module

public import impl.Execution
public import impl.ShardServer
public import impl.Socket
public import impl.Workers

/-! The one program, whose first argument says what it is to be.

`rbe server` holds everything in memory, evicts what was not used for longest once that is full, and
has no authentication, so it listens on this machine alone unless told otherwise. It runs actions too
if it has `--execute`, itself, or `--workers`, on the workers that connect there.

`rbe worker` runs actions for a server, at most `--jobs` at once, in directories that it makes and
removes below `--directory`. Input files stay there for the next actions, in `rbe-shared`: up to 8 GiB, and
about half of the space there is.

`rbe shard` keeps blobs and results in memory for a server with `--shards`, which then has none itself. The server
can be given any number of them, always in the same order.

Anyone who can connect to a server that runs actions can run commands as the user that they run as, so
such a server and its workers refuse any address that is not of this machine, as do shards. Every other user of the
machine can still connect. -/

def usage : String :=
  "usage: rbe server [--listen=ADDRESS:PORT] [--memory=GIB | --shards=ADDRESS:PORT,...] [--log] [--execute=DIRECTORY [MACHINE] | --workers=ADDRESS:PORT]
       rbe shard --listen=ADDRESS:PORT [--memory=GIB]
       rbe worker --server=ADDRESS:PORT --directory=DIRECTORY [--memory=GIB] [MACHINE]
MACHINE: [--jobs=N | --devices=DEVICES] [--platform=NAME=VALUE,...]
DEVICES: such as '8 cpu, 2 board(2 pair(2 gpu))'; --jobs=8 is '8 cpu'"

/-- Has each call write a line to standard error once it is answered. -/
def logged (service : Grpc.Service) : Grpc.Service := fun path => (service path).map fun make => do
  let handler ← make
  let start ← IO.monoMsNow
  let line (reply : Grpc.Reply) : IO Grpc.Reply := do
    let method := (path.splitOn "/").getLast!
    IO.eprintln s!"{method} {reply.status.code} {reply.messages.foldl (· + ·.size) 0}B {(← IO.monoMsNow) - start}ms"
    return reply
  return { handler with finish := do
    match ← handler.finish with
    | .now reply => return .now (← line reply)
    | .later reply abandon => return .later (← IO.mapTask (fun r => do line (← IO.ofExcept r)) reply) abandon }

/-- The most bytes to take from a connection at once. -/
def readSize : USize := 262144

/-- Sends all there is to send for now. -/
partial def sendOutput (client : Socket) (conn : Grpc.Conn) : IO Grpc.Conn := do
  let (output, conn) := conn.takeOutput
  if output.size == 0 then return conn
  client.send output
  sendOutput client conn

/-- Serves one connection until either side closes it. -/
def serve (client : Socket) (service : Grpc.Service) : IO Unit := do
  let waker ← try Waker.new catch e => do client.close; throw e
  -- Nothing may use the waker once it is closed: the system gives its number to another connection.
  let isOpen ← Std.Mutex.new true
  let abandoned ← IO.mkRef ∅
  let mut conn : Grpc.Conn := { abandoned, wake := isOpen.atomically do if ← get then waker.wake }
  try
    let mut input := ByteArray.empty -- our SETTINGS do not wait for the client
    repeat
      let (used, next) ← conn.receive service input
      conn := next
      repeat -- until the client sends more
        conn ← conn.collect
        conn ← sendOutput client conn
        if conn.http.closed || conn.pending.isEmpty then break
        if ← client.wait waker then break
      if conn.http.closed then break
      let kept := input.size - used
      input ← client.recv input used.toUSize readSize
      if input.size == kept then break
    client.finish
  catch _ => pure () -- the client went away
  for (_, abandon) in ← abandoned.get do abandon
  isOpen.atomically do
    set false
    try waker.close catch _ => pure ()
  try client.close catch _ => pure ()

/-- The least memory to give the cache, in GiB: it has to fit any blob that we accept. -/
def minMemory : Nat := MAX_CAS_BLOB_SIZE_BYTES.toUInt64.toNat / 1073741824 + 1

/-- `--name=value` arguments by name, and `--name` ones with nothing. `none` for anything else, or for
a name that is not one of these or comes twice. -/
def parseArguments (names : List String) (args : List String) : Option (List (String × String)) :=
  args.foldlM (init := []) fun all arg => do
    let name := (arg.splitOn "=").head!
    if !names.contains name || (all.lookup name).isSome then none
    return (name, (arg.drop (name.length + 1)).toString) :: all

/-- What is wrong with the arguments. -/
abbrev Parse := Except String

def number (args : List (String × String)) (name : String) (least default : Nat) : Parse Nat :=
  match args.lookup name with
  | none => return default
  | some value => match value.toNat?.filter (· ≥ least) with
    | some n => return n
    | none => throw s!"{name} is a number, and at least {least}"

def addressOf (name value : String) (thisMachine : Bool) : Parse (UInt32 × UInt16) := do
  let some (address, port) := Shards.readAddress value | throw s!"{name} is an IPv4 address and a port: {value}"
  if thisMachine && address >>> 24 != 127 then
    throw s!"{name} has to be an address of this machine alone where actions run, such as 127.0.0.1:8980"
  return (address, port)

/-- In GiB. -/
def memoryOf (args : List (String × String)) : Parse Nat :=
  return (← number args "--memory" minMemory 4) * 1073741824

/-- Accepts connections, for ever. -/
def acceptAll (listening : Socket) (service : Grpc.Service) : IO Unit := do
  repeat
    try
      let client ← listening.accept
      discard <| IO.asTask (prio := .dedicated) (serve client service)
    catch e => -- such as too many open files, which passes when clients leave
      IO.eprintln s!"cannot accept a connection: {e}"
      IO.sleep 100

/-- Says where a server listens: with port 0, the system chose one. -/
def announce (what : String) (listen : String) (s : Socket) : IO Unit := do
  IO.println s!"{what}{(listen.splitOn ":").head!}:{← s.port}"
  (← IO.getStdout).flush

/-- The platform properties of a worker, as `Platform.keyOf`, and its devices: `--jobs` is short for that many cores. -/
def machine (args : List (String × String)) : Parse (String × String) := do
  if (args.lookup "--jobs").isSome && (args.lookup "--devices").isSome then throw "either --jobs or --devices"
  let properties ← Platform.readProperties ((args.lookup "--platform").getD "")
  if properties.any fun p => p.1 == "devices" || p.1 == "within" then
    throw "what a worker has goes into --devices, and not into --platform"
  let devices := (args.lookup "--devices").getD s!"{← number args "--jobs" 1 8} cpu"
  if (Platform.deviceNames (← Platform.readItems devices)).isEmpty then throw "a worker needs a device"
  return (Platform.keyOf properties, devices)

def server (args : List (String × String)) : Parse (IO Unit) := do
  let execute := args.lookup "--execute"
  let workers := args.lookup "--workers"
  if execute.isSome && workers.isSome then throw "either --execute or --workers"
  if execute == some "" then throw "--execute needs a directory"
  if execute.isNone && ["--jobs", "--devices", "--platform"].any (fun name => (args.lookup name).isSome) then
    throw "--jobs, --devices and --platform go with --execute"
  let listen := (args.lookup "--listen").getD "127.0.0.1:8980"
  let (address, port) ← addressOf "--listen" listen (execute.isSome || workers.isSome)
  let forWorkers ← workers.mapM (addressOf "--workers" · true)
  let memory ← memoryOf args
  let shards ← (args.lookup "--shards").mapM fun names => do
    if (args.lookup "--memory").isSome then throw "--memory is for the shards to have, and not for a server with --shards"
    return (names, ← (names.splitOn ",").mapM (addressOf "--shards" · true))
  let (key, devices) ← machine args
  return do
    let cache ← match shards with
      | none => Cache.new memory
      | some (names, addresses) => Cache.shards <$> Shards.new names addresses
    let pool ← Pool.new
    if let some directory := execute then
      pool.work (← Execution.Worker.new directory) (return .ofCache cache (← cache.group)) key devices
    let service ← if execute.isNone && workers.isNone then pure cache.service
      else pure (← Execution.Executor.new cache pool.run).service
    let service := if (args.lookup "--log").isSome then logged service else service
    let listening ← Socket.listen address port
    announce "listening on grpc://" listen listening
    if let some (address, port) := forWorkers then
      let listening ← Socket.listen address port
      announce "workers connect to " (workers.getD "") listening
      discard <| IO.asTask (prio := .dedicated) (Workers.serve pool cache listening)
    acceptAll listening service

def shard (args : List (String × String)) : Parse (IO Unit) := do
  let some listen := args.lookup "--listen" | throw "--listen is missing"
  let (address, port) ← addressOf "--listen" listen true
  let memory ← memoryOf args
  return do
    let listening ← Socket.listen address port
    announce "a shard at " listen listening
    ShardServer.serve (← Locked.new memory) listening

def worker (args : List (String × String)) : Parse (IO Unit) := do
  let some server := args.lookup "--server" | throw "--server is missing"
  let some directory := (args.lookup "--directory").filter (!·.isEmpty) | throw "--directory is missing"
  let (address, port) ← addressOf "--server" server true
  let memory ← memoryOf args
  let (key, devices) ← machine args
  return do Workers.work address port (← Execution.Worker.new directory) key devices (← Cache.new memory)

public def main (args : List String) : IO UInt32 := do
  let role := match args with
    | "server" :: args => (parseArguments ["--listen", "--memory", "--execute", "--jobs", "--devices", "--platform",
        "--workers", "--shards", "--log"] args).map server
    | "shard" :: args => (parseArguments ["--listen", "--memory"] args).map shard
    | "worker" :: args => (parseArguments ["--server", "--directory", "--jobs", "--devices", "--platform", "--memory"] args).map worker
    | _ => none
  match role with
  | none => IO.eprintln usage; return 2
  | some (.error e) => IO.eprintln e; return 2
  | some (.ok run) => run; return 0
