module

public import impl.Combine
public import impl.Execution
public import impl.ShardServer
public import impl.Socket
public import impl.Workers
public import Std.Async.System

/-! The one program, whose first argument says what it is to be.

`rbe server` holds everything in memory, evicts what was not used for longest once that is full, and has no authentication, so it listens on
this machine alone unless told otherwise. It runs actions too if it has `--execute`, itself, or `--workers`, on the workers that connect
there.

`rbe worker` runs actions for a server, at most `--jobs` at once, in directories that it makes and removes below `--directory`. Input files
stay there for the next actions, in `rbe-shared`: up to 8 GiB, and about half of the space there is. A result names the worker that ran
the action: by its `--node`, or else by the name of its host.

`rbe shard` keeps blobs and results in memory for a server with `--shards`, which then has none itself: its `--memory` is for what clients
are about to get. The server can be given any number of shards, always in the same order.

Anyone who can connect to a server that runs actions can run commands as the user that they run as, so such a server and its workers refuse
any address that is not of this machine, as do shards. Every other user of the machine can still connect. -/

/-- The least memory to give the cache, in GiB: it has to fit any blob that we accept. -/
def minMemory : Nat := MAX_CAS_BLOB_SIZE_BYTES.toUInt64.toNat / 1073741824 + 1

/-- What a role has if a flag is left out. -/
def defaultListen : String := "127.0.0.1:8980"
def defaultMemory : Nat := 4
def defaultJobs : Nat := 8

def usage : String :=
  s!"usage: rbe server [--listen=ADDRESS:PORT] [--memory=GIB] [--shards=ADDRESS:PORT,...] [--log[=FILE]] \
    [--execute=DIRECTORY [MACHINE] | --workers=ADDRESS:PORT]
       rbe shard --listen=ADDRESS:PORT [--memory=GIB]
       rbe worker --server=ADDRESS:PORT --directory=DIRECTORY [--memory=GIB] [MACHINE]
MACHINE: [--jobs=N | --devices=DEVICES] [--platform=NAME=VALUE,...] [--node=NAME [--address=HOST] [--location=PLACES]]
DEVICES: such as '8 cpu, 2 board(2 pair(2 gpu))'; --jobs=8 is '8 cpu'
PLACES: such as 'spine1/leaf3/ultra2', for actions that run on several machines
If left out: --listen={defaultListen} for a server, --memory={defaultMemory}, in GiB and at least {minMemory}, and --jobs={defaultJobs}. \
    --log alone writes to standard error."

/-- What takes the lines of the log, if there is one: standard error with `--log` alone, and the file that it names else, to which
each line is added as it comes. -/
def logTo (args : List (String × String)) : IO (Option (String → IO Unit)) :=
  match args.lookup "--log" with
  | none => return none
  | some "" => return some (IO.eprintln ·)
  | some path => do
    let file ← IO.FS.Handle.mk path .append
    return some fun line => do
      file.putStrLn line
      file.flush

/-- Has each call write a line to the log once it is answered: `Grpc.Reply.logged`, in `impl.Plain`, says what is in it. -/
def logged (write : String → IO Unit) (service : Grpc.Service) : Grpc.Service := fun path => (service path).map fun make => do
  let handler ← make
  let start ← IO.monoMsNow
  let line (reply : Grpc.Reply) : IO Grpc.Reply := do
    let method := (path.splitOn "/").getLast!
    write (reply.logged method ((← IO.monoMsNow) - start))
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
  if output.size == 0 then return ← conn.settle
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

/-- What is wrong with the arguments: the flag first, where it is about one. -/
abbrev Parse := Except String

/-- `--name=value` arguments by name, and `--name` ones with nothing. Anything else is refused, and so is a name that is not one of
these or comes twice: the error says which it is, and what there is. -/
def parseArguments (names : List String) (args : List String) : Parse (List (String × String)) :=
  args.foldlM (init := []) fun all arg => do
    let name := (arg.splitOn "=").head!
    if !names.contains name then throw s!"{Affinity.short name} is no flag here: there are {" ".intercalate names}"
    if (all.lookup name).isSome then throw s!"{name} is there twice"
    return (name, (arg.drop (name.length + 1)).toString) :: all

/-- A flag that is a number `of` something, and what it is if the flag is left out. -/
def number (args : List (String × String)) (name : String) (least default : Nat) (of : String := "") : Parse Nat :=
  match args.lookup name with
  | none => return default
  | some value => match value.toNat?.filter (· ≥ least) with
    | some n => return n
    | none => throw s!"{name} is a number{of}, and at least {least}: not {Affinity.short value}"

/-- What is wrong with the value of a flag, with the flag before it. -/
def ofFlag (name : String) (r : Except String α) : Parse α := r.mapError fun e => s!"{name}: {e}"

/-- Listens where a flag says. If that cannot be, such as at a port that is taken, the error names the flag. -/
def listenAt (name value : String) (address : UInt32) (port : UInt16) : IO Socket :=
  try Socket.listen address port catch e => throw <| .userError s!"{name}: cannot listen at {value}: {e}"

def addressOf (name value : String) (thisMachine : Bool) : Parse (UInt32 × UInt16) := do
  let some (address, port) := Shards.readAddress value | throw s!"{name} is an IPv4 address and a port: {value}"
  if thisMachine && address >>> 24 != 127 then
    throw s!"{name} has to be an address of this machine alone where actions run, such as 127.0.0.1:8980"
  return (address, port)

/-- In GiB. -/
def memoryOf (args : List (String × String)) : Parse Nat :=
  return (← number args "--memory" minMemory defaultMemory " of GiB") * 1073741824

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
def machine (args : List (String × String)) : Parse (String × String × Option Pool.Node) := do
  if (args.lookup "--jobs").isSome && (args.lookup "--devices").isSome then throw "either --jobs or --devices"
  let properties ← ofFlag "--platform" (Platform.readProperties ((args.lookup "--platform").getD ""))
  if let some why := Platform.refusedOfWorker properties then throw why
  let devices := (args.lookup "--devices").getD s!"{← number args "--jobs" 1 defaultJobs} cpu"
  let said := if (args.lookup "--devices").isSome then "--devices" else "--jobs"
  if (Platform.deviceNames (← ofFlag said (Platform.readItems devices))).isEmpty then throw s!"{said}: a worker needs a device"
  let node ← match args.lookup "--node" with
    | none =>
      if (args.lookup "--address").isSome || (args.lookup "--location").isSome then
        throw "--address and --location go with --node"
      pure none
    | some name =>
      if name.isEmpty || !name.all (fun c => c.isAlphanum || c == '_' || c == '-' || c == '.') || name.length > 60 then
        throw "--node is a name of letters, digits, '_', '-' and '.'"
      let word (s : String) := !s.isEmpty && s.all fun c => c.isAlphanum || c == '_' || c == '-' || c == '.' || c == ':'
      let address := (args.lookup "--address").getD name
      let location := (args.lookup "--location").getD ""
      if !word address then throw "--address has letters, digits, '_', '-', '.' and ':'"
      if !((location.splitOn "/").filter (!·.isEmpty)).all word then
        throw "--location is places of letters, digits, '_', '-', '.' and ':', with '/' between them"
      pure (some { name, address, location : Pool.Node })
  -- The device that only this machine has: see `Platform.nodeKind`.
  let devices := match node with
    | none => devices
    | some node => s!"{devices}, 1 {Platform.nodeKind node.name}"
  -- What can be wrong now is what the device of the machine adds, such as one device too many.
  discard <| ofFlag "--node" ((Platform.readItems devices).mapError fun e => s!"with the device that stands for the machine, {e}")
  return (Platform.keyOf properties, devices, node)

/-- What a worker calls itself in the results of its actions, by `Metadata.called`: after its machine, if that has a name for
actions that run on several, and else after this host, whose name is nothing if the system does not say it. `Metadata.named` sees
to its length. -/
def workerName (node : Option Pool.Node) : IO String := do
  let host ← try Std.Async.System.getHostName catch _ => pure ""
  return Metadata.called (node.map (·.name)) host

def server (args : List (String × String)) : Parse (IO Unit) := do
  let execute := args.lookup "--execute"
  let workers := args.lookup "--workers"
  if execute.isSome && workers.isSome then throw "either --execute or --workers"
  if execute == some "" then throw "--execute needs a directory"
  if execute.isNone && ["--jobs", "--devices", "--platform", "--node", "--address", "--location"].any
      (fun name => (args.lookup name).isSome) then
    throw "--jobs, --devices, --platform and --node go with --execute"
  let listen := (args.lookup "--listen").getD defaultListen
  let (address, port) ← addressOf "--listen" listen (execute.isSome || workers.isSome)
  let forWorkers ← workers.mapM (addressOf "--workers" · true)
  let memory ← memoryOf args
  let shards ← (args.lookup "--shards").mapM fun names => do
    return (names, ← (names.splitOn ",").mapM (addressOf "--shards" · true))
  let (key, devices, node) ← machine args
  return do
    let cache ← match shards with
      | none => Cache.new memory
      | some (names, addresses) => Cache.shards <$> Shards.new names addresses memory
    let pool ← Pool.new (Combine.results (return .ofCache cache (← cache.group)))
    let log ← logTo args
    if let some directory := execute then
      pool.work (← Execution.Worker.new directory (← workerName node)) (return .ofCache cache (← cache.group)) key devices node
    let service ← if execute.isNone && workers.isNone then pure cache.service
      else pure (← Execution.Executor.new cache pool.run (note := log.getD fun _ => pure ())).service
    let service := match log with
      | some write => logged write service
      | none => service
    let listening ← listenAt "--listen" listen address port
    announce "listening on grpc://" listen listening
    if let some (address, port) := forWorkers then
      let listening ← listenAt "--workers" (workers.getD "") address port
      announce "workers connect to " (workers.getD "") listening
      discard <| IO.asTask (prio := .dedicated) (Workers.serve pool cache listening)
    acceptAll listening service

def shard (args : List (String × String)) : Parse (IO Unit) := do
  let some listen := args.lookup "--listen" | throw "--listen is missing"
  let (address, port) ← addressOf "--listen" listen true
  let memory ← memoryOf args
  return do
    let listening ← listenAt "--listen" listen address port
    announce "a shard at " listen listening
    ShardServer.serve (← Locked.new memory) listening

def worker (args : List (String × String)) : Parse (IO Unit) := do
  let some server := args.lookup "--server" | throw "--server is missing"
  let some directory := (args.lookup "--directory").filter (!·.isEmpty) | throw "--directory is missing"
  let (address, port) ← addressOf "--server" server true
  let memory ← memoryOf args
  let (key, devices, node) ← machine args
  return do
    Workers.work address port (← Execution.Worker.new directory (← workerName node)) key devices (← Cache.new memory)
      (node := node)

public def main (args : List String) : IO UInt32 := do
  -- A flag that is not known is named, above the usage: what is wrong with the value of one that is, is said alone.
  let parsed (names : List String) (args : List String) := (parseArguments names args).mapError fun e => s!"{e}\n{usage}"
  let role := match args with
    | "server" :: args => some (parsed ["--listen", "--memory", "--execute", "--jobs", "--devices", "--platform",
        "--workers", "--shards", "--log", "--node", "--address", "--location"] args >>= server)
    | "shard" :: args => some (parsed ["--listen", "--memory"] args >>= shard)
    | "worker" :: args => some (parsed ["--server", "--directory", "--jobs", "--devices", "--platform", "--memory",
        "--node", "--address", "--location"] args >>= worker)
    | _ => none
  match role with
  | none => IO.eprintln usage; return 2
  | some (.error e) => IO.eprintln e; return 2
  | some (.ok run) => run; return 0
