module

public import impl.Combine
public import impl.Execution
public import impl.Setup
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
any address that is not of this machine, as do shards. Every other user of the machine can still connect.

`impl.Setup` reads the arguments and decides all of that: here are only the sockets, the threads and the files. -/

/-- What takes the lines of the log, if there is one: each line is added to a file as it comes. -/
def logTo : Setup.Log → IO (Option (String → IO Unit))
  | .none => return none
  | .standardError => return some (IO.eprintln ·)
  | .file path => do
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

/-- Listens where a flag says. If that cannot be, such as at a port that is taken, the error names the flag. -/
def listenAt (name value : String) (address : UInt32) (port : UInt16) : IO Socket :=
  try Socket.listen address port catch e => throw <| .userError s!"{name}: cannot listen at {value}: {e}"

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

/-- What a worker calls itself in the results of its actions, by `Metadata.called`: after its machine, if that has a name for
actions that run on several, and else after this host, whose name is nothing if the system does not say it. `Metadata.named` sees
to its length. -/
def workerName (node : Option Setup.Node) : IO String := do
  let host ← try Std.Async.System.getHostName catch _ => pure ""
  return Metadata.called (node.map (·.name)) host

/-- The machine of a worker as the pool takes it. -/
def nodeOf (node : Option Setup.Node) : Option Pool.Node :=
  node.map fun node => { name := node.name, address := node.address, location := node.location }

/-- Does what a role is to do, for ever. -/
def run : Setup.Role → IO Unit
  | .server setup machine log => do
    let cache ← match setup.shards with
      | none => Cache.new setup.memory
      | some (names, addresses) => Cache.shards <$> Shards.new names addresses setup.memory
    let pool ← Pool.new (Combine.results (return .ofCache cache (← cache.group)))
    let log ← logTo log
    if let some directory := setup.execute then
      pool.work (← Execution.Worker.new directory (← workerName machine.node)) (return .ofCache cache (← cache.group)) machine.key
        machine.devices (nodeOf machine.node)
    let service ← if setup.runsActions then pure (← Execution.Executor.new cache pool.run (note := log.getD fun _ => pure ())).service
      else pure cache.service
    let service := match log with
      | some write => logged write service
      | none => service
    let listening ← listenAt "--listen" setup.clients.said setup.clients.address setup.clients.port
    announce "listening on grpc://" setup.clients.said listening
    if let some workers := setup.workers then
      let listening ← listenAt "--workers" workers.said workers.address workers.port
      announce "workers connect to " workers.said listening
      discard <| IO.asTask (prio := .dedicated) (Workers.serve pool cache listening)
    acceptAll listening service
  | .shard setup => do
    let listening ← listenAt "--listen" setup.listen.said setup.listen.address setup.listen.port
    announce "a shard at " setup.listen.said listening
    ShardServer.serve (← Locked.new setup.memory) listening
  | .worker setup machine => do
    Workers.work setup.address setup.port (← Execution.Worker.new setup.directory (← workerName machine.node)) machine.key
      machine.devices (← Cache.new setup.memory) (node := nodeOf machine.node)

public def main (args : List String) : IO UInt32 := do
  match Setup.read args with
  | .error e => IO.eprintln e; return 2
  | .ok role => run role; return 0
