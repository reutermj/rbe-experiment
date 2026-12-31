module

public import impl.Execution
public import impl.Socket

/-! The server: `server [--listen=ADDRESS:PORT] [--memory=GIB] [--execute=DIRECTORY [--jobs=N]] [--log]`.
It holds everything in memory, evicts what was not used for longest once that is full, and has no
authentication, so it listens on this machine alone unless told otherwise.

With `--execute` it runs actions, too, at most `N` at once, in directories that it makes and removes
below that one. Anyone who can connect can then run commands as the user that the server runs as, so it
refuses to listen anywhere but on this machine. Every other user of the machine can still connect. -/

def usage : String :=
  "usage: server [--listen=ADDRESS:PORT] [--memory=GIB] [--execute=DIRECTORY [--jobs=N]] [--log]"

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
    | .later reply => return .later (← IO.mapTask (fun r => do line (← IO.ofExcept r)) reply) }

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
  let waker ← Waker.new
  let mut conn : Grpc.Conn := { wake := waker.wake }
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
  conn.settle
  try waker.close catch _ => pure ()
  try client.close catch _ => pure ()

/-- `ADDRESS:PORT`, the address as four numbers with dots. -/
def parseListen (s : String) : Option (UInt32 × UInt16) := do
  let [address, port] := s.splitOn ":" | none
  let port ← port.toNat?
  if port ≥ 65536 then none
  let bytes ← (address.splitOn ".").mapM fun part => do
    let n ← part.toNat?
    if n < 256 then some n.toUInt32 else none
  let [a, b, c, d] := bytes | none
  return (a <<< 24 ||| b <<< 16 ||| c <<< 8 ||| d, port.toUInt16)

/-- The least memory to give the cache, in GiB: it has to fit any blob that we accept. -/
def minMemory : Nat := MAX_CAS_BLOB_SIZE_BYTES.toUInt64.toNat / 1073741824 + 1

public def main (args : List String) : IO UInt32 := do
  let mut listen := "127.0.0.1:8980"
  let mut memory := 4
  let mut log := false
  let mut execute := none
  let mut jobs := 8
  for arg in args do
    if arg == "--log" then log := true
    else if arg.startsWith "--listen=" then listen := (arg.drop 9).toString
    else if arg.startsWith "--memory=" then
      let some gib := (arg.drop 9).toString.toNat?.filter (· ≥ minMemory)
        | IO.eprintln s!"--memory is in GiB, and at least {minMemory}"; return 2
      memory := gib
    else if arg.startsWith "--execute=" then execute := some (arg.drop 10).toString
    else if arg.startsWith "--jobs=" then
      let some n := (arg.drop 7).toString.toNat?.filter (· > 0)
        | IO.eprintln "--jobs is at least 1"; return 2
      jobs := n
    else
      IO.eprintln s!"unknown argument {arg}; {usage}"
      return 2
  let some (address, port) := parseListen listen
    | IO.eprintln s!"not an IPv4 address and port: {listen}"; return 2
  let cache ← Cache.new (memory * 1073741824)
  let service ← match execute with
    | none => pure cache.service
    | some directory => do
      if address >>> 24 != 127 then
        IO.eprintln "with --execute, --listen has to be an address of this machine alone, such as 127.0.0.1:8980"
        return 2
      if directory.isEmpty then IO.eprintln "--execute needs a directory"; return 2
      pure (← Execution.Worker.new cache directory jobs).service
  let service := if log then logged service else service
  let server ← Socket.listen address port
  -- With port 0, the system chose one.
  IO.println s!"listening on grpc://{(listen.splitOn ":").head!}:{← server.port}"
  (← IO.getStdout).flush
  repeat
    try
      let client ← server.accept
      discard <| IO.asTask (prio := .dedicated) (serve client service)
    catch e => -- such as too many open files, which passes when clients leave
      IO.eprintln s!"cannot accept a connection: {e}"
      IO.sleep 100
  return 0
