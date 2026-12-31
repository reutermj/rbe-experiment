module

public import impl.Cache
public import impl.Socket

/-! The cache server: `server [--listen=ADDRESS:PORT] [--log]`. It holds everything in memory, and
has no authentication, so it listens on this machine alone unless told otherwise. -/

/-- Has each call write a line to standard error once it is answered. -/
def logged (service : Grpc.Service) : Grpc.Service := fun path => (service path).map fun make => do
  let handler ← make
  let start ← IO.monoMsNow
  return { handler with finish := do
    let reply ← handler.finish
    let method := (path.splitOn "/").getLast!
    IO.eprintln s!"{method} {reply.status.code} {reply.messages.foldl (· + ·.size) 0}B {(← IO.monoMsNow) - start}ms"
    return reply }

/-- The most bytes to take from a connection at once. -/
def readSize : USize := 262144

/-- Serves one connection until either side closes it. -/
def serve (client : Socket) (service : Grpc.Service) : IO Unit := do
  try
    let mut conn : Grpc.Conn := {}
    let mut input := ByteArray.empty -- our SETTINGS do not wait for the client
    repeat
      let (used, next) ← conn.receive service input
      conn := next
      repeat
        let (output, next) := conn.takeOutput
        conn := next
        if output.size == 0 then break
        client.send output
      if conn.http.closed then break
      let kept := input.size - used
      input ← client.recv input used.toUSize readSize
      if input.size == kept then break
    client.finish
  catch _ => pure () -- the client went away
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

public def main (args : List String) : IO UInt32 := do
  let mut listen := "127.0.0.1:8980"
  let mut log := false
  for arg in args do
    if arg == "--log" then log := true
    else if arg.startsWith "--listen=" then listen := (arg.drop 9).toString
    else
      IO.eprintln s!"unknown argument {arg}; usage: server [--listen=ADDRESS:PORT] [--log]"
      return 2
  let some (address, port) := parseListen listen
    | IO.eprintln s!"not an IPv4 address and port: {listen}"; return 2
  let cache ← Cache.new
  let service := if log then logged cache.service else cache.service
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
