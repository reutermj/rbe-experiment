module

public import Std.Async.TCP
public import impl.Cache

/-! The cache server: `server [--listen=ADDRESS:PORT] [--log]`. It holds everything in memory, and
has no authentication, so it listens on this machine alone unless told otherwise. -/

open Std.Async.TCP Std.Net

/-- Has each call write a line to standard error once it is answered. -/
def logged (service : Grpc.Service) : Grpc.Service := fun path => (service path).map fun make => do
  let handler ← make
  let start ← IO.monoMsNow
  return { handler with finish := do
    let reply ← handler.finish
    let method := (path.splitOn "/").getLast!
    IO.eprintln s!"{method} {reply.status.code} {reply.messages.size}B {(← IO.monoMsNow) - start}ms"
    return reply }

/-- The most bytes to take from a connection at once. Each time costs a wait for another thread. -/
def readSize : UInt64 := 262144

/-- Serves one connection until either side closes it. -/
def serve (client : Socket.Client) (service : Grpc.Service) : IO Unit := do
  try
    client.noDelay
    let mut conn : Grpc.Conn := {}
    let mut input := ByteArray.empty -- our SETTINGS do not wait for the client
    repeat
      let (output, next) ← conn.step service input
      conn := next
      if output.size > 0 then (client.send output).block
      if conn.http.closed then break
      let some bytes ← (client.recv? readSize).block | break
      input := bytes
    client.shutdown.block
  catch _ => pure () -- the client went away
  client.close

def parseListen (s : String) : Option SocketAddress := do
  let [address, port] := s.splitOn ":" | none
  let port ← port.toNat?
  if port ≥ 65536 then none
  return .v4 { addr := ← IPv4Addr.ofString address, port := port.toUInt16 }

public def main (args : List String) : IO UInt32 := do
  let mut listen := "127.0.0.1:8980"
  let mut log := false
  for arg in args do
    if arg == "--log" then log := true
    else if arg.startsWith "--listen=" then listen := (arg.drop 9).toString
    else
      IO.eprintln s!"unknown argument {arg}; usage: server [--listen=ADDRESS:PORT] [--log]"
      return 2
  let some address := parseListen listen
    | IO.eprintln s!"not an IPv4 address and port: {listen}"; return 2
  let cache ← Cache.new
  let service := if log then logged cache.service else cache.service
  let server ← Socket.Server.mk
  server.bind address
  server.listen 128
  -- With port 0, the system chose one.
  let .v4 bound ← server.getSockName | return 1
  IO.println s!"listening on grpc://{bound.addr}:{bound.port}"
  (← IO.getStdout).flush
  repeat
    let client ← server.accept.block
    discard <| IO.asTask (prio := .dedicated) (serve client service)
  return 0
