module

public import impl.Http2
public import model.service.Rpc

/-! gRPC over HTTP/2, the server side
(https://github.com/grpc/grpc/blob/master/doc/PROTOCOL-HTTP2.md). Without compression, which no
client may use before the server says it supports it. Tested, not proved. -/

public section

namespace Grpc

open Hpack (Header)

/-- The largest message we accept, gRPC's own default. -/
def maxMessageSize : Nat := 4194304

/-- How a call ended. The message must be printable ASCII without `%`. -/
structure Status where
  code : rpc_code
  message : String := ""
deriving Inhabited

def ok : Status := { code := RPC_OK }
/-- gRPC's RESOURCE_EXHAUSTED, for requests above one of our limits. -/
def resourceExhausted (message : String) : Status := { code := 8, message }
def invalidArgument (message : String) : Status := { code := RPC_INVALID_ARGUMENT, message }
def unimplemented (message : String) : Status := { code := RPC_UNIMPLEMENTED, message }

/-- Appends a message to a stream of them: a byte saying it is not compressed, its length, and it. -/
def putMessage (out message : ByteArray) : ByteArray :=
  let n := message.size
  (out |>.push 0 |>.push (n / 16777216).toUInt8 |>.push (n / 65536).toUInt8
    |>.push (n / 256).toUInt8 |>.push n.toUInt8) ++ message

structure Reply where
  status : Status
  /-- The messages, put together by `putMessage`. -/
  messages : ByteArray := .empty
deriving Inhabited

def Reply.one (message : ByteArray) : Reply := { status := ok, messages := putMessage .empty message }

/-- What a call does with its request: `message` with each message, `finish` once it is complete.
A call that `message` refuses ends there. -/
structure Handler where
  message : ByteArray → IO (Except Status Unit)
  finish : IO Reply

/-- A call with one request message. -/
def unary (f : ByteArray → IO Reply) : IO Handler := do
  let request ← IO.mkRef (none : Option ByteArray)
  return {
    message := fun m => do
      if (← request.get).isSome then return .error (invalidArgument "more than one request message")
      request.set (some m)
      return .ok ()
    finish := do
      let some m ← request.get | return { status := invalidArgument "no request message" }
      f m }

/-- The calls a server answers, by path. -/
abbrev Service := String → Option (IO Handler)

/-- A call in progress. -/
structure Call where
  handler : Handler
  /-- What came of a message that is not complete yet. -/
  buffer : IO.Ref ByteArray

private def Call.data (call : Call) (data : ByteArray) : IO (Except Status Unit) := do
  let buffer := (← call.buffer.swap .empty) ++ data
  let mut pos := 0
  while pos + 5 ≤ buffer.size do
    if buffer[pos]! != 0 then return .error (unimplemented "compressed messages")
    let n := buffer[pos + 1]!.toNat * 16777216 + buffer[pos + 2]!.toNat * 65536
      + buffer[pos + 3]!.toNat * 256 + buffer[pos + 4]!.toNat
    if n > maxMessageSize then return .error (resourceExhausted "message too large")
    if pos + 5 + n > buffer.size then break
    if let .error e ← call.handler.message (buffer.extract (pos + 5) (pos + 5 + n)) then
      return .error e
    pos := pos + 5 + n
  call.buffer.set (if pos == 0 then buffer else buffer.extract pos buffer.size)
  return .ok ()

private def Call.finish (call : Call) : IO Reply := do
  if (← call.buffer.get).size > 0 then
    return { status := invalidArgument "the request ends within a message" }
  call.handler.finish

/-- A connection and its calls. -/
structure Conn where
  http : Http2.Conn := .new
  calls : Std.HashMap UInt32 Call := ∅

private def responseHeaders : Array Header :=
  #[.ofStrings ":status" "200", .ofStrings "content-type" "application/grpc"]

private def Conn.reply (c : Conn) (id : UInt32) (r : Reply) : Conn :=
  let status := #[Header.ofStrings "grpc-status" (toString r.status.code)]
  let trailers := if r.status.message.isEmpty then status
    else status.push (.ofStrings "grpc-message" r.status.message)
  let http := if r.status.code == RPC_OK then
      c.http.respond id (some responseHeaders) r.messages trailers
    else c.http.respond id none .empty (responseHeaders ++ trailers)
  { http, calls := c.calls.erase id }

private def header (headers : Array Header) (name : String) : String :=
  match headers.find? (·.name == name.toUTF8) with
  | some h => (String.fromUTF8? h.value).getD ""
  | none => ""

private def Conn.event (c : Conn) (service : Service) : Http2.Event → IO Conn
  | .headers id headers => do
    if header headers ":method" != "POST"
        || !(header headers "content-type").startsWith "application/grpc" then
      return { c with http := c.http.respond id none .empty #[.ofStrings ":status" "415"] }
    let some handler := service (header headers ":path")
      | return c.reply id { status := unimplemented "unknown method" }
    let call := { handler := ← handler, buffer := ← IO.mkRef .empty }
    return { c with calls := c.calls.insert id call }
  | .data id data => do
    let some call := c.calls[id]? | return c -- already answered
    match ← call.data data with
    | .ok () => return c
    | .error status => return c.reply id { status }
  | .finished id => do
    let some call := c.calls[id]? | return c
    return c.reply id (← call.finish)
  | .reset id => return { c with calls := c.calls.erase id }

/-- Takes in bytes from the client, and gives those to send back. -/
def Conn.step (c : Conn) (service : Service) (bytes : ByteArray) : IO (ByteArray × Conn) := do
  let { http, calls } := c
  let (events, http) := http.receive bytes
  let mut c : Conn := { http, calls }
  for e in events do
    c ← c.event service e
  let { http, calls } := c
  let (output, http) := http.takeOutput
  return (output, { http, calls })

end Grpc
