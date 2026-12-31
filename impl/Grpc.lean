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

/-- What comes before a message of `n` bytes: a byte saying it is not compressed, and its length. -/
def messageHeader (n : Nat) : ByteArray :=
  ByteArray.empty |>.push 0 |>.push (n / 16777216).toUInt8 |>.push (n / 65536).toUInt8
    |>.push (n / 256).toUInt8 |>.push n.toUInt8

structure Reply where
  status : Status
  /-- The messages, each after its `messageHeader`, in parts of any size. -/
  messages : Array Bytes := #[]
deriving Inhabited

def Reply.one (message : ByteArray) : Reply := { status := ok, messages := #[.ofByteArray (messageHeader message.size ++ message)] }

/-- What a call does with its request: `message` with each message, `finish` once it is complete.
A call that `message` refuses ends there. -/
structure Handler where
  message : Bytes → IO (Except Status Unit)
  finish : IO Reply

/-- A call with one request message. -/
def unary (f : ByteArray → IO Reply) : IO Handler := do
  let request ← IO.mkRef (none : Option ByteArray)
  return {
    message := fun m => do
      if (← request.get).isSome then return .error (invalidArgument "more than one request message")
      request.set (some m.toByteArray)
      return .ok ()
    finish := do
      let some m ← request.get | return { status := invalidArgument "no request message" }
      f m }

/-- The calls a server answers, by path. -/
abbrev Service := String → Option (IO Handler)

/-- A call in progress. -/
structure Call where
  handler : Handler
  /-- What came of a message that is not complete yet, and of its header. -/
  buffer : IO.Ref ByteArray

/-- The length in the header of a message, the first five of these bytes. -/
private def messageLength (b : Bytes) : Except Status Nat := do
  if b.get 0 != 0 then throw (unimplemented "compressed messages")
  let n := (b.get 1).toNat * 16777216 + (b.get 2).toNat * 65536 + (b.get 3).toNat * 256 + (b.get 4).toNat
  if n > maxMessageSize then throw (resourceExhausted "message too large")
  return n

/-- Takes in the next bytes of the request. A message that is all in `data` is not copied. -/
private def Call.data (call : Call) (data : Bytes) : IO (Except Status Unit) := do
  let mut buffer ← call.buffer.swap .empty
  let mut pos := 0
  while pos < data.size do
    if buffer.size == 0 && pos + 5 ≤ data.size then
      let n ← match messageLength (data.slice pos (pos + 5)) with
        | .ok n => pure n
        | .error e => return .error e
      if pos + 5 + n ≤ data.size then
        if let .error e ← call.handler.message (data.slice (pos + 5) (pos + 5 + n)) then return .error e
        pos := pos + 5 + n
      else
        buffer := (data.slice pos data.size).appendTo (.emptyWithCapacity (min (5 + n) 65536))
        pos := data.size
    else if buffer.size < 5 then
      let next := min data.size (pos + (5 - buffer.size))
      buffer := (data.slice pos next).appendTo buffer
      pos := next
    else
      let n ← match messageLength (.ofByteArray buffer) with
        | .ok n => pure n
        | .error e => return .error e
      let next := min data.size (pos + (5 + n - buffer.size))
      buffer := (data.slice pos next).appendTo buffer
      pos := next
    -- An empty message is complete with its header, and may be the last thing to come.
    if buffer.size ≥ 5 then
      match messageLength (.ofByteArray buffer) with
      | .error e => return .error e
      | .ok n =>
        if buffer.size == 5 + n then
          if let .error e ← call.handler.message ((Bytes.ofByteArray buffer).slice 5 (5 + n)) then
            return .error e
          buffer := .empty
  call.buffer.set buffer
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
    else c.http.respond id none #[] (responseHeaders ++ trailers)
  { http, calls := c.calls.erase id }

private def header (headers : Array Header) (name : String) : String :=
  match headers.find? (·.name == name.toUTF8) with
  | some h => (String.fromUTF8? h.value).getD ""
  | none => ""

private def Conn.event (c : Conn) (service : Service) : Http2.Event → IO Conn
  | .headers id headers => do
    if header headers ":method" != "POST"
        || !(header headers "content-type").startsWith "application/grpc" then
      return { c with http := c.http.respond id none #[] #[.ofStrings ":status" "415"] }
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

/-- Takes in bytes from the client, and says how many of them it is done with. The rest has to come
again, followed by more. -/
def Conn.receive (c : Conn) (service : Service) (input : ByteArray) : IO (Nat × Conn) := do
  let { http, calls } := c
  let (events, used, http) := http.receive input
  let mut c : Conn := { http, calls }
  for e in events do
    c ← c.event service e
  return (used, c)

/-- Some bytes to send now, or none if there are none. -/
def Conn.takeOutput (c : Conn) : ByteArray × Conn :=
  let { http, calls } := c
  let (output, http) := http.takeOutput
  (output, { http, calls })

end Grpc
