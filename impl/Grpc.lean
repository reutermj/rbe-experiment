module

public import impl.Http2
public import spec.external.grpc.Status

/-! gRPC over HTTP/2, the server side (https://github.com/grpc/grpc/blob/master/doc/PROTOCOL-HTTP2.md). Without compression, which no client
may use before the server says it supports it. Tested, not proved. -/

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
/-- For requests above one of our limits. -/
def resourceExhausted (message : String) : Status := { code := RPC_RESOURCE_EXHAUSTED, message }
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
  /-- What to run, once, when the messages are sent, or nobody waits for them any more. -/
  done : Option (BaseIO Unit) := none
  /-- How the call went, where a message says so and `status` is `ok` whatever came of it, as with `Execute`: the status that the
  client has then. For the log alone: `impl.Plain` has the line. -/
  told : Option Status := none
deriving Inhabited

def Reply.one (message : ByteArray) : Reply := { status := ok, messages := #[.ofByteArray (messageHeader message.size ++ message)] }

/-- A reply, or a task that makes it, for one that takes long enough to be worth another thread. `abandon` is run if nobody waits for that
any more: the client gave up on the call, or went away. -/
inductive Answer where
  | now (reply : Reply)
  | later (reply : Task (Except IO.Error Reply)) (abandon : BaseIO Unit := pure ())

/-- Messages that a call sends before its reply, while that is made on another thread. Nothing is kept here of what is to be sent:
whoever has this says what there is when asked. -/
structure Early where
  /-- The messages to send now, each after its `messageHeader`. The connection's thread asks, whenever it is woken, until the reply
  is there or nobody waits for it any more. -/
  take : BaseIO (Array Bytes)
  /-- Is given what to run, on any thread, when `take` may have something: the connection's `wake`. -/
  listen : BaseIO Unit → BaseIO Unit

/-- What a call does with its request: `message` with each message, `finish` once it is complete. A call that `message` refuses ends there.
`early` is asked once `finish` gave a reply that comes `later`. -/
structure Handler where
  message : Bytes → IO (Except Status Unit)
  finish : IO Answer
  early : BaseIO (Option Early) := pure none

/-- Answers now, or on another thread if the work is `large`. `reply` is a function for all of the work to be there: what an `IO` action
does before its first effect may happen when it is made. -/
def answering (large : Bool) (reply : Unit → IO Reply) : IO Answer :=
  if large then return .later (← IO.asTask (do reply (← pure ()))) else return .now (← reply ())

/-- A call with one request message. -/
def unary (f : ByteArray → IO Answer) : IO Handler := do
  let request ← IO.mkRef (none : Option ByteArray)
  return {
    message := fun m => do
      if (← request.get).isSome then return .error (invalidArgument "more than one request message")
      request.set (some m.toByteArray)
      return .ok ()
    finish := do
      let some m ← request.get | return .now { status := invalidArgument "no request message" }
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

private def Call.finish (call : Call) : IO Answer := do
  if (← call.buffer.get).size > 0 then
    return .now { status := invalidArgument "the request ends within a message" }
  call.handler.finish

/-- A call whose request is complete, and whose reply another thread makes. -/
structure Pending where
  id : UInt32
  reply : Task (Except IO.Error Reply)
  /-- Runs the connection's `wake`, once `reply` is there. -/
  woken : Task Unit
  early : Option Early := none

/-- The most replies in the making on other threads for one connection. -/
def maxPending : Nat := 100

/-- The most calls of one connection that its client gave up on, and whose reply is still being made. -/
def maxAbandoned : Nat := 1000

/-- A connection and its calls. -/
structure Conn where
  /-- Is run, on any thread, when a reply is there for `collect` to take, or was abandoned: so perhaps after the connection is closed. -/
  wake : BaseIO Unit
  /-- What to run for each of `pending` if nobody waits for it any more, and for each of `sending` once it is sent, or nobody waits for it.
  Not in those, for whoever closes the connection after an error, and has no `Conn` then. -/
  abandoned : IO.Ref (Std.HashMap UInt32 (BaseIO Unit))
  http : Http2.Conn := .new
  calls : Std.HashMap UInt32 Call := ∅
  pending : Array Pending := #[]
  /-- The calls that have a reply with something to run once it is sent. -/
  sending : Array UInt32 := #[]
  /-- `woken` of those that the client gave up on, but for some that have ended since. Not the replies: those may be large, and nobody
  counts them any more. -/
  left : Array (Task Unit) := #[]

private def responseHeaders : Array Header :=
  #[.ofStrings ":status" "200", .ofStrings "content-type" "application/grpc"]

private def Conn.reply (c : Conn) (id : UInt32) (r : Reply) : Conn :=
  let status := #[Header.ofStrings "grpc-status" (toString r.status.code)]
  let trailers := if r.status.message.isEmpty then status
    else status.push (.ofStrings "grpc-message" r.status.message)
  -- After messages that went out early, an error is the trailers of the response that they began.
  let began := c.http.streams[id]?.any (·.started)
  let http := if r.status.code == RPC_OK then
      c.http.respond id (some responseHeaders) r.messages trailers
    else c.http.respond id none #[] (if began then trailers else responseHeaders ++ trailers)
  { c with http, calls := c.calls.erase id }

/-- `Conn.reply`, and has `done` run in time. -/
private def Conn.replyWith (c : Conn) (id : UInt32) (r : Reply) : BaseIO Conn := do
  let some done := r.done | return c.reply id r
  c.abandoned.modify (·.insert id done)
  return { c.reply id r with sending := c.sending.push id }

/-- Runs what waits for replies to be sent, for those that are. -/
def Conn.settle (c : Conn) : BaseIO Conn := do
  if c.sending.isEmpty then return c
  let (left, sent) := c.sending.partition c.http.streams.contains
  for id in sent do
    -- There is nothing if the client gave the call up.
    if let some done ← c.abandoned.modifyGet fun all => (all[id]?, all.erase id) then done
  return { c with sending := left }

private def header (headers : Array Header) (name : String) : String :=
  match headers.find? (·.name == name.toUTF8) with
  | some h => (String.fromUTF8? h.value).getD ""
  | none => ""

/-- Runs `wake` once `reply` is there. A function of its own so that the task holds on to nothing but these: Lean copies whatever a task can
reach before each change to it, so holding on to a `Conn` has every upload on it copied with each of its messages. -/
@[noinline] private def wakeAfter (reply : Task (Except IO.Error Reply)) (wake : BaseIO Unit) :
    BaseIO (Task Unit) :=
  BaseIO.mapTask (fun _ => wake) reply (sync := true)

/-- Takes the replies that other threads have made, and of each call that has none yet the messages that it sends before. -/
def Conn.collect (c : Conn) : IO Conn := do
  if c.pending.isEmpty then return c
  let mut left := #[]
  let mut c := c
  let pending := c.pending
  c := { c with pending := #[] }
  for p in pending do
    if ← IO.hasFinished p.reply then
      IO.wait p.woken -- which comes right after
      c.abandoned.modify (·.erase p.id)
      c ← c.replyWith p.id (← IO.ofExcept p.reply.get)
    else
      if let some early := p.early then
        let messages ← early.take
        if !messages.isEmpty then c := { c with http := c.http.push p.id responseHeaders messages }
      left := left.push p
  return { c with pending := left }

/-- For a call that the client gave up on. Its reply is not waited for. -/
private def Conn.abandon (c : Conn) (id : UInt32) : IO Conn := do
  if let some abandon := (← c.abandoned.get)[id]? then abandon
  c.abandoned.modify (·.erase id)
  let left ← (c.left ++ (c.pending.filter (·.id == id)).map (·.woken)).filterM fun t => return !(← IO.hasFinished t)
  return { c with calls := c.calls.erase id, pending := c.pending.filter (·.id != id), left }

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
    if c.left.size ≥ maxAbandoned && !(← c.left.anyM fun t => IO.hasFinished t) then
      return c.reply id { status := resourceExhausted "too many calls that were given up on still run" }
    match ← call.finish with
    | .now reply => c.replyWith id reply
    | .later reply abandon =>
      c.abandoned.modify (·.insert id do
        abandon
        discard <| BaseIO.mapTask (t := reply) fun
          | .ok { done := some done, .. } => done
          | _ => pure ())
      if h : c.pending.size ≥ maxPending then discard <| IO.wait (c.pending[0]'(by unfold maxPending at h; omega)).reply
      let c ← c.collect
      let woken ← wakeAfter reply c.wake
      let early ← call.handler.early
      if let some early := early then early.listen c.wake
      return { c with calls := c.calls.erase id, pending := c.pending.push { id, reply, woken, early } }
  | .reset id => c.abandon id

/-- Takes in bytes from the client, and says how many of them it is done with. The rest has to come again, followed by more. -/
def Conn.receive (c : Conn) (service : Service) (input : ByteArray) : IO (Nat × Conn) := do
  let { wake, abandoned, http, calls, pending, sending, left } := c
  let (events, used, http) := http.receive input
  let mut c : Conn := { wake, abandoned, http, calls, pending, sending, left }
  for e in events do
    c ← c.event service e
  return (used, c)

/-- Some bytes to send now, or none if there are none. -/
def Conn.takeOutput (c : Conn) : ByteArray × Conn :=
  let { wake, abandoned, http, calls, pending, sending, left } := c
  let (output, http) := http.takeOutput
  (output, { wake, abandoned, http, calls, pending, sending, left })

end Grpc
