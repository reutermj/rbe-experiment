module

public import Std.Data.TreeMap
public import impl.Bytes
public import impl.Hpack
public import spec.claims.Room.Rules

/-! The server side of an HTTP/2 connection (RFC 9113), without I/O: `receive` takes the bytes that came in and gives the events they amount
to; `respond` queues a response; `takeOutput` gives bytes to send, until there are none. Tested, not proved. What is decided
of a client's windows is in `spec.claims.Room.Rules`, with properties: here it is only asked. -/

public section

namespace Http2

open Hpack (Header)

/-- Error codes (section 7). -/
inductive ErrorCode where
  | noError | protocolError | flowControlError | streamClosed | frameSizeError | refusedStream
  | cancel | compressionError | enhanceYourCalm
deriving BEq, Inhabited, Repr

def ErrorCode.toUInt32 : ErrorCode → UInt32
  | noError => 0 | protocolError => 1 | flowControlError => 3 | streamClosed => 5
  | frameSizeError => 6 | refusedStream => 7 | cancel => 8 | compressionError => 9 | enhanceYourCalm => 11

/-- The largest frame we accept, HTTP/2's default for SETTINGS_MAX_FRAME_SIZE. -/
def maxFrameSize : Nat := 16384
/-- The most requests a client may have open. -/
def maxStreams : Nat := 100
/-- The most bytes of compressed headers a request may have. -/
def maxHeaderBlock : Nat := 65536
/-- The largest a window may get (section 6.9.1). -/
def maxWindow : Int := 2147483647

inductive Event where
  | headers (id : UInt32) (headers : Array Header)
  | data (id : UInt32) (data : Bytes)
  /-- The client sent all of the request. -/
  | finished (id : UInt32)
  /-- The client gave the request up. -/
  | reset (id : UInt32)
deriving Inhabited

structure Stream where
  /-- Whether the client can still send on it. -/
  receiving : Bool
  /-- What the client may still send on it. -/
  window : Room.Window := {}
  sendWindow : Int
  /-- Whether the first headers of the response went out. -/
  started : Bool := false
  /-- The response's body so far, and its trailers once `respond` was called. -/
  body : Array Bytes := #[]
  /-- What was sent of it: so many of its parts, and so many bytes of the next. -/
  sentParts : Nat := 0
  sentBytes : Nat := 0
  /-- How many bytes are still to be sent. -/
  unsent : Nat := 0
  trailers : Option ByteArray := none
  /-- How many bytes came on it and went out. -/
  moved : Nat := 0
deriving Inhabited

structure Conn where
  prefaceSeen : Bool := false
  settingsSeen : Bool := false
  decoder : Hpack.Decoder := {}
  /-- A header block whose CONTINUATION frames are still to come: its stream, whether the request ends with it, and its bytes so far. -/
  block : Option (UInt32 × Bool × ByteArray) := none
  streams : Std.TreeMap UInt32 Stream := ∅
  lastId : UInt32 := 0
  /-- What the client may still send on all streams together. -/
  window : Room.Window := (({} : Room.Window).widen).1
  sendWindow : Int := 65535
  peerInitialWindow : Int := 65535
  peerMaxFrame : Nat := 16384
  output : ByteArray := .empty
  events : Array Event := #[]
  /-- How many bytes came on all streams and went out. -/
  moved : Nat := 0
  /-- Set after a connection error; `takeOutput` then gives the last bytes to send. -/
  closed : Bool := false
deriving Inhabited

private abbrev M := EStateM ErrorCode Conn

private def putU32 (out : ByteArray) (v : UInt32) : ByteArray :=
  out |>.push (v >>> 24).toUInt8 |>.push (v >>> 16).toUInt8 |>.push (v >>> 8).toUInt8
    |>.push v.toUInt8

private def getU32 (b : ByteArray) (pos : Nat) : UInt32 :=
  b[pos]!.toUInt32 <<< 24 ||| b[pos + 1]!.toUInt32 <<< 16 ||| b[pos + 2]!.toUInt32 <<< 8
    ||| b[pos + 3]!.toUInt32

private def frameHeader (out : ByteArray) (length : Nat) (type flags : UInt8) (id : UInt32) :
    ByteArray :=
  putU32 (out |>.push (length / 65536).toUInt8 |>.push (length / 256).toUInt8
    |>.push length.toUInt8 |>.push type |>.push flags) id

private def frame (type flags : UInt8) (id : UInt32) (payload : ByteArray) (out : ByteArray) :
    ByteArray :=
  frameHeader out payload.size type flags id ++ payload

private def windowUpdate (id : UInt32) (n : Nat) : ByteArray → ByteArray :=
  frame 8 0 id (putU32 .empty n.toUInt32)

private def rstStream (id : UInt32) (code : ErrorCode) : ByteArray → ByteArray :=
  frame 3 0 id (putU32 .empty code.toUInt32)

private def setting (id : UInt16) (value : Nat) (out : ByteArray) : ByteArray :=
  putU32 (out |>.push (id >>> 8).toUInt8 |>.push id.toUInt8) value.toUInt32

private def write (f : ByteArray → ByteArray) (c : Conn) : Conn :=
  { c with output := f c.output }

/-- A new connection, with our SETTINGS to send. -/
def Conn.new : Conn :=
  let settings := .empty |> setting 3 maxStreams |> setting 6 Hpack.maxHeaderListSize
  write (fun out => out |> frame 4 0 0 settings |> windowUpdate 0 (({} : Room.Window).widen).2) {}

private def emit (e : Event) : M Unit := modify fun c => { c with events := c.events.push e }

/-- Resets one stream, and leaves the connection as it is. -/
private def resetStream (id : UInt32) (code : ErrorCode) : M Unit := do
  let known := (← get).streams.contains id
  modify fun c => write (rstStream id code) { c with streams := c.streams.erase id }
  if known then emit (.reset id)

/-- The client sent all of the request on `id`. -/
private def finish (id : UInt32) : M Unit := do
  modify fun c => { c with streams := c.streams.modify id ({ · with receiving := false }) }
  emit (.finished id)

private def headerBlock (id : UInt32) (endStream : Bool) (block : ByteArray) : M Unit := do
  -- Decoded even for a stream we refuse, since it changes the table.
  let some (headers, decoder) := (← get).decoder.decode block | throw .compressionError
  modify fun c => { c with decoder }
  match (← get).streams[id]? with
  | some s => -- trailers, which end the request
    if !s.receiving then throw .streamClosed
    if !endStream then throw .protocolError
    finish id
  | none =>
    if id ≤ (← get).lastId then
      return -- a stream we answered or reset; the client had not heard yet
    modify fun c => { c with lastId := id }
    if (← get).streams.size ≥ maxStreams then
      resetStream id .refusedStream
      return
    modify fun c => { c with
      streams := c.streams.insert id { receiving := true, sendWindow := c.peerInitialWindow } }
    emit (.headers id headers)
    if endStream then finish id

/-- Removes the padding of a DATA or HEADERS frame. -/
private def unpad (flags : UInt8) (p : Bytes) : M Bytes := do
  if flags &&& 0x8 == 0 then return p
  if p.size == 0 then throw .frameSizeError
  let pad := (p.get 0).toNat
  if pad ≥ p.size then throw .protocolError
  return p.slice 1 (p.size - pad)

private def onData (flags : UInt8) (id : UInt32) (p : Bytes) : M Unit := do
  if id == 0 || id > (← get).lastId then throw .protocolError
  let endStream := flags &&& 0x1 != 0
  let data ← unpad flags p
  let some (window, more) := (← get).window.take p.size | throw .flowControlError
  modify fun c => { c with window, moved := c.moved + p.size }
  if more > 0 then modify (write (windowUpdate 0 more))
  match (← get).streams[id]? with
  | none => return -- a stream we answered or reset
  | some s =>
    if !s.receiving then
      resetStream id .streamClosed
      return
    let some (window, more) := s.window.take p.size | throw .flowControlError
    modify fun c => { c with streams := c.streams.insert id { s with window, moved := s.moved + p.size } }
    if more > 0 && !endStream then modify (write (windowUpdate id more))
    if data.size > 0 then emit (.data id data)
    if endStream then finish id

private def onHeaders (flags : UInt8) (id : UInt32) (payload : Bytes) : M Unit := do
  if id % 2 == 0 then throw .protocolError
  let mut p := (← unpad flags payload).toByteArray
  if flags &&& 0x20 != 0 then -- a priority, which we ignore
    if p.size < 5 then throw .frameSizeError
    p := p.extract 5 p.size
  let endStream := flags &&& 0x1 != 0
  if flags &&& 0x4 != 0 then headerBlock id endStream p
  else modify fun c => { c with block := some (id, endStream, p) }

private def onContinuation (flags : UInt8) (id : UInt32) (p : ByteArray) : M Unit := do
  let some (blockId, endStream, start) := (← get).block | throw .protocolError
  if id != blockId then throw .protocolError
  let block := start ++ p
  if block.size > maxHeaderBlock then throw .enhanceYourCalm
  if flags &&& 0x4 != 0 then
    modify fun c => { c with block := none }
    headerBlock id endStream block
  else modify fun c => { c with block := some (id, endStream, block) }

private def onSettings (flags : UInt8) (id : UInt32) (p : ByteArray) : M Unit := do
  if id != 0 then throw .protocolError
  if flags &&& 0x1 != 0 then
    if p.size != 0 then throw .frameSizeError
    return
  if p.size % 6 != 0 then throw .frameSizeError
  for i in [0:p.size / 6] do
    let value := (getU32 p (6 * i + 2)).toNat
    match p[6 * i]!.toNat * 256 + p[6 * i + 1]!.toNat with
    | 4 =>
      if value > maxWindow then throw .flowControlError
      let change := value - (← get).peerInitialWindow
      if (← get).streams.any fun _ s => s.sendWindow + change > maxWindow then
        throw .flowControlError
      modify fun c => { c with
        peerInitialWindow := value
        streams := c.streams.map fun _ s => { s with sendWindow := s.sendWindow + change } }
    | 5 =>
      if value < 16384 || value > 16777215 then throw .protocolError
      modify fun c => { c with peerMaxFrame := value }
    | _ => pure ()
  modify fun c => write (frame 4 0x1 0 .empty) { c with settingsSeen := true }

private def onWindowUpdate (id : UInt32) (p : ByteArray) : M Unit := do
  if p.size != 4 then throw .frameSizeError
  let n : Int := (getU32 p 0 &&& 0x7fffffff).toNat
  if id == 0 then
    if n == 0 then throw .protocolError
    if (← get).sendWindow + n > maxWindow then throw .flowControlError
    modify fun c => { c with sendWindow := c.sendWindow + n }
  else
    if id > (← get).lastId then throw .protocolError
    let some s := (← get).streams[id]? | return
    if n == 0 then resetStream id .protocolError
    else if s.sendWindow + n > maxWindow then resetStream id .flowControlError
    else modify fun c => { c with
      streams := c.streams.modify id fun s => { s with sendWindow := s.sendWindow + n } }

private def onFrame (type flags : UInt8) (id : UInt32) (payload : Bytes) : M Unit := do
  -- Nothing may come between the frames of a header block.
  if (← get).block.isSome && type != 9 then throw .protocolError
  if !(← get).settingsSeen && type != 4 then throw .protocolError
  if type == 0 then onData flags id payload
  else if type == 1 then onHeaders flags id payload
  else
  let p := payload.toByteArray
  match type with
  | 2 => if id == 0 then throw .protocolError -- PRIORITY, ignored
  | 3 =>
    if p.size != 4 then throw .frameSizeError
    if id == 0 || id > (← get).lastId then throw .protocolError
    if (← get).streams.contains id then
      modify fun c => { c with streams := c.streams.erase id }
      emit (.reset id)
  | 4 => onSettings flags id p
  | 5 => throw .protocolError -- PUSH_PROMISE, which clients cannot send
  | 6 =>
    if p.size != 8 then throw .frameSizeError
    if id != 0 then throw .protocolError
    if flags &&& 0x1 == 0 then modify (write (frame 6 0x1 0 p))
  | 7 => pure () -- GOAWAY: the client opens no more streams, but still wants its answers
  | 8 => onWindowUpdate id p
  | 9 => onContinuation flags id p
  | _ => pure () -- unknown types are ignored

private def preface : ByteArray := "PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n".toUTF8

/-- Handles the whole frames in `input`, and says where the rest starts. -/
private def frames (input : ByteArray) : M Nat := do
  let mut pos := 0
  if !(← get).prefaceSeen then
    if input.size < preface.size then return 0
    if input.extract 0 preface.size != preface then throw .protocolError
    modify fun c => { c with prefaceSeen := true }
    pos := preface.size
  while pos + 9 ≤ input.size do
    let length := (getU32 input pos >>> 8).toNat
    if length > maxFrameSize then throw .frameSizeError
    let next := pos + 9 + length
    if next > input.size then break
    let id := getU32 input (pos + 5) &&& 0x7fffffff
    onFrame input[pos + 3]! input[pos + 4]! id ((Bytes.ofByteArray input).slice (pos + 9) next)
    pos := next
  return pos

/-- Takes in bytes from the client, and says how many of them it is done with. The rest, less than a frame, has to come again, followed by
more. -/
def Conn.receive (c : Conn) (input : ByteArray) : Array Event × Nat × Conn :=
  if c.closed then (#[], input.size, c) else
  let (used, c) := match (frames input).run c with
    | .ok used c => (used, c)
    | .error code c =>
      let payload := putU32 (putU32 .empty c.lastId) code.toUInt32
      (input.size, write (frame 7 0 0 payload) { c with closed := true })
  (c.events, used, { c with events := #[] })

/-- Lets the client send as much on `id` as it wants from now on, as far as the window of the connection goes. -/
def Conn.widen (c : Conn) (id : UInt32) : Conn :=
  match c.streams[id]? with
  | none => c
  | some s =>
    let (window, more) := s.window.widen
    let c := { c with streams := c.streams.insert id { s with window } }
    if more > 0 && s.receiving then write (windowUpdate id more) c else c

/-- A response as the rules see it. -/
def Stream.answer (s : Stream) : Room.Answer := { unsent := s.unsent, window := s.sendWindow.toNat }

/-- How many more bytes of the response on `id` the client can take, as far as its stream goes. -/
def Conn.takes (c : Conn) (id : UInt32) : Nat := (c.streams[id]?.map fun s => Room.takes s.answer).getD 0

/-- What the client can still be sent on the connection, after what goes out next of the responses that are there. -/
def Conn.round (c : Conn) : Room.Round := .begin c.sendWindow.toNat (c.streams.toList.map (·.2.answer))

/-- Ends the request on `id` and its response, whatever there is of them. -/
def Conn.cancel (c : Conn) (id : UInt32) : Conn := write (rstStream id .cancel) { c with streams := c.streams.erase id }

/-- Sends some of the body of the response on `id` before the rest of it is there: after the first headers, which go out at once
unless they have, and as the client's windows allow. `respond` ends the response. -/
def Conn.push (c : Conn) (id : UInt32) (headers : Array Header) (body : Array Bytes) : Conn :=
  match c.streams[id]? with
  | none => c
  | some s =>
    let c := if s.started then c else write (frame 1 0x4 id (Hpack.encode headers)) c
    let more := body.foldl (fun n part => n + part.size) 0
    let s : Stream := { s with started := true, body := s.body ++ body, unsent := s.unsent + more }
    { c with streams := c.streams.insert id s }

/-- Answers the request on `id`, or ends the answer that `push` began. The first headers go out at once, unless they have, and the
body and trailers as the client's windows allow. A response with no body and no `headers` of its own is `trailers` alone. -/
def Conn.respond (c : Conn) (id : UInt32) (headers : Option (Array Header)) (body : Array Bytes)
    (trailers : Array Header) : Conn :=
  match c.streams[id]? with
  | none => c
  | some s =>
    let c := match headers with
      | some headers => if s.started then c else write (frame 1 0x4 id (Hpack.encode headers)) c
      | none => c
    let more := body.foldl (fun n part => n + part.size) 0
    let s : Stream := { s with started := s.started || headers.isSome, body := s.body ++ body, unsent := s.unsent + more }
    { c with streams := c.streams.insert id { s with trailers := some (Hpack.encode trailers) } }

/-- Adds the next bytes of the response on `id` to the output, as many as `Room.sends` says. -/
private def flushStream (c : Conn) (id : UInt32) (s : Stream) : Conn := Id.run do
  let maxFrame := min c.peerMaxFrame maxFrameSize
  let mut left := Room.sends c.sendWindow.toNat s.answer
  -- Place for all of it at once, if it is the first: otherwise it is moved each time that it has doubled.
  let mut out := if c.output.isEmpty && left > maxFrame then .emptyWithCapacity (left + left / 256 + 256) else c.output
  let mut c := { c with output := .empty }
  let sent := left
  let mut part := s.sentParts
  let mut pos := s.sentBytes
  while left > 0 do
    let mut n := min left maxFrame
    left := left - n
    out := frameHeader out n 0 0 id
    while n > 0 && part < s.body.size do
      let bytes := s.body[part]!
      let k := min n (bytes.size - pos)
      out := (bytes.slice pos (pos + k)).appendTo out
      n := n - k
      pos := pos + k
      if pos == bytes.size then
        part := part + 1
        pos := 0
  c := { c with sendWindow := c.sendWindow - sent, moved := c.moved + sent }
  if let some trailers := s.trailers then
    if sent == s.unsent then
      out := frame 1 0x5 id trailers out
      -- The client need not send the rest of its request.
      if s.receiving then out := rstStream id .noError out
      return { c with output := out, streams := c.streams.erase id }
  -- Nothing holds on to what was sent: more may be pushed for long.
  let (body, sentParts) := if sent == s.unsent then (#[], 0) else (s.body, part)
  let s := { s with
    body, sentParts, sentBytes := pos, unsent := s.unsent - sent, sendWindow := s.sendWindow - sent, moved := s.moved + sent }
  return { c with output := out, streams := c.streams.insert id s }

/-- Some bytes to send now, or none if there are none. -/
def Conn.takeOutput (c : Conn) : ByteArray × Conn := Id.run do
  let mut c := c
  if !c.closed then
    for (id, s) in c.streams.toList do
      if s.trailers.isSome || s.unsent > 0 then c := flushStream c id s
  return (c.output, { c with output := .empty })

end Http2
