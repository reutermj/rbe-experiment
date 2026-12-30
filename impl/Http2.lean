module

public import Std.Data.TreeMap
public import impl.Hpack

/-! The server side of an HTTP/2 connection (RFC 9113), without I/O: `receive` takes the bytes that
came in and gives the events they amount to; `respond` queues a response; `takeOutput` gives the
bytes to send. Tested, not proved. -/

public section

namespace Http2

open Hpack (Header)

/-- Error codes (section 7). -/
inductive ErrorCode where
  | noError | protocolError | flowControlError | streamClosed | frameSizeError | refusedStream
  | compressionError | enhanceYourCalm
deriving BEq, Inhabited, Repr

def ErrorCode.toUInt32 : ErrorCode → UInt32
  | noError => 0 | protocolError => 1 | flowControlError => 3 | streamClosed => 5
  | frameSizeError => 6 | refusedStream => 7 | compressionError => 9 | enhanceYourCalm => 11

/-- The largest frame we accept, HTTP/2's default for SETTINGS_MAX_FRAME_SIZE. -/
def maxFrameSize : Nat := 16384
/-- The most requests a client may have open. -/
def maxStreams : Nat := 100
/-- The most bytes of compressed headers a request may have. -/
def maxHeaderBlock : Nat := 65536
/-- The receive window of each stream and of the connection. `receive` hands data on at once, so
the windows are topped up whenever `windowStep` bytes came in. -/
def receiveWindow : Nat := 1048576
/-- How much of a window the client uses before we top it up. Small enough that the client never
waits for it, large enough that we do not answer every frame. -/
def windowStep : Nat := 262144
/-- The largest a window may get (section 6.9.1). -/
def maxWindow : Int := 2147483647

inductive Event where
  | headers (id : UInt32) (headers : Array Header)
  | data (id : UInt32) (data : ByteArray)
  /-- The client sent all of the request. -/
  | finished (id : UInt32)
  /-- The client gave the request up. -/
  | reset (id : UInt32)
deriving Inhabited

structure Stream where
  /-- Whether the client can still send on it. -/
  receiving : Bool
  /-- How many bytes came in since the last WINDOW_UPDATE. -/
  received : Nat := 0
  sendWindow : Int
  /-- The response's body and trailers, once `respond` was called. -/
  body : ByteArray := .empty
  sent : Nat := 0
  trailers : Option ByteArray := none
deriving Inhabited

structure Conn where
  input : ByteArray := .empty
  prefaceSeen : Bool := false
  settingsSeen : Bool := false
  decoder : Hpack.Decoder := {}
  /-- A header block whose CONTINUATION frames are still to come: its stream, whether the request
  ends with it, and its bytes so far. -/
  block : Option (UInt32 × Bool × ByteArray) := none
  streams : Std.TreeMap UInt32 Stream := ∅
  lastId : UInt32 := 0
  /-- How many bytes came in since the last WINDOW_UPDATE, on all streams. -/
  received : Nat := 0
  sendWindow : Int := 65535
  peerInitialWindow : Int := 65535
  peerMaxFrame : Nat := 16384
  output : ByteArray := .empty
  events : Array Event := #[]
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
  let settings := .empty |> setting 3 maxStreams |> setting 4 receiveWindow
    |> setting 6 Hpack.maxHeaderListSize
  write (fun out => out |> frame 4 0 0 settings |> windowUpdate 0 (receiveWindow - 65535)) {}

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
private def unpad (flags : UInt8) (p : ByteArray) : M ByteArray := do
  if flags &&& 0x8 == 0 then return p
  let some pad := p[0]? | throw .frameSizeError
  if pad.toNat ≥ p.size then throw .protocolError
  return p.extract 1 (p.size - pad.toNat)

private def onData (flags : UInt8) (id : UInt32) (p : ByteArray) : M Unit := do
  if id == 0 || id > (← get).lastId then throw .protocolError
  let endStream := flags &&& 0x1 != 0
  let data ← unpad flags p
  let received := (← get).received + p.size
  if received ≥ windowStep then
    modify fun c => write (windowUpdate 0 received) { c with received := 0 }
  else modify fun c => { c with received }
  match (← get).streams[id]? with
  | none => return -- a stream we answered or reset
  | some s =>
    if !s.receiving then
      resetStream id .streamClosed
      return
    let received := s.received + p.size
    let update := received ≥ windowStep && !endStream
    modify fun c => { c with
      streams := c.streams.insert id { s with received := if update then 0 else received } }
    if update then modify (write (windowUpdate id received))
    if data.size > 0 then emit (.data id data)
    if endStream then finish id

private def onHeaders (flags : UInt8) (id : UInt32) (p : ByteArray) : M Unit := do
  if id % 2 == 0 then throw .protocolError
  let mut p ← unpad flags p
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

private def onFrame (type flags : UInt8) (id : UInt32) (p : ByteArray) : M Unit := do
  -- Nothing may come between the frames of a header block.
  if (← get).block.isSome && type != 9 then throw .protocolError
  if !(← get).settingsSeen && type != 4 then throw .protocolError
  match type with
  | 0 => onData flags id p
  | 1 => onHeaders flags id p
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

private def frames (input : ByteArray) : M Unit := do
  let mut pos := 0
  if !(← get).prefaceSeen then
    if input.size < preface.size then
      modify fun c => { c with input }
      return
    if input.extract 0 preface.size != preface then throw .protocolError
    modify fun c => { c with prefaceSeen := true }
    pos := preface.size
  while pos + 9 ≤ input.size do
    let length := (getU32 input pos >>> 8).toNat
    if length > maxFrameSize then throw .frameSizeError
    let next := pos + 9 + length
    if next > input.size then break
    let id := getU32 input (pos + 5) &&& 0x7fffffff
    onFrame input[pos + 3]! input[pos + 4]! id (input.extract (pos + 9) next)
    pos := next
  modify fun c => { c with input := input.extract pos input.size }

/-- Takes in bytes from the client. -/
def Conn.receive (c : Conn) (bytes : ByteArray) : Array Event × Conn :=
  if c.closed then (#[], c) else
  let input := c.input ++ bytes
  let c := match (frames input).run { c with input := .empty } with
    | .ok _ c => c
    | .error code c =>
      let payload := putU32 (putU32 .empty c.lastId) code.toUInt32
      write (frame 7 0 0 payload) { c with closed := true }
  (c.events, { c with events := #[] })

/-- Answers the request on `id`. The first headers go out at once, and the body and trailers as the
client's windows allow. A response with no body and no `headers` of its own is `trailers` alone. -/
def Conn.respond (c : Conn) (id : UInt32) (headers : Option (Array Header)) (body : ByteArray)
    (trailers : Array Header) : Conn :=
  if !c.streams.contains id then c else
  let c := match headers with
    | some headers => write (frame 1 0x4 id (Hpack.encode headers)) c
    | none => c
  { c with streams := c.streams.modify id fun s =>
      { s with body, trailers := some (Hpack.encode trailers) } }

/-- Adds as much of the response on `id` to the output as the windows allow. -/
private def flushStream (c : Conn) (id : UInt32) (s : Stream) : Conn := Id.run do
  let some trailers := s.trailers | return c
  let max := min c.peerMaxFrame maxFrameSize
  let mut out := c.output
  let mut c := { c with output := .empty }
  let mut sent := s.sent
  let mut window := s.sendWindow
  while sent < s.body.size && window > 0 && c.sendWindow > 0 do
    let n := min (min (s.body.size - sent) max) (min window c.sendWindow).toNat
    out := frameHeader out n 0 0 id
    out := s.body.copySlice sent out out.size n false
    sent := sent + n
    window := window - n
    c := { c with sendWindow := c.sendWindow - n }
  if sent == s.body.size then
    out := frame 1 0x5 id trailers out
    -- The client need not send the rest of its request.
    if s.receiving then out := rstStream id .noError out
    return { c with output := out, streams := c.streams.erase id }
  return { c with output := out, streams := c.streams.insert id { s with sent, sendWindow := window } }

/-- The bytes to send now. -/
def Conn.takeOutput (c : Conn) : ByteArray × Conn := Id.run do
  let mut c := c
  if !c.closed then
    for (id, s) in c.streams.toList do
      if s.trailers.isSome then c := flushStream c id s
  return (c.output, { c with output := .empty })

end Http2
