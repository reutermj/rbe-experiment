module

import impl.Http2

/-! HTTP/2 connections: the events of a request, however its bytes arrive; responses that stay within the client's windows; and errors. -/

open Http2 Hpack

def u32 (v : Nat) : ByteArray :=
  ⟨#[(v / 16777216).toUInt8, (v / 65536).toUInt8, (v / 256).toUInt8, v.toUInt8]⟩

def frame (type flags : UInt8) (id : Nat) (payload : ByteArray) : ByteArray :=
  (u32 payload.size).extract 1 4 ++ ⟨#[type, flags]⟩ ++ u32 id ++ payload

def preface : ByteArray := "PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n".toUTF8
def settings (window : Nat) : ByteArray := frame 4 0 0 (⟨#[0, 4]⟩ ++ u32 window)
def requestHeaders : Array Header := #[.ofStrings ":path" "/x", .ofStrings "a" "b"]
def block : ByteArray := encode requestHeaders
def text (s : String) : ByteArray := s.toUTF8

/-- All that is to be sent. -/
partial def drain (c : Conn) (out : ByteArray := .empty) : ByteArray × Conn :=
  let (more, c) := c.takeOutput
  if more.size == 0 then (out, c) else drain c (out ++ more)

/-- A connection that is given whole frames. -/
def give (c : Conn) (bytes : ByteArray) : Array Event × Conn :=
  let (events, _, c) := c.receive bytes
  (events, c)

def describe : Event → String
  | .headers id hs => s!"headers {id} {hs == requestHeaders}"
  | .data id d => s!"data {id} {String.fromUTF8! d.toByteArray}"
  | .finished id => s!"finished {id}"
  | .reset id => s!"reset {id}"

/-- The frames in `bytes`: type, flags, stream, payload. -/
def parse (bytes : ByteArray) : Array (Nat × Nat × Nat × ByteArray) := Id.run do
  let mut out := #[]
  let mut pos := 0
  let at' (i : Nat) := bytes[i]!.toNat
  while pos + 9 ≤ bytes.size do
    let n := at' pos * 65536 + at' (pos + 1) * 256 + at' (pos + 2)
    let id := at' (pos + 7) * 256 + at' (pos + 8)
    out := out.push (at' (pos + 3), at' (pos + 4), id, bytes.extract (pos + 9) (pos + 9 + n))
    pos := pos + 9 + n
  return out

def check (name : String) (ok : Bool) (detail : String := "") : StateT UInt32 IO Unit := do
  if !ok then
    IO.eprintln s!"{name} {detail}"
    set (1 : UInt32)

/-- The error code of the GOAWAY that ends `output`, if one does. -/
def goaway (output : ByteArray) : Option Nat := do
  let (7, _, _, p) ← (parse output).back? | none
  p[7]?.map (·.toNat)

def tests : StateT UInt32 IO Unit := do
  let opened := preface ++ settings 65535
  -- A request with padding, a priority, a CONTINUATION, an unknown frame and one that only pings.
  let request := preface ++ settings 65535
    ++ frame 1 0x28 1 (⟨#[2, 0, 0, 0, 0, 9]⟩ ++ block.extract 0 4 ++ ⟨#[0, 0]⟩)
    ++ frame 9 0x4 1 (block.extract 4 block.size)
    ++ frame 0 0 1 (text "one") ++ frame 99 0 1 (text "?") ++ frame 6 0 0 (text "pingpong")
    ++ frame 0 0x9 1 (⟨#[3]⟩ ++ text "two" ++ ⟨#[0, 0, 0]⟩)
  let want := #["headers 1 true", "data 1 one", "data 1 two", "finished 1"]
  for step in [1, 2, 7, 10, 1000] do
    let mut c := Conn.new
    let mut got := #[]
    let mut pos := 0
    let mut input := ByteArray.empty
    while pos < request.size do
      input := input ++ request.extract pos (pos + step)
      let (events, used, next) := c.receive input
      input := input.extract used input.size
      c := next
      got := got ++ events.map describe
      pos := pos + step
    check s!"{step} bytes at a time" (got == want) (toString got)
    check "all of the input is used" (input.size == 0)
    let (output, _) := drain c
    check "the answer to PING" ((parse output).contains (6, 1, 0, text "pingpong"))
    check "the answer to SETTINGS" ((parse output).contains (4, 1, 0, .empty))

  -- A body of 100000 bytes, a stream window of 40000 and a connection window of 65535.
  let body : ByteArray := ⟨Array.ofFn fun (i : Fin 100000) => (i.val * 31 / 7).toUInt8⟩
  let start := preface ++ settings 40000 ++ frame 1 0x5 1 block
  let mut c := (give .new start).2
  let whole := Bytes.ofByteArray body
  let parts := #[whole.slice 0 1, whole.slice 1 1, whole.slice 1 40000, whole.slice 40000 40010,
    whole.slice 40010 100000]
  c := c.respond 1 (some #[.ofStrings ":status" "200"]) parts #[.ofStrings "grpc-status" "0"]
  let mut got := ByteArray.empty
  let mut ended := false
  -- What each round gives the client's windows, and what should have come by then.
  for (stream, conn, total) in [(0, 0, 40000), (40000, 0, 65535), (0, 10000, 75535),
      (40000, 100000, 100000)] do
    let grant (id n : Nat) := if n == 0 then ByteArray.empty else frame 8 0 id (u32 n)
    c := (give c (grant 1 stream ++ grant 0 conn)).2
    let (output, next) := drain c
    c := next
    for (type, flags, id, p) in parse output do
      if type == 0 then
        check "DATA" (id == 1 && p.size ≤ 16384 && !ended)
        got := got ++ p
      if type == 1 && flags == 5 then ended := true
    check "within the windows" (got.size == total) s!"{got.size}, not {total}"
  check "the whole body, then trailers" (got == body && ended && c.streams.isEmpty)

  -- A long upload that may send all: we top the client's windows up long before they run out, but not at every frame.
  let mut up := (give .new (opened ++ frame 1 0x4 1 block)).2.widen 1
  up := (drain up).2
  let mut windows : Int × Int := (Room.fullWindow, Room.fullWindow)
  let mut updates := 0
  for _ in [0:300] do
    let size := 16384
    up := (give up (frame 0 0 1 ⟨Array.replicate size 7⟩)).2
    windows := (windows.1 - size, windows.2 - size)
    let (output, next) := drain up
    up := next
    for (type, _, id, p) in parse output do
      check "only WINDOW_UPDATE" (type == 8 && p.size == 4)
      let n := p[1]!.toNat * 65536 + p[2]!.toNat * 256 + p[3]!.toNat
      windows := if id == 0 then (windows.1 + n, windows.2) else (windows.1, windows.2 + n)
      updates := updates + 1
    check "the client's windows" (min windows.1 windows.2 > Room.fullWindow - Room.windowStep
      && max windows.1 windows.2 ≤ Room.fullWindow) (toString windows)
  check "few updates" (updates == 2 * (300 / 16)) (toString updates)

  -- Without room, the window of a stream is not topped up, and who sends more than it ends the connection.
  let mut narrow := (drain (give .new (opened ++ frame 1 0x4 1 block)).2).2
  for _ in [0:3] do narrow := (give narrow (frame 0 0 1 ⟨Array.replicate 16384 7⟩)).2
  narrow := (give narrow (frame 0 0 1 ⟨Array.replicate 16383 7⟩)).2
  check "nothing is told to a stream without room" ((drain narrow).1.size == 0 && !narrow.closed)
  let (output, after) := drain (give narrow (frame 0 0 1 (text "x"))).2
  check "more than the window" (after.closed && goaway output == some 3) s!"{goaway output}"
  let (output, wide) := drain (narrow.widen 1)
  check "the window is opened" ((parse output).map (fun f => (f.1, f.2.2.1, f.2.2.2)) == #[(8, 1, u32 Room.fullWindow)])
  check "and then the client may send" (!(give wide (frame 0 0 1 (text "x"))).2.closed)

  -- Errors of the connection.
  for (name, bytes, code) in [
      ("no preface", text "GET / HTTP/1.1\r\nHost: localhost\r\n\r\n", 1),
      ("no SETTINGS first", preface ++ frame 6 0 0 (text "pingpong"), 1),
      ("a frame too large", opened ++ frame 0 0 1 ⟨Array.replicate 16385 0⟩, 6),
      ("DATA before HEADERS", opened ++ frame 0 0 1 (text "x"), 1),
      ("an even stream", opened ++ frame 1 0x5 2 block, 1),
      ("a frame inside a header block", opened ++ frame 1 0 1 block ++ frame 0 0 1 .empty, 1),
      ("bad HPACK", opened ++ frame 1 0x5 1 ⟨#[0x80]⟩, 9),
      ("padding longer than the frame", opened ++ frame 1 0x4 1 block ++ frame 0 8 1 ⟨#[9, 0]⟩, 1),
      ("a window too large", opened ++ frame 8 0 0 (u32 2147483647), 3)] do
    let (output, after) := (give .new bytes).2 |> drain
    check name (after.closed && goaway output == some code) s!"{goaway output}"

  -- One stream too many is refused, and the others go on.
  let mut many := opened
  for i in [0:maxStreams + 1] do many := many ++ frame 1 0x4 (2 * i + 1) block
  let (events, after) := give .new many
  let (output, _) := drain after
  check "too many streams" (!after.closed && events.size == maxStreams
    && (parse output).contains (3, 0, 2 * maxStreams + 1, u32 7))

public def main : IO UInt32 := return (← tests.run 0).2
