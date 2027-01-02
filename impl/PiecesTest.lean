module

import impl.Grpc

/-! Random requests, cut into random pieces at each layer: messages into DATA frames, header blocks into CONTINUATION frames, and all of it
into what single reads bring. Whatever the cuts, each call has the messages that its client sent, and the client has the answers, within the
windows that it gives. And bytes with random damage have the same outcome for HTTP/2 in pieces as at once, whether or not that is the right
one.

Each case follows from its number, which a failure names: `bazel test //impl:pieces_test --test_arg=NUMBER` runs that one alone. If the test
runs into its time limit, the last number in its log is the case.

Not here: strings in Huffman's code, indexes into HPACK's fixed table, changes of the size of the other one and entries pushed out of it.
Trailers and RST_STREAM from the client, settings that make a window smaller, and uploads that ask for room. -/

open Grpc Hpack

/-! ## Random choices -/

abbrev Choose := StateT StdGen IO

def check (ok : Bool) (message : String) : Choose Unit := do
  if !ok then throw (.userError message)

/-- A number from `low` to `high`. -/
def between (low high : Nat) : Choose Nat := modifyGet fun g => randNat g low high

/-- Whether something happens that does so once in `n` times. -/
def onceIn (n : Nat) : Choose Bool := return (← between 1 n) == 1

def bytes (n : Nat) : Choose ByteArray := do
  let (a, b) := (← between 0 255, ← between 1 255)
  return ⟨Array.ofFn fun (i : Fin n) => (a + i.val * b + i.val / 256).toUInt8⟩

/-- Cuts `data` into pieces of at most `most` bytes each, now and then into empty ones. -/
def cut (data : ByteArray) (most : Nat) : Choose (List ByteArray) := do
  let mut out := []
  let mut pos := 0
  while pos < data.size do
    let size ← between 1 (if ← onceIn 3 then min most 6 else most)
    let n := if ← onceIn 8 then 0 else size
    out := data.extract pos (pos + n) :: out
    pos := pos + n
  return out.reverse

/-! ## What the client sends -/

def u32 (v : Nat) : ByteArray :=
  ⟨#[(v / 16777216).toUInt8, (v / 65536).toUInt8, (v / 256).toUInt8, v.toUInt8]⟩

def frame (type flags : UInt8) (id : Nat) (payload : ByteArray) : ByteArray :=
  (u32 payload.size).extract 1 4 ++ ⟨#[type, flags]⟩ ++ u32 id ++ payload

/-- A number with a prefix of `n` bits, after the bits of `first` (RFC 7541, 5.1). -/
def integer (first : UInt8) (n value : Nat) : ByteArray := Id.run do
  let most := 2 ^ n - 1
  if value < most then return ⟨#[first + value.toUInt8]⟩
  let mut out : ByteArray := ⟨#[first + most.toUInt8]⟩
  let mut left := value - most
  while left ≥ 128 do
    out := out.push (128 + left % 128).toUInt8
    left := left / 128
  return out.push left.toUInt8

/-- The client's table of headers, the newest first. What is put there stays under the 4096 bytes that the server's table has. -/
abbrev Table := List Header

/-- A header in one of the forms that there are, and the table after it. -/
def encodeHeader (table : Table) (h : Header) : Choose (ByteArray × Table) := do
  let text (b : ByteArray) := integer 0 7 b.size ++ b
  if let some i := table.findIdx? (· == h) then
    if !(← onceIn 4) then return (integer 0x80 7 (62 + i), table)
  let name := table.findIdx? (·.name == h.name)
  let rest (first : UInt8) (n : Nat) : ByteArray := match name with
    | some i => integer first n (62 + i) ++ text h.value
    | none => integer first n 0 ++ text h.name ++ text h.value
  if (← onceIn 2) && (table.foldl (· + ·.size) h.size) ≤ maxTableSize then return (rest 0x40 6, h :: table)
  return (rest (if ← onceIn 2 then 0x10 else 0) 4, table)

/-- What a call does with its messages. -/
inductive Kind where
  /-- It answers with all of them. -/
  | echo
  /-- It refuses the second one. -/
  | refuse
  /-- There is no such call. -/
  | unknown
deriving BEq

def Kind.name : Kind → String
  | .echo => "echo"
  | .refuse => "refuse"
  | .unknown => "unknown"

structure Sent where
  id : Nat
  kind : Kind
  path : String
  messages : List ByteArray

/-- A frame with some padding, or none. -/
def padded (type flags : UInt8) (id : Nat) (payload : ByteArray) : Choose ByteArray := do
  if ← onceIn 2 then return frame type flags id payload
  let n ← between 0 20
  return frame type (flags ||| 8) id (⟨#[n.toUInt8]⟩ ++ payload ++ ⟨Array.replicate n 0⟩)

/-- The frames that open a call. Nothing may come between them. -/
def opening (table : Table) (s : Sent) : Choose (ByteArray × Table) := do
  let mut block := ByteArray.empty
  let mut table := table
  let extra := (List.range (← between 0 3)).map fun i => Header.ofStrings s!"x-{i}" s!"{s.kind.name} {i}"
  for h in [.ofStrings ":method" "POST", .ofStrings ":path" s.path, .ofStrings "content-type" "application/grpc"] ++ extra do
    let (more, next) ← encodeHeader table h
    block := block ++ more
    table := next
  let pieces ← cut block (if block.size < 1000 then 40 else 9000)
  let last := pieces.length - 1
  let mut out := ByteArray.empty
  for (piece, i) in pieces.zipIdx do
    let flags : UInt8 := if i == last then 4 else 0
    if i > 0 then out := out ++ frame 9 flags s.id piece
    else if ← onceIn 2 then out := out ++ (← padded 1 flags s.id piece)
    else out := out ++ (← padded 1 (flags ||| 0x20) s.id (⟨#[0, 0, 0, 0, 16]⟩ ++ piece)) -- with a priority
  return (out, table)

def framed (messages : List ByteArray) : ByteArray := messages.foldl (fun out m => out ++ ⟨#[0]⟩ ++ u32 m.size ++ m) .empty

/-- The frames with the messages of a call. -/
def body (s : Sent) : Choose (List ByteArray) := do
  let all := framed s.messages
  let pieces ← cut all (← between (1 + all.size / 1000) 9000)
  -- The request ends with the last piece, or with an empty frame.
  let pieces := if pieces.isEmpty || (← onceIn 2) then pieces ++ [.empty] else pieces
  let last := pieces.length - 1
  pieces.zipIdx.mapM fun (piece, i) => padded 0 (if i == last then 1 else 0) s.id piece

/-- A frame that is for no call, and what a PING is to be answered with. -/
def noise : Choose (ByteArray × Option ByteArray) := do
  match ← between 0 3 with
  | 0 => let p ← bytes 8; return (frame 6 0 0 p, some p)
  | 1 => return (frame 2 0 (← between 1 99) ⟨#[0, 0, 0, 0, 16]⟩, none)
  | 2 => return (frame 77 0xff (← between 0 99) (← bytes (← between 0 30)), none)
  | _ => return (frame 6 1 0 (← bytes 8), none)

def randomSent (i : Nat) : Choose Sent := do
  let kind ← match ← between 0 5 with
    | 0 => pure Kind.refuse
    | 1 => pure Kind.unknown
    | _ => pure Kind.echo
  let count ← between 0 6
  -- All of a call stays below the 64 KiB that a client may send without asking, with its padding: so `body` cuts a long one into larger
  -- pieces.
  let messages ← (List.range count).mapM fun _ => do bytes (← match ← between 0 3 with
    | 0 => between 0 6
    | 1 => between 0 300
    | 2 => pure 0
    | _ => between 0 6000)
  -- Some paths are so long that their length takes three bytes or four.
  let more ← if ← onceIn 4 then (do if ← onceIn 4 then between 16600 18000 else between 0 1000) else pure 0
  return { id := 2 * i + 1, kind, path := s!"/{kind.name}/{← between 0 3}" ++ "".pushn 'p' more, messages }

/-- All that the client sends after the connection is opened, and what its PINGs bring back. -/
def randomInput (sent : List Sent) : Choose (ByteArray × List ByteArray) := do
  let mut table : Table := []
  let mut out := ByteArray.empty
  let mut pings := []
  let mut toOpen := sent
  let mut opened : List (List ByteArray) := []
  while !toOpen.isEmpty || !opened.isEmpty do
    if ← onceIn 5 then
      let (bytes, ping) ← noise
      out := out ++ bytes
      pings := ping.toList ++ pings
    if let s :: rest := toOpen then
      if opened.isEmpty || (← onceIn 4) then
        let (bytes, next) ← opening table s
        out := out ++ bytes
        table := next
        toOpen := rest
        opened := (← body s) :: opened
        continue
    let i ← between 0 (opened.length - 1)
    if let next :: rest := opened[i]! then
      out := out ++ next
      opened := opened.set i rest
    opened := opened.filter (!·.isEmpty)
  return (out, pings.reverse)

/-! ## The server and what comes back -/

/-- A service that writes down which calls it has, by path, each with the messages that it got, in the order in which they ended. -/
def service (log : IO.Ref (List (String × List ByteArray))) : Service := fun path =>
  if path.startsWith "/unknown" then none else some do
    let got ← IO.mkRef ([] : List ByteArray)
    let refuses := path.startsWith "/refuse"
    return {
      room := fun _ _ => throw (.userError "a small call asks for room")
      message := fun m => do
        if refuses && !(← got.get).isEmpty then return .error (invalidArgument "no")
        got.modify (m.toByteArray :: ·)
        return .ok ()
      finish := do
        let messages := (← got.get).reverse
        log.modify ((path, messages) :: ·)
        return .now { status := ok, messages := messages.toArray.map fun m => .ofByteArray (messageHeader m.size ++ m) } }

/-- What the client has of each call, and how much more it takes. -/
structure Client where
  /-- The calls of which the first headers are there. -/
  begun : List Nat := []
  got : Std.HashMap Nat ByteArray := ∅
  /-- The status with which each call ended. -/
  ended : Std.HashMap Nat String := ∅
  pongs : List ByteArray := []
  window : Int := 65535
  windows : Std.HashMap Nat Int := ∅
  firstWindow : Nat
  /-- What the server sent and is less than a frame. -/
  rest : ByteArray := .empty

def Client.left (c : Client) (id : Nat) : Int := c.windows.getD id c.firstWindow

/-- Takes what the server sent. -/
def Client.take (c : Client) (output : ByteArray) : Choose Client := do
  let mut c := c
  let mut pos := 0
  while pos + 9 ≤ output.size do
    let at' (i : Nat) := output[pos + i]!.toNat
    let n := at' 0 * 65536 + at' 1 * 256 + at' 2
    let id := at' 7 * 256 + at' 8
    let payload := output.extract (pos + 9) (pos + 9 + n)
    check (payload.size == n && n ≤ 16384) "a frame that is cut or too long"
    match at' 3 with
    | 0 =>
      check (c.begun.contains id) s!"DATA of call {id} before its headers"
      check (!c.ended.contains id) "DATA after the end"
      c := { c with
        got := c.got.insert id (c.got.getD id .empty ++ payload)
        window := c.window - n, windows := c.windows.insert id (c.left id - n) }
      check (c.window ≥ 0 && c.left id ≥ 0) s!"more than the windows of call {id} allow"
    | 1 =>
      let some (headers, _) := ({} : Decoder).decode payload | throw (.userError "headers that do not decode")
      check (!c.ended.contains id) s!"headers of call {id} after its end"
      if !c.begun.contains id then
        check (headers.contains (.ofStrings ":status" "200")) s!"the first headers of call {id} do not say 200"
        c := { c with begun := id :: c.begun }
      if at' 4 % 2 == 1 then
        let status := (headers.find? (·.name == "grpc-status".toUTF8)).bind fun h => String.fromUTF8? h.value
        c := { c with ended := c.ended.insert id (status.getD "none") }
    | 3 => check (c.ended.contains id) s!"call {id} is reset before its end"
    | 6 => if at' 4 == 1 then c := { c with pongs := payload :: c.pongs }
    | 7 => throw (.userError s!"the connection ends with error {payload[7]!}")
    | _ => pure ()
    pos := pos + 9 + n
  check (pos == output.size) "output that ends within a frame"
  return c

/-- Sends all that there is for now, as `impl.Main` does. -/
partial def drain (conn : Grpc.Conn) (c : Client) : Choose (Grpc.Conn × Client) := do
  let conn ← (← conn.collect).feed
  let (output, conn) := conn.takeOutput
  if output.isEmpty then return (← conn.settle, c)
  drain conn (← c.take output)

/-- Gives the server some bytes, as reads of at most `most` bytes bring them. -/
def give (serve : Service) (conn : Grpc.Conn) (c : Client) (input : ByteArray) (most : Nat) : Choose (Grpc.Conn × Client) := do
  let mut conn := conn
  let mut c := c
  let mut kept := ByteArray.empty
  for read in ← cut input most do
    kept := kept ++ read
    let (used, next) ← conn.receive serve kept
    check (used ≤ kept.size) "more is used than there was"
    kept := kept.extract used kept.size
    conn := next
    if ← onceIn 2 then (conn, c) ← drain conn c
  check kept.isEmpty s!"{kept.size} bytes are left of whole frames"
  drain conn c

def preface : ByteArray := "PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n".toUTF8

/-- One connection with up to eight calls. Gives how many. -/
def calls : Choose Nat := do
  let sent ← (List.range (← between 1 8)).mapM randomSent
  let (input, pings) ← randomInput sent
  let firstWindow ← between 0 20000
  let log ← IO.mkRef []
  let serve := service log
  let mut conn : Grpc.Conn := { abandoned := ← IO.mkRef ∅, room := ← Room.new 0, wake := pure () }
  let mut c : Client := { firstWindow }
  let all := preface ++ frame 4 0 0 (⟨#[0, 4]⟩ ++ u32 firstWindow) ++ input
  (conn, c) ← give serve conn c all (← between 1 (if all.size < 3000 then 20 else 30000))
  check (c.pongs.reverse == pings) "the answers to PING"
  -- The client takes some more each time, until it has all.
  let mut rounds := 0
  while c.ended.size < sent.length do
    rounds := rounds + 1
    check (rounds < 20000) "the answers do not end"
    let mut more := ByteArray.empty
    for s in sent do
      if !c.ended.contains s.id && (← onceIn 2) then
        let n ← between 1 9000
        more := more ++ frame 8 0 s.id (u32 n)
        c := { c with windows := c.windows.insert s.id (c.left s.id + n) }
    if ← onceIn 2 then
      let n ← between 1 30000
      more := more ++ frame 8 0 0 (u32 n)
      c := { c with window := c.window + n }
    if ← onceIn 4 then
      -- A larger first window makes those of all open calls larger, too.
      let n ← between 1 9000
      more := more ++ frame 4 0 0 (⟨#[0, 4]⟩ ++ u32 (c.firstWindow + n))
      c := { c with firstWindow := c.firstWindow + n, windows := c.windows.map fun _ left => left + n }
    (conn, c) ← give serve conn c more 20
    for s in sent do
      check (c.ended.contains s.id || c.window ≤ 0 || c.left s.id ≤ 0) s!"call {s.id} does not go on, and its windows allow it"
  check (conn.http.streams.isEmpty && conn.calls.isEmpty) "a call is left that has ended"
  for s in sent do
    let refused := s.kind == .refuse && s.messages.length > 1
    let want := if s.kind == .unknown then "12" else if refused then "3" else "0"
    check (c.ended[s.id]? == some want) s!"call {s.id}, {s.kind.name}, ended with {c.ended[s.id]?}, not {want}"
    let answer := if want == "0" then framed s.messages else .empty
    check (c.got.getD s.id .empty == answer) s!"call {s.id} has another answer"
  -- Each call that was answered is there once, with its path and its messages.
  let want := sent.filter fun s => s.kind == .echo || (s.kind == .refuse && s.messages.length ≤ 1)
  let mut seen ← (log.get : IO _)
  check (seen.length == want.length) "another number of calls"
  for s in want do
    check (seen.contains (s.path, s.messages)) s!"no call with the path and the messages of {s.id}"
    seen := seen.erase (s.path, s.messages)
  return sent.length

/-! ## Damaged bytes -/

def describe : Http2.Event → String × ByteArray
  | .headers id hs => (s!"headers {id}", hs.foldl (fun out h => out ++ u32 h.name.size ++ h.name ++ u32 h.value.size ++ h.value) .empty)
  | .data id d => (s!"data {id}", d.toByteArray)
  | .finished id => (s!"finished {id}", .empty)
  | .reset id => (s!"reset {id}", .empty)

/-- What comes of some bytes, as reads bring them: the events, what is sent back, and whether the connection is closed. -/
def outcome (reads : List ByteArray) : List (String × ByteArray) × ByteArray × Bool := Id.run do
  let mut c := Http2.Conn.new
  let mut kept := ByteArray.empty
  let mut events := #[]
  for read in reads do
    let (more, used, next) := c.receive (kept ++ read)
    kept := (kept ++ read).extract used (kept.size + read.size)
    events := events ++ more.map describe
    c := next
  return (events.toList, c.takeOutput.1, c.closed)

/-- Gives whether the damage closed the connection. -/
def damaged : Choose Bool := do
  let sent ← (List.range (← between 1 4)).mapM randomSent
  let (input, _) ← randomInput sent
  let mut all := preface ++ frame 4 0 0 .empty ++ input
  for _ in [0:← between 1 3] do
    let i ← between 0 (min (all.size - 1) (if ← onceIn 2 then 200 else all.size - 1))
    all := all.set! i (← between 0 255).toUInt8
  let whole := outcome [all]
  let pieces := outcome (← cut all (← between 1 (if all.size < 3000 then 20 else 30000)))
  check (whole.1 == pieces.1) "other events in pieces than at once"
  check (whole.2 == pieces.2) "another answer in pieces than at once"
  return whole.2.2

/-- Gives how many calls there were, and whether the damage closed the connection. -/
def runCase (n : Nat) : IO (Nat × Bool) := do
  IO.eprintln n
  try
    let (count, g) ← calls.run (mkStdGen (n * 1000003)) -- small numbers next to each other begin alike
    return (count, (← damaged.run g).1)
  catch e => throw (.userError s!"case {n}: {e}")

public def main (args : List String) : IO Unit := do
  if let some n := args.head?.bind (·.toNat?) then discard (runCase n); return
  let count := 5000
  let mut closed := 0
  let mut sizes := #[]
  for n in [0:count] do
    let (size, closes) ← runCase n
    if !sizes.contains size then sizes := sizes.push size
    if closes then closed := closed + 1
  if sizes.size != 8 then throw (.userError s!"only connections with these numbers of calls: {sizes}")
  if closed < count / 10 || closed > count * 9 / 10 then throw (.userError s!"the damage closed {closed} of {count} connections")
  IO.println s!"{count} connections as expected; damage closed {closed}"
