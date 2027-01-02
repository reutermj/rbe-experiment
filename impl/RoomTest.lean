module

import impl.Cache

/-! Memory for calls in progress, with real locks and connections, as `spec/tested/Room.md` says:

* Threads that ask for room and give it back in any order never have more than there is, and each is told whether it gets any.
* A call that waits gets its room once another is done, and is forgotten if its client leaves.
* A call whose client does nothing for a minute is ended, whatever else goes on, and one that waits is not.
* An upload is not told that it may send more until it has room, and gives its room back however it ends.
* Clients that take nothing of large blobs have the server keep next to nothing for them, and are told if a blob is evicted meanwhile. -/

open Grpc Hpack

def check (ok : Bool) (message : String) : IO Unit := do
  if !ok then throw (.userError message)

/-! ## Threads -/

/-- Eight threads that ask for room of random sizes, work for a moment, and give it back: some of them wait, and some leave. -/
def threads : IO Unit := do
  let limit := 1000
  let room ← Room.new limit
  let held ← IO.mkRef 0
  let most ← IO.mkRef 0
  let waited ← IO.mkRef 0
  let workers ← (List.range 8).mapM fun t => IO.asTask (prio := .dedicated) do
    let mut r := mkStdGen (t * 7919 + 1)
    for _ in [0:3000] do
      let (size, r') := randNat r 1 600
      let (leaves, r') := randNat r' 0 9
      r := r'
      let ticket ← room.ask size
      if !(← IO.hasFinished ticket.got) then
        waited.modify (· + 1)
        if leaves == 0 then ticket.left
      if ← IO.wait ticket.got then
        let now ← held.modifyGet fun n => (n + size, n + size)
        most.modify (max now)
        IO.sleep 0
        held.modify (· - size)
      ticket.done
      if leaves == 1 then ticket.done -- more than once does no harm
  for t in workers do IO.ofExcept (← IO.wait t)
  check ((← most.get) ≤ limit) s!"{← most.get} at once of {limit}"
  check ((← most.get) > limit * 9 / 10) s!"never more than {← most.get} at once of {limit}"
  check ((← waited.get) > 100) s!"only {← waited.get} waited"
  check ((← room.inUse) == (0, 0)) s!"there is something left: {← room.inUse}"

/-- Who waits is let past by nobody, and waits until they have room or leave. -/
def order : IO Unit := do
  let room ← Room.new 100
  let first ← room.ask 80
  check first.got.get "there is room"
  check (!(← IO.wait (← room.ask 101).got)) "more than there is"
  let second ← room.ask 30
  let third ← room.ask 10
  IO.sleep 200
  check (!(← IO.hasFinished second.got) && !(← IO.hasFinished third.got)) "it has room that is not there, or overtook one that waits"
  second.left
  check (!(← IO.wait second.got) && (← IO.wait third.got)) "the third has no room though the second has left"
  check ((← room.inUse) == (90, 0)) s!"{← room.inUse}"

/-! ## Connections -/

def u32 (v : Nat) : ByteArray :=
  ⟨#[(v / 16777216).toUInt8, (v / 65536).toUInt8, (v / 256).toUInt8, v.toUInt8]⟩

def frame (type flags : UInt8) (id : Nat) (payload : ByteArray) : ByteArray :=
  (u32 payload.size).extract 1 4 ++ ⟨#[type, flags]⟩ ++ u32 id ++ payload

def headers (id : Nat) (path : String) : ByteArray := frame 1 0x4 id <| encode
  #[.ofStrings ":method" "POST", .ofStrings ":path" path, .ofStrings "content-type" "application/grpc"]

/-- A client: what it got of each stream, whether that has ended, and how much more it was told that it may send on it. -/
structure Client where
  service : Service
  conn : IO.Ref Grpc.Conn
  woken : IO.Ref Nat
  got : IO.Ref (Std.HashMap Nat ByteArray)
  ended : IO.Ref (Std.HashMap Nat ByteArray)
  windows : IO.Ref (Std.HashMap Nat Nat)
  /-- The streams that the server reset, other than after its answer. -/
  reset : IO.Ref (List Nat)

/-- Takes all that the server sends now. -/
partial def Client.drain (c : Client) : IO Unit := do
  let conn ← (← c.conn.get).collect
  let (output, conn) := (← conn.feed).takeOutput
  let conn ← if output.isEmpty then conn.settle else pure conn
  c.conn.set conn
  if output.isEmpty then return
  let mut pos := 0
  while pos + 9 ≤ output.size do
    let at' (i : Nat) := output[pos + i]!.toNat
    let n := at' 0 * 65536 + at' 1 * 256 + at' 2
    let id := at' 7 * 256 + at' 8
    let payload := output.extract (pos + 9) (pos + 9 + n)
    if at' 3 == 0 then c.got.modify fun all => all.insert id (all.getD id .empty ++ payload)
    if at' 3 == 1 && at' 4 % 2 == 1 then c.ended.modify (·.insert id payload)
    if at' 3 == 3 && payload[3]! == 8 then c.reset.modify (id :: ·)
    if at' 3 == 8 then c.windows.modify fun all => all.insert id (all.getD id 0 + payload[1]!.toNat * 65536 + payload[2]!.toNat * 256
      + payload[3]!.toNat)
    pos := pos + 9 + n
  c.drain

def Client.give (c : Client) (bytes : ByteArray) : IO Unit := do
  let (_, conn) ← (← c.conn.get).receive c.service bytes
  c.conn.set conn
  c.drain

/-- A client with these windows, for a stream at first and for the connection. -/
def connect (cache : Cache) (room : Room) (stream connection : Nat := 2000000000) : IO Client := do
  let woken ← IO.mkRef 0
  let conn ← IO.mkRef ({ abandoned := ← IO.mkRef ∅, room, wake := woken.modify (· + 1) } : Grpc.Conn)
  let c : Client :=
    { service := cache.service room, conn, woken, got := ← IO.mkRef ∅, ended := ← IO.mkRef ∅, windows := ← IO.mkRef ∅
      reset := ← IO.mkRef [] }
  c.give ("PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n".toUTF8 ++ frame 4 0 0 (⟨#[0, 4]⟩ ++ u32 stream) ++ frame 8 0 0 (u32 connection))
  return c

/-- What `impl.Main` does when a connection ends. -/
def Client.close (c : Client) : IO Unit := do
  for (_, abandon) in ← (← c.conn.get).abandoned.get do abandon

/-- Waits for something that other threads do. -/
def Client.until (c : Client) (what : String) (so : IO Bool) : IO Unit := do
  for _ in [0:500] do
    c.drain
    if ← so then return
    IO.sleep 10
  throw (.userError s!"not in 5 s: {what}")

def digestOf (data : ByteArray) : Digest := { hash := Sha256.hash data, size_bytes := data.size.toInt64 }
def hexOf (data : ByteArray) : String := String.fromUTF8! (Messages.pushHash .empty (digestOf data).hash)

def writePath : String := "/google.bytestream.ByteStream/Write"

/-- DATA frames for a message. -/
def framed (id : Nat) (last : Bool) (m : ByteArray) : ByteArray := Id.run do
  let m := messageHeader m.size ++ m
  let mut out := ByteArray.empty
  let mut pos := 0
  while pos < m.size do
    let next := min m.size (pos + 16384)
    out := out ++ frame 0 (if last && next == m.size then 1 else 0) id (m.extract pos next)
    pos := next
  return out

/-- A message of an upload: the bytes of `data` from `start` to `stop`. -/
def piece (data : ByteArray) (start stop : Nat) : ByteArray :=
  let name := s!"uploads/x/blobs/{hexOf data}/{data.size}".toUTF8
  let m := Messages.putNumber (if start == 0 then Messages.putBytes .empty 1 name else .empty) 2 start.toUInt64
  let m := if stop == data.size then Messages.putNumber m 3 1 else m
  Messages.putBytes m 10 (data.extract start stop)

def blob (n : Nat) (b : UInt8) : ByteArray := ⟨Array.replicate n b⟩

/-- Sends the rest of an upload, as far as it goes with the window of the connection. -/
def Client.finishUpload (c : Client) (id : Nat) (data : ByteArray) (start : Nat) : IO Unit := do
  let mut pos := start
  while pos < data.size do
    let next := min data.size (pos + 16000)
    c.give (framed id (next == data.size) (piece data pos next))
    pos := next

/-- The first 64,000 bytes of an upload, which need no room. -/
def Client.startUpload (c : Client) (id : Nat) (data : ByteArray) : IO Unit := do
  c.give (headers id writePath)
  for i in [0:4] do c.give (framed id false (piece data (16000 * i) (16000 * (i + 1))))

def Client.widened (c : Client) (id : Nat) : IO Bool := return (← c.windows.get).contains id
def Client.isOk (c : Client) (id : Nat) : IO Bool :=
  return (← c.ended.get)[id]? == some (encode #[.ofStrings "grpc-status" "0"])
/-- The number in `grpc-status`, if the call has ended. -/
def Client.statusOf (c : Client) (id : Nat) : IO (Option String) := do
  let some block := (← c.ended.get)[id]? | return none
  let some (headers, _) := ({} : Decoder).decode block | return none
  return (headers.find? (·.name == "grpc-status".toUTF8)).bind fun h => String.fromUTF8? h.value
def Client.hasEnded (c : Client) (id : Nat) : IO Bool := return (← c.ended.get).contains id

def uploads : IO Unit := do
  let cache ← Cache.new 1000000000
  let room ← Room.new 3000000
  let has (data : ByteArray) : IO Bool := do cache.has (← cache.group) (digestOf data)
  let (a, b) := (blob 2000000 1, blob 2000000 2)
  let one ← connect cache room
  let two ← connect cache room
  one.startUpload 1 a
  check (← one.widened 1) "the first upload is not let go on"
  -- A small one asks for no room, also if a message of it is cut: what is there of that is not to come any more.
  let small := blob 60000 4
  let second := framed 3 true (piece small 30000 60000)
  one.give (headers 3 writePath ++ framed 3 false (piece small 0 30000) ++ second.extract 0 16393) -- its first frame
  check ((← room.inUse) == (2000000, 0)) s!"a small upload of which a message is cut asked for room: {← room.inUse}"
  one.give (second.extract 16393 second.size)
  one.until "the small upload that was cut" (one.isOk 3)
  two.startUpload 1 b
  check (!(← two.widened 1)) "the second upload has room that is not there"
  check ((← room.inUse) == (2000000, 1)) s!"{← room.inUse}"
  -- A small one needs no room, and is not held up.
  two.give (headers 3 writePath)
  two.finishUpload 3 (blob 50000 3) 0
  two.until "the small upload" (two.isOk 3)
  two.woken.set 0
  one.finishUpload 1 a 64000
  one.until "the first upload" (one.isOk 1)
  two.until "room for the second" (two.widened 1)
  check ((← two.woken.get) > 0) "nobody woke the connection"
  two.finishUpload 1 b 64000
  two.until "the second upload" (two.isOk 1)
  check ((← has a) && (← has b) && (← has (blob 50000 3))) "an upload is not stored"
  check ((← room.inUse) == (0, 0)) s!"after uploads that ended well: {← room.inUse}"
  let stored := b
  let (a, b) := (blob 2000000 11, blob 2000000 12)
  -- However an upload ends, its room is free again.
  one.startUpload 5 a
  two.startUpload 5 b
  two.give (frame 3 0 5 (u32 8))
  check ((← room.inUse) == (2000000, 0)) s!"after one that waited was given up: {← room.inUse}"
  one.give (frame 3 0 5 (u32 8))
  check ((← room.inUse) == (0, 0)) s!"after one was given up: {← room.inUse}"
  one.startUpload 7 a
  two.startUpload 7 b
  one.close
  two.until "room after a connection has ended" (two.widened 7)
  two.finishUpload 7 (blob 2000000 9) 64000 -- other bytes than its name says
  two.until "the answer to a wrong upload" (two.hasEnded 7)
  check ((← room.inUse) == (0, 0)) s!"after a connection ended and a wrong upload: {← room.inUse}"
  -- A first message that is larger than the first window still says what it needs, and one that is longer than all of the blob is refused.
  two.give (headers 9 writePath)
  let m := piece a 0 1500000
  let all := messageHeader m.size ++ m
  two.give (frame 0 0 9 (all.extract 0 16384) ++ frame 0 0 9 (all.extract 16384 32768) ++ frame 0 0 9 (all.extract 32768 49152)
    ++ frame 0 0 9 (all.extract 49152 65535))
  check (← two.widened 9) "an upload with a large first message is not let go on"
  check ((← room.inUse) == (2000000, 0)) s!"it has other room than it needs: {← room.inUse}"
  two.give (frame 3 0 9 (u32 8))
  let small := blob 70000 4
  two.startUpload 11 small
  check (← two.widened 11) "no room for 70000 bytes"
  -- With the 64000 bytes that are there, that is more than its room and what it may send without.
  two.give (frame 0 0 11 (messageHeader 100000 ++ blob 1000 0))
  two.until "the refusal of a message that is too long" (two.hasEnded 11)
  check (!(← two.isOk 11) && (← room.inUse) == (0, 0)) s!"it was not refused: {← room.inUse}"
  -- If all that is there of the first message is its length, the name is awaited. One that does not begin with a name is refused.
  two.give (headers 15 writePath ++ frame 0 0 15 (all.extract 0 5))
  check (!(← two.hasEnded 15) && !(← two.widened 15)) "a first message of which only the length is there"
  two.give (frame 0 0 15 (all.extract 5 40))
  check (!(← two.hasEnded 15) && !(← two.widened 15)) "a first message of which half a name is there"
  two.give (frame 0 0 15 (all.extract 40 200))
  check (← two.widened 15) "a first message of which the name is there"
  two.give (frame 3 0 15 (u32 8) ++ headers 17 writePath ++ frame 0 0 17 (messageHeader 1000000 ++ blob 100 9))
  check ((← two.statusOf 17) == some "3") s!"a first message without a name ended with {← two.statusOf 17}"
  -- One of a blob that is there is answered before it is all there, and needs no room.
  two.startUpload 19 stored
  check ((← two.isOk 19) && (← room.inUse) == (0, 0)) "an upload of a blob that is there was not answered"
  two.give (framed 19 true (piece stored 64000 80000)) -- which the client had sent before it knew
  check (!(← two.conn.get).http.closed) "the connection is closed"
  -- One for which there is never room is refused at once.
  let huge := blob 3000001 5
  two.startUpload 21 huge
  check ((← two.hasEnded 21) && !(← two.isOk 21)) "an upload larger than all room"
  -- The last name in a message counts. One that names a small blob first, for which it gets room, and then a large one, is refused.
  let named := piece small 0 0 ++ piece a 0 100000
  let all := messageHeader named.size ++ named
  two.give (headers 23 writePath ++ frame 0 0 23 (all.extract 0 16384) ++ frame 0 0 23 (all.extract 16384 32768)
    ++ frame 0 0 23 (all.extract 32768 49152) ++ frame 0 0 23 (all.extract 49152 65535))
  check ((← room.inUse) == (70000, 0)) s!"it has other room than the first name says: {← room.inUse}"
  two.give (frame 0 0 23 (all.extract 65535 80000) ++ frame 0 0 23 (all.extract 80000 96000) ++ frame 0 0 23 (all.extract 96000 all.size))
  check ((← two.statusOf 23) == some "3" && (← room.inUse) == (0, 0)) s!"a message with two names ended with {← two.statusOf 23}"

/-- Someone looks at the calls at this time, in milliseconds. -/
def Client.lookAt (c : Client) (now : Nat) : IO Unit := do
  c.conn.set (← (← c.conn.get).overlook now)
  c.drain

/-- An upload that stops is ended after a minute, though its client goes on with another, and the one that waited for its room goes on. -/
def stopped : IO Unit := do
  let cache ← Cache.new 1000000000
  let room ← Room.new 3000000
  let (a, b) := (blob 2000000 1, blob 2000000 2)
  let one ← connect cache room
  let two ← connect cache room
  one.startUpload 1 a
  two.startUpload 1 b
  -- It goes on for some time, and is not ended, however long it takes.
  for i in [0:5] do
    one.give (framed 1 false (piece a (16000 * (i + 4)) (16000 * (i + 5))))
    one.lookAt (100000 + 50000 * i)
    two.lookAt (100000 + 50000 * i)
  one.give (headers 3 writePath)
  for i in [0:6] do
    one.give (framed 3 false (piece (blob 60000 3) (1000 * i) (1000 * (i + 1))) ++ frame 6 0 0 (blob 8 0))
    one.lookAt (309000 + 10000 * i)
    two.lookAt (309000 + 10000 * i)
  check ((← one.reset.get).isEmpty && (← room.inUse) == (2000000, 1)) s!"it was ended too early: {← one.reset.get}"
  one.lookAt 360000
  check ((← one.reset.get) == [1]) s!"not the one upload that stopped was ended: {← one.reset.get}"
  -- The one that waited is not ended, and its minute begins only now.
  two.until "room after one that stopped" (two.widened 1)
  two.lookAt 365000
  two.lookAt 424000
  check ((← two.reset.get).isEmpty) "one that waited was ended"
  two.finishUpload 1 b 64000
  two.until "the upload that waited" (two.isOk 1)
  check ((← room.inUse) == (0, 0)) s!"{← room.inUse}"

/-- So is an answer that its client does not take. One that is not taken as others use the connection's window is not. -/
def notTaken : IO Unit := do
  let service : Service := fun _ => some (unary (large := true) fun m => return .now (.one m))
  let message := messageHeader 100000 ++ blob 100000 0
  let answer (stream connection : Nat) : IO (Client × Room) := do
    let room ← Room.new 300000
    let c := { ← connect (← Cache.new 1000) room stream connection with service }
    c.give (headers 1 "/echo" ++ frame 0 0 1 (message.extract 0 16384) ++ frame 0 0 1 (message.extract 16384 32768)
      ++ frame 0 0 1 (message.extract 32768 49152) ++ frame 0 0 1 (message.extract 49152 65535))
    check ((← room.inUse) == (200010, 0)) s!"{← room.inUse}"
    c.give (frame 0 0 1 (message.extract 65535 80000) ++ frame 0 0 1 (message.extract 80000 90000)
      ++ frame 0 1 1 (message.extract 90000 message.size))
    c.lookAt 1000
    return (c, room)
  let (c, room) ← answer 1000 2000000000
  c.give (frame 8 0 1 (u32 1000))
  c.lookAt 50000
  c.give (frame 8 0 0 (u32 1000)) -- of no use to this answer
  c.lookAt 109000
  check ((← c.reset.get).isEmpty) "an answer that is taken slowly was ended"
  c.lookAt 110000
  check ((← c.reset.get) == [1] && (← room.inUse) == (0, 0)) s!"an answer that is not taken keeps its room: {← room.inUse}"
  -- The connection's window is used up: 65535 bytes and these.
  let (c, _) ← answer 2000000000 1000
  -- This one has to wait for the other, which takes all.
  c.give (headers 3 "/echo" ++ framed 3 true (blob 60000 0))
  for i in [1:4] do
    c.give (frame 8 0 0 (u32 1000))
    c.lookAt (50000 * i)
  check ((← c.reset.get).isEmpty) "an answer was ended while the client took some"
  c.lookAt 210000
  check ((← c.reset.get).mergeSort == [1, 3]) "not both answers were ended though the client takes nothing at all"

/-- The data in the messages of a `Read`. -/
def dataOf (messages : ByteArray) : ByteArray := Id.run do
  let mut out := ByteArray.empty
  let mut pos := 0
  while pos + 5 ≤ messages.size do
    let n := messages[pos + 1]!.toNat * 16777216 + messages[pos + 2]!.toNat * 65536 + messages[pos + 3]!.toNat * 256
      + messages[pos + 4]!.toNat
    let m := messages.extract (pos + 5) (pos + 5 + n)
    if let some fs := Messages.fields m then out := out ++ Messages.lastBytes fs 10
    pos := pos + 5 + n
  return out

def readOf (id : Nat) (data : ByteArray) (offset : Nat := 0) : ByteArray :=
  headers id "/google.bytestream.ByteStream/Read" ++ framed id true
    (Messages.putNumber (Messages.putBytes .empty 1 s!"blobs/{hexOf data}/{data.size}".toUTF8) 2 offset.toUInt64)

def reads : IO Unit := do
  let limit := 20000000
  let cache ← Cache.new limit
  let room ← Room.new 1000
  let data : ByteArray := ⟨Array.ofFn fun (i : Fin 5000000) => (i.val * 31 / 7).toUInt8⟩
  let put (data : ByteArray) : IO Unit := do check (← cache.put (blobKey (digestOf data)) data) "no room"
  put data
  -- All of it, from several places on, and with windows that fit no message.
  for (i, offset) in [(0, 0), (1, 1), (2, 65536), (3, 4999999), (4, 5000000), (5, 1234567)] do
    let c ← connect cache room
    c.give (readOf 1 data offset)
    check ((← c.isOk 1) && dataOf ((← c.got.get).getD 1 .empty) == data.extract offset data.size) s!"read {i} is wrong"
  let c ← connect cache room (stream := 100000)
  c.give (readOf 1 data)
  for i in [0:120] do c.give (frame 8 0 1 (u32 (i * 997 + 1)))
  check ((← c.isOk 1) && dataOf ((← c.got.get).getD 1 .empty) == data) "read with small windows is wrong"
  -- A client that takes nothing: what is kept for each of its streams is no more than a message.
  let c ← connect cache room (stream := 1000)
  for i in [0:50] do c.give (readOf (2 * i + 1) data)
  let keptFor (c : Client) : IO Nat := do
    let streams := (← c.conn.get).http.streams
    return streams.foldl (init := 0) fun n _ s => s.body.foldl (init := n) fun n part => n + part.buffer.size
  check ((← keptFor c) ≤ 50 * 65600) s!"{← keptFor c} bytes are kept for a client that takes nothing"
  -- Nor of a connection that takes little, with many streams that could have all: 65535 bytes and these.
  for more in [5, 100, 70000, 300000, 1000000] do
    let narrow ← connect cache room (connection := more)
    narrow.give <| (List.range 20).foldl (init := .empty) fun all i => all ++ readOf (2 * i + 3) data
    check ((← keptFor narrow) ≤ 20 * 65600) s!"{← keptFor narrow} bytes are kept for a connection that takes {65535 + more}"
    -- A little first, so that the first stream has some left when the others are offered what there is then.
    for next in [1000, 200000, 1000, 400000] do
      narrow.give (frame 8 0 0 (u32 next))
      check ((← keptFor narrow) ≤ 20 * 65600) s!"{← keptFor narrow} bytes are kept for one that takes {next} more"
    narrow.give (frame 8 0 0 (u32 200000000))
    for i in [0:20] do
      check ((← narrow.isOk (2 * i + 3)) && dataOf ((← narrow.got.get).getD (2 * i + 3) .empty) == data) s!"read {i} of many is wrong"
  -- If it is evicted meanwhile, the client is told that it is not there.
  for i in [0:30] do put (blob 2000000 (i + 10).toUInt8)
  check (!(← cache.has (← cache.group) (digestOf data))) "it was not evicted"
  c.give (frame 8 0 1 (u32 1000000))
  check ((← c.ended.get)[1]? == some (encode #[.ofStrings "grpc-status" "5"])) "the rest of an evicted blob"

/-- A result with a large tree waits for room, and what it is told is right. -/
def results : IO Unit := do
  let cache ← Cache.new 1000000000
  let room ← Room.new 1000000
  let tree := Messages.putBytes .empty 99 (blob 600000 0) -- a field that no `Tree` has
  check (← cache.put (blobKey (digestOf tree)) tree) "no room"
  let action := digestOf "action".toUTF8
  let result := Messages.putBytes .empty 3 (Messages.putBytes .empty 3 (Messages.putDigest .empty (digestOf tree)))
  check (← cache.put (resultKey action) result) "no room"
  let other ← room.ask 500000
  let c ← connect cache room
  let ask (id : Nat) : IO Unit := do
    c.give (headers id "/build.bazel.remote.execution.v2.ActionCache/GetActionResult"
      ++ framed id true (Messages.putBytes .empty 2 (Messages.putDigest .empty action)))
    IO.sleep 100
    c.drain
  ask 1
  check (!(← c.hasEnded 1) && (← room.inUse) == (500000, 1)) s!"it did not wait: {← room.inUse}"
  ask 3
  c.give (frame 3 0 3 (u32 8))
  check ((← room.inUse) == (500000, 1)) s!"one whose client has left still waits: {← room.inUse}"
  other.done
  c.until "a result with a large tree" (c.isOk 1)
  check ((← c.got.get).getD 1 .empty == messageHeader result.size ++ result) "another result"
  c.until "its room is free" (return (← room.inUse) == (0, 0))
  -- One that turns out to need more than it asked for asks again. If its client leaves then, at whatever moment, it does not wait for ever.
  let larger := Messages.putBytes .empty 99 (blob 900000 0)
  check (← cache.put (blobKey (digestOf larger)) larger) "no room"
  let other' := Messages.putBytes .empty 3 (Messages.putBytes .empty 3 (Messages.putDigest .empty (digestOf larger)))
  let mut r := mkStdGen 1
  for i in [0:200] do
    check (← cache.put (resultKey action) result) "no room"
    let first ← room.ask 500000
    let id := 5 + 2 * i
    c.give (headers id "/build.bazel.remote.execution.v2.ActionCache/GetActionResult"
      ++ framed id true (Messages.putBytes .empty 2 (Messages.putDigest .empty action)))
    c.until "it waits" (return (← room.inUse).2 == 1)
    let second ← room.ask 300000
    check (← cache.put (resultKey action) other') "no room"
    first.done
    let (spins, r') := randNat r 0 2000
    r := r'
    for _ in [0:spins] do discard <| room.inUse
    c.give (frame 3 0 id (u32 8))
    let mut left := 500
    while left > 0 && (← room.inUse) != (300000, 0) do
      IO.sleep 2
      left := left - 1
    check (left > 0) s!"one whose client has left still waits or has room, after {spins} looks: {← room.inUse}"
    second.done

public def main : IO UInt32 := do
  threads
  uploads
  reads
  results
  order
  stopped
  notTaken
  return 0
