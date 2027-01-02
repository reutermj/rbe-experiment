module

import impl.Cache

/-! What the proofs do not cover:

* The storage with real locks and threads: a full one evicts what was not used for longest, refuses nothing that can fit, and counts its
  bytes right.
* Blobs over the limit are refused before their bytes come.
* Several calls on one connection at once: a call which another thread answers does not have the others' uploads copied. Lean copies what
  several threads can reach before each change, so a task that holds on to too much makes uploads take time quadratic in their size, with
  the same answers.
* A call that the client gives up on is abandoned, and no other. -/

open Grpc Hpack

def u32 (v : Nat) : ByteArray :=
  ⟨#[(v / 16777216).toUInt8, (v / 65536).toUInt8, (v / 256).toUInt8, v.toUInt8]⟩

def frame (type flags : UInt8) (id : Nat) (payload : ByteArray) : ByteArray :=
  (u32 payload.size).extract 1 4 ++ ⟨#[type, flags]⟩ ++ u32 id ++ payload

def headers (id : Nat) (path : String) : ByteArray := frame 1 0x4 id <| encode
  #[.ofStrings ":method" "POST", .ofStrings ":path" path, .ofStrings "content-type" "application/grpc"]

/-- A DATA frame with a message. -/
def message (id : Nat) (last : Bool) (m : ByteArray) : ByteArray :=
  frame 0 (if last then 1 else 0) id (messageHeader m.size ++ m)

def uploadSize : Nat := 64000000
def pieceSize : Nat := 16000

/-- How many ms an upload takes on a connection where a large `FindMissingBlobs` came first, or not. -/
def upload (cache : Cache) (withLarge : Bool) (name : ByteArray) : IO Nat := do
  let woken ← IO.mkRef 0
  let room ← Room.new 4000000000
  let mut c : Grpc.Conn := { abandoned := ← IO.mkRef ∅, room, wake := woken.modify (· + 1) }
  let give (c : Grpc.Conn) (bytes : ByteArray) : IO Grpc.Conn := do
    let (_, c) ← c.receive (cache.service room) bytes
    let mut c := c
    repeat
      let (output, next) := c.takeOutput
      c := next
      if output.size == 0 then break
    return c
  c ← give c ("PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n".toUTF8 ++ frame 4 0 0 .empty)
  c ← give c (headers 1 "/google.bytestream.ByteStream/Write")
  if withLarge then
    let digests := (Array.range 100).map fun i => { (default : Digest) with size_bytes := i.toInt64 }
    c ← give c (headers 3
      "/build.bazel.remote.execution.v2.ContentAddressableStorage/FindMissingBlobs")
    c ← give c (message 3 true (Messages.encodeDigests digests))
    if c.pending.size != 1 then throw (.userError "the large call was not given to another thread")
  let piece : ByteArray := ⟨Array.replicate pieceSize 7⟩
  let start ← IO.monoMsNow
  for i in [0:uploadSize / pieceSize] do
    let offset := i * pieceSize
    let m := Messages.putNumber (if i == 0 then Messages.putBytes .empty 1 name else .empty) 2 offset.toUInt64
    let last := offset + pieceSize == uploadSize
    let m := if last then Messages.putNumber m 3 1 else m
    c ← give c (message 1 last (Messages.putBytes m 10 piece))
  let time := (← IO.monoMsNow) - start
  for p in c.pending do IO.wait p.woken
  c ← c.collect
  if !c.pending.isEmpty then throw (.userError "a reply did not come")
  -- The upload's own reply needs no other thread if its hashing has kept up.
  if withLarge && (← woken.get) == 0 then throw (.userError "not woken for the reply")
  return time

/-- How the server answers the first message of an upload that says it has `size` bytes. -/
def firstMessage (cache : Cache) (size : Nat) : IO (Except Status Unit) := do
  let some write := cache.service (← Room.new 4000000000) false "/google.bytestream.ByteStream/Write" | throw (.userError "no Write")
  let hex := String.fromUTF8! (Messages.pushHash .empty (default : Digest).hash)
  let name := s!"uploads/x/blobs/{hex}/{size}".toUTF8
  (← write).message (.ofByteArray (Messages.putBytes (Messages.putBytes .empty 1 name) 10 ⟨#[7]⟩))

def check (ok : Bool) (message : String) : IO Unit := do
  if !ok then throw (.userError message)

/-- Two calls that wait for something: the client resets the first, and gets an answer to the second. -/
def abandoning : IO Unit := do
  let replies ← IO.mkRef (#[] : Array (IO.Promise Reply))
  let left ← IO.mkRef (#[] : Array Nat)
  let service : Service := fun _ => some <| unary fun _ => do
    let reply ← IO.Promise.new
    let n := (← replies.get).size
    replies.modify (·.push reply)
    return .later (reply.result?.map fun r => .ok (r.getD { status := unimplemented "" })) (left.modify (·.push n))
  let abandoned ← IO.mkRef ∅
  let c : Grpc.Conn := { abandoned, room := ← Room.new 0, wake := pure () }
  let (_, c) ← c.receive service ("PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n".toUTF8 ++ frame 4 0 0 .empty
    ++ headers 1 "/x" ++ message 1 true .empty ++ headers 3 "/x" ++ message 3 true .empty)
  check (c.pending.size == 2 && (← abandoned.get).size == 2) "the calls do not wait"
  let (_, c) ← c.receive service (frame 3 0 1 (u32 8))
  check ((← left.get) == #[0] && c.pending.size == 1) "the first call was not abandoned, or not alone"
  if let some reply := (← replies.get)[1]? then reply.resolve (.one .empty)
  for p in c.pending do IO.wait p.woken
  let c ← c.collect
  check (c.pending.isEmpty && (← abandoned.get).isEmpty) "there is something left"
  check ((← left.get) == #[0]) "the second call was abandoned, too"

  -- There is an end to how many a client can start and give up on while they run.
  let mut c := c
  for i in [0:maxAbandoned + 10] do
    let id := 5 + 2 * i
    let (_, next) ← c.receive service (headers id "/x" ++ message id true .empty)
    let (_, next) ← next.receive service (frame 3 0 id (u32 8))
    c := next.takeOutput.2
  check ((← replies.get).size == 2 + maxAbandoned - 1) s!"{(← replies.get).size} calls run"

def key (i : Nat) : index_key :=
  blobKey { hash := Sha256.hash (toString i).toUTF8, size_bytes := i.toInt64 }

/-- Data of three sizes, shared by the entries: making it would take most of the time. -/
def samples : Array ByteArray := #[10000, 13000, 17000].map fun n => ⟨Array.replicate n 0⟩

def sample (i : Nat) : ByteArray := samples[i % 3]!

/-- Stores three times what fits. One entry is used all the time, and one never. -/
def eviction : IO Unit := do
  let limit := 10000000
  let storage ← Locked.new limit
  let put (i : Nat) : IO Unit := do
    check (← storage.put (key i) (sample i)) "nothing is refused"
  let has (i : Nat) : IO Bool := return (← storage.use (← storage.newest) (key i)).1.isSome
  for i in [0:600] do put i
  for i in [0:600] do check (← has i) "nothing is evicted while it fits"
  for i in [0:2400] do
    if i ≥ 600 then put i
    check (← has 0) "what is used stays"
  check (← has 2399) "the latest stays"
  check (!(← has 1)) "what is not used goes"
  let (ledger, bytes) ← storage.bytes
  check (ledger == bytes && bytes ≤ limit) s!"{bytes} bytes, {ledger} in the ledger, {limit} allowed"
  check (bytes ≥ limit * 8 / 10) s!"only {bytes} of {limit} bytes used"

/-- The same from many threads, which also replace and look up each other's entries. -/
def evictionAtOnce : IO Unit := do
  let limit := 10000000
  let storage ← Locked.new limit
  let threads ← (List.range 8).mapM fun t => IO.asTask (prio := .dedicated) do
    for i in [0:600] do
      let k := (i * 7919 + t * 104729) % 5000
      check (← storage.put (key k) (sample i)) "nothing is refused"
      discard <| storage.use (← storage.newest) (key ((k * 31) % 5000))
  for t in threads do IO.ofExcept (← IO.wait t)
  let (ledger, bytes) ← storage.bytes
  check (ledger == bytes && bytes ≤ limit) s!"{bytes} bytes, {ledger} in the ledger, {limit} allowed"

/-- What is stored again, over and over, is there all the time. -/
def storedAgain : IO Unit := do
  let storage ← Locked.new 10000000
  let put : IO Unit := do check (← storage.put (key 0) (sample 0)) "nothing is refused"
  put
  let writers ← (List.range 3).mapM fun _ => IO.asTask (prio := .dedicated) do for _ in [0:20000] do put
  let mut looks := 0
  while !(← writers.allM fun t => IO.hasFinished t) do
    check (← storage.use (← storage.newest) (key 0)).1.isSome s!"it was missing while it was stored again, at look {looks}"
    looks := looks + 1
  for t in writers do IO.ofExcept (← IO.wait t)
  check (looks > 100) "too few looks"

public def main : IO UInt32 := do
  abandoning
  storedAgain
  let start ← IO.monoMsNow
  eviction
  let middle ← IO.monoMsNow
  evictionAtOnce
  IO.println s!"eviction: {middle - start} ms, with 8 threads {(← IO.monoMsNow) - middle} ms"
  -- Before their bytes have come, and with the code REAPI gives.
  let limit := MAX_CAS_BLOB_SIZE_BYTES.toUInt64.toNat
  match ← firstMessage (← Cache.new 4000000000) limit, ← firstMessage (← Cache.new 4000000000) (limit + 1) with
  | .ok (), .error { code := 3, .. } => pure ()
  | _, _ => IO.eprintln "max_cas_blob_size_bytes is not the limit"; return 1

  let data : ByteArray := ⟨Array.replicate uploadSize 7⟩
  let d : Digest := { hash := Sha256.hash data, size_bytes := uploadSize.toInt64 }
  let hex := String.fromUTF8! (Messages.pushHash .empty d.hash)
  let name := s!"uploads/x/blobs/{hex}/{uploadSize}".toUTF8
  let cache ← Cache.new 4000000000
  let alone ← upload cache false name
  if !(← cache.has (← cache.group) d) then
    IO.eprintln "the upload was not stored"
    return 1
  let beside ← upload (← Cache.new 4000000000) true name
  IO.println s!"{alone} ms alone, {beside} ms beside a large call"
  -- Copying the blob with each message takes about ten times as long at this size.
  if beside > 3 * alone + 200 then
    IO.eprintln "an upload beside a large call is far slower"
    return 1
  return 0
