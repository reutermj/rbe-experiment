module

public import Std.Sync.Mutex
public import impl.Grpc
public import impl.Messages
public import impl.Store

/-! The cache's calls, on one store in memory. `FindMissingBlobs`, `Read` and `Write` answer with the
functions of `impl.Store`, which are proved to be the model's, also for a store in parts. The action
cache is not proved to be `model.service.ActionCache` yet. -/

public section

open Grpc

/-- A value for each of many parts of the digests, with a lock of its own.

Lean never updates in place what several threads can reach, so adding to a table copies all of it.
In parts, that is a few entries, and calls rarely wait for each other. `Store.whole_read_eq` and the
theorems around it prove that a store in parts answers as one store. -/
structure Sharded (α : Type) where
  private mk ::
  private shards : Array (Std.Mutex α)
  private nonempty : 0 < shards.size

namespace Sharded

/-- How many parts: a million digests make 61 in each. -/
def count : Nat := 16384

def new (a : α) : IO (Sharded α) := do
  let first ← Std.Mutex.new a
  let mut shards : { s : Array (Std.Mutex α) // 0 < s.size } := ⟨#[first], by simp⟩
  for _ in [1:count] do
    shards := ⟨shards.val.push (← Std.Mutex.new a), by simp⟩
  return { shards := shards.val, nonempty := shards.property }

/-- The part that `d` is in, by high bits of the hash: a `HashMap` in it uses the low ones. -/
@[inline] private def shard (s : Sharded α) (d : Digest) : Std.Mutex α :=
  s.shards[(hash d >>> 32).toNat % s.shards.size]'(Nat.mod_lt _ s.nonempty)

/-- Runs `f` on the value for `d`'s part. It is locked meanwhile, so `f` should only look `d` up. -/
@[inline] def ask (s : Sharded α) (d : Digest) (f : α → β) : IO β :=
  (s.shard d).atomically do return f (← get)

/-- Changes the value for `d`'s part. -/
@[inline] def change (s : Sharded α) (d : Digest) (f : α → β × α) : IO β :=
  (s.shard d).atomically (modifyGet f)

end Sharded

structure Cache where
  /-- Each blob is in its digest's part. Hashing, decoding and copying happen outside the lock. -/
  store : Sharded Store
  /-- Encoded `ActionResult`s, by their action's digest. -/
  actions : Sharded (Std.HashMap Digest ByteArray)

def Cache.new : IO Cache := return { store := ← Sharded.new {}, actions := ← Sharded.new ∅ }

private def Cache.has (c : Cache) (d : Digest) : IO Bool := c.store.ask d (·.has d)
private def Cache.get? (c : Cache) (d : Digest) : IO (Option ByteArray) := c.store.ask d (·.get? d)

private def malformed : Reply := { status := invalidArgument "malformed or unsupported request" }

/-- From how many bytes to parse or hash on, a call is worth another thread. Handing it over takes
several µs of work, and this many bytes take more. -/
private def largeSize : Nat := 4096
private def largeHash : Nat := 32768

private def Cache.findMissingBlobs (c : Cache) (data : ByteArray) : IO Answer := answering (data.size ≥ largeSize) fun _ => do
  if let some request := Messages.decodeUsualFindMissingBlobs data then
    return .one (← Messages.copyDigests data request fun d => return !(← c.has d))
  let some request := Messages.decodeAnyFindMissingBlobs data | return malformed
  return .one (Messages.encodeDigests (← request.filterM fun d => return !(← c.has d)))

/-- The bytes of a blob in each message of a `Read`. -/
private def readPiece : Nat := 65536

private def Cache.read (c : Cache) (data : ByteArray) : IO Answer := answering false fun _ => do
  let some request := Messages.decodeRead data | return malformed
  let blob ← c.get? request.resource
  let (code, blob) := Store.readFrom blob request
  if code != RPC_OK then return { status := { code } }
  -- What comes before each piece, which stays where it is stored.
  let header (n : Nat) : Bytes :=
    let field := Messages.putVarint (ByteArray.empty.push 82) n.toUInt64 -- `data`, field 10
    .ofByteArray (messageHeader (field.size + n) ++ field)
  let whole := header readPiece
  let mut messages := Array.emptyWithCapacity (2 * (blob.size / readPiece + 1))
  let mut pos := 0
  while pos < blob.size do
    let piece := (Bytes.ofByteArray blob).slice pos (pos + readPiece)
    messages := messages.push (if piece.size == readPiece then whole else header piece.size)
    messages := messages.push piece
    pos := pos + readPiece
  return { status := ok, messages }

/-- An upload waits when about twice this many of its bytes are still to be hashed. -/
private def maxUnhashed : Nat := 1048576

private def Cache.write (c : Cache) : IO Handler := do
  let upload ← IO.mkRef ({} : Store.Upload)
  let answer (upload : Store.Done) : IO Reply := do
    let code ← c.store.change upload.resource (·.write upload)
    if code != RPC_OK then return { status := { code } }
    return .one (Messages.encodeWrite upload.resource.size_bytes)
  -- What was being hashed a while ago, and up to where. We wait for it before going much further.
  let earlier ← IO.mkRef (Task.pure Sha256.initial, 0)
  return {
    message := fun data => do
      let some (request, bytes) := Messages.decodeWrite data | return .error malformed.status
      upload.modify (·.add request bytes)
      -- What `Store.write` would answer in the end, but before the bytes fill our memory. The first
      -- message names the blob, and none this large is there already.
      if (← upload.modifyGet fun u => (u.resource.size_bytes, u)) > MAX_CAS_BLOB_SIZE_BYTES then
        return .error (invalidArgument "the blob is larger than max_cas_blob_size_bytes")
      let (hash, hashed) ← upload.modifyGet fun u => ((u.hash, u.hashed), u)
      let (task, upTo) ← earlier.get
      if hashed ≥ upTo + maxUnhashed then
        discard <| IO.wait task
        earlier.set (hash, hashed)
      return .ok ()
    finish := do
      let upload ← upload.swap {}
      if (← IO.hasFinished upload.hash) && upload.data.size < upload.hashed + largeHash then
        return .now (← answer upload.done)
      return .later (← IO.mapTask (answer <| upload.doneWith ·) upload.hash) }

/-- Whether every blob an action result refers to, these and those in the trees, can be read. REAPI
has a server check that when it returns a result, as Bazel does not. -/
private def Cache.complete (c : Cache) (blobs trees : Array Digest) : IO Bool := do
  if !(← blobs.allM c.has) then return false
  for tree in trees do
    let some tree ← c.get? tree | return false
    let some files := Messages.treeFiles tree | return false
    if !(← files.allM c.has) then return false
  return true

private def Cache.getActionResult (c : Cache) (data : ByteArray) : IO Answer := do
  let some digest := Messages.decodeGetActionResult data | return .now malformed
  let notFound : Reply := { status := { code := RPC_NOT_FOUND } }
  let some result ← c.actions.ask digest (·[digest]?) | return .now notFound
  let some (blobs, trees) := Messages.actionResultBlobs result | return .now notFound
  answering (result.size ≥ largeSize || !trees.isEmpty) fun _ => do
    return if ← c.complete blobs trees then .one result else notFound

private def Cache.updateActionResult (c : Cache) (data : ByteArray) : IO Answer := answering false fun _ => do
  let some (digest, result) := Messages.decodeUpdateActionResult data | return malformed
  if (Messages.actionResultBlobs result).isNone then return malformed
  c.actions.change digest fun actions => ((), actions.insert digest result)
  return .one result

def Cache.service (c : Cache) : Service
  | "/build.bazel.remote.execution.v2.Capabilities/GetCapabilities" =>
    some (unary fun _ => return .now (.one (Messages.encodeCapabilities GetCapabilities)))
  | "/build.bazel.remote.execution.v2.ContentAddressableStorage/FindMissingBlobs" =>
    some (unary c.findMissingBlobs)
  | "/build.bazel.remote.execution.v2.ActionCache/GetActionResult" => some (unary c.getActionResult)
  | "/build.bazel.remote.execution.v2.ActionCache/UpdateActionResult" =>
    some (unary c.updateActionResult)
  | "/google.bytestream.ByteStream/Read" => some (unary c.read)
  | "/google.bytestream.ByteStream/Write" => some c.write
  | _ => none -- answered with UNIMPLEMENTED
