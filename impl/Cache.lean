module

public import Std.Sync.Mutex
public import impl.Grpc
public import impl.Messages
public import impl.Store

/-! The cache's calls, on one store in memory. `FindMissingBlobs`, `Read` and `Write` answer with the
functions of `impl.Store`, which are proved to be the model's, also for a store in parts. The action cache has no model yet. -/

public section

open Grpc

namespace Cache

/-- The largest blob we store. An upload is held in memory until it is complete. -/
def maxBlobSize : Int64 := 1073741824

end Cache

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

private def Cache.findMissingBlobs (c : Cache) (data : ByteArray) : IO Reply := do
  let some request := Messages.decodeFindMissingBlobs data | return malformed
  return .one (Messages.encodeDigests (← request.filterM fun d => return !(← c.has d)))

/-- The bytes of a blob in each message of a `Read`. -/
private def readPiece : Nat := 65536

private def Cache.read (c : Cache) (data : ByteArray) : IO Reply := do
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

private def Cache.write (c : Cache) : IO Handler := do
  let upload ← IO.mkRef ({} : Store.Upload)
  return {
    message := fun data => do
      let some (request, bytes) := Messages.decodeWrite data | return .error malformed.status
      if request.resource.size_bytes > Cache.maxBlobSize then
        return .error (resourceExhausted "blob too large")
      upload.modify (·.add request bytes)
      return .ok ()
    finish := do
      let upload := (← upload.swap {}).done
      let code ← c.store.change upload.resource (·.write upload)
      if code != RPC_OK then return { status := { code } }
      return .one (Messages.encodeWrite upload.resource.size_bytes) }

/-- Whether every blob an action result refers to can be read. REAPI has a server check that when it
returns a result, as Bazel does not. -/
private def Cache.complete (c : Cache) (result : ByteArray) : IO Bool := do
  let some (blobs, trees) := Messages.actionResultBlobs result | return false
  if !(← blobs.allM c.has) then return false
  for tree in trees do
    let some tree ← c.get? tree | return false
    let some files := Messages.treeFiles tree | return false
    if !(← files.allM c.has) then return false
  return true

private def Cache.getActionResult (c : Cache) (data : ByteArray) : IO Reply := do
  let some digest := Messages.decodeGetActionResult data | return malformed
  let some result ← c.actions.ask digest (·[digest]?)
    | return { status := { code := RPC_NOT_FOUND } }
  if !(← c.complete result) then return { status := { code := RPC_NOT_FOUND } }
  return .one result

private def Cache.updateActionResult (c : Cache) (data : ByteArray) : IO Reply := do
  let some (digest, result) := Messages.decodeUpdateActionResult data | return malformed
  if (Messages.actionResultBlobs result).isNone then return malformed
  c.actions.change digest fun actions => ((), actions.insert digest result)
  return .one result

def Cache.service (c : Cache) : Service
  | "/build.bazel.remote.execution.v2.Capabilities/GetCapabilities" =>
    some (unary fun _ => return .one Messages.serverCapabilities)
  | "/build.bazel.remote.execution.v2.ContentAddressableStorage/FindMissingBlobs" =>
    some (unary c.findMissingBlobs)
  | "/build.bazel.remote.execution.v2.ActionCache/GetActionResult" => some (unary c.getActionResult)
  | "/build.bazel.remote.execution.v2.ActionCache/UpdateActionResult" =>
    some (unary c.updateActionResult)
  | "/google.bytestream.ByteStream/Read" => some (unary c.read)
  | "/google.bytestream.ByteStream/Write" => some c.write
  | _ => none -- answered with UNIMPLEMENTED
