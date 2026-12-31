module

public import Std.Sync.Mutex
public import impl.Grpc
public import impl.Messages
public import impl.Storage

/-! The cache's calls, on one store in memory. `FindMissingBlobs`, `Read` and `Write` answer with the
functions of `impl.Store`, which are proved to be the model's, also for a store in parts. The action
cache is not proved to be `model.service.ActionCache` yet. -/

public section

open Grpc

/-- The storage, each part with a lock of its own.

Lean never updates in place what several threads can reach, so adding to a table copies all of it.
In parts, that is a few entries, and calls rarely wait for each other. -/
structure Locked where
  private mk ::
  /-- The most memory that entries may take. -/
  limit : Nat
  private ledger : Std.Mutex Ledger
  private evicting : Std.Mutex Unit
  private parts : Array (Std.Mutex Store)
  private nonempty : 0 < parts.size

namespace Locked

/-- How many parts: a million digests make 61 in each. -/
def count : Nat := 16384

def new (limit : Nat) : IO Locked := do
  let ledger ← Std.Mutex.new {}
  let evicting ← Std.Mutex.new ()
  let first ← Std.Mutex.new {}
  let mut parts : { s : Array (Std.Mutex Store) // 0 < s.size } := ⟨#[first], by simp⟩
  for _ in [1:count] do
    parts := ⟨parts.val.push (← Std.Mutex.new {}), by simp⟩
  return { limit, ledger, evicting, parts := parts.val, nonempty := parts.property }

/-- The part that `d` is in, by high bits of the hash: a `HashMap` in it uses the low ones. -/
@[inline] private def part (s : Locked) (d : Digest) : Std.Mutex Store :=
  s.parts[(hash d >>> 32).toNat % s.parts.size]'(Nat.mod_lt _ s.nonempty)

/-- What calls do with the storage. -/
abbrev Step := ReaderT Locked IO

@[always_inline] private instance : Steps Step where
  ledger f s := s.ledger.atomically (modifyGet f)
  part d f s := (s.part d).atomically (modifyGet f)
  parts f init and s := s.parts.foldlM (init := init) fun all part => return and all (← part.atomically (modifyGet f))
  alone steps s := s.evicting.atomically (steps s)

/-- `Storage.newest`, `use` and `put`, with these locks. -/
def newest (s : @& Locked) : IO UInt64 := (Storage.newest : Step UInt64) s
def use (s : @& Locked) (group : UInt64) (key : index_key) : IO (Option ByteArray × UInt64) :=
  (Storage.use s.limit group key : Step _) s
def put (s : Locked) (key : index_key) (data : ByteArray) : IO Bool := (Storage.put s.limit key data : Step _) s

/-- How much memory the ledger says is taken, and how much entries take. The same between calls. -/
def bytes (s : Locked) : IO (Nat × Nat) := do
  let ledger ← s.ledger.atomically get
  let mut bytes := 0
  for part in s.parts do
    bytes := bytes + (← part.atomically get).entries.fold (init := 0) fun n _ e => n + Storage.memoryOf e.data
  return (ledger.bytes, bytes)

end Locked

/-- The newest group, which each call asks for once, and keeps. It is apart from the storage so that
looking something up only borrows that: counting references to it, all threads on one place in memory,
would take longer than the rest. -/
abbrev Group := IO.Ref UInt64

def Locked.group (s : Locked) : IO Group := do IO.mkRef (← s.newest)

private def Locked.get? (s : @& Locked) (g : Group) (key : index_key) : IO (Option ByteArray) := do
  let group ← g.get
  let (data, now) ← s.use group key
  if now != group then g.set now
  return data

/-- The blob for a digest, if it can be read. The empty one always can. -/
def Locked.blob? (s : @& Locked) (g : Group) (d : Digest) : IO (Option ByteArray) :=
  if d = Store.emptyDigest then return some .empty else s.get? g (blobKey d)

def Locked.has (s : @& Locked) (g : Group) (d : Digest) : IO Bool := return (← s.blob? g d).isSome

abbrev Cache := Locked

/-- A cache whose blobs and action results take at most `limit` bytes. -/
def Cache.new (limit : Nat) : IO Cache := Locked.new limit

private def malformed : Reply := { status := invalidArgument "malformed or unsupported request" }

/-- The answer when other calls take all the memory that one makes room for, again and again. -/
private def full : Reply := { status := resourceExhausted "no memory for this now" }

/-- From how many bytes to parse or hash on, a call is worth another thread. Handing it over takes
several µs of work, and this many bytes take more. -/
private def largeSize : Nat := 4096
private def largeHash : Nat := 32768

private def Cache.findMissingBlobs (c : Cache) (data : ByteArray) : IO Answer := answering (data.size ≥ largeSize) fun _ => do
  let group ← c.group
  if let some request := Messages.decodeUsualFindMissingBlobs data then
    return .one (← Messages.copyDigests data request fun d => return !(← c.has group d))
  let some request := Messages.decodeAnyFindMissingBlobs data | return malformed
  return .one (Messages.encodeDigests (← request.filterM fun d => return !(← c.has group d)))

/-- The bytes of a blob in each message of a `Read`. -/
private def readPiece : Nat := 65536

private def Cache.read (c : Cache) (data : ByteArray) : IO Answer := answering false fun _ => do
  let some request := Messages.decodeRead data | return malformed
  let blob ← c.blob? (← c.group) request.resource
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
    let (code, data) := Store.verdict (← c.has (← c.group) upload.resource) upload
    if code != RPC_OK then return { status := { code } }
    if let some data := data then
      if !(← c.put (blobKey upload.resource) data) then return full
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
private def Cache.complete (c : Cache) (group : Group) (blobs trees : Array Digest) : IO Bool := do
  if !(← blobs.allM (c.has group)) then return false
  for tree in trees do
    let some tree ← c.blob? group tree | return false
    let some files := Messages.treeFiles tree | return false
    if !(← files.allM (c.has group)) then return false
  return true

/-- The result of an action, still encoded, if there is one and all that it refers to can be read. -/
def Cache.result? (c : Cache) (group : Group) (action : Digest) : IO (Option ByteArray) := do
  let some result ← c.get? group (resultKey action) | return none
  let some (blobs, trees) := Messages.actionResultBlobs result | return none
  return if ← c.complete group blobs trees then some result else none

private def Cache.getActionResult (c : Cache) (data : ByteArray) : IO Answer := do
  let some digest := Messages.decodeGetActionResult data | return .now malformed
  let notFound : Reply := { status := { code := RPC_NOT_FOUND } }
  let group ← c.group
  let some result ← c.get? group (resultKey digest) | return .now notFound
  let some (blobs, trees) := Messages.actionResultBlobs result | return .now notFound
  answering (result.size ≥ largeSize || !trees.isEmpty) fun _ => do
    return if ← c.complete group blobs trees then .one result else notFound

private def Cache.updateActionResult (c : Cache) (data : ByteArray) : IO Answer := answering false fun _ => do
  let some (digest, result) := Messages.decodeUpdateActionResult data | return malformed
  if (Messages.actionResultBlobs result).isNone then return malformed
  if !(← c.put (resultKey digest) result) then return full
  return .one result

/-- The calls of the cache. `execution` is whether there are more, for `GetCapabilities` to say. -/
def Cache.service (c : Cache) (execution : Bool := false) : Service
  | "/build.bazel.remote.execution.v2.Capabilities/GetCapabilities" =>
    some (unary fun _ => return .now (.one (Messages.encodeCapabilities (GetCapabilities execution))))
  | "/build.bazel.remote.execution.v2.ContentAddressableStorage/FindMissingBlobs" =>
    some (unary c.findMissingBlobs)
  | "/build.bazel.remote.execution.v2.ActionCache/GetActionResult" => some (unary c.getActionResult)
  | "/build.bazel.remote.execution.v2.ActionCache/UpdateActionResult" =>
    some (unary c.updateActionResult)
  | "/google.bytestream.ByteStream/Read" => some (unary c.read)
  | "/google.bytestream.ByteStream/Write" => some c.write
  | _ => none -- answered with UNIMPLEMENTED
