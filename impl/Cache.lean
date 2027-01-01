module

public import Std.Sync.Mutex
public import impl.ActionCache
public import impl.Grpc
public import impl.Messages
public import impl.Shards
public import impl.Storage

/-! The cache's calls, on one store in memory, or on several in `impl.Shards`. `FindMissingBlobs`, `Read` and `Write` answer with the
functions of `impl.Store`, and the action cache with those of `impl.ActionCache`, which are proved to be the model's. -/

public section

open Grpc

/-- The storage, each part with a lock of its own.

Lean never updates in place what several threads can reach, so adding to a table copies all of it. In parts, that is a few entries, and
calls rarely wait for each other. -/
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

/-- The newest group, which each call asks for once, and keeps. It is apart from the storage so that looking something up only borrows that:
counting references to it, all threads on one place in memory, would take longer than the rest. -/
abbrev Group := IO.Ref UInt64

def Locked.group (s : Locked) : IO Group := do IO.mkRef (← s.newest)

def Locked.get? (s : @& Locked) (g : Group) (key : index_key) : IO (Option ByteArray) := do
  let group ← g.get
  let (data, now) ← s.use group key
  if now != group then g.set now
  return data

/-- The blob for a digest, if it can be read. The empty one always can. -/
def Locked.blob? (s : @& Locked) (g : Group) (d : Digest) : IO (Option ByteArray) :=
  if d = Store.emptyDigest then return some .empty else s.get? g (blobKey d)

def Locked.has (s : @& Locked) (g : Group) (d : Digest) : IO Bool := return (← s.blob? g d).isSome

/-- Where blobs and results are. -/
inductive Cache where
  | here (storage : Locked)
  | shards (shards : Shards)

namespace Cache

/-- A cache whose blobs and action results take at most `limit` bytes. -/
def new (limit : Nat) : IO Cache := return .here (← Locked.new limit)

/-- Whether its calls wait for other hosts. -/
def waits : Cache → Bool
  | here _ => false
  | shards _ => true

/-- With shards, each has groups of its own, and starts from its newest at each request. -/
def group : @& Cache → IO Group
  | here s => s.group
  | shards _ => IO.mkRef 0

private def get? (c : @& Cache) (g : Group) (key : index_key) : IO (Option ByteArray) :=
  match c with
  | here s => s.get? g key
  | shards s => s.get? key

/-- The blob for a digest, if it can be read. The empty one always can. -/
def blob? (c : @& Cache) (g : Group) (d : Digest) : IO (Option ByteArray) :=
  match c with
  | here s => s.blob? g d
  | shards s => if d = Store.emptyDigest then return some .empty else s.get? (blobKey d)

def has (c : @& Cache) (g : Group) (d : Digest) : IO Bool :=
  match c with
  | here s => s.has g d
  | shards s => Shards.hasAll s.find [d]

/-- Whether all of these blobs can be read. -/
def hasAll (c : @& Cache) (g : Group) (digests : Array Digest) : IO Bool :=
  match c with
  | here s => digests.allM (s.has g)
  | shards s => Shards.hasAll s.find digests.toList

def put (c : Cache) (key : index_key) (data : ByteArray) : IO Bool :=
  match c with
  | here s => s.put key data
  | shards s => s.put key data

end Cache

private def malformed : Reply := { status := invalidArgument Messages.notServed }

/-- A status with words for whoever reads Bazel's output, where what decides gives a code alone. `NOT_FOUND` has none: Bazel expects
it, and shows it to nobody. -/
private def because (code : rpc_code) (why : String) : Status := { code, message := if code == RPC_NOT_FOUND then "" else why }

/-- The answer when other calls take all the memory that one makes room for, again and again. -/
private def full : Reply := { status := resourceExhausted "no memory for this now" }

/-- From how many bytes to parse or hash on, a call is worth another thread. Handing it over takes several µs of work, and this many bytes
take more. -/
private def largeSize : Nat := 4096
private def largeHash : Nat := 32768

/-- `answering`, but if the cache waits for others, then on a thread that is there for that alone. If they fail, the client may try again.
-/
private def Cache.answering (c : Cache) (large : Bool) (reply : Unit → IO Reply) : IO Answer := do
  let .shards s := c | Grpc.answering large reply
  if !(← s.enter) then return .now { status := resourceExhausted "too many calls wait for the storage" }
  return .later <| ← IO.asTask (prio := .dedicated) do
    try reply () catch e =>
      IO.eprintln (toString e)
      return { status := { code := RPC_UNAVAILABLE, message := "no answer from the storage" } }
    finally s.leave

private def Cache.findMissingBlobs (c : Cache) (data : ByteArray) : IO Answer := c.answering (data.size ≥ largeSize) fun _ => do
  if let .shards s := c then
    let some digests := Messages.decodeFindMissingBlobs data | return malformed
    let there ← Shards.present s.find digests.toList
    return .one (Messages.encodeDigests ((digests.toList.zip there).filterMap fun (d, is) => if is then none else some d).toArray)
  let group ← c.group
  if let some request := Messages.decodeUsualFindMissingBlobs data then
    return .one (← Messages.copyDigests data request fun d => return !(← c.has group d))
  let some request := Messages.decodeAnyFindMissingBlobs data | return malformed
  return .one (Messages.encodeDigests (← request.filterM fun d => return !(← c.has group d)))

/-- The bytes of a blob in each message of a `Read`. -/
private def readPiece : Nat := 65536

/-- The answer to a `Read`, given the blob if there is one. -/
private def readReply (blob : Option ByteArray) (request : ReadRequest) : Reply := Id.run do
  let (code, blob) := Store.readFrom blob request
  if code != RPC_OK then
    return { status := because code "a Read with a read_limit, which this server does not have, or from beyond the end of the blob" }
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

private def Cache.read (c : Cache) (data : ByteArray) : IO Answer := c.answering false fun _ => do
  let some request := Messages.decodeRead data | return malformed
  -- No blob has a size that is not its own, so if this one is none, then there is no such blob.
  let size := request.resource.size_bytes
  if size < 0 || size > MAX_CAS_BLOB_SIZE_BYTES then return { status := { code := (Store.readFrom none request).1 } }
  let .shards s := c | return readReply (← c.blob? (← c.group) request.resource) request
  let size := size.toUInt64.toNat
  if !(← s.reserve size) then return { status := resourceExhausted "clients take their blobs too slowly" }
  try
    return { readReply (← c.blob? (← c.group) request.resource) request with done := some (s.release size) }
  catch e => s.release size; throw e
/-- An upload waits when about twice this many of its bytes are still to be hashed. -/
private def maxUnhashed : Nat := 1048576

private def Cache.write (c : Cache) : IO Handler := do
  let upload ← IO.mkRef ({} : Store.PartialUpload)
  let answer (upload : Store.Done) : IO Reply := do
    let (code, data) := Store.verdict (← c.has (← c.group) upload.resource) upload
    if code != RPC_OK then
      return { status := because code "an upload that names no blob, or whose bytes are not those of the digest and size in its \
        name, or are more than max_cas_blob_size_bytes" }
    if let some data := data then
      if !(← c.put (blobKey upload.resource) data) then return full
    return .one (Messages.encodeWrite upload.resource.size_bytes)
  -- What was being hashed a while ago, and up to where. We wait for it before going much further.
  let earlier ← IO.mkRef (Task.pure Sha256.initial, 0)
  return {
    message := fun data => do
      let some (request, bytes) := Messages.decodeWrite data | return .error malformed.status
      upload.modify (·.add request bytes)
      -- What `Store.write` would answer in the end, but before the bytes fill our memory. The first message names the blob, and none this
      -- large is there already.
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
      if c.waits then return ← c.answering true fun _ => do answer upload.done
      if (← IO.hasFinished upload.hash) && upload.data.size < upload.hashed + largeHash then
        return .now (← answer upload.done)
      return .later (← IO.mapTask (answer <| upload.doneWith ·) upload.hash) }

/-- The result of an action, still encoded, if there is one and all that it refers to can be read. -/
def Cache.result? (c : Cache) (group : Group) (action : Digest) : IO (Option ByteArray) := do
  let (code, result) ← ActionCache.get (c.blob? group) (c.hasAll group) (ActionCache.find (← c.get? group (resultKey action)))
  return if code == RPC_OK then some result else none

private def Cache.getActionResult (c : Cache) (data : ByteArray) : IO Answer := do
  let some digest := Messages.decodeGetActionResult data | return .now malformed
  if c.waits then return ← c.answering true fun _ => do
    match ← c.result? (← c.group) digest with
    | some result => return .one result
    | none => return { status := { code := RPC_NOT_FOUND } }
  let group ← c.group
  let found := ActionCache.find (← c.get? group (resultKey digest))
  let large := found.any fun (result, blobs) => result.size ≥ largeSize || !blobs.trees.isEmpty
  Grpc.answering large fun _ => do
    let (code, result) ← ActionCache.get (c.blob? group) (c.hasAll group) found
    return if code == RPC_OK then .one result else { status := { code } }

private def Cache.updateActionResult (c : Cache) (data : ByteArray) : IO Answer := c.answering false fun _ => do
  let some (digest, result) := Messages.decodeUpdateActionResult data | return malformed
  let code ← ActionCache.update (c.put (resultKey digest)) result
  return if code == RPC_OK then .one result
    else if code == RPC_RESOURCE_EXHAUSTED then full else malformed

/-- The calls of the cache. `execution` is whether there are more, for `GetCapabilities` to say. -/
def Cache.service (c : Cache) (execution : Bool := false) : Service
  | "/build.bazel.remote.execution.v2.Capabilities/GetCapabilities" =>
    some (unary fun _ => return .now (.one (Messages.encodeCapabilities (Capabilities.GetCapabilities execution))))
  | "/build.bazel.remote.execution.v2.ContentAddressableStorage/FindMissingBlobs" =>
    some (unary c.findMissingBlobs)
  | "/build.bazel.remote.execution.v2.ActionCache/GetActionResult" => some (unary c.getActionResult)
  | "/build.bazel.remote.execution.v2.ActionCache/UpdateActionResult" =>
    some (unary c.updateActionResult)
  | "/google.bytestream.ByteStream/Read" => some (unary c.read)
  | "/google.bytestream.ByteStream/Write" => some c.write
  | _ => none -- answered with UNIMPLEMENTED
