module

public import Std.Data.HashMap
public import impl.Bytes
public import impl.Sha256
public import spec.model.service.ByteStream
public import spec.model.service.Cas
public import spec.model.storage.Index

/-! The store the server runs on: a hash table of blobs, read without copying them, and uploads hashed piece by piece as they come, on other
threads if they are large. `impl.proofs.Store` proves that its calls answer, and change the store, as the model's do. -/

@[expose] public section

/-- The bytes `data` as the model has them. -/
def toBlob (data : ByteArray) : Blob := { data, size := data.size.toUInt64 }

/-- A SHA-256 is as good as random, so eight bytes of it will do. -/
instance : Hashable Digest := ⟨fun d => CStyle.Words.get d.hash.storage 0⟩

/-- A table has keys of its own, `Entries.Key` below, and hashes them to the same. -/
instance : Hashable index_key := ⟨fun key => hash key.digest⟩

/-- A blob or an encoded action result, and the group it was last used in (`spec.model.storage.Index`). -/
structure Entry where
  data : ByteArray
  group : UInt64
deriving Inhabited

/-- A key as a table has it: the four numbers of the hash, the size and whether it is a result, in one object of 64 bytes. An `index_key`
is three objects, one inside the other, of 112 bytes together, and a table would have them for every entry. `impl.proofs.Store` proves
that `of` and `key` undo each other, so that two keys are equal just if they are as these, and that the hash is the same. -/
structure Entries.Key where
  w0 : UInt64
  w1 : UInt64
  w2 : UInt64
  w3 : UInt64
  size : Int64
  is_result : Bool
deriving DecidableEq

namespace Entries.Key

instance : Hashable Key := ⟨(·.w0)⟩

def of (key : index_key) : Key :=
  let ⟨w0, w1, w2, w3⟩ := key.digest.hash.storage
  { w0, w1, w2, w3, size := key.digest.size_bytes, is_result := key.is_result }

def key (k : Key) : index_key where
  is_result := k.is_result
  digest :=
    { hash := { storage := ⟨k.w0, k.w1, k.w2, k.w3⟩, wf := ⟨rfl, fun _ hj h => (h ⟨Nat.zero_le _, hj⟩).elim⟩ }
      size_bytes := k.size }

end Entries.Key

/-- The entries of a part, by key: a hash table that takes and gives an `index_key`, and has an `Entries.Key` for it inside. -/
structure Entries where
  table : Std.HashMap Entries.Key Entry := ∅

namespace Entries

instance : EmptyCollection Entries := ⟨⟨∅⟩⟩
instance : Inhabited Entries := ⟨∅⟩

instance : GetElem? Entries index_key Entry (fun es key => Key.of key ∈ es.table) where
  getElem es key h := es.table[Key.of key]'h
  getElem? es key := es.table[Key.of key]?

@[inline] def insert (es : Entries) (key : index_key) (e : Entry) : Entries := ⟨es.table.insert (.of key) e⟩

@[inline] def erase (es : Entries) (key : index_key) : Entries := ⟨es.table.erase (.of key)⟩

@[inline] def fold {δ : Type} (f : δ → index_key → Entry → δ) (init : δ) (es : Entries) : δ :=
  es.table.fold (fun all k e => f all k.key e) init

@[inline] def filter (f : index_key → Entry → Bool) (es : Entries) : Entries := ⟨es.table.filter fun k e => f k.key e⟩

end Entries

structure Store where
  entries : Entries := ∅
deriving Inhabited

/-- The key of a blob, and of the result of an action. -/
def blobKey (d : Digest) : index_key := { is_result := false, digest := d }
def resultKey (d : Digest) : index_key := { is_result := true, digest := d }

namespace Store

/-- The digest of the empty blob, computed once. -/
def emptyDigest : Digest := { hash := Sha256.hash .empty, size_bytes := 0 }

/-- What `Read` answers with once it has the blob, and the bytes from the offset on. -/
def readFrom (blob : Option ByteArray) (request : ReadRequest) : rpc_code × ByteArray :=
  if request.read_limit != 0 then (RPC_UNIMPLEMENTED, .empty) else
  match blob with
  | none => (RPC_NOT_FOUND, .empty)
  | some data =>
    let offset := request.read_offset
    if offset < 0 || data.size.toUInt64 < offset.toUInt64 then (RPC_OUT_OF_RANGE, .empty)
    else if offset == 0 then (RPC_OK, data)
    else (RPC_OK, data.extract offset.toUInt64.toNat data.size)

/-- What `readFrom` answers for a blob of that size, if there is one, and from where its bytes go: for whoever takes them step by step. -/
def readStart (size : Option Nat) (request : ReadRequest) : rpc_code × Nat :=
  if request.read_limit != 0 then (RPC_UNIMPLEMENTED, 0) else
  match size with
  | none => (RPC_NOT_FOUND, 0)
  | some size =>
    let offset := request.read_offset
    if offset < 0 || size.toUInt64 < offset.toUInt64 then (RPC_OUT_OF_RANGE, 0) else (RPC_OK, offset.toUInt64.toNat)

/-- An upload in progress. -/
structure PartialUpload where
  started : Bool := false
  /-- Whether the first message names a blob, and which. -/
  has_resource : Bool := false
  resource : Digest := default
  /-- Whether the messages so far can be the start of a whole upload, no longer than its digest says. If not, `data` and `hash` do not
  matter to the answer, and are dropped. -/
  whole : Bool := true
  /-- Whether the last message finished the upload. -/
  finished : Bool := false
  data : ByteArray := .empty
  /-- How many bytes of `data`, all whole blocks, are hashed or being hashed. -/
  hashed : Nat := 0
  /-- What those compress to. -/
  hash : Task Sha256.State := .pure Sha256.initial
  /-- How many bytes `data` has memory for. It is only a matter of speed. -/
  room : Nat := 0
deriving Inhabited

/-- Whether `r`, with `size` bytes, can come next in an upload of `resource` that is whole so far. -/
def PartialUpload.accepts (u : PartialUpload) (resource : Digest) (r : WriteRequest) (size : Nat) : Bool :=
  u.whole && !u.finished && (!r.has_resource || r.resource = resource)
    && r.write_offset.toUInt64 == u.data.size.toUInt64 && (0 : Int64) ≤ resource.size_bytes
    && u.data.size + size ≤ resource.size_bytes.toUInt64.toNat

/-- What a call may hold before it has room: as much as its client may send without asking. -/
def firstRoom : Nat := 65535

/-- How much memory to set aside for `need` bytes of an upload that says it has `declared`: for all of them once there are more than
`firstRoom`, as it has room for its whole blob then. So what came is not moved again, which would take memory for both for a moment. -/
def roomFor (need declared : Nat) : Nat := if need ≤ firstRoom then min declared firstRoom else declared

/-- `data`, in memory that has room for `room` bytes. -/
@[inline] def withRoom (data : ByteArray) (room : Nat) : ByteArray :=
  data.copySlice 0 (.emptyWithCapacity room) 0 data.size

/-- How many bytes to hash on another thread at once. That takes about 60 µs, and copying them for it a tenth of that: `data` itself would
not be ours alone to add to. -/
def pieceSize : Nat := 131072

/-- Hashes some more blocks, on another thread. -/
def hashPiece (hash : Task Sha256.State) (piece : ByteArray) : Task Sha256.State :=
  hash.map (Sha256.blocksAll piece)

/-- Takes in the next message: `r`, with `bytes` as its data in place of its own. -/
def PartialUpload.add (u : PartialUpload) (r : WriteRequest) (bytes : Bytes) : PartialUpload :=
  let has_resource := if u.started then u.has_resource else r.has_resource
  let resource := if u.started then u.resource else r.resource
  if u.accepts resource r bytes.size then
    let need := u.data.size + bytes.size
    let hashed := u.hashed
    let hash := u.hash
    let enough := need ≤ u.room
    let room := if enough then u.room else roomFor need resource.size_bytes.toUInt64.toNat
    let data := bytes.appendTo (if enough then u.data else withRoom u.data room)
    if hashed + pieceSize ≤ need then
      let next := 64 * (need / 64)
      let hash := hashPiece hash (data.extract hashed next)
      { started := true, has_resource, resource, whole := true, finished := r.finish_write
        hashed := next, hash, data, room }
    else
      { started := true, has_resource, resource, whole := true, finished := r.finish_write
        hashed, hash, data, room }
  else { started := true, has_resource, resource, whole := false, finished := r.finish_write }

/-- A complete request: whether it names a blob, which one, and the bytes, if they are a whole upload of it. -/
structure Done where
  has_resource : Bool
  resource : Digest
  data : Option ByteArray
deriving Inhabited

/-- Ends an upload, given what `u.hash` came to. This finishes the hash, so that `write` has little left to do. -/
def PartialUpload.doneWith (u : PartialUpload) (hash : Sha256.State) : Done :=
  { has_resource := u.has_resource
    resource := u.resource
    data := if u.whole && u.finished
        && u.resource = 
          { hash := Sha256.finishAll (Sha256.advance hash u.data u.hashed) u.data
            size_bytes := u.data.size.toUInt64.toInt64 }
      then some u.data else none }

/-- Ends an upload. -/
def PartialUpload.done (u : PartialUpload) : Done := u.doneWith u.hash.get

/-- What a complete request is answered with, if there `is` a blob for its digest already or not, and the data to store, if any. On
`RPC_OK`, the size committed is what the digest says. -/
def verdict (is : Bool) (u : Done) : rpc_code × Option ByteArray :=
  if !u.has_resource then (RPC_INVALID_ARGUMENT, none)
  else if is then (RPC_OK, none)
  else if MAX_CAS_BLOB_SIZE_BYTES < u.resource.size_bytes then (RPC_INVALID_ARGUMENT, none)
  else match u.data with
    | none => (RPC_INVALID_ARGUMENT, none)
    | some data => (RPC_OK, some data)

end Store
