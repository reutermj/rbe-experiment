module

public import Std.Data.HashMap
public import impl.Bytes
public import impl.Sha256
public import model.service.ByteStream
public import model.service.Cas

/-! The store the server runs on: a hash table of blobs, read without copying them, and uploads
hashed piece by piece as they come, on other threads if they are large. `impl.Store.Proofs` proves
that its calls answer, and change the store, as the model's do. -/

@[expose] public section

/-- The bytes `data` as the model has them. -/
def toBlob (data : ByteArray) : blob := { data, size := data.size.toUInt64 }

/-- A SHA-256 is as good as random, so eight bytes of it will do. -/
instance : Hashable Digest := ⟨fun d => CStyle.Words.get d.hash.storage 0⟩

structure Store where
  blobs : Std.HashMap Digest ByteArray := ∅
deriving Inhabited

namespace Store

/-- The digest of the empty blob, computed once. -/
def emptyDigest : Digest := { hash := Sha256.hash .empty, size_bytes := 0 }

/-- The blob for `d`, if it can be read. The empty one always can. -/
def get? (s : Store) (d : Digest) : Option ByteArray :=
  if d = emptyDigest then some .empty else s.blobs[d]?

/-- Whether there is a blob for `d`. -/
def has (s : Store) (d : Digest) : Bool := d = emptyDigest || s.blobs.contains d

/-- The digests of `ds` that there is no blob for. -/
def findMissing (s : Store) (ds : Array Digest) : Array Digest := ds.filter (!s.has ·)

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

def read (s : Store) (request : ReadRequest) : rpc_code × ByteArray :=
  readFrom (s.get? request.resource) request

/-- An upload in progress. -/
structure Upload where
  started : Bool := false
  /-- Whether the first message names a blob, and which. -/
  has_resource : Bool := false
  resource : Digest := default
  /-- Whether the messages so far can be the start of a whole upload, no longer than its digest
  says. If not, `data` and `hash` do not matter to the answer, and are dropped. -/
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
def Upload.accepts (u : Upload) (resource : Digest) (r : WriteRequest) (size : Nat) : Bool :=
  u.whole && !u.finished && (!r.has_resource || r.resource = resource)
    && r.write_offset.toUInt64 == u.data.size.toUInt64 && (0 : Int64) ≤ resource.size_bytes
    && u.data.size + size ≤ resource.size_bytes.toUInt64.toNat

/-- The most memory to set aside for an upload before its bytes come. -/
def firstRoom : Nat := 16777216

/-- How much memory to set aside for `need` bytes of an upload that says it has `declared`. -/
def roomFor (need declared : Nat) : Nat := max need (min declared (max (4 * need) firstRoom))

/-- `data`, in memory that has room for `room` bytes. -/
@[inline] def withRoom (data : ByteArray) (room : Nat) : ByteArray :=
  data.copySlice 0 (.emptyWithCapacity room) 0 data.size

/-- How many bytes to hash on another thread at once. That takes about 60 µs, and copying them for it
a tenth of that: `data` itself would not be ours alone to add to. -/
def pieceSize : Nat := 131072

/-- Hashes some more blocks, on another thread. -/
def hashPiece (hash : Task Sha256.State) (piece : ByteArray) : Task Sha256.State :=
  hash.map (Sha256.blocksAll piece)

/-- Takes in the next message: `r`, with `bytes` as its data in place of its own. -/
def Upload.add (u : Upload) (r : WriteRequest) (bytes : Bytes) : Upload :=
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

/-- A complete request: whether it names a blob, which one, and the bytes, if they are a whole
upload of it. -/
structure Done where
  has_resource : Bool
  resource : Digest
  data : Option ByteArray
deriving Inhabited

/-- Ends an upload, given what `u.hash` came to. This finishes the hash, so that `write` has little
left to do. -/
def Upload.doneWith (u : Upload) (hash : Sha256.State) : Done :=
  { has_resource := u.has_resource
    resource := u.resource
    data := if u.whole && u.finished
        && u.resource = 
          { hash := Sha256.finishAll (Sha256.advance hash u.data u.hashed) u.data
            size_bytes := u.data.size.toUInt64.toInt64 }
      then some u.data else none }

/-- Ends an upload. -/
def Upload.done (u : Upload) : Done := u.doneWith u.hash.get

/-- Answers a complete request. On `RPC_OK`, the size committed is what the digest says. -/
def write (s : Store) (u : Done) : rpc_code × Store :=
  if !u.has_resource then (RPC_INVALID_ARGUMENT, s)
  else if s.has u.resource then (RPC_OK, s)
  else if MAX_CAS_BLOB_SIZE_BYTES < u.resource.size_bytes then (RPC_INVALID_ARGUMENT, s)
  else match u.data with
    | none => (RPC_INVALID_ARGUMENT, s)
    | some data => (RPC_OK, { s with blobs := s.blobs.insert u.resource data })

end Store
