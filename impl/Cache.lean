module

public import Std.Sync.Mutex
public import impl.Grpc
public import impl.Messages

/-! The cache's calls. `FindMissingBlobs`, `Read` and `Write` are the model's own functions, run on
one store in memory. The action cache has no model yet. -/

public section

namespace Cache

open Grpc

/-- The largest blob we store. An upload is held in memory until it is complete. -/
def maxBlobSize : Int64 := 1073741824

structure Store where
  cas : IO.Ref blob_map
  /-- Encoded `ActionResult`s, by their action's digest, encoded too. -/
  actions : IO.Ref (Std.HashMap String ByteArray)
  /-- Held to change `cas`. Calls that only read it see the store as it was at one moment. -/
  writing : Std.BaseMutex

def Store.new : IO Store :=
  return { cas := ← IO.mkRef cas_new, actions := ← IO.mkRef ∅, writing := ← Std.BaseMutex.new }

private def malformed : Reply := { status := invalidArgument "malformed or unsupported request" }

private def Store.findMissingBlobs (s : Store) (data : ByteArray) : IO Reply := do
  let some request := Messages.decodeFindMissingBlobs data | return malformed
  return .one (Messages.encodeFindMissingBlobs (FindMissingBlobs (← s.cas.get) request))

/-- The bytes of a blob in each message of a `Read`. -/
private def readPiece : Nat := 65536

private def Store.read (s : Store) (data : ByteArray) : IO Reply := do
  let some request := Messages.decodeRead data | return malformed
  let (code, response) := Read (← s.cas.get) request default
  if code != RPC_OK then return { status := { code } }
  let blob := response.data.data
  let mut messages := ByteArray.emptyWithCapacity (blob.size + 16 * (blob.size / readPiece + 1))
  let mut pos := 0
  while pos < blob.size do
    let next := min blob.size (pos + readPiece)
    messages := putMessage messages (Messages.putBytes .empty 10 (blob.extract pos next))
    pos := next
  return { status := ok, messages }

/-- An upload in progress, whose messages are joined into one as they come. The model takes them
all at once and copies the data again for each.

`whole` says whether the messages so far can be the start of a whole upload, as `write_is_whole`
has it, that is no longer than its digest says. If not, the data does not matter to the answer. -/
structure Upload where
  started : Bool := false
  has_resource : Bool := false
  resource : Digest := default
  whole : Bool := true
  finished : Bool := false
  data : ByteArray := .empty

def Upload.add (u : Upload) (r : WriteRequest) : Upload :=
  let u := if u.started then u
    else { u with started := true, has_resource := r.has_resource, resource := r.resource }
  let whole := u.whole && !u.finished
    && (!r.has_resource || digest_equal r.resource u.resource)
    && r.write_offset.toUInt64 == u.data.size.toUInt64
    && 0 ≤ u.resource.size_bytes
    && u.data.size + r.data.data.size ≤ u.resource.size_bytes.toUInt64.toNat
  { u with whole, finished := r.finish_write, data := if whole then u.data ++ r.data.data else .empty }

/-- One message that `Write` answers as it would all those of the upload. -/
def Upload.join (u : Upload) : Array WriteRequest :=
  if !u.started then #[] else #[{
    has_resource := u.has_resource
    resource := u.resource
    write_offset := 0
    finish_write := u.whole && u.finished
    data := { data := u.data, size := u.data.size.toUInt64 } }]

private def Store.write (s : Store) : IO Handler := do
  let upload ← IO.mkRef ({} : Upload)
  return {
    message := fun data => do
      let some request := Messages.decodeWrite data | return .error malformed.status
      if request.resource.size_bytes > maxBlobSize then
        return .error (resourceExhausted "blob too large")
      upload.modify (·.add request)
      return .ok ()
    finish := do
      let requests := (← upload.swap {}).join
      s.writing.lock
      let (code, cas, response) :=
        Write (← s.cas.get) requests requests.size.toUInt32 default
      s.cas.set cas
      s.writing.unlock
      if code != RPC_OK then return { status := { code } }
      return .one (Messages.encodeWrite response) }

private def actionKey (d : Digest) : String :=
  String.fromUTF8! (Messages.hashHex d.hash) ++ "/" ++ toString d.size_bytes

/-- Whether every blob an action result refers to can be read. REAPI has a server check that when it
returns a result, as Bazel does not. -/
def complete (cas : blob_map) (result : ByteArray) : Bool := Option.isSome do
  let (blobs, trees) ← Messages.actionResultBlobs result
  guard (blobs.all (cas_has cas))
  for tree in trees do
    let (code, response) := Read cas { resource := tree, read_offset := 0, read_limit := 0 } default
    guard (code == RPC_OK)
    guard ((← Messages.treeFiles response.data.data).all (cas_has cas))

private def Store.getActionResult (s : Store) (data : ByteArray) : IO Reply := do
  let some digest := Messages.decodeGetActionResult data | return malformed
  let some result := (← s.actions.get)[actionKey digest]?
    | return { status := { code := RPC_NOT_FOUND } }
  if !complete (← s.cas.get) result then return { status := { code := RPC_NOT_FOUND } }
  return .one result

private def Store.updateActionResult (s : Store) (data : ByteArray) : IO Reply := do
  let some (digest, result) := Messages.decodeUpdateActionResult data | return malformed
  if (Messages.actionResultBlobs result).isNone then return malformed
  s.actions.modify (·.insert (actionKey digest) result)
  return .one result

def Store.service (s : Store) : Service
  | "/build.bazel.remote.execution.v2.Capabilities/GetCapabilities" =>
    some (unary fun _ => return .one Messages.serverCapabilities)
  | "/build.bazel.remote.execution.v2.ContentAddressableStorage/FindMissingBlobs" =>
    some (unary s.findMissingBlobs)
  | "/build.bazel.remote.execution.v2.ActionCache/GetActionResult" => some (unary s.getActionResult)
  | "/build.bazel.remote.execution.v2.ActionCache/UpdateActionResult" =>
    some (unary s.updateActionResult)
  | "/google.bytestream.ByteStream/Read" => some (unary s.read)
  | "/google.bytestream.ByteStream/Write" => some s.write
  | _ => none -- answered with UNIMPLEMENTED

end Cache
