module

public import Std.Sync.Mutex
public import impl.Grpc
public import impl.Messages
public import impl.Store

/-! The cache's calls, on one store in memory. `FindMissingBlobs`, `Read` and `Write` answer with the
functions of `impl.Store`, which are proved to be the model's. The action cache has no model yet. -/

public section

open Grpc

namespace Cache

/-- The largest blob we store. An upload is held in memory until it is complete. -/
def maxBlobSize : Int64 := 1073741824

end Cache

structure Cache where
  /-- Locked only to look blobs up or to add one: hashing, decoding and copying happen outside, so
  that connections do not wait for each other's. -/
  store : Std.Mutex Store
  /-- Encoded `ActionResult`s, by their action's digest. -/
  actions : Std.Mutex (Std.HashMap Digest ByteArray)

def Cache.new : IO Cache := return { store := ← Std.Mutex.new {}, actions := ← Std.Mutex.new ∅ }

/-- Runs `f` on the store. It must not return the store itself: a second reference to it would have
the next upload copy the whole table. -/
@[inline] private def Cache.ask (c : Cache) (f : Store → α) : IO α :=
  c.store.atomically do return f (← get)

private def malformed : Reply := { status := invalidArgument "malformed or unsupported request" }

private def Cache.findMissingBlobs (c : Cache) (data : ByteArray) : IO Reply := do
  let some request := Messages.decodeFindMissingBlobs data | return malformed
  return .one (Messages.encodeDigests (← c.ask (·.findMissing request)))

/-- The bytes of a blob in each message of a `Read`. -/
private def readPiece : Nat := 65536

private def Cache.read (c : Cache) (data : ByteArray) : IO Reply := do
  let some request := Messages.decodeRead data | return malformed
  let blob ← c.ask (·.get? request.resource)
  let (code, blob) := Store.readFrom blob request
  if code != RPC_OK then return { status := { code } }
  let mut messages := ByteArray.emptyWithCapacity (blob.size + 16 * (blob.size / readPiece + 1))
  let mut pos := 0
  while pos < blob.size do
    let next := min blob.size (pos + readPiece)
    messages := putMessage messages (Messages.putBytes .empty 10 (blob.extract pos next))
    pos := next
  return { status := ok, messages }

private def Cache.write (c : Cache) : IO Handler := do
  let upload ← IO.mkRef ({} : Store.Upload)
  return {
    message := fun data => do
      let some request := Messages.decodeWrite data | return .error malformed.status
      if request.resource.size_bytes > Cache.maxBlobSize then
        return .error (resourceExhausted "blob too large")
      upload.modify (·.add request)
      return .ok ()
    finish := do
      let upload := (← upload.swap {}).done
      let code ← c.store.atomically (modifyGet (·.write upload))
      if code != RPC_OK then return { status := { code } }
      return .one (Messages.encodeWrite upload.resource.size_bytes) }

/-- Whether every blob an action result refers to can be read. REAPI has a server check that when it
returns a result, as Bazel does not. -/
private def Cache.complete (c : Cache) (result : ByteArray) : IO Bool := do
  let some (blobs, trees) := Messages.actionResultBlobs result | return false
  let some trees ← c.ask fun s => if blobs.all s.has then trees.mapM s.get? else none
    | return false
  let some files := trees.mapM Messages.treeFiles | return false
  if files.isEmpty then return true
  c.ask fun s => files.all (·.all s.has)

private def Cache.getActionResult (c : Cache) (data : ByteArray) : IO Reply := do
  let some digest := Messages.decodeGetActionResult data | return malformed
  let some result ← c.actions.atomically (return (← get)[digest]?)
    | return { status := { code := RPC_NOT_FOUND } }
  if !(← c.complete result) then return { status := { code := RPC_NOT_FOUND } }
  return .one result

private def Cache.updateActionResult (c : Cache) (data : ByteArray) : IO Reply := do
  let some (digest, result) := Messages.decodeUpdateActionResult data | return malformed
  if (Messages.actionResultBlobs result).isNone then return malformed
  c.actions.atomically (modify (·.insert digest result))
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
