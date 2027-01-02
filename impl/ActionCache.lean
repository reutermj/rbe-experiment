module

public import impl.Messages
public import impl.Store
public import spec.claims.Room.Rules

/-! What the action cache answers, apart from its storage: `m` is what looking up and storing take, `IO` in the server.
`impl.proofs.ActionCache` proves that these are the model's answers. -/

@[expose] public section

namespace ActionCache

/-- What `UpdateActionResult` answers for an encoded result. `put` stores it, unless there is no room. What does not decode is not stored:
we could not tell which blobs it needs. -/
@[inline] def update {m : Type → Type} [Monad m] (put : ByteArray → m Bool)
    (result : ByteArray) : m rpc_code := do
  if (Messages.actionResultBlobs result).isNone then return RPC_INVALID_ARGUMENT
  if ← put result then return RPC_OK else return RPC_RESOURCE_EXHAUSTED

/-- The encoded result that was found for an action, if any, with what it refers to. -/
def find (result : Option ByteArray) : Option (ByteArray × Messages.ResultBlobs) := do
  let result ← result
  return (result, ← Messages.actionResultBlobs result)

/-- How much room the answer to `GetActionResult` needs, with what was found. -/
def roomFor (found : Option (ByteArray × Messages.ResultBlobs)) : Nat :=
  match found with
  | none => 0
  | some (result, blobs) =>
    Room.forResult MAX_CAS_BLOB_SIZE_BYTES.toNatClampNeg result.size (blobs.trees.toList.map (·.size_bytes.toNatClampNeg))

variable {m : Type → Type} [Monad m] (blob? : Digest → m (Option ByteArray)) (hasAll : Array Digest → m Bool)

/-- Whether the tree can be read, with every file in it. -/
@[inline] def hasTree (d : Digest) : m Bool := do
  let some tree ← blob? d | return false
  let some files := Messages.treeFiles tree | return false
  hasAll files

/-- Whether every blob that a result refers to can be read, all but those in trees at once: `blob?` and `hasAll` look blobs up, which uses
them. REAPI has a server check that when it returns a result, as Bazel does not. -/
@[specialize] def complete (blobs : Messages.ResultBlobs) : m Bool := do
  if !(← hasAll (blobs.files ++ blobs.stdout.toArray ++ blobs.stderr.toArray)) then return false
  blobs.trees.allM (hasTree blob? hasAll)

/-- What `GetActionResult` answers with what was found: the result, on `RPC_OK`. -/
@[specialize] def get (found : Option (ByteArray × Messages.ResultBlobs)) :
    m (rpc_code × ByteArray) := do
  let some (result, blobs) := found | return (RPC_NOT_FOUND, .empty)
  if ← complete blob? hasAll blobs then return (RPC_OK, result) else return (RPC_NOT_FOUND, .empty)

/-- `get` for a call that has room for so many bytes, or how many it needs if those are more: then it gives up what it has. `result?` is
given how many bytes it may fetch, and gives what is stored for the action, or how many bytes that has if those are more. -/
@[specialize] def getWithin (result? : Nat → m (Except Nat (Option ByteArray))) (room : Nat) :
    m (Except Nat (rpc_code × ByteArray)) := do
  match ← result? room with
  | .error need => return .error need
  | .ok result =>
    let found := find result
    if roomFor found > room then return .error (roomFor found)
    return .ok (← get blob? hasAll found)

/-- The cached result that `Execute` answers with, given how its turns with `getWithin` ended, or nothing if the action is to run. It runs
too if the call gets no room: its client asked for a run, and may have been refused the cached result before. If the client has left,
`impl.Pool` does not run it. -/
def cached : Room.Turn (rpc_code × ByteArray) → Option ByteArray
  | .answer (code, result) => if code = RPC_OK then some result else none
  | _ => none

end ActionCache
