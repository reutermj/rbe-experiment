module

public import impl.Messages
public import impl.Store

/-! What the action cache answers, apart from its storage: `m` is what looking up and storing take,
`IO` in the server. `impl.proofs.ActionCache` proves that these are the model's answers. -/

@[expose] public section

namespace ActionCache

/-- What `UpdateActionResult` answers for an encoded result. `put` stores it, unless there is no
room. What does not decode is not stored: we could not tell which blobs it needs. -/
@[inline] def update {m : Type → Type} [Monad m] (put : ByteArray → m Bool)
    (result : ByteArray) : m rpc_code := do
  if (Messages.actionResultBlobs result).isNone then return RPC_INVALID_ARGUMENT
  if ← put result then return RPC_OK else return RPC_RESOURCE_EXHAUSTED

/-- The encoded result that was found for an action, if any, with what it refers to. -/
def find (result : Option ByteArray) : Option (ByteArray × Messages.ResultBlobs) := do
  let result ← result
  return (result, ← Messages.actionResultBlobs result)

variable {m : Type → Type} [Monad m] (blob? : Digest → m (Option ByteArray)) (hasAll : Array Digest → m Bool)

/-- Whether the tree can be read, with every file in it. -/
@[inline] def hasTree (d : Digest) : m Bool := do
  let some tree ← blob? d | return false
  let some files := Messages.treeFiles tree | return false
  hasAll files

/-- Whether every blob that a result refers to can be read, all but those in trees at once: `blob?` and `hasAll` look
blobs up, which uses them. REAPI has a server check that when it
returns a result, as Bazel does not. -/
@[specialize] def complete (blobs : Messages.ResultBlobs) : m Bool := do
  if !(← hasAll (blobs.files ++ blobs.stdout.toArray ++ blobs.stderr.toArray)) then return false
  blobs.trees.allM (hasTree blob? hasAll)

/-- What `GetActionResult` answers with what was found: the result, on `RPC_OK`. -/
@[specialize] def get (found : Option (ByteArray × Messages.ResultBlobs)) :
    m (rpc_code × ByteArray) := do
  let some (result, blobs) := found | return (RPC_NOT_FOUND, .empty)
  if ← complete blob? hasAll blobs then return (RPC_OK, result) else return (RPC_NOT_FOUND, .empty)

end ActionCache
