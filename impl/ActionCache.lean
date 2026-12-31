module

public import impl.Messages
public import impl.Store

/-! What the action cache answers, apart from its storage: `m` is what looking up and storing take,
`IO` in the server. `impl.ActionCache.Proofs` proves that these are the model's answers. -/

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

variable {m : Type → Type} [Monad m] (blob? : Digest → m (Option ByteArray))

/-- Whether the blob can be read. `blob?` looks it up, which uses it. -/
@[inline] def has (d : Digest) : m Bool := return (← blob? d).isSome

@[inline] def hasIfSet : Option Digest → m Bool
  | none => return true
  | some d => has blob? d

/-- Whether the tree can be read, with every file in it. -/
@[inline] def hasTree (d : Digest) : m Bool := do
  let some tree ← blob? d | return false
  let some files := Messages.treeFiles tree | return false
  files.allM (has blob?)

/-- Whether every blob that a result refers to can be read. REAPI has a server check that when it
returns a result, as Bazel does not. -/
@[specialize] def complete (blobs : Messages.ResultBlobs) : m Bool := do
  if !(← blobs.files.allM (has blob?)) then return false
  if !(← hasIfSet blob? blobs.stdout) then return false
  if !(← hasIfSet blob? blobs.stderr) then return false
  blobs.trees.allM (hasTree blob?)

/-- What `GetActionResult` answers with what was found: the result, on `RPC_OK`. -/
@[specialize] def get (found : Option (ByteArray × Messages.ResultBlobs)) :
    m (rpc_code × ByteArray) := do
  let some (result, blobs) := found | return (RPC_NOT_FOUND, .empty)
  if ← complete blob? blobs then return (RPC_OK, result) else return (RPC_NOT_FOUND, .empty)

end ActionCache
