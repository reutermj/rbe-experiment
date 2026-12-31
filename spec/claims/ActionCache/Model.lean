module

public import impl.ActionCache
public import spec.model.service.ActionCache

/-! What `spec.claims.Claims` says of the action cache is written in these words. -/

@[expose] public section

namespace ActionCache

/-- An encoded result as the model has it, if it decodes. `rest` stands for all that the server
passes on without looking at it, and here is the whole message. -/
def toModel (result : ByteArray) : Option ActionResult :=
  (Messages.actionResultBlobs result).map fun r =>
    { output_files := r.files, n_output_files := r.files.size.toUInt32
      output_directories := r.trees, n_output_directories := r.trees.size.toUInt32
      has_stdout_digest := r.stdout.isSome, stdout_digest := r.stdout.getD default
      has_stderr_digest := r.stderr.isSome, stderr_digest := r.stderr.getD default
      rest := toBlob result }

/-- What the server decodes a tree to, as the model has it. -/
def toTree (tree : ByteArray) : tree_files :=
  match Messages.treeFiles tree with
  | none => { valid := false, files := #[], n_files := 0 }
  | some files => { valid := true, files, n_files := files.size.toUInt32 }

/-- What ties the blobs that the server finds, by `blob?`, to a store of the model's. -/
structure Ties (cas : blob_map) (blob? : Digest → Option ByteArray) : Prop where
  /-- It finds what `cas` has, and the empty blob. -/
  same : ∀ d, (if d = digest_of empty_blob then some empty_blob else cas.find d) =
    (blob? d).map toBlob
  /-- `tree_of`, of which the model says nothing, is what the server decodes. -/
  tree : ∀ d data, blob? d = some data → tree_of (toBlob data) = toTree data
  /-- No blob is too large to count its bytes, and no tree its files. -/
  size : ∀ d data, blob? d = some data → data.size < 2 ^ 63
  files : ∀ d data files, blob? d = some data → Messages.treeFiles data = some files →
    files.size < 2 ^ 32

/-- Looks blobs up in `blob?`, and writes down which, the last one first. -/
def recorded (blob? : Digest → Option ByteArray) (d : Digest) :
    StateM (List Digest) (Option ByteArray) :=
  modifyGet fun log => (blob? d, d :: log)

/-- Whether all of some blobs are there, looked up one by one: `Locked.has`, in the server. -/
def oneByOne (blob? : Digest → Option ByteArray) (digests : Array Digest) :
    StateM (List Digest) Bool :=
  digests.allM fun d => return (← recorded blob? d).isSome

/-- `x` gives `b`, and looks up at least `all` if that is true. -/
def Looks (x : StateM (List Digest) Bool) (b : Bool) (all : Digest → Prop) : Prop :=
  ∀ log, ∃ log', x.run log = (b, log') ∧ (∀ d ∈ log, d ∈ log') ∧ (b = true → ∀ d, all d → d ∈ log')

/-- `hasAll` says whether all of some blobs are there, and has looked all of them up if so, but for
the empty one: that is always there, and need not be stored. -/
def AsksAll (blob? : Digest → Option ByteArray)
    (hasAll : Array Digest → StateM (List Digest) Bool) : Prop :=
  ∀ digests, Looks (hasAll digests) (digests.all fun d => (blob? d).isSome) fun d =>
    d ∈ digests ∧ d ≠ Store.emptyDigest

/-- What shards answer for some blobs, all of them looked up: `Shards.find`, if they can be reached.
-/
def found (blob? : Digest → Option ByteArray) (digests : List Digest) :
    StateM (List Digest) (List Bool) :=
  modifyGet fun log => (digests.map fun d => (blob? d).isSome, digests ++ log)

/-- Stores with `put`, and writes down what it was given, in order. -/
def recordedPut (put : ByteArray → Bool) (result : ByteArray) : StateM (List ByteArray) Bool :=
  modifyGet fun log => (put result, log ++ [result])

end ActionCache
