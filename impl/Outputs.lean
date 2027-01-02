module

public import Std.Data.HashMap
public import impl.ExecutionMessages
public import impl.Store
public import spec.claims.Outputs.Rules
public import spec.claims.Statuses.Rules

/-! What an action left: the files at the paths it names are stored, with all that is below them if they are directories, and a `Tree` for
each of those. `m` is what looking at files takes, `IO` in the server, and `π` is what says where one is, a path there.
`impl.proofs.Outputs` proves that the messages show what there was. -/

@[expose] public section

namespace Execution

/-- What there is at a place. A link is not followed. -/
inductive Kind (π : Type) where
  | nothing
  | file (size : UInt64) (executable : Bool)
  | symlink (target : String)
  | directory
  /-- A socket, for one. -/
  | other

/-- Where outputs are, and where they go. -/
structure Disk (m : Type → Type) (π : Type) where
  look : π → m (Kind π)
  read : π → m ByteArray
  /-- What is in a directory, by name. -/
  entries : π → m (List (String × π))
  /-- Stores a blob under its digest. Whether there was room. -/
  put : Digest → ByteArray → m Bool

def digestOf (data : ByteArray) : Digest := { hash := Sha256.hash data, size_bytes := data.size.toInt64 }

/-- The directories below an output, encoded, each after those in it, and once. -/
structure Children where
  all : Array ByteArray := #[]
  /-- The same, by their digests. -/
  seen : Std.HashMap Digest ByteArray := ∅

def Children.add (c : Children) (digest : Digest) (child : ByteArray) : Children :=
  if c.seen[digest]? == some child then c
  else { all := c.all.push child, seen := c.seen.insert digest child }

/-- A REAPI `Tree` before it is encoded: a directory, and all directories below it, each encoded. -/
structure Tree where
  root : ByteArray
  /-- Each before those in it, and once. -/
  children : Array ByteArray

def Tree.of (root : Messages.Directory) (children : Children) : Tree := ⟨Messages.encodeDirectory root, children.all.reverse⟩

def Tree.encode (tree : Tree) : ByteArray := Messages.encodeTree tree.root tree.children

section
variable {m : Type → Type} [Monad m] {π : Type} (disk : Disk m π)

/-- What failed, with why. -/
abbrev Failure := rpc_code × String

/-- Stores a blob, unless it is one that a client could not have stored. `path` is for people, as below. -/
@[inline] def store (path : String) (data : ByteArray) : ExceptT Failure m Digest := do
  if data.size > MAX_CAS_BLOB_SIZE_BYTES.toUInt64.toNat then
    throw (Statuses.notStored true, s!"the output '{path}' is larger than max_cas_blob_size_bytes")
  let digest := digestOf data
  if ← disk.put digest data then return digest
  else throw (Statuses.notStored false, s!"no memory for the output '{path}'")

/-- Stores a file. `size` is how large it was: one that is too large is not read. `path` is for people, as below. -/
@[inline] def storeFile (path : String) (place : π) (size : UInt64) : ExceptT Failure m Digest := do
  if size > MAX_CAS_BLOB_SIZE_BYTES.toUInt64 then
    throw (Statuses.notStored true, s!"the output '{path}' is larger than max_cas_blob_size_bytes")
  store disk path (← disk.read place)

/-- Sorted by name, as REAPI has directories. -/
def byName (entries : List (String × π)) : List (String × π) := entries.mergeSort fun a b => a.1 ≤ b.1

/-- The path of what is called `name` in the output `path`. -/
def inOutput (path name : String) : String := if path.isEmpty then name else s!"{path}/{name}"

/-- Adds one entry of the directory `path` to what is known of it. `storeBelow` is `storeDirectory`, for one in it. -/
@[specialize] def addEntry (path : String) (storeBelow : String → π → Children → ExceptT Failure m (Messages.Directory × Children)) :
    Messages.Directory × Children → String × π → ExceptT Failure m (Messages.Directory × Children) :=
  fun (out, children) (name, place) => do
    match ← disk.look place with
    | .file size executable =>
      let digest ← storeFile disk (inOutput path name) place size
      return ({ out with files := out.files.push (name, digest, executable) }, children)
    | .symlink target => return ({ out with symlinks := out.symlinks.push (name, target) }, children)
    | .directory =>
      let (child, children) ← storeBelow (inOutput path name) place children
      let child := Messages.encodeDirectory child
      let digest := digestOf child
      return ({ out with directories := out.directories.push (name, digest) }, children.add digest child)
    | .nothing => throw (RPC_INTERNAL, s!"the output '{inOutput path name}' went away, or its name is not UTF-8")
    | .other => throw (RPC_INVALID_ARGUMENT, s!"the output '{inOutput path name}' is no file, directory or link")

/-- Stores the files below a directory, and says what is in it. `depth` is how many directories there may be in one another. -/
@[specialize] def storeDirectory :
    (depth : Nat) → (path : String) → π → Children → ExceptT Failure m (Messages.Directory × Children)
  | 0, path, _, _ => throw (RPC_INVALID_ARGUMENT, s!"too many output directories in one another: {path}")
  | depth + 1, path, place, children => do
    (byName (← disk.entries place)).foldlM (addEntry disk path (storeDirectory depth))
      ({ files := #[], directories := #[], symlinks := #[] }, children)

/-- Stores what is at the paths that an action names, as far as there is anything, and adds it to `out`. -/
@[specialize] def storeOutputs (outputs : List (String × π)) (out : Messages.Outputs) :
    ExceptT Failure m Messages.Outputs :=
  outputs.foldlM (init := out) fun out (path, place) => do
    match ← disk.look place with
    | .nothing => return out
    | .file size executable =>
      let digest ← storeFile disk path place size
      return { out with files := out.files.push (path, digest, executable) }
    | .symlink target => return { out with symlinks := out.symlinks.push (path, target) }
    | .directory =>
      let (root, children) ← storeDirectory disk maxDepth path place {}
      let tree ← store disk path (Tree.of root children).encode
      return { out with directories := out.directories.push (path, tree) }
    | .other => throw (RPC_INVALID_ARGUMENT, s!"the output '{path}' is no file, directory or link")

end

end Execution
