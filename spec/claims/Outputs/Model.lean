module

public import impl.Outputs

/-! What `spec.claims.Claims` says of an action's outputs is written in these words. -/

@[expose] public section

namespace Execution

/-- What an action left at a place, with all that is below it. -/
inductive Node where
  | nothing
  | file (data : ByteArray) (executable : Bool)
  | symlink (target : String)
  | directory (entries : List (String × Node))
  | other

def Node.kind : Node → Kind Node
  | .nothing => .nothing
  | .file data executable => .file data.size.toUInt64 executable
  | .symlink target => .symlink target
  | .directory _ => .directory
  | .other => .other

/-- Blobs that were stored, each with the digest that it was stored under, the last one first. -/
abbrev Stored := List (Digest × ByteArray)

/-- Outputs that do not change while they are looked at, and a storage that has room for what `room` says, and writes down what it stores.
-/
def Node.disk (room : ByteArray → Bool) : Disk (StateM Stored) Node where
  look node := return node.kind
  read node := return match node with
    | .file data _ => data
    | _ => .empty
  entries node := return match node with
    | .directory entries => entries
    | _ => []
  put digest data := modifyGet fun stored =>
    if room data then (true, (digest, data) :: stored) else (false, stored)

/-- What comes of storing outputs: the answer, and all that is stored then. -/
def runOutputs (x : ExceptT Failure (StateM Stored) α) (stored : Stored) :
    Except Failure α × Stored :=
  StateT.run (ExceptT.run x) stored

/-- What the size of a blob may be: the limit that clients are told. -/
def IsSmall (data : ByteArray) : Prop :=
  data.size ≤ MAX_CAS_BLOB_SIZE_BYTES.toUInt64.toNat

instance (data : ByteArray) : Decidable (IsSmall data) := by unfold IsSmall; infer_instance

/-- With what an action ends of which a blob is not stored: `INVALID_ARGUMENT` if the blob is too large, which it would be each
time, and `RESOURCE_EXHAUSTED` if it is not, so that there was no room for it. -/
def refusalFor (data : ByteArray) : rpc_code := if IsSmall data then RPC_RESOURCE_EXHAUSTED else RPC_INVALID_ARGUMENT

/-- `Shows children stored directory entries`: that the message `directory` says what `entries` are, in their order. Each file is `stored`
under the digest that it has there. And each directory is in `children`, encoded, as a message that shows in turn what is in it, by name. -/
inductive Shows (children : List ByteArray) (stored : Stored) :
    Messages.Directory → List (String × Node) → Prop where
  | empty : Shows children stored { files := #[], directories := #[], symlinks := #[] } []
  | file {shown entries name data executable} :
    Shows children stored shown entries → (digestOf data, data) ∈ stored → IsSmall data →
    Shows children stored
      { shown with files := shown.files.push (name, digestOf data, executable) }
      (entries ++ [(name, .file data executable)])
  | symlink {shown entries name target} :
    Shows children stored shown entries →
    Shows children stored { shown with symlinks := shown.symlinks.push (name, target) }
      (entries ++ [(name, .symlink target)])
  | directory {shown entries name child below} :
    Shows children stored shown entries →
    Messages.encodeDirectory child ∈ children → Shows children stored child (byName below) →
    Shows children stored
      { shown with directories :=
          shown.directories.push (name, digestOf (Messages.encodeDirectory child)) }
      (entries ++ [(name, .directory below)])

/-- Whether a directory with `entries` is somewhere in one with `top`, or is that. -/
inductive IsIn (top : List (String × Node)) : List (String × Node) → Prop where
  | itself : IsIn top top
  | deeper {entries name inner} :
    IsIn top entries → (name, .directory inner) ∈ entries → IsIn top inner

/-- That `root` and `children` are the `Tree` of a directory with `entries`: the root shows what is in it, and each child shows what is in
some directory there. All directories in a child come after it, and all of those in the root are among the children. None is there twice,
unless two that differ have the same digest. -/
def IsTree (stored : Stored) (root : Messages.Directory) (children : List ByteArray)
    (entries : List (String × Node)) : Prop :=
  Shows children stored root (byName entries) ∧
  (∀ n, ∀ h : n < children.length, ∃ child below, children[n] = Messages.encodeDirectory child ∧
    IsIn entries below ∧ Shows (children.drop (n + 1)) stored child (byName below)) ∧
  ((∀ a ∈ children, ∀ b ∈ children, digestOf a = digestOf b → a = b) → children.Nodup)

/-- `ShowsOutputs stored before outputs left`: that `outputs` say what was `left` at some paths, in their order, after what they said
`before`. Nothing is said of a path where there is nothing. -/
inductive ShowsOutputs (stored : Stored) (before : Messages.Outputs) :
    Messages.Outputs → List (String × Node) → Prop where
  | start : ShowsOutputs stored before before []
  | nothing {outputs left path} :
    ShowsOutputs stored before outputs left →
    ShowsOutputs stored before outputs (left ++ [(path, .nothing)])
  | file {outputs left path data executable} :
    ShowsOutputs stored before outputs left → (digestOf data, data) ∈ stored → IsSmall data →
    ShowsOutputs stored before
      { outputs with files := outputs.files.push (path, digestOf data, executable) }
      (left ++ [(path, .file data executable)])
  | symlink {outputs left path target} :
    ShowsOutputs stored before outputs left →
    ShowsOutputs stored before { outputs with symlinks := outputs.symlinks.push (path, target) }
      (left ++ [(path, .symlink target)])
  | directory {outputs left path root children entries tree} :
    ShowsOutputs stored before outputs left → IsTree stored root children.toList entries →
    tree = Messages.encodeTree (Messages.encodeDirectory root) children →
    (digestOf tree, tree) ∈ stored → IsSmall tree →
    ShowsOutputs stored before
      { outputs with directories := outputs.directories.push (path, digestOf tree) }
      (left ++ [(path, .directory entries)])

/-- Whether all that is at a place can be an output: no file is too large, nothing is of another kind, and no more than `depth` directories
are in one another, this one included. -/
inductive CanBeOutput : (depth : Nat) → Node → Prop where
  | file {depth data executable} :
    IsSmall data →
    CanBeOutput depth (.file data executable)
  | symlink {depth target} : CanBeOutput depth (.symlink target)
  | directory {depth entries} :
    (∀ entry ∈ entries, CanBeOutput depth entry.2) → CanBeOutput (depth + 1) (.directory entries)

/-- Whether a blob is a file of an output, or a `Tree` of a directory. -/
def IsBlobOf (data : ByteArray) : Node → Prop
  | .file held _ => data = held
  | .directory entries =>
    (∃ below name executable, IsIn entries below ∧ (name, .file data executable) ∈ below) ∨
      ∃ stored root children, IsTree stored root children.toList entries ∧
        data = Messages.encodeTree (Messages.encodeDirectory root) children
  | _ => False

end Execution
