module

public import impl.Inputs
public import spec.model.service.Execution

/-! What `spec.claims.Claims` says of an action's inputs is written in these words. -/

@[expose] public section

namespace Execution

/-- What the server decodes a `Directory` to, as the model has it. -/
def toDirectory (data : ByteArray) : directory_message :=
  match Messages.decodeDirectory data with
  | none => { valid := false, files := #[], n_files := 0, directories := #[], n_directories := 0 }
  | some d =>
    { valid := true
      files := d.files.map (·.2.1), n_files := d.files.size.toUInt32
      directories := d.directories.map (·.2), n_directories := d.directories.size.toUInt32 }

/-- What ties the blobs that the server finds, by `blob?`, to a store of the model's. -/
structure Ties (cas : blob_map) (blob? : Digest → Option ByteArray) : Prop where
  /-- It finds what `cas` has, and the empty blob. -/
  same : ∀ d, (if d = Digest.of Blob.empty then some Blob.empty else cas.find d) =
    (blob? d).map toBlob
  /-- `directory_of`, of which the model says nothing, is what the server decodes. -/
  directory : ∀ d data, blob? d = some data → directory_of (toBlob data) = toDirectory data
  /-- No blob is too large to count its bytes, and no directory what is in it. -/
  size : ∀ d data, blob? d = some data → data.size < 2 ^ 63
  entries : ∀ d data directory, blob? d = some data →
    Messages.decodeDirectory data = some directory →
      directory.files.size < 2 ^ 32 ∧ directory.directories.size < 2 ^ 32

/-- The directory that a digest stands for, if it can be read. -/
def directory? (blob? : Digest → Option ByteArray) (d : Digest) : Option Messages.Directory :=
  (blob? d).bind Messages.decodeDirectory

/-- `IsBelow blob? path root input`: that `input` is somewhere below the directory `root`, which is itself at `path`. -/
inductive IsBelow (blob? : Digest → Option ByteArray) : String → Digest → Input → Prop where
  | file {path root directory name digest data executable} :
    directory? blob? root = some directory → (name, digest, executable) ∈ directory.files →
    blob? digest = some data →
    IsBelow blob? path root (.file (below path name) digest data executable)
  | symlink {path root directory name target} :
    directory? blob? root = some directory → (name, target) ∈ directory.symlinks →
    IsBelow blob? path root (.symlink (below path name) target)
  | directory {path root directory name digest} :
    directory? blob? root = some directory → (name, digest) ∈ directory.directories →
    IsBelow blob? path root (.directory (below path name))
  | deeper {path root directory name digest input} :
    directory? blob? root = some directory → (name, digest) ∈ directory.directories →
    IsBelow blob? (below path name) digest input → IsBelow blob? path root input

/-- What is in a directory itself, as inputs. A file that is missing would be here without data. -/
def contents (blob? : Digest → Option ByteArray) (path : String) (directory : Messages.Directory) :
    List Input :=
  (directory.files.toList.map fun (name, digest, executable) =>
      .file (below path name) digest ((blob? digest).getD .empty) executable) ++
    (directory.symlinks.toList.map fun (name, target) => .symlink (below path name) target) ++
    directory.directories.toList.map fun (name, _) => .directory (below path name)

/-- `IsListing blob? directories inputs`: that `inputs` lists all that is below some directories, each given with its path, and as often as
it is referred to: what is in the first one, then what is below those in it, and then what is below the others. -/
inductive IsListing (blob? : Digest → Option ByteArray) :
    List (String × Digest) → List Input → Prop where
  | done : IsListing blob? [] []
  | next {path digest others directory inputs} :
    directory? blob? digest = some directory →
    (∀ file ∈ directory.files, (blob? file.2.1).isSome) →
    IsListing blob? ((directory.directories.toList.map fun (name, digest) =>
      (below path name, digest)) ++ others) inputs →
    IsListing blob? ((path, digest) :: others) (contents blob? path directory ++ inputs)

/-- Each input has a proper name, and comes after the directory that it is in, or is in the input root. So no path leads out of that, and
all can be made one after the other, unless two of them have the same path. -/
def InOrder (inputs : List Input) : Prop :=
  ∀ n, ∀ h : n < inputs.length, ∃ directory name, Messages.isName name = true ∧
    inputs[n].path = below directory name ∧
    (directory = "" ∨ .directory directory ∈ inputs.take n)

/-- `IsReached blob? root directory`: that a walk from the directory `root` comes to `directory`. -/
inductive IsReached (blob? : Digest → Option ByteArray) (root : Digest) : Digest → Prop where
  | root : IsReached blob? root root
  | deeper {parent directory name digest} :
    IsReached blob? root parent → directory? blob? parent = some directory →
    (name, digest) ∈ directory.directories → IsReached blob? root digest

/-- Whether an action with this input root needs a blob: for a directory, or for a file in one. -/
def Needs (blob? : Digest → Option ByteArray) (root digest : Digest) : Prop :=
  IsReached blob? root digest ∨ ∃ parent directory, IsReached blob? root parent ∧
    directory? blob? parent = some directory ∧ ∃ file ∈ directory.files, file.2.1 = digest

/-- How large some inputs are. -/
def sizeOf (inputs : List Input) : Size := inputs.foldl Size.add {}

end Execution
