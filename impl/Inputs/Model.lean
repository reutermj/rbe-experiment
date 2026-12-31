module

public import impl.Inputs
public import model.service.Execution

/-! What `impl.Claims` says of an action's inputs is written in these words. -/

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
  same : ∀ d, (if d = digest_of empty_blob then some empty_blob else cas.find d) =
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

/-- `IsBelow blob? path root input`: that `input` is somewhere below the directory `root`, which is
itself at `path`. -/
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

/-- Each input has a proper name, and comes after the directory that it is in, or is in the input
root. So all of them are below that, and can be made one after the other. -/
def InOrder (inputs : List Input) : Prop :=
  ∀ n, ∀ h : n < inputs.length, ∃ directory name, Messages.isName name = true ∧
    inputs[n].path = below directory name ∧
    (directory = "" ∨ .directory directory ∈ inputs.take n)

instance : LE Size := ⟨fun a b => a.files ≤ b.files ∧ a.bytes ≤ b.bytes ∧ a.names ≤ b.names⟩

end Execution
