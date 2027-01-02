module

public import spec.external.reapi.Digest

/-! What an input of an action is, which path it has, and how many and how large all of them may be. `impl.Inputs` uses these, and
`spec.claims.Inputs` says what is proved of the inputs that it finds. -/

@[expose] public section

namespace Execution

/-- One thing to make, its path relative to the input root. -/
inductive Input where
  | directory (path : String)
  | file (path : String) (digest : Digest) (data : ByteArray) (executable : Bool)
  | symlink (path target : String)
deriving DecidableEq

def Input.path : Input → String
  | .directory path | .file path .. | .symlink path _ => path

/-- What there is of some inputs, each counted as often as it is referred to: a few blobs can stand for any number. -/
structure Size where
  /-- Files and links. In a walk also files that are missing, as looking for them takes time, too. -/
  files : Nat := 0
  /-- What the files hold. -/
  bytes : Nat := 0
  /-- Bytes of paths, and of what links hold. -/
  names : Nat := 0

def Size.add (s : Size) : Input → Size
  | .directory path => { s with names := s.names + path.utf8ByteSize }
  | .file path _ data _ => ⟨s.files + 1, s.bytes + data.size, s.names + path.utf8ByteSize⟩
  | .symlink path target => ⟨s.files + 1, s.bytes, s.names + path.utf8ByteSize + target.utf8ByteSize⟩

/-- The most inputs that an action may have. All of them are in memory at once, but for what files hold, if the storage is here and has it
anyway. -/
def maxInputs : Size := { files := 1000000, bytes := 17179869184, names := 268435456 }

def Size.fits (s : Size) : Bool :=
  s.files ≤ maxInputs.files && s.bytes ≤ maxInputs.bytes && s.names ≤ maxInputs.names

/-- The most missing blobs to name in one answer, which a client has to accept as one message. -/
def maxMissing : Nat := 10000

/-- The path of what is called `name` in a directory. The input root has the empty path. -/
def below (directory name : String) : String :=
  if directory.isEmpty then name else s!"{directory}/{name}"

end Execution
