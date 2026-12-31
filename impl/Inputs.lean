module

public import Std.Data.HashSet
public import impl.ExecutionMessages
public import impl.Store

/-! What an action's directory is to hold: a walk over the `Directory` messages below its input root. `m` is what
reading a blob takes, `IO` in the server. `impl.proofs.Inputs` proves that it answers as the model's `inputs_check`,
and finds all inputs. -/

@[expose] public section

namespace Execution

/-- One thing to make, its path relative to the input root. -/
inductive Input where
  | directory (path : String)
  | file (path : String) (digest : Digest) (data : ByteArray) (executable : Bool)
  | symlink (path target : String)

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

/-- The most inputs that an action may have. All of them are in memory at once, but for what files hold, if the storage
is here and has it anyway. -/
def maxInputs : Size := { files := 1000000, bytes := 17179869184, names := 268435456 }

def Size.fits (s : Size) : Bool :=
  s.files ≤ maxInputs.files && s.bytes ≤ maxInputs.bytes && s.names ≤ maxInputs.names

/-- The most missing blobs to name in one answer, which a client has to accept as one message. -/
def maxMissing : Nat := 10000

/-- Why an action cannot have its inputs, apart from missing blobs. -/
inductive Refusal where
  /-- A directory does not decode. -/
  | malformed
  /-- More directories than `MAX_INPUT_DIRECTORIES`. -/
  | tooMany
  /-- They do not fit `maxInputs`. -/
  | tooLarge

/-- What a walk has found. -/
structure Found where
  /-- Each after the directory it is in. -/
  inputs : Array Input := #[]
  size : Size := {}
  /-- Blobs that are missing, the first one found first, and no more than `maxMissing`. If there are any, they are the
  answer. -/
  missing : Array Digest := #[]
  /-- `missing` as a set, to look them up. -/
  named : Std.HashSet Digest := ∅
  /-- Why the walk ended early, if it did. -/
  refused : Option Refusal := none

namespace Found

def miss (f : Found) (d : Digest) : Found :=
  if f.missing.size ≥ maxMissing || (f.missing.size > 0 && f.named.contains d) then f
  else { f with missing := f.missing.push d, named := f.named.insert d }

/-- `miss`, for a file. -/
def missFile (fits : Size → Bool) (f : Found) (d : Digest) : Found :=
  let size := { f.size with files := f.size.files + 1 }
  { f.miss d with size, refused := if fits size then f.refused else some .tooLarge }

def refuse (f : Found) (why : Refusal) : Found := { f with refused := some why }

def add (fits : Size → Bool) (f : Found) (input : Input) : Found :=
  let size := f.size.add input
  { f with inputs := f.inputs.push input, size, refused := if fits size then f.refused else some .tooLarge }

/-- Adds an input for each of a list, until they are too large. -/
@[specialize] def addAll (fits : Size → Bool) (input : α → Input) : List α → Found → Found
  | [], f => f
  | a :: as, f => if f.refused.isSome then f else addAll fits input as (f.add fits (input a))

end Found

/-- The path of what is called `name` in a directory. The input root has the empty path. -/
def below (directory name : String) : String :=
  if directory.isEmpty then name else s!"{directory}/{name}"

/-- Reads the files in the directory `path`, until they are too large. -/
@[specialize] def readFiles {m : Type → Type} [Monad m] (blob? : Digest → m (Option ByteArray)) (fits : Size → Bool)
    (path : String) : List (String × Digest × Bool) → Found → m Found
  | [], f => return f
  | (name, digest, executable) :: files, f => do
    if f.refused.isSome then return f
    match ← blob? digest with
    | none => readFiles blob? fits path files (f.missFile fits digest)
    | some data => readFiles blob? fits path files (f.add fits (.file (below path name) digest data executable))

/-- Reads all that is below the directories in `stack`, the first one first and those in it right after it, so in the
order of the model. `left` is how many more directories there may be. All blobs are read here, so that none can be
evicted before it is used. After a missing one the walk goes on, to name others too. -/
@[specialize] def walk {m : Type → Type} [Monad m] (blob? : Digest → m (Option ByteArray)) (fits : Size → Bool)
    (left : Nat) (stack : List (String × Digest)) (f : Found) : m Found :=
  match stack with
  | [] => return f
  | (path, digest) :: stack => do
    match ← blob? digest with
    | none => walk blob? fits left stack (f.miss digest)
    | some data =>
      match Messages.decodeDirectory data with
      | none => return f.refuse .malformed
      | some directory =>
        let f ← readFiles blob? fits path directory.files.toList f
        if f.refused.isSome then return f
        if h : directory.directories.size > left then return f.refuse .tooMany
        else
          let f := f.addAll fits (fun (name, target) => .symlink (below path name) target) directory.symlinks.toList
          let f := f.addAll fits (fun (name, _) => .directory (below path name)) directory.directories.toList
          if f.refused.isSome then return f
          walk blob? fits (left - directory.directories.size)
            (directory.directories.toList.map (fun (name, digest) => (below path name, digest)) ++ stack) f
termination_by left + stack.length
decreasing_by all_goals simp; try omega

/-- All that is below an input root. -/
@[specialize] def inputs {m : Type → Type} [Monad m] (blob? : Digest → m (Option ByteArray)) (fits : Size → Bool)
    (root : Digest) : m Found :=
  walk blob? fits (MAX_INPUT_DIRECTORIES.toNat - 1) [("", root)] {}

end Execution
