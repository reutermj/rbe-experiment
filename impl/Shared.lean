module

public import Std.Data.TreeMap
public import Std.Sync.Mutex
public import impl.Files
public import impl.Store

/-! Input files that a machine has already, for its next actions: those get a link to them and not a copy. There are
two generations, and what is used goes to the young one. Once that is half of what may be kept, the old one goes, and
the young one is old.

**An action can change what others get.** Files are read-only, but their owner can change that, and all actions run as
the owner. A file that is not as it was written, by its size, time and permissions, is not given out again. That
notices accidents between actions, and nothing that happens while others have the file already. -/

@[expose] public section

namespace Shared

/-- The most bytes and files to keep. -/
def maxBytes : Nat := 8589934592
def maxFiles : Nat := 200000

/-- A file that is kept. -/
structure Kept where
  digest : Digest
  executable : Bool
  size : Nat
  /-- When it was written. -/
  modified : IO.FS.SystemTime
  /-- `Files.mode`. -/
  mode : UInt32
  /-- Its name. No two ever have the same. -/
  number : Nat

structure Generation where
  /-- By `keyOf`. -/
  files : Std.TreeMap UInt64 Kept := ∅
  /-- What all files take. -/
  bytes : Nat := 0

structure State where
  young : Generation := {}
  old : Generation := {}

/-- Files with the same key are not kept together. That is so rare that it does not matter. -/
def keyOf (digest : Digest) (executable : Bool) : UInt64 :=
  hash digest ^^^ if executable then 1 else 0

def Generation.all (g : Generation) : List Kept := g.files.toList.map (·.2)

def Generation.insert (g : Generation) (key : UInt64) (k : Kept) : Generation :=
  { files := g.files.insert key k, bytes := g.bytes + k.size }

def Generation.erase (g : Generation) (key : UInt64) : Generation :=
  match g.files[key]? with
  | none => g
  | some k => { files := g.files.erase key, bytes := g.bytes - k.size }

/-- Whether there is room for `size` more bytes. -/
def Generation.hasRoom (g : Generation) (size : Nat) : Bool :=
  g.bytes + size ≤ maxBytes / 2 && g.files.size < maxFiles / 2

/-- Adds a file with a new key to the young generation. Gives what is not kept any more. -/
def State.insert (s : State) (key : UInt64) (k : Kept) : List Kept × State :=
  if s.young.hasRoom k.size then ([], { s with young := s.young.insert key k })
  else if ({} : Generation).hasRoom k.size then
    (s.old.all, { young := ({} : Generation).insert key k, old := s.young })
  else ([k], s)

/-- Keeps a file, unless there is one with its key. Gives what is not kept, or not any more. -/
def State.add (s : State) (k : Kept) : List Kept × State :=
  let key := keyOf k.digest k.executable
  if s.young.files.contains key || s.old.files.contains key then ([k], s) else s.insert key k

/-- Looks for a file, which is young then. Gives what is not kept any more, too. -/
def State.use (s : State) (digest : Digest) (executable : Bool) : (Option Kept × List Kept) × State :=
  let key := keyOf digest executable
  let same (k : Kept) : Bool := k.digest == digest && k.executable == executable
  match s.young.files[key]? with
  | some k => ((if same k then some k else none, []), s)
  | none => match s.old.files[key]? with
    | none => ((none, []), s)
    | some k =>
      let (gone, s) := { s with old := s.old.erase key }.insert key k
      ((if same k then some k else none, gone), s)

/-- A generation without a file, if it has that, and the file. -/
def Generation.without (g : Generation) (k : Kept) : List Kept × Generation :=
  let key := keyOf k.digest k.executable
  match g.files[key]? with
  | none => ([], g)
  | some there => if there.number == k.number then ([there], g.erase key) else ([], g)

/-- Forgets a file, if it is still kept. Gives what is not kept any more. -/
def State.forget (s : State) (k : Kept) : List Kept × State :=
  let (gone, young) := s.young.without k
  let (gone', old) := s.old.without k
  (gone ++ gone', { young, old })

/-- Forgets what was not used for longest, for lack of space. Gives what is not kept any more. -/
def State.shrink (s : State) : List Kept × State := (s.old.all, { young := {}, old := s.young })

end Shared

end

public section

/-- The files that are kept, in a directory of their own. -/
structure Shared where
  private mk ::
  private directory : System.FilePath
  private state : Std.Mutex Shared.State
  private count : IO.Ref Nat
  /-- As long as this is open, no other process uses the directory. -/
  private lock : IO.FS.Handle

namespace Shared

/-- Keeps files in `directory / "rbe-shared"`, or `none` if another process does, or it cannot. What one kept that has ended is removed.
`remove` removes a directory. -/
def new (directory : System.FilePath) (remove : System.FilePath → IO Unit) : IO (Option Shared) := do
  try
    let lock ← IO.FS.Handle.mk (directory / "rbe-shared.lock") .append
    if !(← lock.tryLock) then return none
    let directory := directory / "rbe-shared"
    if ← directory.pathExists then remove directory
    IO.FS.createDir directory
    return some { directory, state := ← Std.Mutex.new {}, count := ← IO.mkRef 0, lock }
  catch e =>
    IO.eprintln s!"inputs are copied for each action, as they cannot be kept: {e}"
    return none

private def fileOf (s : Shared) (k : Kept) : System.FilePath := s.directory / toString k.number

/-- Changes the state, and removes the files that are not kept any more. Who has a link to one still has it. -/
private def change (s : Shared) (act : State → (α × List Kept) × State) : IO α := do
  let (a, gone) ← s.state.atomically (modifyGet act)
  for k in gone do discard <| (IO.FS.removeFile (s.fileOf k)).toBaseIO
  return a

/-- Makes a link at `path`, where nothing may be, to a file with these contents. Whether there was one: if not, there
is nothing at `path`. -/
def link (s : Shared) (digest : Digest) (executable : Bool) (path : System.FilePath) : IO Bool := do
  let some k ← s.change (·.use digest executable) | return false
  let forget : IO Unit := s.change fun state => let (gone, state) := state.forget k; (((), gone), state)
  -- It may be gone by now, or have as many names as a file can: then the next copy takes its place.
  if !(← (IO.FS.hardLink (s.fileOf k) path).toBaseIO) matches .ok _ then forget; return false
  let data ← path.symlinkMetadata
  if data.byteSize.toNat == k.size && data.modified == k.modified && (← Files.mode path) == k.mode then return true
  IO.FS.removeFile path
  forget
  return false

private def shrink (s : Shared) : IO Unit :=
  s.change fun state => let (gone, state) := state.shrink; (((), gone), state)

/-- Keeps nothing of what there is now: something else needs the space. -/
def clear (s : Shared) : IO Unit := do s.shrink; s.shrink

/-- Has what is kept take no more space than there is left for all else, for now. Once half of what it may take is
young, that is old. -/
def makeRoom (s : Shared) : IO Unit := do
  -- For bytes and for files: whether what is `young`, or that and the `old`, is too much.
  let tooMuch (young old free : Nat) : Bool := let may := (young + old + free) / 2; young > may / 2 || young + old > may
  for _ in [0:2] do
    let (young, old) ← s.state.atomically (return ((← get).young, (← get).old))
    if tooMuch young.bytes old.bytes (← Files.free s.directory).toNat
        || tooMuch young.files.size old.files.size (← Files.freeFiles s.directory).toNat then s.shrink

/-- Keeps the file at `path`, which was only just written and which nobody may write to any more. -/
def keep (s : Shared) (digest : Digest) (executable : Bool) (path : System.FilePath) : IO Unit := do
  let number ← s.count.modifyGet fun n => (n, n + 1)
  let data ← path.symlinkMetadata
  let k : Kept := { digest, executable, size := data.byteSize.toNat, modified := data.modified
                    mode := ← Files.mode path, number }
  IO.FS.hardLink path (s.fileOf k)
  s.change fun state => let (gone, state) := state.add k; (((), gone), state)
  s.makeRoom

end Shared
