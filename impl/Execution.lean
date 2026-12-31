module

public import Std.Data.HashSet
public import Std.Sync.SharedMutex
public import impl.Cache
public import impl.ExecutionMessages
public import impl.Files
public import impl.Platform
public import impl.Shared

/-! `Execute`: runs actions on this machine, as the user the server runs as. The model is
`model.service.Execution`. Tested, not proved.

**There is no sandbox.** An action has a directory of its own, and nothing keeps it from the rest of
the machine: whoever may call `Execute` may do all that the server's user may. So the server runs
actions only if told to, and then listens on this machine alone. -/

public section

open Grpc

namespace Execution

/-- What failed, with why. -/
abbrev Try := ExceptT (rpc_code × String) IO

/-- Where an action's blobs come from, and its outputs go. -/
structure Blobs where
  get : Digest → IO (Option ByteArray)
  has : Digest → IO Bool
  /-- Stores a blob under its digest. Whether there was room. -/
  put : Digest → ByteArray → IO Bool

def Blobs.ofCache (c : Cache) (group : Group) : Blobs where
  get := c.blob? group
  has := c.has group
  put d data := do if ← c.has group d then return true else c.put (blobKey d) data

/-- What runs actions. -/
structure Worker where
  private mk ::
  /-- Where each action has its directory. -/
  private directory : System.FilePath
  /-- Shared while a file is written that can be executed, and held alone while a process starts. A new
  process has a copy of what we have open for a moment, and a file that anyone may still write to
  cannot be executed: "Text file busy". -/
  private starting : Std.SharedMutex Unit
  /-- What its directories begin with, unlike those that another process left behind. -/
  private name : String
  private count : IO.Ref Nat
  /-- Inputs for the next actions, unless another process in the same directory keeps some. -/
  private shared : Option Shared

/-- Whoever asked for an action. If they have left, it need not begin any more. Has to `leave` in the end, with an
answer or without: what is to run then may hold on to all of the action. -/
structure Caller where
  private mk ::
  private left : IO.Promise Unit

def Caller.new : BaseIO Caller := return { left := ← IO.Promise.new }
def Caller.leave (c : Caller) : BaseIO Unit := c.left.resolve ()
def Caller.hasLeft (c : Caller) : BaseIO Bool := c.left.isResolved
/-- Runs `act` when the caller leaves, if ever. -/
def Caller.onLeaving (c : Caller) (act : BaseIO Unit) : BaseIO Unit :=
  discard <| BaseIO.mapTask (fun left => if left.isSome then act else pure ()) c.left.result?

/-- One with directories below `directory`. How many actions there are at once is up to who calls it. -/
def Worker.new (directory : System.FilePath) : IO Worker := do
  IO.FS.createDirAll directory
  let name := (← IO.getRandomBytes 8).foldl (init := "rbe") fun s b => s!"{s}-{b}"
  let directory ← IO.FS.realPath directory
  return { directory, name, shared := ← Shared.new directory Files.removeTree
           starting := ← Std.SharedMutex.new (), count := ← IO.mkRef 0 }

/-! ## Inputs -/

/-- One thing to make, its path relative to the input root. What comes before it has its directory. -/
inductive Input where
  | directory (path : String)
  | file (path : String) (digest : Digest) (data : ByteArray) (executable : Bool)
  | symlink (path target : String)

/-- The most files and links an action's inputs may have, and the most bytes, each counted as often as
it is referred to: a few blobs can stand for any number of files. -/
def maxInputFiles : Nat := 1000000
def maxInputBytes : Nat := 17179869184

/-- The most missing blobs to name in one answer, which a client has to accept as one message. -/
def maxMissing : Nat := 10000

private def below (directory name : String) : String :=
  if directory.isEmpty then name else s!"{directory}/{name}"

/-- All inputs below a root, read already, so that none can be evicted in between; or the blobs that
are missing. The directories are walked in the order of the model's `inputs_check`, and the first thing
wrong decides, as there: but if that is a missing blob, others that are missing are named too, as far as
the walk gets. -/
def inputs (blobs : Blobs) (root : Digest) : Try (Except (Array Digest) (Array Input)) := do
  let mut stack := [("", root)]
  let mut count := 1
  let mut found := #[]
  let mut missing : Std.HashSet Digest := ∅
  let mut files := 0
  let mut bytes := 0
  repeat
    let (path, digest) :: rest := stack | break
    stack := rest
    let some data ← blobs.get digest | missing := missing.insert digest; continue
    let some directory := Messages.decodeDirectory data
      | if !missing.isEmpty then break
        throw (RPC_INVALID_ARGUMENT, s!"the input directory '{path}' is malformed")
    files := files + directory.files.size + directory.symlinks.size
    for (name, digest, executable) in directory.files do
      match ← blobs.get digest with
      | none => missing := missing.insert digest
      | some data =>
        bytes := bytes + data.size
        found := found.push (.file (below path name) digest data executable)
      if bytes > maxInputBytes || files > maxInputFiles then break
    count := count + directory.directories.size
    if count > MAX_INPUT_DIRECTORIES.toNat || files > maxInputFiles || bytes > maxInputBytes then
      if !missing.isEmpty then break
      throw (RPC_INVALID_ARGUMENT, "too many or too large inputs")
    for (name, target) in directory.symlinks do
      found := found.push (.symlink (below path name) target)
    for (name, _) in directory.directories do
      found := found.push (.directory (below path name))
    stack := directory.directories.foldr (init := stack) fun (name, digest) stack => (below path name, digest) :: stack
  if missing.isEmpty then return .ok found
  return .error (missing.toArray.extract 0 maxMissing)

/-- Writes a new file. It is closed when this returns. -/
@[noinline] private def writeNew (path : System.FilePath) (data : ByteArray) : IO Unit := do
  let file ← IO.FS.Handle.mk path .writeNew
  file.write data
  file.flush

/-- Makes an input below `root`. That fails if there is something already, a link for one: so nothing
is made outside of `root`, whatever a client says.

A file that this machine has already is linked to that, and not copied: most actions have the same compiler and
headers. See `impl.Shared` for what that means. -/
private def Worker.make (w : Worker) (root : System.FilePath) : Input → IO Unit
  | .directory path => IO.FS.createDir (root / path)
  | .symlink path target => Files.symlink target (root / path)
  | .file path digest data executable => do
    let path := root / path
    if let some shared := w.shared then if ← shared.link digest executable path then return
    let may : IO.AccessRight := { read := true, execution := executable }
    let write : IO Unit := if executable then w.starting.atomicallyRead do writeNew path data else writeNew path data
    match ← write.toBaseIO, w.shared with
    | .ok (), _ => pure ()
    | .error e, none => throw e
    | .error e, some shared =>
      -- If there is no space, what is kept for others may take it.
      if !(e matches .resourceExhausted ..) then throw e
      shared.clear
      discard <| (IO.FS.removeFile path).toBaseIO
      write
    IO.setAccessRights path { user := may, group := may, other := may }
    if let some shared := w.shared then
      -- The action has its file, whether others can have it or not.
      discard <| (shared.keep digest executable path).toBaseIO

/-! ## The process -/

/-- The most bytes a command may write to its standard output, and to its standard error. -/
def maxLog : Nat := 67108864

/-- What a process writes to a pipe. -/
private structure Log where
  data : IO.Ref ByteArray
  tooLarge : IO.Ref Bool
  /-- Ends once nobody can write to the pipe any more. -/
  reader : Task (Except IO.Error Unit)

private partial def readLog (pipe : IO.FS.Handle) (data : IO.Ref ByteArray) (tooLarge : IO.Ref Bool) :
    IO Unit := do
  let piece ← Files.readSome pipe 65536
  if piece.isEmpty then return
  if (← data.modifyGet fun d => (d.size, d)) + piece.size ≤ maxLog then data.modify (· ++ piece)
  else tooLarge.set true
  readLog pipe data tooLarge

private def Log.start (pipe : IO.FS.Handle) : IO Log := do
  let data ← IO.mkRef .empty
  let tooLarge ← IO.mkRef false
  return { data, tooLarge, reader := ← IO.asTask (prio := .dedicated) (readLog pipe data tooLarge) }

/-- How a process ended. -/
private inductive End where
  | exited (code : UInt32)
  | timedOut
  | wroteTooMuch
  /-- It ended, but something that it left running goes on writing to its output. -/
  | neverQuiet

/-- Waits for a process until `deadline`, in milliseconds. It looks after 1 ms, and then ever more
rarely, so that it notices the end at most a tenth of the time or 10 ms late. -/
private partial def waitUntil {cfg} (child : IO.Process.Child cfg) (logs : List Log) (start deadline : Nat) :
    IO End := do
  if let some code ← child.tryWait then return .exited code
  let now ← IO.monoMsNow
  if now ≥ deadline then return .timedOut
  if ← logs.anyM (·.tooLarge.get) then return .wroteTooMuch
  IO.sleep (min (min 10 (1 + (now - start) / 10)) (deadline - now)).toUInt32
  waitUntil child logs start deadline

/-- For how long nothing more may come from a process that has ended, in milliseconds, before we take what it
wrote for complete. A process that left our group may still hold the pipe, for ever. -/
private def lastOutput : Nat := 2000

/-- For how long to wait in all, for one that goes on writing. -/
private def allOutput : Nat := 60000

/-- What was written, or `none` if it is too much or there is no end to it. `size` is how much there was at `since`. -/
private partial def Log.finish (log : Log) (deadline size since : Nat) : IO (Option ByteArray) := do
  let finished ← IO.hasFinished log.reader
  if ← log.tooLarge.get then return none
  let now ← IO.monoMsNow
  let current ← log.data.modifyGet fun d => (d.size, d)
  -- An error is not the end of the output.
  if finished then if let .error e := log.reader.get then throw e
  if finished || (current == size && now ≥ since + lastOutput) then return some (← log.data.get)
  if now ≥ deadline then return none
  IO.sleep 1
  if current == size then log.finish deadline size since else log.finish deadline current now

/-- Runs a command to its end, or for at most `timeout` milliseconds. Then ends whatever it started
and left running, unless that has left its process group. -/
private def Worker.run (w : Worker) (args : IO.Process.SpawnArgs) (timeout : Nat) :
    Try (End × ByteArray × ByteArray) := do
  let args := { args with stdin := .null, stdout := .piped, stderr := .piped, setsid := true }
  let child ← match ← (w.starting.atomically (IO.Process.spawn args) : IO _).toBaseIO with
    | .ok child => pure child
    | .error e => throw (RPC_INVALID_ARGUMENT, s!"cannot run {args.cmd}: {e}")
  let start ← IO.monoMsNow
  let stdout ← Log.start child.stdout
  let stderr ← Log.start child.stderr
  let ended : Except IO.Error End ← (waitUntil child [stdout, stderr] start (start + timeout)).toBaseIO
  try child.kill catch _ => pure () -- which finds nobody, most of the time
  let now ← IO.monoMsNow
  let out ← stdout.finish (now + allOutput) 0 now
  let err ← stderr.finish (now + allOutput) 0 now
  let ended ← (IO.ofExcept ended : IO End)
  match ended, out, err with
  | _, some out, some err => return (ended, out, err)
  | .timedOut, _, _ => return (.timedOut, out.getD .empty, err.getD .empty)
  -- Also if it ended by itself: what is missing from its output must not look like success.
  | _, _, _ =>
    let tooMuch ← [stdout, stderr].anyM (·.tooLarge.get)
    return (if tooMuch then .wroteTooMuch else .neverQuiet, .empty, .empty)

/-! ## Outputs -/

/-- Stores a blob. -/
private def store (blobs : Blobs) (data : ByteArray) : Try Digest := do
  let digest : Digest := { hash := Sha256.hash data, size_bytes := data.size.toInt64 }
  if !(← blobs.put digest data) then throw (RPC_RESOURCE_EXHAUSTED, "no memory for the outputs")
  return digest

private def storeFile (blobs : Blobs) (path : System.FilePath) (size : UInt64) : Try Digest := do
  if size > MAX_CAS_BLOB_SIZE_BYTES.toUInt64 then
    throw (RPC_RESOURCE_EXHAUSTED, s!"the output {path} is larger than max_cas_blob_size_bytes")
  store blobs (← IO.FS.readBinFile path)

/-- The directories below one, encoded, each after those in it, and once. -/
private structure Children where
  seen : Std.HashSet Digest := ∅
  all : Array ByteArray := #[]

/-- Stores the files below a directory, and encodes it. -/
private partial def storeDirectory (blobs : Blobs) (path : System.FilePath) :
    StateT Children Try ByteArray := do
  let mut out : Messages.Directory := { files := #[], directories := #[], symlinks := #[] }
  for entry in (← path.readDir).qsort (·.fileName < ·.fileName) do
    let data ← entry.path.symlinkMetadata
    match data.type with
    | .file =>
      let digest ← storeFile blobs entry.path data.byteSize
      out := { out with files := out.files.push (entry.fileName, digest, ← Files.isExecutable entry.path) }
    | .symlink => out := { out with symlinks := out.symlinks.push (entry.fileName, ← Files.readLink entry.path) }
    | .dir =>
      let child ← storeDirectory blobs entry.path
      let digest : Digest := { hash := Sha256.hash child, size_bytes := child.size.toInt64 }
      modify fun s => if s.seen.contains digest then s
        else { seen := s.seen.insert digest, all := s.all.push child }
      out := { out with directories := out.directories.push (entry.fileName, digest) }
    | .other => throwThe (rpc_code × String) (RPC_INVALID_ARGUMENT, s!"the output {entry.path} is no file, directory or link")
  return Messages.encodeDirectory out

/-- Stores what is at the paths an action names, as far as there is anything. -/
private def storeOutputs (blobs : Blobs) (directory : System.FilePath) (paths : Array String)
    (out : Messages.Outputs) : Try Messages.Outputs := do
  let mut out := out
  for path in paths do
    let full := if path.isEmpty then directory else directory / path
    let .ok data ← (full.symlinkMetadata : IO _).toBaseIO | continue
    match data.type with
    | .file =>
      out := { out with files := out.files.push (path, ← storeFile blobs full data.byteSize, ← Files.isExecutable full) }
    | .symlink => out := { out with symlinks := out.symlinks.push (path, ← Files.readLink full) }
    | .dir =>
      let (root, children) ← (storeDirectory blobs full).run {}
      let tree ← store blobs (Messages.encodeTree root children.all.reverse)
      out := { out with directories := out.directories.push (path, tree) }
    | .other => throw (RPC_INVALID_ARGUMENT, s!"the output {path} is no file, directory or link")
  return out

/-! ## The call -/

/-- Whether a path is relative and stays below where it starts. The empty one does. -/
def isBelow (path : String) : Bool := path.isEmpty || (path.splitOn "/").all Messages.isName

/-- Variables that a command has unless it sets them itself. -/
private def defaults (tmp : System.FilePath) : Array (String × Option String) :=
  #[("PATH", some "/usr/local/bin:/usr/bin:/bin"), ("TMPDIR", some tmp.toString)]

/-- Runs a command in `directory`, which is new, empty and its own, and stores what it leaves. -/
private def Worker.runIn (w : Worker) (blobs : Blobs) (directory : System.FilePath) (command : Messages.Command)
    (inputs : Array Input) (timeout : Nat) (devices : String) : Try (Option Unit × Messages.Outputs) := do
  -- An action can do without, such as if someone removed what is kept.
  if let some shared := w.shared then discard <| shared.makeRoom.toBaseIO
  let root := directory / "root"
  let tmp := directory / "tmp"
  IO.FS.createDir root
  IO.FS.createDir tmp
  for input in inputs do
    if let .error e ← (w.make root input).toBaseIO then
      throw (RPC_INVALID_ARGUMENT, s!"cannot set up the inputs: {e}")
  let cwd := if command.workingDirectory.isEmpty then root else root / command.workingDirectory
  if !(← cwd.isDir) then throw (RPC_INVALID_ARGUMENT, "the working directory is not among the inputs")
  for path in command.outputPaths do
    if let some parent := (cwd / path).parent then IO.FS.createDirAll parent
  let (ended, stdout, stderr) ← w.run (timeout := timeout) {
    cmd := command.arguments[0]!, args := command.arguments.extract 1, cwd
    env := defaults tmp ++ (if devices.isEmpty then #[] else #[("RBE_DEVICES", some devices)])
      ++ command.environment.map fun (name, value) => (name, some value), inheritEnv := false }
  let log (data : ByteArray) : Try (Option Digest) := do
    if data.isEmpty then return none else return some (← store blobs data)
  let logs : Messages.Outputs := { stdout := ← log stdout, stderr := ← log stderr }
  match ended with
  | .wroteTooMuch => throw (RPC_RESOURCE_EXHAUSTED, s!"the command wrote more than {maxLog} bytes to its output")
  | .neverQuiet => throw (RPC_RESOURCE_EXHAUSTED, "something that the command left running goes on writing to its output")
  | .timedOut => return (none, logs)
  | .exited code => return (some (), ← storeOutputs blobs cwd command.outputPaths { logs with exitCode := code })

/-- Gives an action a directory, which is gone afterwards. -/
private def Worker.withDirectory (w : Worker) (act : System.FilePath → Try α) : Try α := do
  let n ← w.count.modifyGet fun n => (n, n + 1)
  let directory := w.directory / s!"{w.name}-{n}"
  IO.FS.createDir directory
  try act directory
  finally
    if let .error e ← (Files.removeTree directory).toBaseIO then
      IO.eprintln s!"cannot remove {directory}: {e}"

/-- What came of an action that was run. -/
structure Performed where
  executed : Messages.Executed
  /-- Whether the command ended with exit code 0: only then is the result to be cached. -/
  succeeded : Bool := false
deriving Inhabited

private def missing (digests : Array Digest) : Messages.Executed :=
  { status := RPC_FAILED_PRECONDITION, message := "blobs are missing", missing := digests }

/-- The most an action may run, in milliseconds. -/
private def limit : Int := MAX_TIMEOUT_SECONDS.toInt * 1000

/-- An action that may run: what the model's `execute_start` asks of one before the cache. -/
private def acceptedAction (data : ByteArray) : Except (rpc_code × String) Messages.Action := do
  let some action := Messages.decodeAction data | throw (RPC_INVALID_ARGUMENT, "malformed action")
  if let .error e := Platform.wanted action.platform then throw (RPC_INVALID_ARGUMENT, e)
  let timeout := action.timeout.getD limit
  if timeout < 0 || timeout > limit then
    throw (RPC_INVALID_ARGUMENT, s!"the timeout is not between 0 and {MAX_TIMEOUT_SECONDS} seconds")
  return action

/-- Runs an encoded action, whatever is cached: the second half of the model's `execute_start`, and
the run. The command finds `devices` in a variable, `RBE_DEVICES`, unless there is nothing in it. -/
def Worker.perform (w : Worker) (blobs : Blobs) (data : ByteArray) (devices : String := "") : IO Performed := do
  let result : Except (rpc_code × String) Performed ← ExceptT.run <| show Try Performed from do
    let action ← liftExcept (acceptedAction data)
    let some command ← blobs.get action.command | return { executed := missing #[action.command] }
    let some command := Messages.decodeCommand command | throw (RPC_INVALID_ARGUMENT, "malformed command")
    if !command.platform.isEmpty && action.platform.isEmpty then
      throw (RPC_INVALID_ARGUMENT, "platform properties only in the command, and not in the action")
    if command.arguments.isEmpty then throw (RPC_INVALID_ARGUMENT, "a command without arguments")
    if !isBelow command.workingDirectory || !command.outputPaths.all isBelow then
      throw (RPC_INVALID_ARGUMENT, "a working directory or output path that is not below the input root")
    let inputs ← match ← inputs blobs action.inputRoot with
      | .error digests => return { executed := missing digests }
      | .ok inputs => pure inputs
    let timeout := action.timeout.getD limit
    let (finished, outputs) ← w.withDirectory (w.runIn blobs · command inputs timeout.toNat devices)
    let result := Messages.encodeActionResult outputs
    if finished.isNone then
      return { executed := { result, status := RPC_DEADLINE_EXCEEDED, message := s!"stopped after {timeout} ms" } }
    return { executed := { result }, succeeded := outputs.exitCode == 0 }
  match result with
  | .ok performed => return performed
  | .error (status, message) => return { executed := { status, message } }
where
  liftExcept {α} (e : Except (rpc_code × String) α) : Try α := ExceptT.mk (pure e)

/-- What to answer after an error: if the storage cannot be reached, the client may ask again. -/
def failed (e : IO.Error) : Messages.Executed :=
  { status := if Shards.isUnreachable e then RPC_UNAVAILABLE else RPC_INTERNAL, message := toString e }

/-- What answers `Execute`. -/
structure Executor where
  private mk ::
  cache : Cache
  /-- Runs an encoded action, here or elsewhere. -/
  private run : Caller → ByteArray → IO Performed
  private count : IO.Ref Nat
  /-- How many calls there are now. -/
  private calls : IO.Ref Nat

/-- The most calls at once: each has a thread, mostly to wait, and a process that cannot have another one ends. -/
def maxCalls : Nat := 5000

def Executor.new (cache : Cache) (run : Caller → ByteArray → IO Performed) : IO Executor :=
  return { cache, run, count := ← IO.mkRef 0, calls := ← IO.mkRef 0 }

/-- `Execute`, but for encoding the answer. The steps are those of the model's `execute_start` and
`execute_finish`, in the same order. -/
def Executor.execute (e : Executor) (caller : Caller) (request : ExecuteRequest) : IO Messages.Executed := do
  let c := e.cache
  let group ← c.group
  let some data ← c.blob? group request.action_digest | return missing #[request.action_digest]
  let action ← match acceptedAction data with
    | .ok action => pure action
    | .error (status, message) => return { status, message }
  if !request.skip_cache_lookup && !action.doNotCache then
    if let some result ← c.result? group request.action_digest then return { result, cached := true }
  let performed ← e.run caller data
  -- If there is no memory to keep it, or no shard to have it, then the client still has it.
  if performed.succeeded && !action.doNotCache then
    if let .error e ← (c.put (resultKey request.action_digest) performed.executed.result).toBaseIO then
      IO.eprintln s!"a result is not cached: {e}"
  return performed.executed

private def Executor.answer (e : Executor) (data : ByteArray) : IO Answer := do
  let some request := Messages.decodeExecute data
    | return .now { status := invalidArgument "malformed or unsupported request" }
  if (← e.calls.modifyGet fun n => (n, n + 1)) ≥ maxCalls then
    e.calls.modify (· - 1)
    return .now { status := resourceExhausted "too many actions run or wait" }
  let n ← e.count.modifyGet fun n => (n, n + 1)
  -- On a thread of its own, as it mostly waits, and there are few others for calls that do not.
  let caller ← Caller.new
  return .later (abandon := caller.leave) (← IO.asTask (prio := .dedicated) do
    let done ← try e.execute caller request catch error => pure (failed error)
    caller.leave
    e.calls.modify (· - 1)
    return .one (Messages.encodeOperation s!"operations/{n}" request.action_digest done))

/-- The calls of a cache that runs actions, too. -/
def Executor.service (e : Executor) : Service
  | "/build.bazel.remote.execution.v2.Execution/Execute" => some (unary e.answer)
  | "/build.bazel.remote.execution.v2.Execution/WaitExecution" =>
    some (unary fun _ => return .now { status := { code := WaitExecution, message := "no such operation" } })
  | path => e.cache.service (execution := true) path

end Execution
