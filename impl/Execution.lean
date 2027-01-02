module

public import Std.Sync.SharedMutex
public import Std.Time.DateTime.Timestamp
public import impl.Cache
public import impl.Driver
public import impl.ExecutionMessages
public import impl.Files
public import impl.Inputs
public import impl.Outputs
public import impl.Platform
public import impl.Requested
public import impl.Shared
public import spec.claims.Statuses.Rules

/-! `Execute`: runs actions on this machine, as the user the server runs as. The model is `spec.model.service.Execution`. Tested, not
proved, but for how an action and its command are read (`impl.Requested`), which inputs an action has (`impl.Inputs`), what is stored of its
outputs (`impl.Outputs`), and what a client is told before the answer (`spec.claims.Progress`).

**There is no sandbox.** An action has a directory of its own, and nothing keeps it from the rest of the machine: whoever may call `Execute`
may do all that the server's user may. So the server runs actions only if told to, and then listens on this machine alone. -/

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
  /-- Shared while a file is written that can be executed, and held alone while a process starts. A new process has a copy of what we have
  open for a moment, and a file that anyone may still write to cannot be executed: "Text file busy". -/
  private starting : Std.SharedMutex Unit
  /-- What its directories begin with, unlike those that another process left behind. -/
  private name : String
  private count : IO.Ref Nat
  /-- Inputs for the next actions, unless another process in the same directory keeps some. -/
  private shared : Option Shared
  /-- What it calls itself in the results of its actions. -/
  private machine : String

/-- Whoever asked for an action. If they have left, it need not begin any more. Has to `leave` in the end, with an answer or without: what
is to run then may hold on to all of the action. -/
structure Caller where
  private mk ::
  private left : IO.Promise Unit
  /-- Takes what the queue says of how far the action is. -/
  private hear : Progress.Stage → BaseIO Unit

/-- `hear` is run, on any thread, with each stage that the queue says the action is at. -/
def Caller.new (hear : Progress.Stage → BaseIO Unit := fun _ => pure ()) : BaseIO Caller :=
  return { left := ← IO.Promise.new, hear }
/-- The queue says how far the action is: `impl.Pool` calls this, with what `spec.claims.Progress` says it hears. -/
def Caller.heard (c : Caller) (stage : Progress.Stage) : BaseIO Unit := c.hear stage
def Caller.leave (c : Caller) : BaseIO Unit := c.left.resolve ()
def Caller.hasLeft (c : Caller) : BaseIO Bool := c.left.isResolved
/-- Runs `act` when the caller leaves, if ever. -/
def Caller.onLeaving (c : Caller) (act : BaseIO Unit) : BaseIO Unit :=
  discard <| BaseIO.mapTask (fun left => if left.isSome then act else pure ()) c.left.result?

/-- One with directories below `directory`, which calls itself `machine` in its results. How many actions there are at once is up to
who calls it. -/
def Worker.new (directory : System.FilePath) (machine : String := "") : IO Worker := do
  IO.FS.createDirAll directory
  let name := (← IO.getRandomBytes 8).foldl (init := "rbe") fun s b => s!"{s}-{b}"
  let directory ← IO.FS.realPath directory
  return { directory, name, machine, shared := ← Shared.new directory Files.removeTree
           starting := ← Std.SharedMutex.new (), count := ← IO.mkRef 0 }

/-! ## The clock -/

/-- What this machine's clock says: the time of day, in nanoseconds since 1970. It can be set, also back. 0 if it cannot be read, or
says a time before 1970. -/
def clock : BaseIO UInt64 := do
  let said ← Std.Time.Timestamp.now.toBaseIO
  return Metadata.reading (said.toOption.map (·.toNanosecondsSinceUnixEpoch.toInt))

/-- Writes down what the clock says now, as one of the readings of an action. -/
private def mark (readings : IO.Ref Metadata.Readings) (write : Metadata.Readings → UInt64 → Metadata.Readings) : BaseIO Unit := do
  let time ← clock
  readings.modify (write · time)

/-! ## Inputs -/

/-- The number of the error that the operating system gave, if this is one of its errors: Lean's runtime puts it there. -/
def errno : IO.Error → Option UInt32
  | .alreadyExists _ code _ | .otherError code _ | .resourceBusy code _ | .resourceVanished code _
  | .unsupportedOperation code _ | .hardwareFault code _ | .unsatisfiedConstraints code _ | .illegalOperation code _
  | .protocolError code _ | .timeExpired code _ | .interrupted _ code _ | .noFileOrDirectory _ code _
  | .invalidArgument _ code _ | .permissionDenied _ code _ | .resourceExhausted _ code _ | .inappropriateType _ code _
  | .noSuchThing _ code _ => some code
  | .unexpectedEof | .userError _ => none

/-- All inputs below a root, or the blobs that are missing. -/
def inputsOrMissing (blobs : Blobs) (root : Digest) : Try (Except (Array Digest) (Array Input)) := do
  let found ← (inputs blobs.get blobs.get Size.fits root : IO Found)
  if !found.missing.isEmpty then return .error found.missing
  match found.refused with
  | none => return .ok found.inputs
  | some .malformed => throw (RPC_INVALID_ARGUMENT, "an input directory is malformed")
  | some .largeDirectory =>
    throw (RPC_INVALID_ARGUMENT, s!"the size of an input directory, by its digest, is not between 0 and {maxDirectory} bytes")
  | some .tooMany => throw (RPC_INVALID_ARGUMENT, s!"more than {MAX_INPUT_DIRECTORIES} input directories")
  | some .tooLarge => throw (RPC_INVALID_ARGUMENT, "too many or too large inputs")

/-- Writes a new file. It is closed when this returns. -/
@[noinline] private def writeNew (path : System.FilePath) (data : ByteArray) : IO Unit := do
  let file ← IO.FS.Handle.mk path .writeNew
  file.write data
  file.flush

/-- Makes an input below `root`. That fails if there is something already, a link for one: so nothing is made outside of `root`, whatever a
client says.

A file that this machine has already is linked to that, and not copied: most actions have the same compiler and headers. See `impl.Shared`
for what that means. -/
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
  /-- It was told to stop before its time was over. -/
  | stopped
  | wroteTooMuch
  /-- It ended, but something that it left running goes on writing to its output. -/
  | neverQuiet

/-- Waits for a process until `deadline`, in milliseconds. It looks after 1 ms, and then ever more rarely, so that it notices the end at
most a tenth of the time or 10 ms late. -/
private partial def waitUntil {cfg} (child : IO.Process.Child cfg) (logs : List Log) (start deadline : Nat)
    (stopped : BaseIO Bool) : IO End := do
  if let some code ← child.tryWait then return .exited code
  let now ← IO.monoMsNow
  if now ≥ deadline then return .timedOut
  if ← stopped then return .stopped
  if ← logs.anyM (·.tooLarge.get) then return .wroteTooMuch
  IO.sleep (min (min 10 (1 + (now - start) / 10)) (deadline - now)).toUInt32
  waitUntil child logs start deadline stopped

/-- For how long nothing more may come from a process that has ended, in milliseconds, before we take what it wrote for complete. A process
that left our group may still hold the pipe, for ever. -/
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

/-- Runs a command to its end, or for at most `timeout` milliseconds, or until it is `stopped`, which is as if the time were over. Then ends
whatever it started and left running, unless that has left its process group. -/
private def Worker.run (w : Worker) (args : IO.Process.SpawnArgs) (timeout : Nat) (stopped : BaseIO Bool) :
    Try (End × ByteArray × ByteArray) := do
  let args := { args with stdin := .null, stdout := .piped, stderr := .piped, setsid := true }
  let child ← match ← (w.starting.atomically (IO.Process.spawn args) : IO _).toBaseIO with
    | .ok child => pure child
    | .error e => throw ((Statuses.notStarted (errno e)).status, s!"cannot run {args.cmd}: {e}")
  let start ← IO.monoMsNow
  let stdout ← Log.start child.stdout
  let stderr ← Log.start child.stderr
  let ended : Except IO.Error End ← (waitUntil child [stdout, stderr] start (start + timeout) stopped).toBaseIO
  try child.kill catch _ => pure () -- which finds nobody, most of the time
  let now ← IO.monoMsNow
  let out ← stdout.finish (now + allOutput) 0 now
  let err ← stderr.finish (now + allOutput) 0 now
  let ended ← (IO.ofExcept ended : IO End)
  match ended, out, err with
  | _, some out, some err => return (ended, out, err)
  | .timedOut, _, _ => return (.timedOut, out.getD .empty, err.getD .empty)
  | .stopped, _, _ => return (.stopped, out.getD .empty, err.getD .empty)
  -- Also if it ended by itself: what is missing from its output must not look like success.
  | _, _, _ =>
    let tooMuch ← [stdout, stderr].anyM (·.tooLarge.get)
    return (if tooMuch then .wroteTooMuch else .neverQuiet, .empty, .empty)

/-! ## Outputs -/

/-- The files of this machine, and the storage for them. -/
private def Blobs.disk (blobs : Blobs) : Disk IO System.FilePath where
  look path := do
    let data ← match ← path.symlinkMetadata.toBaseIO with
      | .ok data => pure data
      -- The second one is for a path below something that is no directory.
      | .error (.noFileOrDirectory ..) | .error (.inappropriateType ..) => return .nothing
      | .error e => throw e
    match data.type with
    | .file => return .file data.byteSize (← Files.isExecutable path)
    | .symlink => return .symlink (← Files.readLink path)
    | .dir => return .directory
    | .other => return .other
  read path := IO.FS.readBinFile path
  entries path := return (← path.readDir).toList.map fun entry => (entry.fileName, entry.path)
  put := blobs.put

/-! ## The call -/

/-- Whether a path is relative and stays below where it starts. The empty one does. -/
def isBelow (path : String) : Bool := path.isEmpty || (path.splitOn "/").all Messages.isName

/-- Variables that a command has unless it sets them itself. -/
private def defaults (tmp : System.FilePath) : Array (String × Option String) :=
  #[("PATH", some "/usr/local/bin:/usr/bin:/bin"), ("TMPDIR", some tmp.toString)]

/-- Runs a command in `directory`, which is new, empty and its own, and stores what it leaves. Whether it ran to its end, or its time was
over, which is `false`; nothing if it was stopped. -/
private def Worker.runIn (w : Worker) (blobs : Blobs) (directory : System.FilePath) (command : Messages.Command)
    (inputs : Array Input) (timeout : Nat) (devices : String) (more : Array (String × String))
    (stopped : BaseIO Bool) (readings : IO.Ref Metadata.Readings) : Try (Metadata.Finished × Messages.Outputs) := do
  -- An action can do without, such as if someone removed what is kept.
  if let some shared := w.shared then discard <| shared.makeRoom.toBaseIO
  let root := directory / "root"
  let tmp := directory / "tmp"
  IO.FS.createDir root
  IO.FS.createDir tmp
  for input in inputs do
    if let .error e ← (w.make root input).toBaseIO then
      throw ((Statuses.notMade (errno e)).status, s!"cannot set up the inputs: {e}")
  let cwd := if command.workingDirectory.isEmpty then root else root / command.workingDirectory
  if !(← cwd.isDir) then throw (RPC_INVALID_ARGUMENT, "the working directory is not among the inputs")
  for path in command.outputPaths do
    if let some parent := (cwd / path).parent then IO.FS.createDirAll parent
  mark readings ({ · with fetchEnd := · })
  mark readings ({ · with executionStart := · })
  let (ended, stdout, stderr) ← w.run (timeout := timeout) (stopped := stopped) {
    cmd := command.arguments[0]!, args := command.arguments.extract 1, cwd
    env := defaults tmp ++ (if devices.isEmpty then #[] else #[("RBE_DEVICES", some devices)])
      ++ more.map (fun (name, value) => (name, some value))
      ++ command.environment.map fun (name, value) => (name, some value), inheritEnv := false }
  mark readings ({ · with executionEnd := · })
  mark readings ({ · with uploadStart := · })
  let log (name : String) (data : ByteArray) : Try (Option Digest) := do
    if data.isEmpty then return none else return some (← store blobs.disk name data)
  let logs : Messages.Outputs := { stdout := ← log "standard output" stdout, stderr := ← log "standard error" stderr }
  let left ← match ended with
    | .wroteTooMuch => pure (.wroteTooMuch, logs)
    | .neverQuiet => pure (.neverQuiet, logs)
    | .timedOut => pure (.timedOut, logs)
    | .stopped => pure (.stopped, logs)
    | .exited code =>
      let places := command.outputPaths.toList.map fun path => (path, if path.isEmpty then cwd else cwd / path)
      pure (.exited, ← storeOutputs blobs.disk places { logs with exitCode := code })
  mark readings ({ · with uploadEnd := · })
  return left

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
  /-- Which worker ran the command, and what its clock said meanwhile, if the command exited or was stopped. The result does not
  have that: `Executor.execute` puts it there, by `Metadata.made`. -/
  ran : Option Metadata.Ran := none
deriving Inhabited

/-- What comes of an action whose run is given up: a status and why, no result, and nothing to cache. -/
def Performed.gaveUp (status : rpc_code) (message : String) : Performed := { executed := { status, message } }

/-- What `Metadata.made` is asked about. -/
def Performed.handed (p : Performed) : Metadata.Handed :=
  { own := Messages.saysItself p.executed.result, ran := p.ran }

/-- The most an action may run, in milliseconds. -/
private def limit : Int := MAX_TIMEOUT_SECONDS.toInt * 1000

/-- What an action is told that was stopped when its time was over, after so many milliseconds: in seconds, and whose limit it was,
the action's `own` or the server's. -/
def stoppedAfter (ms : Nat) (own : Bool) : String :=
  let seconds := if ms % 1000 == 0 then s!"{ms / 1000}" else s!"{ms / 1000}.{(toString (1000 + ms % 1000)).drop 1}"
  s!"stopped after {seconds} s, {if own then "the timeout of the action" else "the most that an action without a timeout runs here"}"

/-- An action that may run: what the model's `Execution.start` asks of one before the cache. -/
private def acceptedAction (data : ByteArray) : Except (rpc_code × String) Messages.Action := do
  let some action := Messages.decodeAction data | throw (RPC_INVALID_ARGUMENT, "malformed action")
  if let .error e := Platform.wanted action.platform then throw (RPC_INVALID_ARGUMENT, e)
  let timeout := action.timeout.getD limit
  if timeout < 0 || timeout > limit then
    throw (RPC_INVALID_ARGUMENT,
      s!"the timeout of the action is not between 0 and {MAX_TIMEOUT_SECONDS} seconds, the most that one may run here")
  return action

/-- Runs an encoded action, whatever is cached: the second half of the model's `Execution.start`, and the run. The command finds `devices`
in a variable, `RBE_DEVICES`, unless there is nothing in it, and `env`, which is what `impl.Pool` says of the machines of an action that
runs on several. Once `stopped` says so, the command is ended, and the action was `RPC_ABORTED`. -/
def Worker.perform (w : Worker) (blobs : Blobs) (data : ByteArray) (devices : String := "")
    (env : Array (String × String) := #[]) (stopped : BaseIO Bool := pure false) : IO Performed := do
  let readings ← IO.mkRef ({ workerStart := ← clock } : Metadata.Readings)
  let result : Except (rpc_code × String) Performed ← ExceptT.run <| show Try Performed from do
    let action ← liftExcept (acceptedAction data)
    mark readings ({ · with fetchStart := · })
    let command ← match ← (readCommand blobs.get action.command : IO _) with
      | .error refused => return { executed := refused }
      | .ok command => pure command
    let some command := Messages.decodeCommand command | throw (RPC_INVALID_ARGUMENT, "malformed command")
    if !command.platform.isEmpty && action.platform.isEmpty then
      throw (RPC_INVALID_ARGUMENT, "platform properties only in the command, and not in the action")
    if command.arguments.isEmpty then throw (RPC_INVALID_ARGUMENT, "a command without arguments")
    if !isBelow command.workingDirectory || !command.outputPaths.all isBelow then
      throw (RPC_INVALID_ARGUMENT, "a working directory or output path that is not below the input root")
    let inputs ← match ← inputsOrMissing blobs action.inputRoot with
      | .error digests => return { executed := missing digests }
      | .ok inputs => pure inputs
    let timeout := action.timeout.getD limit
    let (finished, outputs) ← w.withDirectory (w.runIn blobs · command inputs timeout.toNat devices env stopped readings)
    mark readings ({ · with workerCompleted := · })
    let result := Messages.encodeActionResult outputs
    -- Whether it tells of the run is `Metadata.Finished.tells`: of a command that exited or was stopped.
    let read ← readings.get
    let ran := if finished.tells then some { worker := w.machine, readings := read } else none
    -- What it ends with is `Metadata.Finished.status`, and why is for people. Only a command that exited or was stopped has
    -- a result.
    let message := match finished with
      | .wroteTooMuch => s!"the command wrote more than {maxLog / 1048576} MiB to its output"
      | .neverQuiet => "something that the command left running goes on writing to its output"
      | .stopped => "stopped, as the action cannot go on"
      | .timedOut => stoppedAfter timeout.toNat action.timeout.isSome
      | .exited => ""
    return { executed := { result := if finished.tells then result else .empty, status := finished.status, message }
             succeeded := finished == .exited && outputs.exitCode == 0, ran }
  match result with
  | .ok performed => return performed
  | .error (status, message) => return .gaveUp status message
where
  liftExcept {α} (e : Except (rpc_code × String) α) : Try α := ExceptT.mk (pure e)

/-- What to answer after an error: if the storage cannot be reached, the client may ask again. -/
def failed (e : IO.Error) : Messages.Executed :=
  { status := if Shards.isUnreachable e then RPC_UNAVAILABLE else RPC_INTERNAL, message := toString e }

/-- What answers `Execute`. -/
structure Executor where
  private mk ::
  cache : Cache
  /-- Runs an encoded action, here or elsewhere, given what it says of where it is to run. -/
  private run : Caller → ByteArray → Option Affinity.Said → IO Performed
  /-- Takes a line for the log. -/
  private note : String → IO Unit
  private count : IO.Ref Nat
  /-- How many calls there are now. -/
  private calls : IO.Ref Nat

/-- The most calls at once: each has a thread, mostly to wait, and a process that cannot have another one ends. -/
def maxCalls : Nat := 5000

def Executor.new (cache : Cache) (run : Caller → ByteArray → Option Affinity.Said → IO Performed)
    (note : String → IO Unit := fun _ => pure ()) : IO Executor :=
  return { cache, run, note, count := ← IO.mkRef 0, calls := ← IO.mkRef 0 }

/-- `Execute`, but for encoding the answer. The steps are those of the model's `Execution.start` and `Execution.finish`, in the same order,
but that an action or a command that is too large is refused before it is looked for (`impl.Requested`): the model has no such limit.
Nor has it keys of actions that share a setup: what an action says of that is read once nothing is cached for it.

A cached result has room in `room`. What is given beside the answer is to be run once that is sent, and frees it. An action that runs has
no such room: it may run for hours. The thread may wait for room, and then for the action, so no others may need it. -/
def Executor.execute (e : Executor) (room : Room) (caller : Caller) (request : ExecuteRequest) :
    IO (Messages.Executed × BaseIO Unit) := do
  let alone (done : Messages.Executed) : Messages.Executed × BaseIO Unit := (done, pure ())
  let c := e.cache
  let group ← c.group
  let data ← match ← readAction (c.blob? group) request.action_digest with
    | .error refused => return alone refused
    | .ok data => pure data
  let action ← match acceptedAction data with
    | .ok action => pure action
    | .error (status, message) => return alone { status, message }
  if !request.skip_cache_lookup && !action.doNotCache then
    match ← c.cachedResult room request.action_digest caller.onLeaving with
    | .found result sent => return ({ result, cached := true }, sent)
    | .nothing => pure ()
    | .noRoom => e.note "no room for the cached result of an action: it runs"
  -- Which actions it shares a setup with, by the blobs that are there now: `Affinity.read` decides it, and who is refused.
  -- Nothing is read for a caller who has left, nor looked up: the pool does not run the action then.
  let read ← Affinity.read (c.blob? group) (monadLift caller.hasLeft) action
  e.note (Affinity.logged read)
  let said ← match read with
    | .ok said => pure said
    | .error message => return alone { status := Affinity.refusedWith, message }
  let queued ← clock
  let performed ← e.run caller data said
  -- What the result says of its run, and whether the worker is believed at all, is `Metadata.made`'s to say. It says it
  -- before the result is stored or answered: so what is cached says the same of this run to whoever gets it later.
  let result ← match Metadata.made queued performed.handed with
    | .refused => return alone { status := RPC_INTERNAL, message := "a worker's result says something of its run by itself" }
    | .bare => pure performed.executed.result
    | .stamped ran => pure (Messages.withMetadata performed.executed.result ran)
  -- If there is no memory to keep it, or no shard to have it, then the client still has it.
  if performed.succeeded && !action.doNotCache then
    if let .error e ← (c.put (resultKey request.action_digest) result).toBaseIO then
      IO.eprintln s!"a result is not cached: {e}"
  return alone { performed.executed with result }

/-- What one call of `Execute` tells its client before the answer: how far the action is. `Progress` decides what is told, and each
of its steps is taken with a lock (`impl.Driver`). Nothing is kept of what was heard but how far it is. -/
structure Telling where
  private mk ::
  private state : Driver Progress.State
  /-- Wakes the connection's thread, once there is one that listens. -/
  private wake : IO.Ref (BaseIO Unit)
  /-- The name of the operation, and its action. -/
  private name : String
  private action : Digest

def Telling.new (name : String) (action : Digest) : BaseIO Telling :=
  return { state := ← Driver.new {}, wake := ← IO.mkRef (pure ()), name, action }

/-- Takes a step, and gives the stage that the client is to be told now, if any. -/
private def Telling.step (t : Telling) (event : Progress.Event) : BaseIO (Option Progress.Stage) :=
  t.state.step (fun s => ((s.step event).2, ([] : List Unit), (s.step event).1)) fun _ => pure ()

/-- The queue says how far the action is. The connection's thread is woken, to look whether that is something to tell. -/
def Telling.heard (t : Telling) (stage : Progress.Stage) : BaseIO Unit := do
  discard <| t.step (.heard stage)
  (← t.wake.get)

/-- The answer is there, or whoever asked has left. -/
def Telling.answered (t : Telling) : BaseIO Unit := discard <| t.step .answered
def Telling.left (t : Telling) : BaseIO Unit := discard <| t.step .left

/-- The message to send now, if any: the connection's thread looks. -/
def Telling.take (t : Telling) : BaseIO (Array Bytes) := do
  let some stage ← t.step .look | return #[]
  let message := Messages.encodeProgress t.name t.action stage
  return #[.ofByteArray (messageHeader message.size ++ message)]

def Telling.early (t : Telling) : Early := { take := t.take, listen := t.wake.set }

/-- Answers a call, and hands `tell` what tells its client of the action meanwhile, if the action is looked at. -/
private def Executor.answer (e : Executor) (room : Room) (tell : Telling → BaseIO Unit) (data : ByteArray) : IO Answer := do
  let some request := Messages.decodeExecute data
    | return .now { status := invalidArgument Messages.notServed }
  if (← e.calls.modifyGet fun n => (n, n + 1)) ≥ maxCalls then
    e.calls.modify (· - 1)
    return .now { status := resourceExhausted "too many actions run or wait" }
  let n ← e.count.modifyGet fun n => (n, n + 1)
  let name := s!"operations/{n}"
  let telling ← Telling.new name request.action_digest
  tell telling
  -- On a thread of its own, as it mostly waits, and there are few others for calls that do not.
  let caller ← Caller.new telling.heard
  return .later (abandon := do telling.left; caller.leave) (← IO.asTask (prio := .dedicated) do
    let (done, free) ← try e.execute room caller request catch error => pure (failed error, pure ())
    -- From here on the client is told nothing but the answer.
    telling.answered
    caller.leave
    e.calls.modify (· - 1)
    -- The call itself is `OK` whatever came of the action: the log has what the message says.
    return { Reply.one (Messages.encodeOperation name request.action_digest done) with
      told := some { code := done.status, message := done.message }, done := some free })

/-- A call of `Execute`: its client is told how far the action is while it waits for the answer. -/
private def Executor.call (e : Executor) (room : Room) : IO Handler := do
  let telling : IO.Ref (Option Telling) ← IO.mkRef none
  return { ← unary (e.answer room fun made => telling.set (some made)) with early := return (← telling.get).map (·.early) }

/-- The calls of a cache that runs actions, too, with the room for those that need much memory. -/
def Executor.service (e : Executor) (room : Room) : Service
  | "/build.bazel.remote.execution.v2.Execution/Execute" => some (e.call room)
  | "/build.bazel.remote.execution.v2.Execution/WaitExecution" =>
    some (unary fun _ => return .now { status := { code := WaitExecution, message := "no such operation" } })
  | path => e.cache.service room (execution := true) path

end Execution
