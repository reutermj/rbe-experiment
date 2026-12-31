module

public import impl.Pool.Steps
public import Std.Data.HashMap
public import Std.Sync.Mutex

/-! Actions that wait, and workers that take them. Each platform has a lock of its own, so what happens on one does not
hold up another. What is decided is in `impl.Pool.Steps`, and `impl.Claims` says what is proved of that. What is here
gives it to threads, and is tested alone: that each step is taken with the lock and followed by what it says is to be
done, that whoever waits hears of it, and that a line that has nothing to do looks again once it is woken.

A line is a connection to a worker, or a thread of this process. Until it has an action it may only `take`, and then
only `finish` or `fail`. -/

public section

namespace Pool

open Steps

/-- Who waits for an action, and what it is. -/
structure Job where
  private mk ::
  action : ByteArray
  private result : IO.Promise Execution.Performed

/-- An action that has a worker. -/
structure Work where
  private mk ::
  job : Job
  /-- The names of its devices, if it said which ones it needs: with a space between those of one part, and a
  semicolon between parts. -/
  devices : String

/-- The actions and workers of one platform. -/
structure Site where
  private mk ::
  private state : Std.Mutex (State Job (BaseIO Unit))

structure _root_.Pool where
  private mk ::
  private sites : Std.Mutex (Std.HashMap String Site)

/-- The most platforms, and the longest key of one. -/
def maxPlatforms : Nat := 1000
def maxKey : Nat := 100000

/-- The longest name that a worker may give itself, in bytes. -/
def maxToken : Nat := 64

/-- The longest encoded action: without its command, it has little but platform properties. -/
def maxAction : Nat := 16384

/-- The platform without properties is always there: its actions may come before its workers. -/
def new : IO Pool := do
  return { sites := ← Std.Mutex.new <| (∅ : Std.HashMap String Site).insert "" { state := ← Std.Mutex.new {} } }

/-- Takes a step, and does what is to be done after it. All of that with the lock: a line that is woken without it may
be gone by then, and its waker be another's. -/
private def Site.step (s : Site) (act : State Job (BaseIO Unit) → α × State Job (BaseIO Unit)) : BaseIO α :=
  s.state.atomically do
    let (a, state) := act (← modifyGet fun state => (state, {}))
    let (effects, state) := state.flush
    for effect in effects do
      match effect with
      | .answer _ job performed => job.result.resolve performed
      | .wake line => line
    set state
    return a

/-- Has a worker run an encoded action, and waits for that, however long it takes for one to have room, or to come at
all: only a platform with properties that no worker ever had is refused. -/
def run (p : Pool) (caller : Execution.Caller) (action : ByteArray) : IO Execution.Performed := do
  if action.size > maxAction then return refused RPC_INVALID_ARGUMENT s!"an action of more than {maxAction} bytes"
  let some decoded := Messages.decodeAction action | return refused RPC_INVALID_ARGUMENT "malformed action"
  let wanted ← match Platform.wanted decoded.platform with
    | .ok w => pure w
    | .error e => return refused RPC_INVALID_ARGUMENT e
  let some site ← p.sites.atomically do return (← get)[wanted.key]?
    | return refused RPC_UNAVAILABLE "no worker with these platform properties has come yet"
  let job : Job := { action, result := ← IO.Promise.new }
  let left ← caller.hasLeft
  let id ← site.step (·.arrive job wanted left)
  -- At once if they have left since.
  caller.onLeaving (site.step fun s => ((), s.withdraw id))
  let some performed ← IO.wait job.result.result? | throw <| .userError "the action was dropped"
  return performed

/-- A worker, for one of its lines. -/
structure Line where
  private mk ::
  private site : Site
  private number : Nat

/-- A worker comes, or one that is there has another line. `token` is what it calls itself, unlike any other, and
unlike itself before it was lost. -/
def join (p : Pool) (token : ByteArray) (key : String) (has : String) : IO Line := do
  let items ← IO.ofExcept ((Platform.readItems has).mapError IO.userError)
  if token.size > maxToken then throw <| .userError "too long a token"
  if key.utf8ByteSize > maxKey then throw <| .userError "too long platform properties"
  let site ← p.sites.atomically do
    if let some site := (← get)[key]? then return site
    if (← get).size ≥ maxPlatforms then throw <| .userError "too many platforms"
    let site : Site := { state := ← Std.Mutex.new {} }
    modify (·.insert key site)
    return site
  return { site, number := ← IO.ofExcept ((← site.step (·.join token items)).mapError IO.userError) }

/-- Waits for an action. `wait` returns once `wake` was called, or else with `true` if the other end of the line is
gone. If it is, then so is the worker. Fails if the worker is gone, for whatever reason. -/
partial def Line.take (l : Line) (wake : BaseIO Unit) (wait : IO Bool) : IO Work := do
  let mut gone := false
  repeat
    if let some (job, devices) ← IO.ofExcept ((← l.site.step (·.look l.number wake gone)).mapError IO.userError) then
      return { job, devices }
    -- An error is taken for the other end's, too.
    gone ← try wait catch _ => pure true
  throw <| .userError "unreachable"

/-- What came of the action that the line has. Its devices are free again. -/
def Line.finish (l : Line) (performed : Execution.Performed) : BaseIO Unit :=
  l.site.step fun s => ((), s.finish l.number performed)

/-- The worker went away while it had an action, which `began` unless the worker was gone already. -/
def Line.fail (l : Line) (began : Bool) : BaseIO Unit :=
  l.site.step fun s => ((), s.fail l.number began)

/-- A worker on this machine, in this process's care: it has the devices that `has` says, and runs what comes on
threads of its own, for ever. -/
def work (p : Pool) (worker : Execution.Worker) (blobs : IO Execution.Blobs) (key has : String) : IO Unit := do
  let items ← IO.ofExcept ((Platform.readItems has).mapError IO.userError)
  for _ in Platform.deviceNames items do
    let line ← p.join "here".toUTF8 key has
    discard <| IO.asTask (prio := .dedicated) do
      repeat
        let woken ← IO.Promise.new
        let work ← line.take (woken.resolve ()) do
          discard <| IO.wait woken.result?
          return false
        let performed ← try worker.perform (← blobs) work.job.action work.devices
          catch e => pure (refused RPC_INTERNAL (toString e))
        line.finish performed

end Pool
