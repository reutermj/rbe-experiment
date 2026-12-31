module

public import impl.Execution
public import impl.Platform
public import impl.Schedule
public import model.cluster.Execution
public import Init.Data.Queue
public import Std.Sync.Mutex

/-! Actions that wait, and workers that take them. Each platform has a queue with a lock of its own, so what
happens on one does not hold up another. `impl.Schedule` decides which action goes where, and `impl.Claims` says what
is proved of that. What is here, giving the actions to threads, is tested alone.

A worker takes one action at a time on each of its lines: a connection, or a thread of this process. It has as many
lines as devices, so there is one for every action, as each has a device at least. -/

public section

namespace Pool

structure Job where
  private mk ::
  action : ByteArray
  private wanted : Platform.Wanted
  /-- How many workers have gone away while they had it. -/
  private lost : Nat := 0
  private caller : Execution.Caller
  /-- Its number in the queue, while it waits there. It gets another one if its worker is lost. -/
  private number : IO.Ref (Option Nat)
  private result : IO.Promise Execution.Performed

/-- An action that has a worker. -/
structure Work where
  private mk ::
  job : Job
  private number : Nat
  /-- The names of its devices, if it said which ones it needs: with a space between those of one part, and a
  semicolon between parts. -/
  devices : String

/-- A line that has nothing to do. -/
private structure Idle where
  /-- Where it finds its next action. -/
  slot : IO.Ref (Option Work)
  wake : BaseIO Unit

private structure Member where
  /-- What the worker calls itself. -/
  token : ByteArray
  devices : Array String
  /-- What it is to run, once it has a line for that. -/
  inbox : Std.Queue Work := ∅
  idle : List Idle := []

private structure State where
  queue : Schedule.Queue := {}
  names : Platform.Names := {}
  /-- What the last workers that were lost called themselves. None of their lines may come any more: another one may
  still run something, on devices that would be given out again. -/
  gone : List ByteArray := []
  /-- Those that wait, by number. -/
  waiting : Std.HashMap Nat Job := ∅
  members : Std.HashMap Nat Member := ∅

/-- The actions and workers of one platform. -/
structure Site where
  private mk ::
  private state : Std.Mutex State

structure _root_.Pool where
  private mk ::
  private sites : Std.Mutex (Std.HashMap String Site)

/-- The most different requests that may wait on one platform: each takes time whenever something starts. -/
def maxDifferent : Nat := 200

/-- The most platforms, and the longest key of one. -/
def maxPlatforms : Nat := 1000
def maxKey : Nat := 100000

/-- The longest name that a worker may give itself, in bytes. -/
def maxToken : Nat := 64

/-- The longest encoded action: without its command, it has little but platform properties. -/
def maxAction : Nat := 16384

/-- How many workers that were lost are remembered. -/
private def maxGone : Nat := 1000

/-- The platform without properties is always there: its actions may come before its workers. -/
def new : IO Pool := do
  return { sites := ← Std.Mutex.new <| (∅ : Std.HashMap String Site).insert "" { state := ← Std.Mutex.new {} } }

/-- Only with the lock. -/
private abbrev Locked := StateT State BaseIO

private def Site.locked (s : Site) (act : Locked α) : BaseIO α :=
  s.state.atomically do
    let (a, state) ← act.run (← modifyGet fun state => (state, {}))
    set state
    return a

/-- The names of the devices that each part has. -/
private def deviceList (names : Array String) (start : Schedule.Start) : String :=
  ";".intercalate <| (List.range start.request.n_parts.toNat).map fun part =>
    " ".intercalate <| (List.range names.size).filterMap fun d =>
      if start.gets[d]! == (part + 1).toUInt32 then names[d]? else none

/-- Has all actions start that can. -/
private def start : Locked Unit := do
  let (queue, starts) := (← get).queue.start
  modify fun s => { s with queue }
  for start in starts.reverse do
    let s ← get
    let (some job, some member) := (s.waiting[start.action]?, s.members[start.worker.id]?) | continue
    job.number.set none
    let work := { job, number := start.action, devices := if job.wanted.says then deviceList member.devices start else "" }
    let member ← match member.idle with
      | [] => pure { member with inbox := member.inbox.enqueue work }
      | line :: idle => do
        line.slot.set (some work)
        line.wake
        pure { member with idle }
    set { s with waiting := s.waiting.erase start.action, members := s.members.insert start.worker.id member }

private def refused (status : rpc_code) (message : String) : Execution.Performed := { executed := { status, message } }

private def abandoned : Execution.Performed := refused RPC_INTERNAL "nobody waits for this any more"

/-- The most names of kinds and types that there may be for an action to add one: the others are for workers, however
much is asked for before they come. -/
private def maxAskedNames : Nat := Platform.maxNames / 2

/-- Uses names, and forgets those that nobody uses any more if there are too many: an action may add some only up to
`most`. The new ones come back, and are not set. -/
private def named (act : StateT Platform.Names (Except String) α) (most : Nat := Platform.maxNames) :
    Locked (Except String (α × Platform.Names)) := do
  let run (names : Platform.Names) := do
    let (a, all) ← act.run names
    if all.numbers.size > max most names.numbers.size then throw "too many names of kinds and types are asked for"
    return (a, all)
  let s ← get
  if let .ok r := run s.names then return .ok r
  let names := s.names.only <| s.queue.workers.flatMap (fun w => w.shape.kinds.toList ++ w.shape.types.toList) ++
    s.queue.lines.flatMap fun l => l.request.within :: l.request.parts.toList.flatMap fun p =>
      p.type :: p.demands.toList.map (·.kind)
  set { s with names }
  return run names

/-- Has a job wait, or says why it cannot: also if nobody waits for it any more. One that had a worker already may
`always` wait. It is then the youngest: it does not get its place in the queue back. -/
private def arrive (job : Job) (always : Bool := false) : Locked (Option Execution.Performed) := do
  -- Whoever leaves after this withdraws the job, once we no longer have the lock.
  if ← job.caller.hasLeft then return some abandoned
  let (request, names) ← match ← named job.wanted.asked.request (if always then Platform.maxNames else maxAskedNames) with
    | .ok r => pure r
    | .error e => return some (refused RPC_RESOURCE_EXHAUSTED e)
  let s ← get
  if !always then
    if !s.queue.lines.any (·.request == request) then
      if !s.queue.accepts request then
        return some (refused RPC_INVALID_ARGUMENT "no worker has the devices that this asks for, even with nothing else to do")
      if s.queue.lines.length ≥ maxDifferent then
        return some (refused RPC_RESOURCE_EXHAUSTED "too many different requests for devices wait for a worker")
  let number := s.queue.nextAction
  job.number.set (some number)
  set { s with names, queue := s.queue.arrive request, waiting := s.waiting.insert number job }
  return none

/-- Has an action that waits not run at all. One that was given to a worker does, even if the worker has not begun: its
result is cached, for the next who asks. -/
private def withdraw (job : Job) : Locked Unit := do
  let some number ← job.number.get | return
  job.number.set none
  modify fun s => { s with queue := s.queue.leave number, waiting := s.waiting.erase number }
  job.result.resolve abandoned
  start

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
  let job : Job := { action, wanted, caller, number := ← IO.mkRef none, result := ← IO.Promise.new }
  if let some no ← site.locked do
      let no ← arrive job
      if no.isNone then start
      return no then return no
  caller.onLeaving (site.locked (withdraw job))
  let some performed ← IO.wait job.result.result? | throw <| .userError "the action was dropped"
  return performed

/-- A worker, for one of its lines. -/
structure Line where
  private mk ::
  private site : Site
  private worker : Nat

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
  let joined ← site.locked do
    if let some (worker, _) := (← get).members.toList.find? (·.2.token == token) then return Except.ok worker
    if (← get).gone.contains token then return .error "it was taken for gone, and has to come back as another one"
    match ← named (Platform.shapeOf items) with
    | .error e => return .error e
    | .ok (shape, names) =>
      let s ← get
      if !shape_valid shape || shape.n_devices == 0 then return .error "a worker without devices"
      let worker := s.queue.nextWorker
      set { s with names, queue := s.queue.join shape
                   members := s.members.insert worker { token, devices := Platform.deviceNames items } }
      start
      return .ok worker
  return { site, worker := ← IO.ofExcept (joined.mapError IO.userError) }

/-- The worker is gone, with all its lines. What it had runs again elsewhere, but for what other lines still have:
those say so themselves, or finish. -/
private def lose (worker : Nat) : Locked Unit := do
  let s ← get
  let some member := s.members[worker]? | return
  set { s with
    queue := s.queue.lose worker, members := s.members.erase worker, gone := (member.token :: s.gone).take maxGone }
  for work in member.inbox.toArray do
    if let some no ← arrive work.job (always := true) then work.job.result.resolve no
  for line in member.idle do line.wake
  start

/-- Waits for an action. `wait` returns once `wake` was called, or else with `true` if the other end of the line is
gone. If it is, then so is the worker. Fails if the worker is gone, for whatever reason. -/
partial def Line.take (l : Line) (wake : BaseIO Unit) (wait : IO Bool) : IO Work := do
  let slot ← IO.mkRef none
  let look : Locked (Except String (Option Work)) := do
    if let some work ← slot.get then return .ok (some work)
    let some member := (← get).members[l.worker]? | return .error "the worker is gone"
    let change (member : Member) : Locked Unit := modify fun s => { s with members := s.members.insert l.worker member }
    if let some (work, inbox) := member.inbox.dequeue? then
      change { member with inbox }
      return .ok (some work)
    change { member with idle := { slot, wake } :: member.idle }
    return .ok none
  if let some work ← IO.ofExcept ((← l.site.locked look).mapError IO.userError) then return work
  repeat
    -- An error is taken for the other end's, too.
    let gone ← try wait catch _ => pure true
    let found ← l.site.locked do
      if let some work ← slot.get then return Except.ok (some work)
      if !(← get).members.contains l.worker then return .error "the worker is gone"
      -- With the same lock, so that nothing is given to a line that is not there any more.
      if gone then lose l.worker; return .error "it went away, or spoke out of turn"
      return .ok none
    if let some work ← IO.ofExcept (found.mapError IO.userError) then return work
  throw <| .userError "unreachable"

/-- What came of an action. Its devices are free again. -/
def Line.finish (l : Line) (work : Work) (performed : Execution.Performed) : BaseIO Unit := do
  l.site.locked do
    modify fun s => { s with queue := s.queue.leave work.number }
    start
  work.job.result.resolve performed

/-- The worker went away while it had an action, which `began` unless the worker was gone already. -/
def Line.fail (l : Line) (work : Work) (began : Bool) : BaseIO Unit := l.site.locked do
  lose l.worker
  let lost := work.job.lost + if began then 1 else 0
  if lost ≥ MAX_LOST_WORKERS.toNat then
    work.job.result.resolve (refused RPC_INTERNAL s!"{lost} workers went away while they ran this")
  else if let some no ← arrive { work.job with lost } (always := true) then work.job.result.resolve no
  else start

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
        line.finish work performed

end Pool
