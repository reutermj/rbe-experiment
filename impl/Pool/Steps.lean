module

public import Std.Data.TreeMap
public import impl.Execution
public import impl.Platform
public import impl.Schedule
public import impl.Strikes
public import spec.model.cluster.Execution

/-! What the actions and workers of one platform do, as steps from one `State` to the next. `impl.Pool` takes each with a lock held, and
does what is in `out` before it lets go: so whatever its threads do is some steps, one after the other, and `spec.claims.Claims` says what
is proved of any such.

A worker takes one action at a time on each of its lines. Actions are given to lines that have nothing to do, or wait in the worker's inbox
for one: a worker has to have as many lines as devices for all of its actions to run at once. -/

@[expose] public section

namespace Pool.Steps

/-- An action that has no answer yet. `J` is what the threads know it by. -/
structure Job (J : Type) where
  to : J
  wanted : Platform.Wanted
  /-- What it asks for, with the numbers of `State.names`. -/
  request : device_request
  /-- How many workers have gone away while they ran it. -/
  lost : Nat := 0
  /-- Whether whoever asked for it has left. -/
  unwanted : Bool := false
  /-- Its number in the queue, while it waits there. It gets another one if its worker is lost. -/
  number : Option Nat := none

/-- An action that has a worker. -/
structure Work where
  job : Nat
  start : Schedule.Start

/-- A worker that is there. `W` is how to wake a line. -/
structure Member (W : Type) where
  /-- What it calls itself. -/
  token : ByteArray
  /-- The names of its devices. -/
  devices : Array String
  /-- What it is to run, once it has a line for that. -/
  inbox : List Work := []
  /-- The lines that have nothing to do. -/
  idle : List (Nat × W) := []

structure Line where
  worker : Nat
  /-- The names of the worker's devices, also once it is lost. -/
  devices : Array String
  work : Option Work := none

/-- What is to be done after a step. -/
inductive Effect (J W : Type) where
  | answer (job : Nat) (to : J) (performed : Execution.Performed)
  /-- The line has an action now, or its worker is lost. -/
  | wake (line : W)

structure State (J W : Type) where
  queue : Schedule.Queue := {}
  names : Platform.Names := {}
  /-- What the last workers that were lost called themselves. None of their lines may come any more: another one may still run something, on
  devices that would be given out again. -/
  gone : List ByteArray := []
  jobs : Std.TreeMap Nat (Job J) := ∅
  /-- The jobs that wait, by their number in the queue. -/
  waiting : Std.TreeMap Nat Nat := ∅
  /-- By their number in the queue. -/
  members : Std.TreeMap Nat (Member W) := ∅
  lines : Std.TreeMap Nat Line := ∅
  nextJob : Nat := 0
  nextLine : Nat := 0
  /-- What is to be done, the last first. -/
  out : List (Effect J W) := []

/-- The most different requests that may wait on one platform: each takes time whenever something starts. An action for several machines is
one for each machine that it waits for (`impl.Pool`), and there are up to `Nodes.maxNodes`. -/
def maxDifferent : Nat := 600

/-- How many workers that were lost are remembered. -/
def maxGone : Nat := 1000

/-- The most names of kinds and types that there may be for an action to add one: the others are for workers, however much is asked for
before they come. -/
def maxAskedNames : Nat := Platform.maxNames / 2

def refused (status : rpc_code) (message : String) : Execution.Performed := { executed := { status, message } }

def abandoned : Execution.Performed := refused RPC_INTERNAL "nobody waits for this any more"

def tooManyLost (lost : Nat) : Execution.Performed :=
  { refused RPC_INTERNAL s!"{lost} workers went away while they ran this" with workersWent := true }

/-- How a run on a single worker ended, as far as `impl.Strikes` goes. -/
def endedWith (p : Execution.Performed) : Strikes.Ended := if p.workersWent then .workerWentTooOften else .otherwise

/-- What an action is told that is not run, as machines went away under it too often, and one whose machines are not there. -/
def notAgain : Execution.Performed :=
  refused RPC_INTERNAL s!"not run: machines went away while they ran this action, {Strikes.most} times or more, the last less than \
    {Strikes.window / 60000} minutes ago"

def noMachines : Execution.Performed :=
  refused RPC_UNAVAILABLE "there are not the machines that this asks for"

def machineLost : Execution.Performed :=
  refused RPC_UNAVAILABLE "a machine of this action went away, or it did not get all of its machines"

/-- What an action is told if its platform has no worker now: one may come, and nothing tells that from one that never will. -/
def noWorkers : Execution.Performed := refused RPC_UNAVAILABLE "no worker is there for these platform properties"

def fitsNowhere : Execution.Performed :=
  refused RPC_INVALID_ARGUMENT "no worker has the devices that this asks for, even with nothing else to do"

def tooManyDifferent : Execution.Performed :=
  refused RPC_RESOURCE_EXHAUSTED "too many different requests for devices wait for a worker"

variable {J W : Type}

/-! ## Parts of steps -/

/-- The job is done with, unless it was already. -/
def State.answer (s : State J W) (id : Nat) (performed : Execution.Performed) : State J W :=
  match s.jobs[id]? with
  | none => s
  | some job => { s with jobs := s.jobs.erase id, out := .answer id job.to performed :: s.out }

/-- Has its worker have an action that starts. -/
def State.give (s : State J W) (start : Schedule.Start) : State J W :=
  match s.waiting[start.action]?, s.members[start.worker.id]? with
  | some id, some member =>
    let s := { s with waiting := s.waiting.erase start.action, jobs := s.jobs.modify id ({ · with number := none }) }
    let work := { job := id, start }
    match member.idle with
    | [] => { s with members := s.members.insert start.worker.id { member with inbox := member.inbox ++ [work] } }
    | (line, wake) :: idle => { s with
        members := s.members.insert start.worker.id { member with idle }
        lines := s.lines.insert line { worker := start.worker.id, devices := member.devices, work := some work }
        out := .wake wake :: s.out }
  | _, _ => s

/-- Has all actions start that can. -/
def State.start (s : State J W) : State J W :=
  let (queue, starts) := s.queue.start
  starts.reverse.foldl .give { s with queue }

/-- Uses names, and forgets those that nobody uses any more if there are too many: an action may add some only up to `most`. The new ones
come back, and are not set. -/
def State.named (s : State J W) (act : StateT Platform.Names (Except String) α) (most : Nat := Platform.maxNames) :
    Except String (α × Platform.Names) :=
  let run (names : Platform.Names) := do
    let (a, all) ← act.run names
    if all.numbers.size > max most names.numbers.size then throw "too many names of kinds and types are asked for"
    return (a, all)
  match run s.names with
  | .ok r => .ok r
  | .error _ => run <| s.names.only <|
    s.queue.workers.flatMap (Platform.numbersOfShape ·.shape) ++
      s.jobs.toList.flatMap (Platform.numbersOfRequest ·.2.request)

/-- Has a job wait that has no worker, or answers why it is not to. It is the youngest then, also if it had a worker already: it does not
get its place in the queue back. -/
def State.enter (s : State J W) (id : Nat) : State J W :=
  match s.jobs[id]? with
  | none => s
  | some job =>
    if job.unwanted then s.answer id abandoned
    else if job.lost ≥ MAX_LOST_WORKERS.toNat then s.answer id (tooManyLost job.lost)
    else { s with
      queue := s.queue.arrive job.request
      waiting := s.waiting.insert s.queue.nextAction id
      jobs := s.jobs.modify id ({ · with number := some s.queue.nextAction }) }

/-- What an action asks for, by numbers, with the names that it needs; or why it is not let in. -/
def State.admit (s : State J W) (wanted : Platform.Wanted) :
    Except Execution.Performed (device_request × Platform.Names) :=
  match s.named wanted.asked.request maxAskedNames with
  | .error e => .error (refused RPC_RESOURCE_EXHAUSTED e)
  | .ok (request, names) =>
    if s.queue.workers.isEmpty then .error noWorkers
    else if s.queue.lines.any (·.request == request) then .ok (request, names)
    else if !s.queue.accepts request then .error fitsNowhere
    else if s.queue.lines.length ≥ maxDifferent then .error tooManyDifferent
    else .ok (request, names)

/-- A worker is gone. Its idle lines are to find out, and what no line of it had yet comes back: that is to `enter` again. What its other
lines have is theirs until they `finish` or `fail`. -/
def State.lose (s : State J W) (worker : Nat) : List Nat × State J W :=
  match s.members[worker]? with
  | none => ([], s)
  | some member => (member.inbox.map (·.job), { s with
      queue := s.queue.lose worker
      members := s.members.erase worker
      gone := (member.token :: s.gone).take maxGone
      out := member.idle.map (fun i => .wake i.2) ++ s.out })

/-- What a line is told to run, with the names of its devices if it said which ones it needs: with a space between those of one part, and a
semicolon between parts. -/
def State.view (s : State J W) (l : Line) (work : Work) : Option (J × String) :=
  s.jobs[work.job]?.map fun job => (job.to, if job.wanted.says then deviceList l.devices work.start else "")
where
  deviceList (names : Array String) (start : Schedule.Start) : String :=
    ";".intercalate <| (List.range start.request.n_parts.toNat).map fun part =>
      " ".intercalate <| (List.range names.size).filterMap fun d =>
        if start.gets[d]! == (part + 1).toUInt32 then names[d]? else none

def State.newLine (s : State J W) (worker : Nat) (devices : Array String) : Nat × State J W :=
  (s.nextLine, { s with lines := s.lines.insert s.nextLine { worker, devices }, nextLine := s.nextLine + 1 })

/-! ## Steps -/

/-- An action comes, or it is refused, with an answer that says so. Gives its number, which nothing else ever has. `left` is whether whoever
asked has left already. -/
def State.arrive (s : State J W) (to : J) (wanted : Platform.Wanted) (left : Bool) : Nat × State J W :=
  let id := s.nextJob
  let next := id + 1
  match s.admit wanted with
  | .error refusal => (id, { s with nextJob := next, out := .answer id to refusal :: s.out })
  | .ok (request, names) =>
    let s := { s with names, nextJob := next, jobs := s.jobs.insert id { to, wanted, request, unwanted := left } }
    (id, (s.enter id).start)

/-- Whoever asked for an action has left. If it waits, then it does not run at all. If a worker has it, it does, even if the worker has not
begun: its result is cached, for the next who asks.

If the worker is lost before this step comes, though the caller had left already, then another worker may be given the action, for nobody.
Then it runs once more, which does no harm. -/
def State.withdraw (s : State J W) (id : Nat) : State J W :=
  match s.jobs[id]? with
  | none => s
  | some job => match job.number with
    | none => { s with jobs := s.jobs.modify id ({ · with unwanted := true }) }
    | some number =>
      ({ s with queue := s.queue.leave number, waiting := s.waiting.erase number }.answer id abandoned).start

/-- A worker comes, or one that is there has another line. `token` is what it calls itself, unlike any other, and unlike itself before it
was lost. Gives the number of the line. -/
def State.join (s : State J W) (token : ByteArray) (items : List Platform.Item) : Except String Nat × State J W :=
  match s.members.toList.find? (·.2.token == token) with
  | some (worker, member) => let (line, s) := s.newLine worker member.devices; (.ok line, s)
  | none =>
    if s.gone.contains token then (.error "it was taken for gone, and has to come back as another one", s)
    else match s.named (Platform.shapeOf items) with
    | .error e => (.error e, s)
    | .ok (shape, names) =>
      if !shape_valid shape || shape.n_devices == 0 then (.error "a worker without devices", s) else
      let worker := s.queue.nextWorker
      let devices := Platform.deviceNames items
      let (line, s) := { s with names, queue := s.queue.join shape
                                members := s.members.insert worker { token, devices } }.newLine worker devices
      (.ok line, s.start)

/-- A line is gone, and with it the worker. If it had an action, then that is to run elsewhere. `began` is whether it may have begun here:
it may then be why the worker went. -/
def State.fail (s : State J W) (line : Nat) (began : Bool) : State J W :=
  match s.lines[line]? with
  | none => s
  | some l =>
    let (own, s) := match l.work with
      | none => ([], s)
      | some work => ([work.job], { s with
          queue := s.queue.leave work.start.action
          lines := s.lines.insert line { l with work := none }
          jobs := s.jobs.modify work.job fun job => { job with lost := job.lost + if began then 1 else 0 } })
    let (jobs, s) := s.lose l.worker
    ((jobs ++ own).foldl State.enter { s with lines := s.lines.erase line }).start

/-- What a line has to run, if anything. If there is nothing, it is idle, until `wake`. `gone` is whether the other end is: if so, and it
has nothing to run, then the worker is lost. An error if the worker is, by now or before. -/
def State.look (s : State J W) (line : Nat) (wake : W) (gone : Bool) :
    Except String (Option (J × String)) × State J W :=
  match s.lines[line]? with
  | none => (.error "the worker is gone", s)
  | some l => match l.work with
    | some work => (.ok (s.view l work), s)
    | none => match s.members[l.worker]? with
      | none => (.error "the worker is gone", { s with lines := s.lines.erase line })
      | some member =>
        if gone then (.error "it went away, or spoke out of turn", s.fail line false) else
        match member.inbox with
        | work :: inbox => (.ok (s.view l work), { s with
            members := s.members.insert l.worker { member with inbox }
            lines := s.lines.insert line { l with work := some work } })
        | [] =>
          if member.idle.any (·.1 == line) then (.ok none, s)
          else (.ok none, { s with
            members := s.members.insert l.worker { member with idle := (line, wake) :: member.idle } })

/-- What came of the action that a line has. Its devices are free again. -/
def State.finish (s : State J W) (line : Nat) (performed : Execution.Performed) : State J W :=
  match s.lines[line]? with
  | none => s
  | some l => match l.work with
    | none => s
    | some work =>
      ({ s with queue := s.queue.leave work.start.action, lines := s.lines.insert line { l with work := none } }.answer
        work.job performed).start

/-- What is to be done after a step, in this order, and what is then left. -/
def State.flush (s : State J W) : List (Effect J W) × State J W := (s.out.reverse, { s with out := [] })

end Pool.Steps
