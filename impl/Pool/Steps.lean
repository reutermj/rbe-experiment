module

public import Std.Data.TreeMap
public import impl.Execution
public import impl.Nodes
public import impl.Platform
public import impl.Schedule
public import spec.model.cluster.Execution

/-! What the actions and workers of one platform do, as steps from one `State` to the next. `impl.Pool` takes each with a lock held, and
does what is in `out` before it lets go: so whatever its threads do is some steps, one after the other, and `spec.claims.Queued`,
`spec.claims.Actions`, `spec.claims.Lines` and `spec.claims.Admitted` say what is proved of any such.

A worker takes one action at a time on each of its lines. Actions are given to lines that have nothing to do, or wait in the worker's inbox
for one: a worker has to have as many lines as devices for all of its actions to run at once.

A worker that goes is remembered for a while, with what it had, as it may be back: meanwhile actions that it could run may come and wait.
When that time is over it is forgotten, and what waits and no worker could run, of those that are there and those that went of late, is
told so (`State.expire`). If more than `maxGone` went, the one that went first is forgotten before that, and the same is done at once
(`State.fail`). So is an action whose worker goes later than that, while a line of it still ran the action (`State.reenter`). That
is how Buildbarn treats a platform whose workers went. -/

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
  /-- What the workers had that went of late, each with the time that it went, in milliseconds: the last first. They count for whether an
  action may wait, until they are forgotten (`expire`, or `lose` when there are more than `maxGone`). A worker that comes back has
  another number, and what is remembered of it stays until its time is over: so it may count twice for a while, which lets nothing in
  that it could not run itself. -/
  went : List (worker_shape × Nat) := []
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

/-- The most lines that may wait on one platform before an action is refused that would make one more: each takes time whenever
something starts. A line is of the actions that ask for the same, and that say `exclusive` with the same key or do not say it. An
action that does not say `exclusive` is still let in where one waits for the same (`joins`), so twice as many lines are let in at
most, and actions whose worker went wait again beside these (`reenter`). An action for several machines is one for each machine
that it waits for (`impl.Pool`), and there are up to `Nodes.maxNodes`. -/
def maxDifferent : Nat := 600

/-- How many workers that were lost are remembered: by what they called themselves, and by what they had. -/
def maxGone : Nat := 1000

/-- The most names of kinds and types that there may be for an action to add one: the others are for workers, however much is asked for
before they come. -/
def maxAskedNames : Nat := Platform.maxNames / 2

def refused (status : rpc_code) (message : String) : Execution.Performed := { executed := { status, message } }

def abandoned : Execution.Performed := refused RPC_INTERNAL "nobody waits for this any more"

/-- What an action is told whose worker went away as often as it is tried. Bazel does not ask again after this status, as it names no
missing blob (`spec.claims.Lost`): after `INTERNAL` it would, and each time the action could take as many workers again. -/
def tooManyLost (lost : Nat) : Execution.Performed :=
  refused RPC_FAILED_PRECONDITION
    s!"{lost} workers went away while they ran this, so it is not tried again: see whether it ends them, such as by taking all their memory"

/-- What an action is told whose machines are not there. -/
def noMachines : Execution.Performed :=
  refused RPC_UNAVAILABLE
    "there are not the machines that this asks for with nodes, and nodes-within if it says that: start workers with --node for \
      them, or ask for fewer"

def machineLost (why : Option String := none) : Execution.Performed :=
  refused RPC_UNAVAILABLE <| match why with
    | none => "a machine of this action went away, or it did not get all of its machines"
    | some why => s!"a machine of this action went away, or it did not get all of its machines: {why}"

/-- What an action is told that comes when its platform has no worker, nor had one until of late: it is refused for good, as
Buildbarn refuses one for a platform that it has no queue for (`spec.requirements.Execution`). `worded` has what the client reads,
which names the platform. -/
def noWorkers : Execution.Performed := refused RPC_FAILED_PRECONDITION "no worker is there that could run this"

/-- What an action is told that was let in, and waited or ran until no worker was left that could run it: the client may ask
again, as it may of Buildbarn when the queue that its action waited in goes. The words are those of `noWorkers`, and `worded`
has what the client reads. -/
def workersWent : Execution.Performed := refused RPC_UNAVAILABLE "no worker is there that could run this"

/-- What an action is told that asks for machines which are not there, nor were of late. If the platform has a machine at all, there
or remembered, the machines that it asks for may come, and it is told `noMachines`. If it has none, nothing could run the action,
and it is answered like any that comes for a platform without workers. -/
def withoutMachines (s : Nodes.State) : Execution.Performed :=
  if s.nodes.isEmpty && s.gone.isEmpty then noWorkers else noMachines

/-- What an action for machines is told that is not let in (`Nodes.State.arrive`): that there are not its machines, or else, if there are,
that too many wait already. -/
def notLetIn (s : Nodes.State) (count : Nat) (within : Option String) : Execution.Performed :=
  if s.couldSoon { id := s.next, count, within } then refused RPC_RESOURCE_EXHAUSTED "too many actions wait for machines"
  else withoutMachines s

/-- What becomes of an action by what was found for its platform: it goes on with that, and if nothing was found, so that nobody
ever had such a platform, it is answered like any that comes for a platform without workers. -/
def forPlatform {α : Type} (found : Option α) : Except Execution.Performed α :=
  match found with
  | some site => .ok site
  | none => .error noWorkers

/-- What an action is told that comes when its platform has no worker, nor had one of late, at the time `now`, by a server that
started at `started` and remembers a worker that went for `grace`, all in milliseconds. While the server has not been up for
that long, the workers may not have come yet, and the client may ask again: the answer is that of one that waited. After that it
is refused for good. Buildbarn has the same time, and compares as here (`spec.requirements.Execution`). -/
def noWorkersAt (now started grace : Nat) : Execution.Performed :=
  if now < started + grace then workersWent else noWorkers

/-- `worded` has what the client reads, which names the platform. -/
def fitsNowhere : Execution.Performed :=
  refused RPC_INVALID_ARGUMENT "no worker has the devices that this asks for, even with nothing else to do"

def tooManyDifferent : Execution.Performed :=
  refused RPC_RESOURCE_EXHAUSTED "too many different requests for devices, or exclusive keys with one request, wait for a worker"

/-! ## What a client is told

The steps answer for a platform, and do not know which one it is. Whoever asked reads of the properties that their action has, in
words that say what to do: `impl.Pool` hands each answer to `worded` with them, each in a line, which changes the words of the three
answers about a platform's workers and nothing else. The properties are the client's, so only so much of them is repeated. -/

/-- The most characters of platform properties that an answer repeats, and the most that `worded` makes an answer have. -/
def maxShown : Nat := 200
def maxWords : Nat := 500

/-- Some lines as one, with a comma and a space between them. -/
def listed : List String → String
  | [] => ""
  | [line] => line
  | line :: rest => line ++ ", " ++ listed rest

/-- A line of at most `maxShown` characters, and three dots for what is left out. -/
def cut (line : String) : String :=
  if line.length ≤ maxShown then line else String.ofList (line.toList.take maxShown) ++ "..."

/-- Which workers an action is for, by its platform properties, each in a line as `Platform.linesOf` has them: with its name and
its value in quotes, so a space that is part of one is seen. -/
def whose (lines : List String) : String :=
  if lines.isEmpty then "without platform properties" else s!"with the platform properties {cut (listed lines)}"

/-- For every case in which the steps say `noWorkers` or `workersWent`: the platform never had a worker, or has none now, or has none
that is large enough, and the action may be one for several machines. -/
def noWorkersFor (lines : List String) : String :=
  s!"no worker {whose lines} is there that could run this: start one \
    {if lines.isEmpty then "without --platform" else "with these in --platform"} that has the devices that the action asks for, \
    and a --node if it asks for nodes, or change the exec_properties of the action"

def fitsNowhereFor (lines : List String) : String :=
  s!"no worker {whose lines} has the devices that this asks for, even with nothing else to do: ask for fewer in its \
    exec_properties, or start a worker with more in --devices"

/-- Whether an answer is this refusal, by its status and its words. -/
def isRefusal (refusal p : Execution.Performed) : Bool :=
  p.executed.status == refusal.executed.status && p.executed.message == refusal.executed.message

/-- What whoever asked is told of an answer, given the platform properties that their action has, each in a line. -/
def worded (lines : List String) (p : Execution.Performed) : Execution.Performed :=
  if isRefusal noWorkers p || isRefusal workersWent p then { p with executed := { p.executed with message := noWorkersFor lines } }
  else if isRefusal fitsNowhere p then { p with executed := { p.executed with message := fitsNowhereFor lines } }
  else p

/-- An answer of the steps, as it is given at that time: `noWorkers` is what `noWorkersAt` says then, and every other answer is as
it is. The steps have no clock for this, so `impl.Pool` asks here with its own before it answers. -/
def atTime (now started grace : Nat) (p : Execution.Performed) : Execution.Performed :=
  if isRefusal noWorkers p then noWorkersAt now started grace else p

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
      s.jobs.toList.flatMap (Platform.numbersOfRequest ·.2.request) ++
      s.went.flatMap (Platform.numbersOfShape ·.1)

/-- The key of an action, if it has one: that of the actions that it shares a setup with, whichever way it wants that used. The
queue gets all that the action said of it (`enter`): the key, by which an action goes to where one of its key last started, and
whether it is `exclusive`. -/
def keyOf (wanted : Platform.Wanted) : Option Affinity.Key := wanted.said.map (·.key)

/-- Has a job wait that has no worker, or answers why it is not to. It is the youngest then, also if it had a worker already: it does not
get its place in the queue back. It waits with its key, also the second time. -/
def State.enter (s : State J W) (id : Nat) : State J W :=
  match s.jobs[id]? with
  | none => s
  | some job =>
    if job.unwanted then s.answer id abandoned
    else if job.lost ≥ MAX_LOST_WORKERS.toNat then s.answer id (tooManyLost job.lost)
    else { s with
      queue := s.queue.arrive job.request job.wanted.said
      waiting := s.waiting.insert s.queue.nextAction id
      jobs := s.jobs.modify id ({ · with number := some s.queue.nextAction }) }

/-- Whether an action could run some time: what it asks for makes sense, and a worker that is there or went of late could run it, if it
had nothing else to do. -/
def State.couldRun (s : State J W) (request : device_request) : Bool :=
  s.queue.accepts request || request_valid request && s.went.any fun g => Schedule.couldRun g.1 request

/-- Whether an action with a request and a claim may come where as many lines wait as may, for a line that waits: the line is for the
same request, and the action has no claim, or the line has its claim. So an action that does not say `exclusive` is let in
whenever some action waits for the same, whatever that one says, and may then be the first of a line of its own: so at most twice
`maxDifferent` lines are let in. Actions whose worker went wait again without asking here (`reenter`). -/
def joins (request : device_request) (claim : Option Affinity.Key) (l : Schedule.Line) : Bool :=
  l.request == request && (claim.isNone || l.claim == claim)

/-- What an action asks for, by numbers, with the names that it needs; or why it is not let in. Where as many lines wait as may, it is
let in only if `joins` says so of a line that is there. -/
def State.admit (s : State J W) (wanted : Platform.Wanted) :
    Except Execution.Performed (device_request × Platform.Names) :=
  match s.named wanted.asked.request maxAskedNames with
  | .error e => .error (refused RPC_RESOURCE_EXHAUSTED e)
  | .ok (request, names) =>
    if s.queue.workers.isEmpty && s.went.isEmpty then .error noWorkers
    else if !s.couldRun request then .error fitsNowhere
    else if s.queue.lines.any (joins request (Affinity.claimOf wanted.said)) then .ok (request, names)
    else if s.queue.lines.length ≥ maxDifferent then .error tooManyDifferent
    else .ok (request, names)

/-- Has a job wait again whose worker is lost, like `enter`: unless no worker could run it any more, of those that are there and those that
went of late. Then it is told so. Its own worker may have been forgotten long ago, while one of its lines still ran this. -/
def State.reenter (s : State J W) (id : Nat) : State J W :=
  match s.jobs[id]? with
  | none => s
  | some job =>
    if !job.unwanted && job.lost < MAX_LOST_WORKERS.toNat && !s.couldRun job.request then s.answer id workersWent else s.enter id

/-- A worker is gone, at a time. Its idle lines are to find out, and what no line of it had yet comes back: that is to `reenter`. What
its other lines have is theirs until they `finish` or `fail`. What it had is remembered for a while. -/
def State.lose (s : State J W) (worker now : Nat) : List Nat × State J W :=
  match s.members[worker]? with
  | none => ([], s)
  | some member => (member.inbox.map (·.job), { s with
      queue := s.queue.lose worker
      members := s.members.erase worker
      gone := (member.token :: s.gone).take maxGone
      went := match s.queue.workers.find? (·.id == worker) with
        | some w => ((w.shape, now) :: s.went).take maxGone
        | none => s.went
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

/-- Whether an action is there: it came, and has no answer yet. -/
def State.has (s : State J W) (id : Nat) : Bool := s.jobs.contains id

/-- `arrive`, with what whoever asked hears of it: `Progress.onArrival`, given whether the action is there after the step. -/
def State.arriveAndHear (s : State J W) (to : J) (wanted : Platform.Wanted) (left : Bool) :
    (Nat × Option Progress.Stage) × State J W :=
  let arrived := s.arrive to wanted left
  ((arrived.1, Progress.onArrival (arrived.2.has arrived.1)), arrived.2)

/-- An action that waits is taken out of the queue, and answered. One that does not wait stays as it is. -/
def State.dismiss (s : State J W) (id : Nat) (performed : Execution.Performed) : State J W :=
  match s.jobs[id]? with
  | none => s
  | some job => match job.number with
    | none => s
    | some number => { s with queue := s.queue.leave number, waiting := s.waiting.erase number }.answer id performed

/-- Whoever asked for an action has left. If it waits, then it does not run at all. If a worker has it, it does, even if the worker has not
begun: its result is cached, for the next who asks.

If the worker is lost before this step comes, though the caller had left already, then another worker may be given the action, for nobody.
Then it runs once more, which does no harm. -/
def State.withdraw (s : State J W) (id : Nat) : State J W :=
  match s.jobs[id]? with
  | none => s
  | some job => match job.number with
    | none => { s with jobs := s.jobs.modify id ({ · with unwanted := true }) }
    | some _ => (s.dismiss id abandoned).start

/-- The workers that went `grace` milliseconds before `now` or longer ago are forgotten. -/
def State.forget (s : State J W) (now grace : Nat) : State J W := { s with went := s.went.filter fun g => now < g.2 + grace }

/-- Those of some requests that no worker could run, of those that are there and those that went of late. It is asked once for each
different request, as that takes a search of every worker: `good` and `bad` have what is known so far. -/
def State.hopeless (s : State J W) (requests : List device_request) (good bad : List device_request := []) : List device_request :=
  match requests with
  | [] => bad
  | r :: rest =>
    if good.contains r || bad.contains r then s.hopeless rest good bad
    else if s.couldRun r then s.hopeless rest (r :: good) bad
    else s.hopeless rest good (r :: bad)

/-- An action that is out of the queue already, by its number there, is told that no worker could run it, and waits no more. -/
def State.turnAway (s : State J W) (number : Nat) : State J W :=
  match s.waiting[number]? with
  | none => s
  | some id => { s with waiting := s.waiting.erase number }.answer id workersWent

/-- Each action that waits and that no worker could run, of those that are there and those that went of late, is told so and waits no
more. Which ones they are is found by the lines of the queue, and not by the actions: a line is of those that wait for the same, and
for each different request the workers are searched once. These lines are taken out of the queue in one pass, and then each of their
actions is told, without a look at the queue. Nothing limits how many give up at once, and the lock is held for all of them. The
queue is then as if each had left it by itself (`dismiss`): `giveUp_eq` in `impl/proofs/Pool.lean`. -/
def State.giveUp (s : State J W) : State J W :=
  let hopeless := s.hopeless (s.queue.lines.map (·.request))
  let (numbers, queue) := s.queue.remove fun l => hopeless.contains l.request
  numbers.foldl .turnAway { s with queue }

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

/-- The first part of `drop`, for a line that is there: it is gone, and the worker with it. Gives the actions that are to run elsewhere:
what nobody had begun with, and the line's own. -/
def State.takeBack (s : State J W) (line : Nat) (l : Line) (began : Bool) (now : Nat) : List Nat × State J W :=
  let (own, s) := match l.work with
    | none => ([], s)
    | some work => ([work.job], { s with
        queue := s.queue.leave work.start.action
        lines := s.lines.insert line { l with work := none }
        jobs := s.jobs.modify work.job fun job => { job with lost := job.lost + if began then 1 else 0 } })
  let (jobs, s) := s.lose l.worker now
  (jobs ++ own, { s with lines := s.lines.erase line })

/-- A line is gone, and with it the worker, at the time `now`. If it had an action, then that is to run elsewhere. `began` is whether it
may have begun here: it may then be why the worker went. -/
def State.drop (s : State J W) (line : Nat) (began : Bool) (now : Nat) : State J W :=
  match s.lines[line]? with
  | none => s
  | some l =>
    let (jobs, s) := s.takeBack line l began now
    (jobs.foldl State.reenter s).start

/-- A line is gone, and with it the worker, as `drop` says. If as many workers were remembered as may be, then one of them is forgotten
early for this one, and an action may have waited for that one alone: so each that waits and that no worker could run any more, of
those that are there and those that are remembered still, gives up at once, as when the time of a worker is over (`expire`). What
waited behind one of these may start. -/
def State.fail (s : State J W) (line : Nat) (began : Bool) (now : Nat) : State J W :=
  let next := s.drop line began now
  if s.went.length < maxGone then next else next.giveUp.start

/-- What a line has to run, if anything. If there is nothing, it is idle, until `wake`. `gone` is whether the other end is: if so, and it
has nothing to run, then the worker is lost, at the time `now`. An error if the worker is, by now or before. -/
def State.look (s : State J W) (line : Nat) (wake : W) (gone : Bool) (now : Nat) :
    Except String (Option (J × String)) × State J W :=
  match s.lines[line]? with
  | none => (.error "the worker is gone", s)
  | some l => match l.work with
    | some work => (.ok (s.view l work), s)
    | none => match s.members[l.worker]? with
      | none => (.error "the worker is gone", { s with lines := s.lines.erase line })
      | some member =>
        if gone then (.error "it went away, or spoke out of turn", s.fail line false now) else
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

/-- It is looked whether the time is over for workers that went, every now and then. Those for which it is are forgotten, and the actions
that wait for such a one alone give up. What waited behind one of these may start. So an action whose only worker went waits for it
for a while, whether other workers are there or not, and no longer. -/
def State.expire (s : State J W) (now grace : Nat) : State J W := (s.forget now grace).giveUp.start

/-- What is to be done after a step, in this order, and what is then left. -/
def State.flush (s : State J W) : List (Effect J W) × State J W := (s.out.reverse, { s with out := [] })

end Pool.Steps
