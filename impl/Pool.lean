module

public import impl.Pool.Steps
public import impl.Driver
public import impl.Nodes
public import spec.claims.Pool.Group
public import Std.Data.HashMap
public import Std.Sync.Mutex

/-! Actions that wait, and workers that take them. Each platform has a lock of its own, so what happens on one does not hold up another.
What is decided is in `impl.Pool.Steps`, and `spec.claims.Queued`, `spec.claims.Actions`, `spec.claims.Lines` and `spec.claims.Admitted` say
what is proved of that. What is here gives it to threads, and is tested alone: that each step is taken with the lock and followed by what
it says is to be done, that whoever waits hears of it, and that a line that has nothing to do looks again once it is woken.

Whoever asked hears how far their action is (`Execution.Caller.heard`): that it waits when it was let in, and that it runs when a
line is told to run it, or the machines of an action for several are told to begin. `spec.claims.Progress` says what is made of that.

A line is a connection to a worker, or a thread of this process. Until it has an action it may only `take`, and then only `finish` or
`fail`.

An action for several machines waits until `impl.Nodes` says which ones it has. Then it is one action for each of them here, which asks for
all devices of that machine, and so starts once nothing else runs there. When these begin, are stopped and have one answer is decided in
`spec.claims.Pool.Group`, of which `spec.claims.Group` says what is proved. That each step there is taken with a lock, and what it says is
done, is tested. -/

public section

namespace Pool

open Steps

/-- Who waits for an action, and what it is. -/
structure Job where
  private mk ::
  action : ByteArray
  /-- Which actions it shares a setup with, and how it wants that used, if it says so: for the line that runs it. The queue has it from
  what is wanted of the action (`Platform.Wanted.said`). -/
  affinity : Option Affinity.Said := none
  private result : IO.Promise Execution.Performed
  /-- Variables for the command that say which of several machines this is. -/
  private env : Array (String × String) := #[]
  /-- Waits until it may begin, on a line that has it. Whether it is to run at all. -/
  private begin : IO Bool := pure true
  /-- Done once it is to stop, if it has begun: it failed on another machine. -/
  private stop : Option (IO.Promise Unit) := none
  /-- What to run when a line is told to run it: whoever asked hears what `Progress.onTaken` says, unless it is for one machine of
  several. -/
  private began : BaseIO Unit := pure ()

/-- An action that has a worker. -/
structure Work where
  private mk ::
  job : Job
  /-- The names of its devices, if it said which ones it needs: with a space between those of one part, and a semicolon between parts. -/
  devices : String

def Work.env (w : Work) : Array (String × String) := w.job.env

/-- Waits until the action may begin: one for several machines does once each of them has it. If this is `false`, it is not to run, and the
line is to `finish` it with anything. -/
def Work.begin (w : Work) : IO Bool := w.job.begin

/-- Whether the action is to stop, though it has begun: it runs on several machines, and cannot go on on one. -/
def Work.stopped (w : Work) : BaseIO Bool := match w.job.stop with
  | none => pure false
  | some stop => stop.isResolved

/-- Does something once the action is to stop, if ever. -/
def Work.onStop (w : Work) (act : BaseIO Unit) : BaseIO Unit := do
  if let some stop := w.job.stop then
    discard <| BaseIO.mapTask (t := stop.result?) fun stopped => if stopped.isSome then act else pure ()

/-- A machine that takes part in actions for several. -/
structure Node where
  /-- What it is called, unlike any other machine of its platform, and a word as in what workers have. -/
  name : String
  /-- Where commands on other machines reach it. -/
  address : String
  /-- The places that it is in, the largest first, with `/` between them. -/
  location : String

private structure Machine where
  token : ByteArray
  address : String
  has : List Platform.Item

/-- The machines of a platform, and the actions for several of them. -/
private structure Gangs where
  state : Nodes.State := {}
  machines : Std.HashMap String Machine := ∅
  /-- Told which machines it has, or what to answer if it is not to have any. -/
  waiting : Std.HashMap Nat (IO.Promise (Except Execution.Performed (List String))) := ∅
  /-- How to stop one that has machines, if it has not begun, and to have it end with an error if it has. -/
  abort : Std.HashMap Nat (BaseIO Unit) := ∅
  /-- Whether a thread is there that has machines and workers forgotten when their time is over: one for the platform, however many
  went. -/
  forgetting : Bool := false

/-- The actions and workers of one platform. -/
structure Site where
  private mk ::
  private state : Driver (State Job (BaseIO Unit))
  private gangs : Std.Mutex Gangs
  /-- For how long a machine or a worker that went is remembered, in milliseconds. -/
  private grace : Nat

private def Site.new (grace : Nat) : BaseIO Site :=
  return { state := ← Driver.new {}, gangs := ← Std.Mutex.new {}, grace }

structure _root_.Pool where
  private mk ::
  private sites : Std.Mutex (Std.HashMap String Site)
  /-- One result of those of all machines of an action, in their order. -/
  private combine : Array Execution.Performed → IO Execution.Performed
  /-- For how long a machine or a worker that went is remembered, in milliseconds: `Nodes.grace` if nobody says otherwise. -/
  private grace : Nat
  /-- When it was made, by the clock that it asks for all else: the server makes it when it starts. -/
  private started : Nat

/-- The most platforms, and the longest key of one. -/
def maxPlatforms : Nat := 1000
def maxKey : Nat := 100000

/-- The longest name that a worker may give itself, in bytes. -/
def maxToken : Nat := 64

/-- The longest encoded action: without its command, it has little but platform properties. -/
def maxAction : Nat := 16384

/-- The platform without properties is always there: an action for it is told that no worker is there, and not that nobody has
such a platform. -/
def new (combine : Array Execution.Performed → IO Execution.Performed := fun all => return all[0]!)
    (grace : Nat := Nodes.grace) : IO Pool := do
  return { sites := ← Std.Mutex.new <| (∅ : Std.HashMap String Site).insert "" (← Site.new grace), combine, grace
           started := ← IO.monoMsNow }

instance : Inhabited (State Job (BaseIO Unit)) := ⟨{}⟩

/-- Takes a step, and does what is to be done after it. All of that with the lock (`impl.Driver`): a line that is woken without it may
be gone by then, and its waker be another's. -/
private def Site.step (s : Site) (act : State Job (BaseIO Unit) → α × State Job (BaseIO Unit)) : BaseIO α :=
  s.state.step
    (fun state =>
      let (a, state) := act state
      let (effects, state) := state.flush
      (a, effects, state))
    fun
      | .answer _ job performed => job.result.resolve performed
      | .wake line => line

/-! ## Several machines -/

/-- Gives machines to the actions that can have them now. With the lock. -/
private def Gangs.grant (g : Gangs) : BaseIO Gangs := do
  let (granted, state) := g.state.grant
  let mut g := { g with state }
  for (id, names) in granted do
    if let some promise := g.waiting[id]? then promise.resolve (.ok names)
    g := { g with waiting := g.waiting.erase id }
  return g

/-- An action for several machines is done, or not wanted any more, or cannot go on, which it is to `hear` if it has machines. -/
private def Site.drop (s : Site) (id : Nat) (hear : Bool := true) : BaseIO Unit := do
  let abort ← s.gangs.atomically do
    let g ← get
    if let some promise := g.waiting[id]? then promise.resolve (.error abandoned)
    set (← Gangs.grant { g with state := g.state.release id, waiting := g.waiting.erase id, abort := g.abort.erase id })
    return g.abort[id]?
  if hear then if let some abort := abort then abort

/-- Actions that gave up are told that their machines are not there, and wait no more. -/
private def Gangs.gaveUp (g : Gangs) (gaveUp : List Nat) : BaseIO Gangs := do
  for id in gaveUp do
    if let some promise := g.waiting[id]? then promise.resolve (.error noMachines)
  return { g with waiting := gaveUp.foldl (·.erase ·) g.waiting }

/-- The time is over for a machine that went: it is forgotten, and those that wait and cannot do without it are told so.
`Nodes.State.expire` says which, with the time that it is. Others that waited behind them may have machines then. -/
private def Gangs.forget (g : Gangs) (grace : Nat) : BaseIO Gangs := do
  let (gaveUp, state) := g.state.expire (← IO.monoMsNow) grace
  Gangs.grant (← { g with state }.gaveUp gaveUp)

/-- Has machines and workers forgotten when their time is over, for as long as any is remembered: it looks every now and then.
`Nodes.State.expire` says for which machines it is time, and the step `expire` of `impl.Pool.Steps` for which workers, and who
gives up then. One thread for the platform, which `watch` starts. -/
private partial def Site.keepForgetting (s : Site) : BaseIO Unit := do
  IO.sleep (Nodes.forgetEvery s.grace).toUInt32
  let now ← IO.monoMsNow
  s.step fun state => ((), state.expire now s.grace)
  -- Whether it may end is asked of the machines as the look left them, with the lock that the look had: `Nodes.State.quiet`.
  let more ← s.gangs.atomically do
    let g ← (← get).forget s.grace
    if g.state.quiet && (← s.state.read (·.went.isEmpty)) then
      set { g with forgetting := false }
      return false
    set g
    return true
  if more then s.keepForgetting

/-- Starts the thread that forgets, if there is none: for whoever has a machine go, in the critical section in which it goes. So
no machine is remembered without a thread that looks, whatever comes between: the thread ends only with this lock, after a look
that left none remembered (`keepForgetting`). -/
private def Site.watching (s : Site) (g : Gangs) : BaseIO Gangs := do
  if g.forgetting then return g
  discard <| BaseIO.asTask (prio := .dedicated) s.keepForgetting
  return { g with forgetting := true }

/-- Sees to it that a thread is there which forgets, if anything is remembered. Whoever has a worker go calls this after that step, with a
later lock. That does no harm for workers: no action waits in vain for a worker when none is remembered, at any time
(`prop_an_action_that_waits_could_run` in `spec.claims.Admitted`), so it does not matter if the thread ended in between. For machines that
is so right after a look, and not at any time, as a machine that comes back in another place is remembered no more: so the thread asks with
the lock of its look (`Nodes.State.quiet`, and `prop_nobody_waits_in_vain_once_a_look_leaves_no_machine_remembered` in
`spec.claims.Waiting`), and whoever has a machine go starts it with the lock of that step (`watching`). -/
private def Site.watch (s : Site) : BaseIO Unit :=
  s.gangs.atomically do
    let g ← get
    if !g.forgetting && !(g.state.gone.isEmpty && (← s.state.read (·.went.isEmpty))) then
      discard <| BaseIO.asTask (prio := .dedicated) s.keepForgetting
      set { g with forgetting := true }

/-- A machine is gone, if it is still the one of that token. The action that has it cannot go on. Those that wait for it may go on
waiting for as long as it is remembered, unless too many went since: `Nodes.State.leave` says who gives up then, and they are told
so here. One whose worker is refused (`remember`) is not remembered for that, but is as it was before it came. Others that waited behind
one for which there are not the machines now may have theirs. -/
private def Site.lost (s : Site) (name : String) (token : ByteArray) (remember : Bool := true) : BaseIO Unit := do
  let gang ← s.gangs.atomically do
    let g ← get
    if (g.machines[name]?.map (·.token)) != some token then return none
    let machines := g.machines.erase name
    if remember then
      let (gang, gaveUp, state) := g.state.leave name (← IO.monoMsNow)
      set (← s.watching (← Gangs.grant (← { g with state, machines }.gaveUp gaveUp)))
      return gang
    -- One whose worker is refused may have been waited for meanwhile: who cannot do without it is told so now. If it was remembered as
    -- gone before it came, it is again (`Nodes.State.remove`), and a thread has to be there that forgets it.
    let (gang, state) := g.state.remove name
    set (← s.watching (← Gangs.forget { g with state, machines } s.grace))
    return gang
  s.watch
  if let some id := gang then s.drop id

/-- Has an action run on several machines at once, each of which it has to itself. -/
private def Site.runOnNodes (s : Site) (p : Pool) (caller : Execution.Caller) (action : ByteArray)
    (affinity : Option Affinity.Said) (wanted : Platform.Wanted) (count : Nat) : IO Execution.Performed := do
  let granted ← IO.Promise.new
  let arrived : Except Execution.Performed Nat ← s.gangs.atomically do
    let g ← get
    -- `Nodes.State.arrive` says whether it is let in, and `Pool.Steps.notLetIn` what it is told at once if it is not.
    let (some id, state) := g.state.arrive count wanted.nodesWithin | return .error (notLetIn g.state count wanted.nodesWithin)
    set (← Gangs.grant { g with state, waiting := g.waiting.insert id granted })
    return .ok id
  -- If it was let in, it waits for its machines now, and whoever asked hears so: `Progress.onArrival`.
  if let some stage := Progress.onArrival arrived.isOk then caller.heard stage
  let id ← match arrived with
    | .error refusal => return refusal
    | .ok id => pure id
  -- Whoever leaves while it waits for machines is done with. Later, the action hears of it.
  let hears : IO.Ref (Option (Group.Event → BaseIO Unit)) ← IO.mkRef none
  caller.onLeaving do
    match ← hears.get with
    | some act => act .left
    | none => s.drop id
  -- It waits for those that have its machines. If one of its machines goes and is not back in time, or is forgotten early, it is
  -- told to give up.
  let names ← match ← IO.wait granted.result? with
    | some (.ok names) => pure names
    | some (.error answer) => return answer
    | none => return abandoned
  -- A machine that has gone since is still one of those that it was given, and so it does not begin without it.
  let machines ← s.gangs.atomically do
    let g ← get
    return names.map fun name => (name, g.machines[name]?)
  let nodes := " ".intercalate (machines.map fun (name, machine) => (machine.map (·.address)).getD name)
  -- What is decided is in `Pool.Group`. Each event is a step with the lock, with what it says is to be done (`impl.Driver`).
  let group ← Driver.new ({ count := names.length } : Group.State)
  let go : IO.Promise Bool ← IO.Promise.new
  let stop : IO.Promise Unit ← IO.Promise.new
  let final : IO.Promise Group.Final ← IO.Promise.new
  let jobs : IO.Ref (Array (Nat × Job)) ← IO.mkRef #[]
  let withdraw : BaseIO Unit := do
    for (number, _) in ← jobs.get do s.step fun state => ((), state.withdraw number)
  let act (event : Group.Event) : BaseIO Unit :=
    group.step (fun g => ((), (g.step event).2, (g.step event).1)) fun
      | .begin all => do
        go.resolve all
        -- Whoever asked hears that it runs, if it begins: `Progress.onBegin`.
        if let some stage := Progress.onBegin all then caller.heard stage
      | .stop => stop.resolve ()
      | .withdraw => withdraw
      | .answer verdict => final.resolve verdict
  hears.set (some act)
  -- One action for each machine.
  let unwanted (r : Execution.Performed) :=
    r.executed.status == RPC_INTERNAL && r.executed.message == abandoned.executed.message
  for ((name, machine), rank) in machines.zipIdx do
    match machine.bind (Platform.Asked.all ·.has) with
    | none => act (.said rank .unwanted)
    | some asked =>
      let job : Job := {
        action, affinity, result := ← IO.Promise.new
        env := #[("RBE_NODE_RANK", toString rank), ("RBE_NODE_COUNT", toString names.length), ("RBE_NODES", nodes),
          ("RBE_NODE", name)]
        begin := do
          act (.ready rank)
          return (← IO.wait go.result?).getD false
        stop := some stop }
      let left ← caller.hasLeft
      -- It is not said that this machine's part waits: the action waited for its machines before.
      let (number, _) ← s.step (·.arriveAndHear job { key := wanted.key, asked, says := false } left)
      jobs.modify (·.push (number, job))
      discard <| BaseIO.mapTask (t := job.result.result?) fun performed => act <| .said rank <| match performed with
        | none => .unwanted
        | some r => if unwanted r then .unwanted else if r.succeeded then .succeeded else .failed
  -- If it was called off meanwhile, then for those that were there by then.
  if ← group.read (·.withdrawn) then withdraw
  if ← caller.hasLeft then act .left
  -- A machine that goes away from now on is heard of. One that is gone already, or was when it got them, is too.
  let has ← s.gangs.atomically do
    let g ← get
    if g.state.nodes.any (·.gang == some id) then set { g with abort := g.abort.insert id (act .lost) }; return true
    return false
  if !has || machines.any (·.2.isNone) then act .lost
  let some verdict ← IO.wait final.result? | throw <| .userError "the action was dropped"
  s.drop id (hear := false)
  match verdict with
  | .nobody => return abandoned
  | .lost =>
    -- The client may ask again, whatever kept the action from its machines: they may be others then.
    let mut why := none
    for (_, job) in ← jobs.get do
      if let some r ← IO.wait job.result.result? then
        if why.isNone && r.executed.status != RPC_OK && !unwanted r then why := some r.executed.message
    return machineLost why
  | .all =>
    let mut results := #[]
    for (_, job) in ← jobs.get do
      let some performed ← IO.wait job.result.result? | throw <| .userError "the action was dropped"
      results := results.push performed
    p.combine results

/-- Has a worker run an action for the workers with some properties, and waits for that: what `run` does once it has read the
action. -/
private def runFor (p : Pool) (caller : Execution.Caller) (action : ByteArray) (affinity : Option Affinity.Said)
    (wanted : Platform.Wanted) : IO Execution.Performed := do
  let site ← match forPlatform (← p.sites.atomically do return (← get)[wanted.key]?) with
    | .ok site => pure site
    | .error refusal => return refusal
  if let some count := wanted.nodes then return ← site.runOnNodes p caller action affinity wanted count
  let job : Job := { action, affinity, result := ← IO.Promise.new, began := caller.heard Progress.onTaken }
  let left ← caller.hasLeft
  -- Whoever asked hears that it waits if it is there after this step, and was not answered at once.
  -- The queue places it by the key that it said, if any: `Schedule.choose`.
  let (id, heard) ← site.step (·.arriveAndHear job { wanted with said := affinity } left)
  -- Without the lock: the order in which stages are heard does not matter, as the furthest is kept (`spec.claims.Progress`).
  if let some stage := heard then caller.heard stage
  -- At once if they have left since.
  caller.onLeaving (site.step fun s => ((), s.withdraw id))
  let some performed ← IO.wait job.result.result? | throw <| .userError "the action was dropped"
  return performed

/-- Has a worker run an encoded action, and waits for that, for as long as workers that are there have other things to do, or one
that went of late may be back. Refused are a platform with properties that no worker ever had, or that has no worker now nor had one
of late (`Pool.Steps.admit`), both with `Pool.Steps.noWorkers`, or with what `Pool.Steps.atTime` makes of it while the server has
not been up for as long as a worker that went is remembered, and an action for several machines that are not there,
or that comes when too many wait for machines (`Nodes.State.arrive`, with what `Pool.Steps.notLetIn` says), or of which one went while it
waited and is not back in time (`Nodes.State.expire`), or is forgotten early as too many went since (`Nodes.State.leave`). One that
waits is told that no worker is left, with `Pool.Steps.workersWent`, once none is left that could run it and those that went are
forgotten, as their time is over (`Pool.Steps.State.expire`) or too many went since (`Pool.Steps.State.fail`), and so is one whose
worker goes when none is left nor remembered that could run it (`Pool.Steps.State.reenter`). Whoever is told so, or that no worker
has the devices, reads which platform properties the action has, and what to do: `Pool.Steps.worded` has the words, for every
answer.

`affinity` is what the action says of the actions that it shares a setup with (`impl.Affinity`), which whoever has its blobs reads. It
goes with the action to the line that takes it, and into the queue, which sends an action to where one of its key last started if it
can start there (`impl.Schedule`). An action for several machines is placed without its key. -/
def run (p : Pool) (caller : Execution.Caller) (action : ByteArray) (affinity : Option Affinity.Said) :
    IO Execution.Performed := do
  if action.size > maxAction then
    return refused RPC_INVALID_ARGUMENT
      s!"an action of more than {maxAction} bytes, which is mostly its platform properties: give it fewer or shorter exec_properties"
  let some decoded := Messages.decodeAction action | return refused RPC_INVALID_ARGUMENT "malformed action"
  let wanted ← match Platform.wanted decoded.platform with
    | .ok w => pure w
    | .error e => return refused RPC_INVALID_ARGUMENT e
  let performed ← p.runFor caller action affinity wanted
  -- A platform without workers is answered otherwise while the server starts: `atTime` says how, and for how long.
  return worded (Platform.linesOf (Platform.forWorkers decoded.platform)) (atTime (← IO.monoMsNow) p.started p.grace performed)

/-- A worker, for one of its lines. -/
structure Line where
  private mk ::
  private site : Site
  private number : Nat
  /-- The name of its machine, if it takes part in actions for several, and what the worker calls itself. -/
  private node : Option String
  private token : ByteArray

/-- A worker comes, or one that is there has another line. `token` is what it calls itself, unlike any other, and unlike itself before it
was lost. -/
def join (p : Pool) (token : ByteArray) (key : String) (has : String) (node : Option Node := none) : IO Line := do
  let items ← IO.ofExcept ((Platform.readItems has).mapError IO.userError)
  if let some node := node then
    if !(Platform.totals items).any (·.1 == Platform.nodeKind node.name) then
      throw <| .userError s!"a machine called {node.name} needs a device {Platform.nodeKind node.name}, and has none"
    if (Platform.Asked.all items).isNone then
      throw <| .userError "too many kinds of devices for a machine that takes part"
    let word (s : String) := !s.isEmpty && s.all fun c => c.isAlphanum || c == '_' || c == '-' || c == '.' || c == ':'
    if !word node.address then throw <| .userError "the address of a machine has letters, digits, '_', '-', '.' and ':'"
    if !((node.location.splitOn "/").filter (!·.isEmpty)).all word then
      throw <| .userError "the places of a machine have letters, digits, '_', '-', '.' and ':'"
  if token.size > maxToken then throw <| .userError "too long a token"
  if key.utf8ByteSize > maxKey then throw <| .userError "too long platform properties"
  let site ← p.sites.atomically do
    if let some site := (← get)[key]? then return site
    if (← get).size ≥ maxPlatforms then throw <| .userError "too many platforms"
    let site ← Site.new p.grace
    modify (·.insert key site)
    return site
  -- The machine is there before the worker is, and nobody's to have until then: so a machine that is refused leaves no worker behind, and
  -- none is given out that has no worker yet.
  let held : Option Nat ← match node with
    | none => pure none
    | some node => do
      let joined : Except String (Option Nat) ← site.gangs.atomically do
        let g ← get
        if let some machine := g.machines[node.name]? then
          return if machine.token == token then .ok none
            else .error s!"there is a machine called {node.name} already: give each worker a --node of its own"
        let location := (node.location.splitOn "/").filter (!·.isEmpty)
        let (hold, state) := g.state.fresh
        match state.join node.name location (some hold) with
        | .error e => return .error e
        | .ok state =>
          set { g with state, machines := g.machines.insert node.name { token, address := node.address, has := items } }
          return .ok (some hold)
      IO.ofExcept (joined.mapError IO.userError)
  match ← site.step (·.join token items) with
  | .error e =>
    if let (some node, some _) := (node, held) then site.lost node.name token (remember := false)
    throw <| .userError e
  | .ok number =>
    if let some hold := held then
      site.gangs.atomically do set (← Gangs.grant { (← get) with state := (← get).state.release hold })
    return { site, number, node := node.map (·.name), token }

/-- The worker of a line is gone, and its machine, if it has one. What is remembered of them is to be forgotten in time. -/
private def Line.lost (l : Line) : BaseIO Unit := do
  if let some name := l.node then l.site.lost name l.token
  l.site.watch

/-- Waits for an action. `wait` returns once `wake` was called, or else with `true` if the other end of the line is gone. If it is, then so
is the worker. Fails if the worker is gone, for whatever reason. -/
partial def Line.take (l : Line) (wake : BaseIO Unit) (wait : IO Bool) : IO Work := do
  let mut gone := false
  repeat
    let now ← IO.monoMsNow
    match ← l.site.step (·.look l.number wake gone now) with
    | .error e => l.lost; throw <| .userError e
    | .ok (some (job, devices)) =>
      job.began
      return { job, devices }
    | .ok none => pure ()
    -- An error is taken for the other end's, too.
    gone ← try wait catch _ => pure true
  throw <| .userError "unreachable"

/-- What came of the action that the line has. Its devices are free again. -/
def Line.finish (l : Line) (performed : Execution.Performed) : BaseIO Unit :=
  l.site.step fun s => ((), s.finish l.number performed)

/-- The worker went away while it had an action, which `began` unless the worker was gone already. -/
def Line.fail (l : Line) (began : Bool) : BaseIO Unit := do
  let now ← IO.monoMsNow
  l.site.step fun s => ((), s.fail l.number began now)
  l.lost

/-- A worker on this machine, in this process's care: it has the devices that `has` says, and runs what comes on threads of its own, for
ever. -/
def work (p : Pool) (worker : Execution.Worker) (blobs : IO Execution.Blobs) (key has : String)
    (node : Option Node := none) : IO Unit := do
  let items ← IO.ofExcept ((Platform.readItems has).mapError IO.userError)
  for _ in Platform.deviceNames items do
    let line ← p.join "here".toUTF8 key has node
    discard <| IO.asTask (prio := .dedicated) do
      repeat
        let woken ← IO.Promise.new
        let work ← line.take (woken.resolve ()) do
          discard <| IO.wait woken.result?
          return false
        if !(← work.begin) then line.finish abandoned else
        let performed ← try worker.perform (← blobs) work.job.action work.devices work.env work.stopped
          catch e => pure { executed := Execution.failed e }
        line.finish performed

end Pool
