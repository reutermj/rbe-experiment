module

import impl.Pool
import Std.Data.HashMap

/-! Actions, workers and callers at random, on threads, with workers that go away and callers that leave: the
statements of `spec/tested/Pool.md`, as far as they can be seen from outside.

Checked of whatever happens:

- No worker runs more at once than it has cores, and an action that has a machine to itself runs alone there.
- An action for several machines begins on all of them or on none, and if it is answered as a success, it ran on each to its end.
  Once it fails on one, it is soon stopped on the others.
- Whoever asks has an answer in time, and an error or a failure only for a reason that the test knows of.
- In the end, when no worker goes away any more, every machine can be had again, and every core: nothing is left taken.

It samples: a run says nothing of the orders of events that did not happen in it. The seed is printed, but threads make a run with the
same seed another one. Run as `pool_fuzz_test [SEEDS [ROUNDS]]`. -/

def machines : List String := ["a", "b", "c"]
def cores : Nat := 2

/-- What an action asks for: so many cores, or so many machines if that is not 0. -/
structure Asked where
  cores : Nat
  nodes : Nat
  /-- The one of its machines on which it fails, by rank, if it is to fail. -/
  failsOn : Option Nat := none
  /-- With how many others like it it is to run at one time, if that is not 0: each goes on until so many run. -/
  together : Nat := 0

/-- For how long a line goes on with an action that is to be stopped, or that is to run with others, before the test says that this does
not happen: in milliseconds, and less than the time that an answer has. -/
def patience : Nat := 5000

/-- Within how many milliseconds an action that failed on one machine is to be seen to stop on each other one. It is a few as a rule.
The threads of the test are late by more than that now and then, by 19 ms in a hundred runs on a machine with little else to do: so a
limit that a client could tell from this one would fail without a fault. -/
def stopWithin : Nat := 1000

structure World where
  pool : Pool
  /-- What each action asks for, by its bytes. -/
  asked : Std.Mutex (Std.HashMap ByteArray (Nat × Asked))
  /-- For each machine, the cores in use, and whether an action has it to itself. -/
  load : Std.Mutex (Std.HashMap String (Nat × Bool))
  /-- For each action for several machines, on how many it began, was called off, and succeeded. -/
  members : Std.Mutex (Std.HashMap Nat (Nat × Nat × Nat))
  /-- When an action for several machines had failed on one of them, in milliseconds: noted with this lock once the pool has heard. -/
  failedAt : Std.Mutex (Std.HashMap Nat Nat)
  /-- When each other machine saw that it was to stop, before it said so. -/
  stoppedAt : Std.Mutex (Std.HashMap Nat (List (String × Nat)))
  /-- The machines that are there: one is taken out before the pool hears that it went, and put in once the pool has it again. So
  the pool has each of these, but for one that a line is about to take away, which `went` has counted by then. -/
  there : IO.Ref (List String)
  /-- How many times a line went away with its machine, counted before the pool hears of it. -/
  went : IO.Ref Nat
  /-- How many times no machine was left there when one was taken out. The pool has no worker only then, or when none is there. -/
  emptied : IO.Ref Nat
  /-- For each action, how many lines went away while they had it, counted before the pool hears of it. -/
  lostWith : Std.Mutex (Std.HashMap Nat Nat)
  /-- How many of the actions that are to run at one time have begun. -/
  together : IO.Ref Nat
  /-- How many actions were answered, by what they asked for and what came of it. -/
  tally : Std.Mutex (Std.HashMap (String × String) Nat)
  /-- The longest that a machine went on after an action failed on another, in milliseconds. -/
  slowest : IO.Ref Nat
  /-- What went wrong. -/
  errors : Std.Mutex (Array String)
  /-- No worker goes away any more. -/
  calm : IO.Ref Bool
  over : IO.Ref Bool

def World.wrong (w : World) (what : String) : BaseIO Unit := w.errors.atomically (modify (·.push what))

/-- An action with a number, which makes its bytes unlike any other's. -/
def action (id : Nat) (properties : List (String × String)) : ByteArray :=
  let digest := Messages.putDigest .empty { hash := Sha256.hash (toString id).toUTF8, size_bytes := 0 }
  let platform := properties.foldl (init := ByteArray.empty) fun out (name, value) =>
    Messages.putBytes out 1 (Messages.putBytes (Messages.putBytes .empty 1 name.toUTF8) 2 value.toUTF8)
  Messages.putBytes (Messages.putBytes (Messages.putBytes .empty 1 digest) 2 digest) 10 platform

def succeeded : Execution.Performed := { executed := { status := RPC_OK }, succeeded := true }
def failed : Execution.Performed := { executed := { status := RPC_OK } }

/-- One line of a worker: takes actions and runs them, until the worker is gone. Whether it went away itself. -/
partial def line (w : World) (machine : String) (l : Pool.Line) : IO Unit := do
  let woken ← IO.Promise.new
  let work ← try l.take (woken.resolve ()) (do discard <| IO.wait woken.result?; return false) catch _ => return
  let some (id, asked) ← w.asked.atomically do return (← get)[work.job.action]?
    | w.wrong "an action that nobody asked for"; l.finish failed; return
  let whole := asked.nodes != 0
  let note (f : Nat × Nat × Nat → Nat × Nat × Nat) : BaseIO Unit :=
    if whole then w.members.atomically (modify fun m => m.insert id (f (m.getD id (0, 0, 0)))) else pure ()
  if !(← work.begin) then
    note fun (b, c, s) => (b, c + 1, s)
    l.finish Pool.Steps.abandoned
    return ← line w machine l
  note fun (b, c, s) => (b + 1, c, s)
  -- It has its cores, or the machine, from here on.
  let fits ← w.load.atomically do
    let (used, taken) := (← get).getD machine (0, false)
    let now := if whole then cores else asked.cores
    modify (·.insert machine (used + now, taken || whole))
    return !taken && (if whole then used == 0 else used + now ≤ cores)
  if !fits then w.wrong s!"{machine} runs action {id} beside more than it has room for"
  -- An action for several machines fails on the one that whoever asked chose, if any, and soon. Another fails now and then.
  let rank := (work.env.find? (·.1 == "RBE_NODE_RANK")).bind (·.2.toNat?)
  let chance ← IO.rand 0 99
  let fails := if whole then asked.failsOn.isSome && asked.failsOn == rank else chance < 15
  let since ← IO.monoMsNow
  if asked.together != 0 then
    -- It keeps its core until all that are to run with it have theirs.
    w.together.modify (· + 1)
    while (← w.together.get) < asked.together && (← IO.monoMsNow) < since + patience do IO.sleep 1
    let now ← w.together.get
    if now < asked.together then w.wrong s!"only {now} of {asked.together} actions for a core each ran at one time"
  else if whole && asked.failsOn.isSome && !fails then
    -- On the other machines it goes on until it is stopped, which it has to be: all have begun, so the one where it fails has too.
    while !(← work.stopped) && (← IO.monoMsNow) < since + patience do IO.sleep 1
    if !(← work.stopped) then
      w.wrong s!"action {id} was not stopped on {machine} in {patience} ms, though it was to fail on another machine"
  else
    -- On one of several machines it takes long, unless it fails there.
    let rounds ← if whole && !fails then pure 40 else IO.rand 0 3
    for _ in [0:rounds] do
      if ← work.stopped then break
      IO.sleep 1
  if whole && (← work.stopped) then
    let now ← IO.monoMsNow
    w.stoppedAt.atomically (modify fun m => m.insert id ((machine, now) :: m.getD id []))
  w.load.atomically (modify fun m =>
    let (used, taken) := m.getD machine (0, false)
    m.insert machine (used - (if whole then cores else asked.cores), taken && !whole))
  if !(← w.calm.get) && (← IO.rand 0 99) < 2 then
    if ← w.there.modifyGet fun there => ((there.erase machine).isEmpty, there.erase machine) then w.emptied.modify (· + 1)
    w.went.modify (· + 1)
    w.lostWith.atomically (modify fun m => m.insert id (m.getD id 0 + 1))
    l.fail true
    return
  let stopped ← work.stopped
  let ok := !fails && !stopped
  if ok then note fun (b, c, s) => (b, c, s + 1)
  if whole && fails && !stopped then
    -- The time is noted once the pool has heard, and whoever has the answer finds it: the answer comes after this step.
    w.failedAt.atomically do
      l.finish failed
      let now ← IO.monoMsNow
      modify (·.insert id now)
  else l.finish (if ok then succeeded else if stopped then { executed := { status := RPC_ABORTED } } else failed)
  line w machine l

/-- A machine: comes with three lines, and again whenever it went away, until all is over. All its old lines have ended by then, so
the pool knows that it went, and has to let it in under its name. -/
partial def machine (w : World) (name : String) (generation : Nat := 0) : IO Unit := do
  if ← w.over.get then return
  let has := s!"{cores} cpu, 1 {Platform.nodeKind name}"
  let node : Pool.Node := { name, address := name, location := if name == "c" then "rack1/ultra2" else "rack1/ultra1" }
  let token := s!"{name}-{generation}".toUTF8
  let mut lines := #[]
  for _ in [0:3] do
    match ← (w.pool.join token "" has (some node)).toBaseIO with
    | .ok l => lines := lines.push l
    | .error e => w.wrong s!"{name} was not let in again: {e}"; return
  w.there.modify (name :: ·)
  let threads ← lines.mapM fun l => IO.asTask (prio := .dedicated) (line w name l)
  for t in threads do
    if let .error e := ← IO.wait t then w.wrong s!"a line of {name} failed: {e}"
  machine w name (generation + 1)

/-- Waits until every machine is there, for at most twenty seconds. -/
def allThere (w : World) (when : String) : IO Unit := do
  for _ in [0:20000] do
    if (← w.there.get).length == machines.length then return
    IO.sleep 1
  w.wrong s!"not every machine is there {when}: {← w.there.get}"

/-- The answer to an action, which has twenty seconds to come. -/
def answerTo (w : World) (what : String) (t : Task (Except IO.Error Execution.Performed)) : IO (Option Execution.Performed) := do
  for _ in [0:20000] do
    if ← IO.hasFinished t then
      match t.get with
      | .ok performed => return some performed
      | .error e => w.wrong s!"{what} failed: {e}"; return none
    IO.sleep 1
  w.wrong s!"no answer in twenty seconds: {what}"
  return none

/-- Asks for one action, and checks its answer. -/
def ask (w : World) (id : Nat) (asked : Asked) (within : Bool) (leaves : Bool) : IO Unit := do
  let properties := if asked.nodes == 0 then [("devices", s!"{asked.cores} cpu")]
    else [("nodes", toString asked.nodes)] ++ if within then [("nodes-within", "ultra")] else []
  let bytes := action id properties
  w.asked.atomically (modify (·.insert bytes (id, asked)))
  -- Read before it is asked for: a machine that is away now, or goes from here on, may be why it does not run.
  let wentBefore ← w.went.get
  let emptiedBefore ← w.emptied.get
  let absent := (← w.there.get).length < machines.length
  let nobody := (← w.there.get).isEmpty
  let caller ← Execution.Caller.new
  let t ← IO.asTask (prio := .dedicated) (w.pool.run caller bytes none)
  if leaves then
    IO.sleep (← IO.rand 0 4).toUInt32
    caller.leave
  let what := s!"action {id} for {properties}"
  let some performed ← answerTo w what t | return
  let status := performed.executed.status
  let wentSince := (← w.went.get) - wentBefore
  let emptiedSince := (← w.emptied.get) - emptiedBefore
  let lost ← w.lostWith.atomically do return (← get).getD id 0
  -- Two machines are in one place and the third is in another, so there are not three in one.
  let possible := !(asked.nodes == 3 && within)
  -- An error has a reason. More cores than a worker has would be refused, but each has two. Whoever left may be told that nobody
  -- waits, or what the action came to without them: that it was stopped, or that it did not get its machines. An action for cores
  -- runs on any machine, so it is told that no worker is there only if none was: when it came, which is for good, or while it
  -- waited, after which it may ask again. Where an action fails on a machine, that machine says why, so nobody who stays is told
  -- that it was stopped.
  let noneWas : Option String :=
    if asked.nodes == 0 then
      (if leaves || nobody || emptiedSince > 0 then none else some "though whoever asked stayed, and a machine was there all the time")
    else if leaves || !possible || absent || wentSince > 0 then none
      else some "though whoever asked stayed, its machines were there, and none went away meanwhile"
  let unfounded : Option String :=
    if status == RPC_OK then none
    else if status == RPC_INTERNAL then (if leaves then none else some "though whoever asked stayed")
    else if status == RPC_UNAVAILABLE then noneWas
    else if status == RPC_ABORTED then
      (if asked.nodes != 0 && leaves then none else some "though whoever asked stayed")
    -- For workers that went, or for a platform that has none, and with no blob named: Bazel would not ask again after it.
    else if status == RPC_FAILED_PRECONDITION then
      (if !performed.executed.missing.isEmpty then some "with a blob named as missing"
        else if performed.executed.message.contains "is there that could run this" then noneWas
        else if asked.nodes == 0 && lost ≥ 3 && performed.executed.message.contains "workers went away while they ran this" then none
        else some s!"though it is not an action for cores that lost three workers: {lost} went away with it")
    else some "which is no answer to this"
  if let some why := unfounded then
    w.wrong s!"{what} was answered with status {status}, {why}: {performed.executed.message}"
  -- Counted, to be printed: what it asked for, and what came of it.
  let kind := if asked.nodes == 0 then s!"{asked.cores} cores" else s!"{asked.nodes} machines"
  let outcome := if performed.succeeded then "succeeded" else if status == RPC_OK then "failed" else s!"status {status}"
  w.tally.atomically (modify fun m => m.insert (kind, outcome) (m.getD (kind, outcome) 0 + 1))
  if asked.nodes != 0 then
    -- The test knows where it fails, and it runs to its end elsewhere unless it is stopped, which is another status.
    if status == RPC_OK && !performed.succeeded && !leaves && asked.failsOn.isNone then
      w.wrong s!"{what} was answered as a failure, though it was to fail on no machine, and whoever asked stayed"
    -- It was stopped in time where it went on, if it failed on a machine and the pool heard so from that machine.
    if let some since ← w.failedAt.atomically do return (← get)[id]? then
      let stopped ← w.stoppedAt.atomically do return (← get).getD id []
      for (machine, seen) in stopped do
        w.slowest.modify (max · (seen - since))
        if seen > since + stopWithin then
          w.wrong s!"action {id} went on for {seen - since} ms on {machine} after it failed on another machine"
    let (began, calledOff, done) ← w.members.atomically do return (← get).getD id (0, 0, 0)
    if began != 0 && began != asked.nodes then w.wrong s!"{what} began on {began} machines"
    if began != 0 && calledOff != 0 then w.wrong s!"{what} began on some machines and was called off on others"
    if performed.succeeded && done != asked.nodes then w.wrong s!"{what} succeeded, though only on {done} machines"

def round (seed rounds : Nat) : IO (Array String × Std.HashMap (String × String) Nat × Nat) := do
  IO.setRandSeed seed
  let w : World := {
    -- What the machines said, as one, in the order of `spec.claims.Combine.Rules`: an error of a machine's own first, then a
    -- failure, then that it was stopped. `impl.Combine` is not what is tried here.
    pool := ← Pool.new (grace := 50) fun all =>
      let statuses := all.map (·.executed.status)
      let status := match statuses.find? (fun s => s != RPC_OK && s != RPC_ABORTED) with
        | some broke => broke
        | none => if all.any (fun r => r.executed.status == RPC_OK && !r.succeeded) then RPC_OK
          else (statuses.find? (· != RPC_OK)).getD RPC_OK
      return { executed := { status }, succeeded := all.all (·.succeeded) }
    asked := ← Std.Mutex.new ∅, load := ← Std.Mutex.new ∅, members := ← Std.Mutex.new ∅, failedAt := ← Std.Mutex.new ∅
    stoppedAt := ← Std.Mutex.new ∅, there := ← IO.mkRef [], went := ← IO.mkRef 0, emptied := ← IO.mkRef 0,
    lostWith := ← Std.Mutex.new ∅, together := ← IO.mkRef 0
    tally := ← Std.Mutex.new ∅, slowest := ← IO.mkRef 0
    errors := ← Std.Mutex.new #[], calm := ← IO.mkRef false, over := ← IO.mkRef false }
  let workers ← machines.mapM fun name => IO.asTask (prio := .dedicated) (machine w name)
  allThere w "at first"
  let next ← IO.mkRef 0
  let callers ← (List.range 4).mapM fun _ => IO.asTask (prio := .dedicated) do
    for _ in [0:rounds] do
      -- Once something is wrong, the run says nothing more.
      if !(← w.errors.atomically get).isEmpty then break
      let id ← next.modifyGet fun n => (n, n + 1)
      let kind ← IO.rand 0 99
      let nodes := if kind < 70 then 0 else (kind - 70) / 10 + 1
      -- Three in ten of those for several machines fail on one of them.
      let (chance, rank) := (← IO.rand 0 9, ← IO.rand 0 (nodes - 1))
      let failsOn := if nodes != 0 && chance < 3 then some rank else none
      let asked : Asked := { cores := if kind < 55 then 1 else if kind < 70 then 2 else 0, nodes, failsOn }
      ask w id asked (within := (← IO.rand 0 3) == 0) (leaves := (← IO.rand 0 9) == 0)
  for t in callers do
    if let .error e := ← IO.wait t then w.wrong s!"a caller failed: {e}"
  -- No machine goes any more. Each action has its answer, so no line has one, and a machine that went is back once its lines have ended.
  w.calm.set true
  allThere w "in the end"
  let last (asked : Asked) (properties : List (String × String)) := do
    let id ← next.modifyGet fun n => (n, n + 1)
    w.asked.atomically (modify (·.insert (action id properties) (id, asked)))
    let t ← IO.asTask (prio := .dedicated) (w.pool.run (← Execution.Caller.new) (action id properties) none)
    pure (s!"the last action {id} for {properties}", t)
  -- Every machine can be had again, by one action for all.
  let (what, t) ← last { cores := 0, nodes := machines.length } [("nodes", toString machines.length)]
  if let some performed ← answerTo w what t then
    if !performed.succeeded then
      w.wrong s!"not every machine can be had in the end: {what} was answered with status {performed.executed.status}"
  -- And every core, by as many actions for one core each as there are cores, which all run at one time.
  let all := machines.length * cores
  let each ← (List.range all).mapM fun _ => last { cores := 1, nodes := 0, together := all } [("devices", "1 cpu")]
  for (what, t) in each do
    if let some performed ← answerTo w what t then
      if performed.executed.status != RPC_OK then
        w.wrong s!"not every core can be had in the end: {what} was answered with status {performed.executed.status}"
  w.over.set true
  for (used, taken) in (← w.load.atomically get).values do
    if used != 0 || taken then w.wrong s!"a machine has {used} cores in use in the end"
  discard <| pure workers
  return (← w.errors.atomically get, ← w.tally.atomically get, ← w.slowest.get)

public def main (args : List String) : IO UInt32 := do
  let seeds := (args.head?.bind (·.toNat?)).getD 4
  let rounds := ((args.drop 1).head?.bind (·.toNat?)).getD 60
  -- The clock alone is the same for copies of the test that start together.
  let first := (← IO.monoMsNow) + (← IO.getRandomBytes 4).foldl (fun n b => n * 256 + b.toNat) 0
  let mut tally : Std.HashMap (String × String) Nat := ∅
  let mut slowest := 0
  for seed in [first:first + seeds] do
    let (errors, counted, slow) ← round seed rounds
    tally := counted.fold (init := tally) fun all key n => all.insert key (all.getD key 0 + n)
    slowest := max slowest slow
    if !errors.isEmpty then
      IO.eprintln s!"with seed {seed}:"
      for e in errors.toList.take 20 do IO.eprintln s!"  {e}"
      -- Threads that still wait do not keep the process.
      IO.Process.exit 1
  -- For whoever reads the log: nothing is required of these numbers.
  let counted := tally.toArray.qsort fun a b => a.1.1 < b.1.1 || (a.1.1 == b.1.1 && a.1.2 < b.1.2)
  for kind in (counted.map (·.1.1)).toList.eraseDups do
    let outcomes := (counted.filter (·.1.1 == kind)).map fun ((_, outcome), n) => s!"{n} {outcome}"
    IO.println s!"  for {kind}: {", ".intercalate outcomes.toList}"
  IO.println s!"  the longest that a machine went on after a failure on another: {slowest} ms"
  IO.println s!"{seeds} runs of {4 * rounds} actions, as expected"
  IO.Process.exit 0
