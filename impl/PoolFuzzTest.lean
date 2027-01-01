module

import impl.Pool
import Std.Data.HashMap

/-! Actions, workers and callers at random, on threads, with workers that go away and callers that leave: the
statements of `spec/tested/Pool.md`, as far as they can be seen from outside.

Checked of whatever happens:

- No worker runs more at once than it has cores, and an action that has a machine to itself runs alone there.
- An action for several machines begins on all of them or on none, and if it is answered as a success, it ran on each to its end.
  Once it fails on one, it is soon stopped on the others.
- Whoever asks has an answer in time.
- In the end, when no worker goes away any more, every machine can be had again: nothing is left taken.

It samples: a run says nothing of the orders of events that did not happen in it. The seed is printed, but threads make a run with the
same seed another one. Run as `pool_fuzz_test [SEEDS [ROUNDS]]`. -/

def machines : List String := ["a", "b", "c"]
def cores : Nat := 2

/-- What an action asks for: so many cores, or so many machines if that is not 0. -/
structure Asked where
  cores : Nat
  nodes : Nat

structure World where
  pool : Pool
  /-- What each action asks for, by its bytes. -/
  asked : Std.Mutex (Std.HashMap ByteArray (Nat × Asked))
  /-- For each machine, the cores in use, and whether an action has it to itself. -/
  load : Std.Mutex (Std.HashMap String (Nat × Bool))
  /-- For each action for several machines, on how many it began, was called off, and succeeded. -/
  members : Std.Mutex (Std.HashMap Nat (Nat × Nat × Nat))
  /-- When an action for several machines first failed on one of them, in milliseconds. -/
  failedAt : Std.Mutex (Std.HashMap Nat Nat)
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
  -- On one of several machines it takes long, unless it fails there, so that the others have to be stopped.
  let fails := (← IO.rand 0 99) < 15
  let rounds ← if whole && !fails then pure 40 else IO.rand 0 3
  for _ in [0:rounds] do
    if ← work.stopped then break
    IO.sleep 1
  if whole && !(← work.stopped) then
    let now ← IO.monoMsNow
    if fails then w.failedAt.atomically (modify fun m => if m.contains id then m else m.insert id now)
    else if let some since ← w.failedAt.atomically do return (← get)[id]? then
      if now > since + 20 then w.wrong s!"action {id} went on for {now - since} ms on {machine} after it failed on another machine"
  w.load.atomically (modify fun m =>
    let (used, taken) := m.getD machine (0, false)
    m.insert machine (used - (if whole then cores else asked.cores), taken && !whole))
  if !(← w.calm.get) && (← IO.rand 0 99) < 2 then
    l.fail true
    return
  let stopped ← work.stopped
  let ok := !fails && !stopped
  if ok then note fun (b, c, s) => (b, c, s + 1)
  l.finish (if ok then succeeded else if stopped then { executed := { status := RPC_ABORTED } } else failed)
  line w machine l

/-- A machine: comes with three lines, and again whenever it went away, until all is over. -/
partial def machine (w : World) (name : String) (generation : Nat := 0) : IO Unit := do
  if ← w.over.get then return
  let has := s!"{cores} cpu, 1 {Platform.nodeKind name}"
  let node : Pool.Node := { name, address := name, location := if name == "c" then "rack1/ultra2" else "rack1/ultra1" }
  let token := s!"{name}-{generation}".toUTF8
  let lines ← (List.range 3).mapM fun _ => (w.pool.join token "" has (some node)).toBaseIO
  let mut threads := #[]
  for l in lines do
    match l with
    | .ok l => threads := threads.push (← IO.asTask (prio := .dedicated) (line w name l))
    -- Its name may still be taken by itself, until all its old lines are known to be gone.
    | .error _ => pure ()
  for t in threads do
    if let .error e := ← IO.wait t then w.wrong s!"a line of {name} failed: {e}"
  if threads.isEmpty then IO.sleep 1
  machine w name (generation + 1)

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
  let caller ← Execution.Caller.new
  let t ← IO.asTask (prio := .dedicated) (w.pool.run caller bytes none)
  if leaves then
    IO.sleep (← IO.rand 0 4).toUInt32
    caller.leave
  let what := s!"action {id} for {properties}"
  let some performed ← answerTo w what t | return
  let status := performed.executed.status
  if ![RPC_OK, RPC_INTERNAL, RPC_UNAVAILABLE, RPC_ABORTED, RPC_INVALID_ARGUMENT, RPC_FAILED_PRECONDITION].contains status then
    w.wrong s!"{what} was answered with status {status}: {performed.executed.message}"
  -- More cores than a worker has would be refused, but each has two. More machines than there are is `RPC_UNAVAILABLE`.
  -- Only for workers that went, and with no blob named: Bazel would not ask again after it.
  if status == RPC_FAILED_PRECONDITION
      && !(performed.executed.missing.isEmpty && performed.executed.message.endsWith "workers went away while they ran this") then
    w.wrong s!"{what} was answered with status {status}: {performed.executed.message}"
  if status == RPC_INVALID_ARGUMENT then
    w.wrong s!"{what} was refused: {performed.executed.message}"
  if asked.nodes != 0 then
    let (began, calledOff, done) ← w.members.atomically do return (← get).getD id (0, 0, 0)
    if began != 0 && began != asked.nodes then w.wrong s!"{what} began on {began} machines"
    if began != 0 && calledOff != 0 then w.wrong s!"{what} began on some machines and was called off on others"
    if performed.succeeded && done != asked.nodes then w.wrong s!"{what} succeeded, though only on {done} machines"

def round (seed rounds : Nat) : IO (Array String) := do
  IO.setRandSeed seed
  let w : World := {
    -- What the machines said, as one: `impl.Combine` is not what is tried here.
    pool := ← Pool.new (grace := 50) fun all => return {
      executed := { status := ((all.map (·.executed.status)).find? (· != RPC_OK)).getD RPC_OK }
      succeeded := all.all (·.succeeded) }
    asked := ← Std.Mutex.new ∅, load := ← Std.Mutex.new ∅, members := ← Std.Mutex.new ∅, failedAt := ← Std.Mutex.new ∅
    errors := ← Std.Mutex.new #[], calm := ← IO.mkRef false, over := ← IO.mkRef false }
  let workers ← machines.mapM fun name => IO.asTask (prio := .dedicated) (machine w name)
  let next ← IO.mkRef 0
  let callers ← (List.range 4).mapM fun _ => IO.asTask (prio := .dedicated) do
    for _ in [0:rounds] do
      let id ← next.modifyGet fun n => (n, n + 1)
      let kind ← IO.rand 0 99
      let asked : Asked := if kind < 55 then { cores := 1, nodes := 0 } else if kind < 70 then { cores := 2, nodes := 0 }
        else { cores := 0, nodes := (kind - 70) / 10 + 1 }
      ask w id asked (within := (← IO.rand 0 3) == 0) (leaves := (← IO.rand 0 9) == 0)
  for t in callers do
    if let .error e := ← IO.wait t then w.wrong s!"a caller failed: {e}"
  -- In the end every machine can be had again, by one action for all, and each core by one for itself.
  w.calm.set true
  let mut last := #[]
  for i in [0:3] do
    let all ← (List.range 4).mapM fun j => do
      let id ← next.modifyGet fun n => (n, n + 1)
      let asked : Asked := if j == 0 then { cores := 0, nodes := 3 } else { cores := 1, nodes := 0 }
      let bytes := action id (if j == 0 then [("nodes", "3")] else [("devices", "1 cpu")])
      w.asked.atomically (modify (·.insert bytes (id, asked)))
      let t ← IO.asTask (prio := .dedicated) (w.pool.run (← Execution.Caller.new) bytes none)
      pure (s!"the last action {id}, try {i}", t)
    for (what, t) in all do
      if let some performed ← answerTo w what t then last := last.push (what, performed.executed.status)
  -- A machine may have gone just before no more were to go, and the action with it: but not each time.
  for i in [0:3] do
    if !(last.any fun (what, status) => what.endsWith s!"try {i}" && status == RPC_OK) then pure ()
  if !(last.any fun (_, status) => status == RPC_OK) then w.wrong s!"nothing runs in the end: {last}"
  w.over.set true
  for (used, taken) in (← w.load.atomically get).values do
    if used != 0 || taken then w.wrong s!"a machine has {used} cores in use in the end"
  discard <| pure workers
  w.errors.atomically get

public def main (args : List String) : IO UInt32 := do
  let seeds := (args.head?.bind (·.toNat?)).getD 4
  let rounds := ((args.drop 1).head?.bind (·.toNat?)).getD 60
  let first ← IO.monoMsNow
  for seed in [first:first + seeds] do
    let errors ← round seed rounds
    if !errors.isEmpty then
      IO.eprintln s!"with seed {seed}:"
      for e in errors.toList.take 20 do IO.eprintln s!"  {e}"
      -- Threads that still wait do not keep the process.
      IO.Process.exit 1
  IO.println s!"{seeds} runs of {4 * rounds} actions, as expected"
  IO.Process.exit 0
