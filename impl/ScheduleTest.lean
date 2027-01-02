module

import impl.Platform
import spec.claims.Schedule.History

/-! What the queue of a platform does with a topology, as a story, and how long it takes when it is full. That it is right at all is proved:
see `spec.claims.Schedule`. -/

open Schedule

def check (ok : Bool) (message : String) : IO Unit := do
  if !ok then throw (.userError message)

/-- A queue whose names for devices are the same for workers and actions. -/
structure Site where
  queue : Queue := {}
  names : Platform.Names := {}

abbrev Story := StateT Site IO

def join (has : String) : Story Unit := do
  let items ← IO.ofExcept ((Platform.readItems has).mapError IO.userError)
  let (shape, names) ← IO.ofExcept (((Platform.shapeOf items).run (← get).names).mapError IO.userError)
  modify fun s => { queue := s.queue.join shape, names }

def request (devices : String) (within : String := "") : Story device_request := do
  let properties := #[("devices", devices)] ++ if within.isEmpty then #[] else #[("within", within)]
  let wanted ← IO.ofExcept ((Platform.wanted properties).mapError IO.userError)
  let (request, names) ← IO.ofExcept ((wanted.asked.request.run (← get).names).mapError IO.userError)
  modify fun s => { s with names }
  return request

def start : Story (List Nat) := modifyGet fun s =>
  let (queue, starts) := s.queue.start
  (starts.reverse.map (·.action), { s with queue })

/-- An action comes. Gives its number, and which ones start then. -/
def arrive (devices : String) (within : String := "") : Story (Nat × List Nat) := do
  let r ← request devices within
  let number := (← get).queue.nextAction
  modify fun s => { s with queue := s.queue.arrive r }
  return (number, ← start)

def leave (action : Nat) : Story (List Nat) := do
  modify fun s => { s with queue := s.queue.leave action }
  start

def topology : Story Unit := do
  -- Two pairs, and a quad of two pairs.
  join "2 pair(2 gpu), quad(2 pair(2 gpu))"
  let (four, now) ← arrive "4 gpu in quad"
  check (now == [four]) "the quad was free"
  let (pairs, now) ← arrive "2 gpu in pair, 2 gpu in pair"
  check (now == [pairs]) "two pairs were free"
  let (mixed, now) ← arrive "2 gpu in pair, 1 gpu, 1 gpu"
  check now.isEmpty "nothing was free"
  check ((← leave pairs) == [mixed]) "a pair and two singles fit on two pairs"
  let (together, now) ← arrive "2 gpu in pair, 2 gpu in pair" "quad"
  check now.isEmpty "the quad was taken"
  discard <| leave mixed
  check ((← leave four) == [together]) "two pairs fit in the quad"
  check (!(← get).queue.accepts (← request "4 gpu in pair")) "accepted four in a pair"
  check (!(← get).queue.accepts (← request "2 gpu in pair" "tray")) "accepted a group that is not there"

def overtaking : Story Unit := do
  join "2 gpu"
  let (first, _) ← arrive "1 gpu"
  let (both, now) ← arrive "2 gpu"
  check now.isEmpty "one was taken"
  -- Small ones use the other one meanwhile, for so long.
  for i in [0:MAX_OVERTAKEN] do
    let (small, now) ← arrive "1 gpu"
    check (now == [small]) s!"the {i}th small one waits"
    check (← leave small).isEmpty "something else started"
  let (late, now) ← arrive "1 gpu"
  check now.isEmpty "it was overtaken too often"
  check ((← leave first) == [both]) "the large one did not get its turn"
  check ((← leave both) == [late]) "the last one was forgotten"

/-- What one waits for is held on one quad, and the others go on with the rest, however many there are. -/
def holding : Story Unit := do
  join "4 cpu, 2 quad(4 gpu)"
  -- Three have some of one quad, and one of the other.
  let (a, _) ← arrive "1 gpu"
  let (b, _) ← arrive "1 gpu"
  let (c, _) ← arrive "1 gpu"
  let (d, now) ← arrive "2 gpu in quad"
  check (now == [d]) "nothing fits in the other quad"
  let (all, now) ← arrive "4 gpu in quad"
  check now.isEmpty "both quads had some taken"
  for i in [0:MAX_OVERTAKEN] do
    let (small, now) ← arrive "1 gpu"
    check (now == [small]) s!"the {i}th small one waits"
    check (← leave small).isEmpty "something else started"
  -- The quad where one has two is held. One GPU of the other is free, and all cores are.
  let mut waiting := []
  for i in [0:100] do
    let (small, now) ← arrive "1 gpu"
    check (now == [small]) s!"the {i}th small one after that waits"
    let (core, now) ← arrive "1 cpu"
    check (now == [core]) s!"the {i}th waits for a core"
    let (two, now) ← arrive "1 gpu"
    check now.isEmpty "it got a GPU that is held"
    waiting := waiting ++ [two]
    -- Whichever of them has it, the one GPU that is not held goes from one to the next.
    check ((← leave small) == waiting.take 1) "the free one was not used"
    discard <| leave core
    check (← leave (waiting.head!)).isEmpty "something else started"
    waiting := waiting.tail
  check ((← leave d) == [all]) "the large one did not start once its quad was free"
  for x in [a, b, c, all] do discard <| leave x

/-- It changes to devices of which fewer are busy, and what comes meanwhile gets the others. -/
def changing : Story Unit := do
  join "2 quad(4 gpu)"
  let (left, _) ← arrive "1 gpu, 1 gpu, 1 gpu" "quad"
  let mut ones := []
  for _ in [0:4] do
    let (one, now) ← arrive "1 gpu"
    check (now == [one]) "there was one free"
    ones := ones ++ [one]
  let (all, _) ← arrive "4 gpu in quad"
  for i in [0:MAX_OVERTAKEN] do
    let (small, now) ← arrive "1 gpu"
    check (now == [small]) s!"the {i}th small one waits"
    check (← leave small).isEmpty "something else started"
  let held : Story Nat := do
    let some h := (← get).queue.lines.findSome? (·.hold) | throw (.userError "nothing is held")
    return h.busy (← get).queue.workers
  check ((← held) == 3) "not the quad with fewer busy ones"
  -- Three of the other quad become free at once, and the last one there is all that is waited for now.
  let [first, second, third, fourth] := ones | throw (.userError "not four")
  check (← leave left).isEmpty "something started"
  check ((← held) == 1) "it still waits for more"
  for one in [second, third, fourth] do
    let (other, now) ← arrive "1 gpu"
    check (now == [other]) "the quad that is not held any more is not used"
    check (← leave one).isEmpty "started too early"
  check ((← leave first) == [all]) "the large one did not start"

/-- An action that runs on several machines is one for each of them here, which only that machine could run. The one for its last
machine holds that machine once it was overtaken often enough, though `MAX_HOLDS` older actions hold devices of another worker: so its
other machines do not wait with nothing to do for as long as those wait. -/
def lastMachine : Story Unit := do
  join "1 gpu, 8 cpu"
  join "4 cpu, 1 second"
  join "4 cpu, 1 first"
  -- One has the GPU for long, and as many as may hold devices wait for it, each for something else.
  let (long, _) ← arrive "1 gpu"
  for cores in [1:MAX_HOLDS + 1] do
    check (← arrive s!"1 gpu, {cores} cpu").2.isEmpty "the GPU was taken"
  for i in [0:MAX_OVERTAKEN] do
    let (small, now) ← arrive "1 cpu"
    check (now == [small]) s!"the {i}th small one waits"
    check (← leave small).isEmpty "something else started"
  check (((← get).queue.lines.filter (·.hold.isSome)).length == MAX_HOLDS) "not all of them hold devices"
  -- Two small ones run on the second machine when the action comes. Its first machine is free.
  let mut running := []
  for _ in [0:2] do
    let (small, now) ← arrive "1 cpu"
    check (now == [small]) "a small one waits for the second machine"
    running := running ++ [small]
  let (first, now) ← arrive "4 cpu, 1 first"
  check (now == [first]) "the first machine was free"
  let (second, now) ← arrive "4 cpu, 1 second"
  check now.isEmpty "the second machine was busy"
  -- Small ones keep coming, each before another is done: so the machine is never free by itself.
  for i in [0:MAX_OVERTAKEN] do
    let (small, now) ← arrive "1 cpu"
    check (now == [small]) s!"the {i}th small one after that waits"
    check (← leave running.head!).isEmpty "the second machine was free"
    running := running.tail ++ [small]
  -- Now it holds the machine: no more start there, and it starts once those that run are done.
  check (← arrive "1 cpu").2.isEmpty "a small one started on a machine that is held"
  check (← leave running.head!).isEmpty "the second machine was free"
  check ((← leave running.tail.head!) == [second]) "the action did not get its last machine"
  check ((← get).queue.workers.any (·.holders.contains (some long))) "the long one is done"

/-- Two large ones that are overtaken at the same time hold different devices, if there are enough. -/
def apart : Story Unit := do
  join "quad(4 gpu)"
  join "quad(4 gpu)"
  let mut ones := []
  for _ in [0:8] do ones := ones ++ [(← arrive "1 gpu").1]
  discard <| arrive "4 gpu in quad"
  discard <| arrive "3 gpu in quad"
  for _ in [0:MAX_OVERTAKEN] do
    check ((← get).queue.lines.all (·.hold.isNone)) "something is held too early"
    let (next, now) ← arrive "1 gpu"
    check now.isEmpty "a small one started, though all is taken"
    let first :: rest := ones | throw (.userError "nothing runs")
    check ((← leave first) == [next]) "the small one did not start"
    ones := rest ++ [next]
  let holds := (← get).queue.lines.filterMap (·.hold)
  check (holds.length == 2) "not both hold something"
  check ((holds.map (·.worker)).eraseDups.length == 2) "both hold devices of one worker"
  for one in ones do discard <| leave one
  check (← get).queue.lines.isEmpty "one of them still waits"

/-- A small one goes where it breaks no pair, though another worker comes first. -/
def choosing : Story Unit := do
  join "2 pair(2 gpu)"
  join "2 pair(2 gpu)"
  -- The first worker has one pair taken, and the second one GPU.
  let (whole, _) ← arrive "2 gpu in pair, 2 gpu in pair"
  let (one, _) ← arrive "1 gpu"
  let (pair, _) ← arrive "2 gpu in pair"
  discard <| leave whole
  let (small, _) ← arrive "1 gpu"
  let workers := (← get).queue.workers
  let workerOf (a : Nat) : Option Nat := (workers.find? (·.holders.contains (some a))).map (·.id)
  check (workerOf small == workerOf one) "it broke a pair of the first worker"
  check (workerOf pair == some 1) "the pair is elsewhere"

/-- Time for each action that comes and goes, with this many waiting. -/
def full (workers : Nat) (has : String) (kinds waiting : Nat) (asks : Nat → String) : Story Unit := do
  for _ in [0:workers] do join has
  for i in [0:waiting] do
    let r ← request (asks (i % kinds))
    modify fun s => { s with queue := s.queue.arrive r }
  let mut running ← start
  let begin ← IO.monoNanosNow
  let rounds := 200
  let mut longest := 0
  for i in [0:rounds] do
    let before ← IO.monoNanosNow
    let some a := running.head? | throw (.userError "nothing runs")
    let started ← leave a
    let (_, more) ← arrive (asks (i % kinds))
    running := running.tail ++ started ++ more
    longest := max longest ((← IO.monoNanosNow) - before)
  let each := ((← IO.monoNanosNow) - begin) / 1000 / rounds
  IO.println s!"{workers} x {has}, {waiting} waiting, {kinds} kinds of them: \
    {each} us for one to leave and one to come, at most {longest / 1000}"

/-- To measure how long it takes with many workers, build with `-c opt` and give their number: `--test_arg=100`. -/
public def main (args : List String) : IO UInt32 := do
  let many := (args.head?.bind (·.toNat?)).getD 10
  topology.run' {}
  overtaking.run' {}
  holding.run' {}
  changing.run' {}
  lastMachine.run' {}
  apart.run' {}
  choosing.run' {}
  (full 1 "8 cpu" 1 10000 fun _ => "1 cpu").run' {}
  (full 1 "64 cpu" 1 10000 fun _ => "1 cpu").run' {}
  (full 1 "64 cpu" 8 10000 fun i => s!"{i + 1} cpu").run' {}
  (full 1 "2 socket(32 cpu), 2 board(2 pair(2 gpu))" 4 10000
    fun i => ["1 cpu", "4 cpu in socket", "2 gpu in pair, 2 cpu", "4 gpu in board"][i]!).run' {}
  (full many "2 socket(32 cpu), 2 board(2 pair(2 gpu))" 4 100000
    fun i => ["1 cpu", "4 cpu in socket", "2 gpu in pair, 2 cpu", "4 gpu in board"][i]!).run' {}
  (full many "64 cpu" 1 100 fun _ => "1 cpu").run' {}
  (full (many / 10) "64 cpu" 200 1000 fun i => s!"{i % 50 + 1} cpu, {i / 50 + 1} cpu").run' {}
  return 0
