module

import impl.Platform
import impl.Schedule.History

/-! What the queue of a platform does with a topology, as a story, and how long it takes when it is full. That it
is right at all is proved: see `impl.Claims`. -/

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

/-- Time for each action that comes and goes, with this many waiting. -/
def full (has : String) (kinds waiting : Nat) (asks : Nat → String) : Story Unit := do
  join has
  for i in [0:waiting] do
    let r ← request (asks (i % kinds))
    modify fun s => { s with queue := s.queue.arrive r }
  let mut running ← start
  let begin ← IO.monoNanosNow
  let rounds := 200
  for i in [0:rounds] do
    let some a := running.head? | throw (.userError "nothing runs")
    let started ← leave a
    let (_, more) ← arrive (asks (i % kinds))
    running := running.tail ++ started ++ more
  IO.println s!"{has}, {waiting} waiting, {kinds} kinds of them: {((← IO.monoNanosNow) - begin) / 1000 / rounds} us for one to leave and one to come"

public def main : IO UInt32 := do
  topology.run' {}
  overtaking.run' {}
  (full "8 cpu" 1 10000 fun _ => "1 cpu").run' {}
  (full "64 cpu" 1 10000 fun _ => "1 cpu").run' {}
  (full "64 cpu" 8 10000 fun i => s!"{i + 1} cpu").run' {}
  (full "2 socket(32 cpu), 2 board(2 pair(2 gpu))" 4 10000
    fun i => ["1 cpu", "4 cpu in socket", "2 gpu in pair, 2 cpu", "4 gpu in board"][i]!).run' {}
  return 0
