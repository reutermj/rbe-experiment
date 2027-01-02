module

import impl.Platform
import impl.Sha256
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

/-- The key of actions that were sent a text: `sentKey` in `impl.Affinity`. -/
def sent (value : String) : Affinity.Key := .sent (Sha256.hash value.toUTF8)

def start : Story (List Nat) := modifyGet fun s =>
  let (queue, starts) := s.queue.start
  (starts.reverse.map (·.action), { s with queue })

/-- What an action says that has a key: that it is `preferred`, or `exclusive`. -/
def said (exclusive : Bool) (key : Affinity.Key) : Affinity.Said := { key, mode := if exclusive then .exclusive else .preferred }

/-- An action comes, with a key if it has one, which it may say is `exclusive`. Gives its number, and which ones start then. -/
def arrive (devices : String) (within : String := "") (key : Option String := none) (exclusive : Bool := false) :
    Story (Nat × List Nat) := do
  let r ← request devices within
  let number := (← get).queue.nextAction
  modify fun s => { s with queue := s.queue.arrive r (key.map fun k => said exclusive (sent k)) }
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

/-- Many small ones that can all start at the same moment: as many overtake the large one as may, and the others wait, as what the large
one holds from then on is all of the worker. -/
def overtakingAtOnce : Story Unit := do
  join "64 cpu"
  let (first, _) ← arrive "24 cpu"
  let (all, now) ← arrive "64 cpu"
  check now.isEmpty "some were taken"
  -- Forty come before anybody looks who can start.
  let small ← request "1 cpu"
  for _ in [0:40] do modify fun s => { s with queue := s.queue.arrive small none }
  let now ← start
  check (now.length == MAX_OVERTAKEN) s!"{now.length} small ones overtook the large one at once"
  for a in now do check (← leave a).isEmpty "a small one started on what is held"
  check ((← leave first) == [all]) "the large one did not get its turn"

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
  -- One more than may keep another from holding devices: it is overtaken as often, and does not start to hold any.
  let (ninth, now) ← arrive "1 gpu, 1 cpu, 1 cpu"
  check now.isEmpty "the GPU was taken"
  for i in [0:MAX_OVERTAKEN] do
    let (small, now) ← arrive "1 cpu"
    check (now == [small]) s!"the {i}th small one waits"
    check (← leave small).isEmpty "something else started"
  check (((← get).queue.lines.filter (·.hold.isSome)).length == MAX_HOLDS) "not just as many hold devices as may keep another from it"
  check ((← get).queue.lines.any fun l => l.first == ninth && l.hold.isNone) "the ninth holds devices"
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

/-- Older actions that hold other devices than an action asks for do not keep it from holding some. As many as may keep another from
it wait for a GPU that is busy for long, and hold cores beside it. A younger one wants all FPGAs, while small ones keep some of these
busy: it holds them once it was overtaken often enough, and starts when the small ones are done. -/
def otherDevices : Story Unit := do
  join "1 gpu, 8 cpu, 4 fpga"
  let (long, _) ← arrive "1 gpu"
  for cores in [1:MAX_HOLDS + 1] do
    check (← arrive s!"1 gpu, {cores} cpu").2.isEmpty "the GPU was taken"
  for i in [0:MAX_OVERTAKEN] do
    let (small, now) ← arrive "1 cpu"
    check (now == [small]) s!"the {i}th small one waits for a core"
    check (← leave small).isEmpty "something else started"
  check (((← get).queue.lines.filter (·.hold.isSome)).length == MAX_HOLDS) "not just as many hold devices as may keep another from it"
  -- A small one has an FPGA when the large one comes, and the next comes each time before that is done.
  let (one, _) ← arrive "1 fpga"
  let mut running := one
  let (all, now) ← arrive "4 fpga"
  check now.isEmpty "an FPGA was taken"
  for i in [0:MAX_OVERTAKEN] do
    let (small, now) ← arrive "1 fpga"
    check (now == [small]) s!"the {i}th small one waits for an FPGA"
    check (← leave running).isEmpty "all FPGAs were free"
    running := small
  -- Now it holds the FPGAs, though none of the older ones has started or left: no more start there.
  check (← arrive "1 fpga").2.isEmpty "a small one started on FPGAs that are held"
  check ((← leave running) == [all]) "the large one did not get the FPGAs"
  check ((← get).queue.workers.any (·.holders.contains (some long))) "the long one is done"

/-- An action goes where one of its key last started, if there is room, and elsewhere at once if there is not, or if that worker
went. One with another key, or none, goes where it would in any case. -/
def home : Story Unit := do
  join "2 cpu"
  join "2 cpu"
  let on (action : Nat) : Story (Option Nat) :=
    return ((← get).queue.workers.find? (·.holders.contains (some action))).map (·.id)
  -- The first worker is full when the first action of the key comes, so that starts on the second one.
  let (full, _) ← arrive "2 cpu"
  let (first, now) ← arrive "1 cpu" (key := some "k")
  check (now == [first] && (← on first) == some 1) "the first of its key did not start on the worker with room"
  discard <| leave full
  discard <| leave first
  -- One without a key goes to the first worker. The next without a home goes there too, as that leaves the other worker whole. But
  -- the next of the key goes to the second worker.
  let (plain, _) ← arrive "1 cpu"
  check ((← on plain) == some 0) "one without a key did not go to the first worker"
  let (second, now) ← arrive "1 cpu" (key := some "k")
  check (now == [second] && (← on second) == some 1) "it did not start where its key last did"
  let (other, _) ← arrive "1 cpu" (key := some "another")
  check ((← on other) == some 0) "one with another key did not go where one without a home goes"
  -- With no room at its home, one of the key starts elsewhere at once, and that is the home then.
  let (third, _) ← arrive "1 cpu" (key := some "k")
  discard <| leave plain
  let (fourth, now) ← arrive "1 cpu" (key := some "k")
  check ((← on third) == some 1 && now == [fourth] && (← on fourth) == some 0) "it waited for its home, or did not start there"
  discard <| leave third
  discard <| leave second
  let (fifth, _) ← arrive "1 cpu" (key := some "k")
  check ((← on fifth) == some 1) "with no room at its new home, it did not start where there was some"
  -- The home goes: the next of the key starts on what is left.
  for action in [other, fourth, fifth] do discard <| leave action
  modify fun s => { s with queue := s.queue.lose 1 }
  let (last, now) ← arrive "1 cpu" (key := some "k")
  check (now == [last] && (← on last) == some 0) "it did not start at once when its home had gone"
  discard <| leave last
  check ((← get).queue.keys.isEmpty) "a key is kept of an action that does not wait"

/-- Actions that say `exclusive`: a worker runs those of one key at a time, beside any that do not say it. One of another key goes
to another worker, or waits for those of the first key to be done, and no younger one of the first key starts there meanwhile. -/
def exclusive : Story Unit := do
  join "4 cpu"
  join "4 cpu"
  let on (action : Nat) : Story (Option Nat) :=
    return ((← get).queue.workers.find? (·.holders.contains (some action))).map (·.id)
  let (a1, now) ← arrive "1 cpu" (key := some "a") (exclusive := true)
  check (now == [a1] && (← on a1) == some 0) "the first of a key did not start on the first worker"
  -- One of another key goes to the second worker, though the first has room and comes first.
  let (b1, now) ← arrive "1 cpu" (key := some "b") (exclusive := true)
  check (now == [b1] && (← on b1) == some 1) "one of another key did not go to the worker without a key"
  -- One of the same key, one without a key and one that only prefers the other key run beside them.
  let (a2, now) ← arrive "1 cpu" (key := some "a") (exclusive := true)
  check (now == [a2] && (← on a2) == some 0) "one of the same key did not start beside the first"
  let (plain, now) ← arrive "1 cpu"
  check (now == [plain] && (← on plain) == some 0) "one without a key did not start where it would without any keys"
  let (prefers, now) ← arrive "1 cpu" (key := some "b")
  check (now == [prefers] && (← on prefers) == some 1) "one that prefers a key did not start at its home"
  -- A third key waits, though both workers have room: each runs another key.
  let (c1, now) ← arrive "1 cpu" (key := some "c") (exclusive := true)
  check now.isEmpty "one of a third key started beside another key"
  -- A younger one of the first key does not start on its worker any more: the one of the third key is older, and could run there.
  let (a3, now) ← arrive "1 cpu" (key := some "a") (exclusive := true)
  check now.isEmpty "a younger one of a key started where an older one of another key waits"
  check ((← get).queue.lines.length == 2) "those of two keys wait in one line, or not each key in one"
  -- What does not say `exclusive` waits for none of this, and is in a line of its own.
  let (other, now) ← arrive "1 cpu"
  check (now == [other]) "one without a key waited for a key"
  -- The first worker is the third key's once those of the first key are done there, and not before.
  check (← leave a1).isEmpty "one of a third key started while one of the first key ran"
  check ((← leave a2) == [c1] && (← on c1) == some 0) "the third key did not get the worker that the first key left"
  -- The younger one of the first key goes where the second key was, as its home runs the third key now.
  check ((← leave b1) == [a3] && (← on a3) == some 1) "the first key did not get the worker that the second key left"
  for action in [plain, prefers, other, c1, a3] do discard <| leave action
  check ((← get).queue.workers.all (·.tenants.isEmpty)) "a worker still has a key when nothing runs"

/-- An action that says `exclusive` does not begin to hold devices on a worker that is closed to it, however often it is overtaken:
they would have nothing to do until the other key is done there, and others would wait for them. -/
def closedHolds : Story Unit := do
  join "8 cpu"
  let (tenant, _) ← arrive "1 cpu" (key := some "a") (exclusive := true)
  -- Nine keys wait for the worker that the first key has.
  let mut keys := []
  for i in [0:9] do
    let (next, now) ← arrive "1 cpu" (key := some s!"k{i}") (exclusive := true)
    check now.isEmpty "one of another key started beside the first"
    keys := keys ++ [next]
  -- Short ones without a key come and go, more often than an action is overtaken before it holds devices.
  for i in [0:MAX_OVERTAKEN + 4] do
    let (small, now) ← arrive "1 cpu"
    check (now == [small]) s!"the {i}th small one waits"
    check (← leave small).isEmpty "something else started"
  check ((← get).queue.lines.all (·.hold.isNone)) "an action holds devices on a worker that is closed to it"
  -- So one without a key that wants all that is free starts at once.
  let (large, now) ← arrive "7 cpu"
  check (now == [large]) "one without a key waited for devices that were held for a worker which is closed"
  discard <| leave large
  -- Once the first key is done there, the oldest of the others has the worker.
  check ((← leave tenant) == keys.take 1) "the oldest of the other keys did not start when the worker opened"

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

/-- One action after the other, each with a key of its own, and more of them than a home is remembered for. -/
def manyKeys : Story Unit := do
  join "1 cpu"
  for i in [0:maxHomes + 1] do
    let (a, _) ← arrive "1 cpu" (key := some s!"key{i}")
    discard <| leave a
  check ((← get).queue.homes.length == maxHomes) "not as many homes as may be are remembered"

/-- Time for each action that comes and goes, with this many waiting. Each may have a key, by when it comes. -/
def full (workers : Nat) (has : String) (kinds waiting : Nat) (asks : Nat → String) (key : Nat → Option String := fun _ => none) :
    Story Unit := do
  for _ in [0:workers] do join has
  for i in [0:waiting] do
    let r ← request (asks (i % kinds))
    modify fun s => { s with queue := s.queue.arrive r ((key i).map fun k => said false (sent k)) }
  let mut running ← start
  let begin ← IO.monoNanosNow
  let rounds := 200
  let mut longest := 0
  for i in [0:rounds] do
    let before ← IO.monoNanosNow
    let some a := running.head? | throw (.userError "nothing runs")
    let started ← leave a
    let (_, more) ← arrive (asks (i % kinds)) (key := key (waiting + i))
    running := running.tail ++ started ++ more
    longest := max longest ((← IO.monoNanosNow) - before)
  let each := ((← IO.monoNanosNow) - begin) / 1000 / rounds
  let homes := (← get).queue.homes.length
  IO.println s!"{workers} x {has}, {waiting} waiting, {kinds} kinds of them{if homes == 0 then "" else s!", {homes} homes"}: \
    {each} us for one to leave and one to come, at most {longest / 1000}"

/-- Time for a round in which nothing starts: `waiting` different requests wait for workers that are busy, each with a key of its
own that has no home, if `key` gives one, and a home is remembered for as many other keys as may be. Those that wait may say
`exclusive`, each with its key. -/
def stuck (waiting : Nat) (what : String) (key : Nat → Option Affinity.Key) (workers : Nat := 1) (exclusive : Bool := false) :
    Story Unit := do
  for _ in [0:workers] do join "64 cpu"
  for i in [0:maxHomes] do
    let r ← request "1 cpu"
    let number := (← get).queue.nextAction
    modify fun s => { s with queue := s.queue.arrive r ((key i).map (said false)) }
    check ((← start) == [number]) "one that makes a home did not start"
    discard <| leave number
  let r ← request "64 cpu"
  for _ in [0:workers] do modify fun s => { s with queue := s.queue.arrive r none }
  check ((← start).length == workers) "the workers were not taken"
  for i in [0:waiting] do
    let r ← request s!"{i % 50 + 1} cpu, {i / 50 + 1} cpu"
    modify fun s => { s with queue := s.queue.arrive r ((key (maxHomes + i)).map (said exclusive)) }
  let rounds := 1000
  let begin ← IO.monoNanosNow
  for _ in [0:rounds] do check (← start).isEmpty "something started"
  let each := ((← IO.monoNanosNow) - begin) / 1000 / rounds
  let q := (← get).queue
  IO.println s!"{q.lines.length} lines wait for {workers} workers and nothing starts, {q.homes.length} homes, {what}: \
    {each} us for a round"

/-- To measure how long it takes with many workers, build with `-c opt` and give their number: `--test_arg=100`. -/
public def main (args : List String) : IO UInt32 := do
  let many := (args.head?.bind (·.toNat?)).getD 10
  topology.run' {}
  overtaking.run' {}
  overtakingAtOnce.run' {}
  holding.run' {}
  changing.run' {}
  lastMachine.run' {}
  otherDevices.run' {}
  home.run' {}
  exclusive.run' {}
  closedHolds.run' {}
  manyKeys.run' {}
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
  -- Only to measure: as many different requests as may wait, without keys and then with
  -- more keys than a home is remembered for.
  if args.isEmpty then return 0
  (full many "64 cpu" 600 10000 fun i => s!"{i % 50 + 1} cpu, {i / 50 + 1} cpu").run' {}
  (full many "64 cpu" 600 10000 (fun i => s!"{i % 50 + 1} cpu, {i / 50 + 1} cpu") fun i => some s!"key{i % 1500}").run' {}
  -- An ordinary load: few different requests, and many workers that are all busy.
  for workers in [100, 400] do
    for kinds in [5, 20] do
      (full workers "64 cpu" kinds 10000 fun i => s!"{i + 1} cpu").run' {}
      (full workers "2 socket(32 cpu), 2 board(2 pair(2 gpu))" kinds 10000
        fun i => ["1 cpu", "4 cpu in socket", "2 gpu in pair, 2 cpu", "4 gpu in board", "2 cpu"][i % 5]! ++
          (if i < 5 then "" else s!", {i / 5} cpu")).run' {}
  for waiting in [1, 10, 600] do
    (stuck waiting "no keys" fun _ => none).run' {}
    (stuck waiting "each action with a key" fun i => some (sent (toString i))).run' {}
    (stuck waiting "each action exclusive with a key" (fun i => some (sent (toString i))) (exclusive := true)).run' {}
  for workers in [10, 100] do
    (stuck 600 "each action with a key" (fun i => some (sent (toString i))) workers).run' {}
    (stuck 600 "each action exclusive with a key" (fun i => some (sent (toString i))) workers (exclusive := true)).run' {}
    (stuck 600 "no keys" (fun _ => none) workers).run' {}
    (stuck 600 "each action exclusive with one key" (fun _ => some (sent "one")) workers (exclusive := true)).run' {}
  return 0
