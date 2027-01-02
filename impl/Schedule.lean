module

public import impl.Placement
public import impl.Affinity.Key
public import Std.Data.TreeMap

/-! Which action runs next, and where: the queue of one platform. Nothing here knows of threads or connections, and actions are numbers,
given out in the order they came.

The oldest action that fits somewhere starts first. So small ones may overtake a large one that waits. Once `MAX_OVERTAKEN` of them
started on workers that could run it, it holds devices that do for it, on one worker. Younger ones no longer get these, and may still have
all others. So what it waits for only becomes less: it starts once all that it holds are free, or before that if it fits elsewhere. It
holds others instead only if fewer of those are busy. With `MAX_HOLDS` older ones that hold devices of a kind that it asks for, on
workers that could run it, it does not start to hold any until one of these starts, leaves, or no longer holds such
devices: what it holds already, it keeps. What is held on other workers does not count: so an action that few workers could run, such as
one for a machine of an action that runs on several, is not kept from holding devices by what others wait for elsewhere. Nor do
devices of other kinds count: so one that asks for FPGAs alone is not kept from holding them by those that hold cores for a GPU. One
that asks for a core too is, even if it waits for the FPGAs alone.

An action may have a key, which it shares with those that use the same setup on a machine. For each key it is remembered where an action
of it last started, its home, for `maxHomes` keys and for as long as that worker is there. An action goes to the home of its key if it can
start there now, and else where it would go without a key: so a key that is `preferred` never keeps the action itself from starting, and
may make others wait that need what it takes.

An action that says `exclusive` with its key has a claim. A worker runs actions with a claim of one key at a time, beside any number
without a claim. So such an action may wait: it starts on no worker where one with a claim of another key runs, and on none that
could run an older action that waits with a claim of another key. The second keeps one key from having a worker for ever while its
actions keep coming: between keys the oldest goes first. An action without a claim waits for none of this.

Actions that ask for the same, with the same claim or without one, are in one line: if the first one does not fit, then none of them does.
So a queue of thousands takes as long to look through as it has different requests and claims. -/

public section

namespace Schedule

open Placement

/-- How many younger actions start on workers that could run an older one, before that holds devices. -/
def MAX_OVERTAKEN : Nat := 16

/-- With so many older actions that hold devices of a kind that it asks for, on workers that could run it, an action does not start to
hold any. That keeps more for those that fit, and fewer look for devices to hold on those workers. It is no limit on how many hold
devices on a platform: where each of many workers has an action that it alone could run, each of these may hold devices, and so may as
many for each kind of device that a worker has. A round takes longer for it. -/
def MAX_HOLDS : Nat := 8

structure Worker where
  id : Nat
  shape : worker_shape
  /-- For each device, the action that has it, if any. -/
  holders : Array (Option Nat)
  /-- The actions with a claim that run here, each with the key of it: no more than run here, and all with one key. -/
  tenants : List (Nat × Affinity.Key) := []

def Worker.new (id : Nat) (shape : worker_shape) : Worker :=
  { id, shape, holders := Array.replicate shape.n_devices.toNat none }

def Worker.free (w : Worker) : Array Bool := w.holders.map (·.isNone)

/-- Devices that are kept for an action that waits. -/
structure Hold where
  worker : Nat
  /-- As if it had them: `given` in `spec.requirements.Placement`. -/
  gets : Array UInt32

/-- What of a worker is not held, and either free or with an action that `gone` says will be. -/
def Worker.once (w : Worker) (holds : List Hold) (gone : (device action : Nat) → Bool) : Array Bool :=
  let holds := holds.filter (·.worker == w.id)
  w.holders.mapIdx fun d h => (match h with | none => true | some a => gone d a) && !holds.any (·.gets[d]! != 0)

/-- What of a worker is free and not held. -/
def Worker.open (w : Worker) (holds : List Hold) : Array Bool := w.once holds fun _ _ => false

/-- How many of some devices are busy. -/
def Worker.busy (w : Worker) (gets : Array UInt32) : Nat :=
  (List.range w.shape.n_devices.toNat).countP fun d => gets[d]! != 0 && w.holders[d]!.isSome

/-- How many of the devices that are held are busy. -/
def Hold.busy (h : Hold) (workers : List Worker) : Nat :=
  match workers.find? (·.id == h.worker) with
  | some w => w.busy h.gets
  | none => 0

/-- Gives an action the devices that `gets` has for it: `given` in `spec.requirements.Placement`. If it has a claim, it is a tenant. -/
def Worker.take (w : Worker) (action : Nat) (gets : Array UInt32) (claim : Option Affinity.Key) : Worker :=
  { w with
    holders := w.holders.mapIdx fun d h => if gets[d]! != 0 then some action else h
    tenants := match claim with
      | some key => (action, key) :: w.tenants
      | none => w.tenants }

/-- Takes back what an action has. -/
def Worker.release (w : Worker) (action : Nat) : Worker :=
  { w with
    holders := w.holders.map fun h => if h == some action then none else h
    tenants := w.tenants.filter (·.1 != action) }

/-- Whether a worker of a shape could run something, if it had nothing else to do. -/
def couldRun (shape : worker_shape) (request : device_request) : Bool :=
  (place shape (Array.replicate shape.n_devices.toNat true) request).isSome

/-- Actions that wait and ask for the same, with the same claim or without one. There is always one. -/
structure Line where
  request : device_request
  /-- The key that each of them has a worker for among keys, if they say `exclusive`. -/
  claim : Option Affinity.Key := none
  /-- The oldest. -/
  first : Nat
  /-- Those after it, and then those in `back`, the youngest first. -/
  rest : List Nat := []
  back : List Nat := []
  /-- The workers that could run it, if they had nothing else to do. -/
  able : List Nat
  /-- The younger actions that started on one of these while `first` waited, or the `MAX_OVERTAKEN` youngest of them, the youngest first.
  For any other in the line, those that are younger than it overtook it. -/
  overtakers : List Nat := []
  /-- What is held for `first`. -/
  hold : Option Hold := none

def Line.waiting (l : Line) : List Nat := l.first :: (l.rest ++ l.back.reverse)

/-- A line of some actions, for the same as this one. -/
def Line.of (l : Line) (rest back : List Nat) : Option Line :=
  let starting (first : Nat) (rest : List Nat) (back : List Nat) : Line :=
    { l with first, rest, back, overtakers := l.overtakers.filter (· > first), hold := none }
  match rest with
  | first :: rest => some (starting first rest back)
  | [] => match back.reverse with
    | first :: rest => some (starting first rest [])
    | [] => none

/-- The line without its first. -/
def Line.next (l : Line) : Option Line := l.of l.rest l.back

/-- The line without an action. -/
def Line.without (action : Nat) (l : Line) : Option Line :=
  if l.first == action then l.next
  else some { l with rest := l.rest.filter (· != action), back := l.back.filter (· != action) }

/-- Whether it was overtaken too often, and so may hold devices. -/
def Line.keeps (l : Line) : Bool := l.overtakers.length ≥ MAX_OVERTAKEN

/-- Puts a number among others, the largest first. -/
def insertDown (n : Nat) : List Nat → List Nat
  | [] => [n]
  | m :: ns => if m ≤ n then n :: m :: ns else m :: insertDown n ns

/-- A younger action starts on a worker. -/
def Line.overtaken (action worker : Nat) (l : Line) : Line :=
  if l.able.contains worker then { l with overtakers := (insertDown action l.overtakers).take MAX_OVERTAKEN } else l

/-- The actions that have any of some devices, each once. -/
def Worker.users (w : Worker) (gets : Array UInt32) : List Nat :=
  ((List.range w.holders.size).filterMap fun (d : Nat) => if gets[d]! != 0 then w.holders[d]! else none).eraseDups

/-- Devices that a request could have on a worker with as few of the actions there `gone` as we find. `gets` has some, and `actions` are
what is still to try without. -/
def Worker.spare (w : Worker) (holds : List Hold) (request : device_request) :
    (actions : List Nat) → (gets : Array UInt32) → Array UInt32
  | [], gets => gets
  | a :: actions, gets =>
    let others := (w.users gets).filter (· != a)
    match place w.shape (w.once holds fun _ b => others.contains b) request with
    | some gets => w.spare holds request actions gets
    | none => w.spare holds request actions gets

/-- Devices of a worker that a request could have some time, with few of them busy: for all that is busy there, and for what is busy in one
group that the request may need, as if that were gone. -/
def Worker.soon (w : Worker) (holds : List Hold) (request : device_request) : Option (Array UInt32) :=
  let types := request.within :: (List.range request.n_parts.toNat).map fun i => request.parts[i]!.type
  let groups := (List.range w.shape.n_groups.toNat).filter fun g => g != 0 && types.contains w.shape.types[g]!
  let all := place w.shape (w.once holds fun _ _ => true) request
  groups.foldl (init := all) fun best g =>
    match best, place w.shape (w.once holds fun d _ => in_group w.shape d.toUInt32 g.toUInt32) request with
    | some b, some gets => if w.busy gets < w.busy b then some gets else best
    | none, some gets => some gets
    | _, none => best

/-- The devices with the fewest busy ones that we find for a request. -/
def aim (request : device_request) (holds : List Hold) (workers : List Worker) : Option Hold :=
  let best := workers.foldl (init := none) fun (best : Option (Worker × Array UInt32)) w =>
    match best, w.soon holds request with
    | some b, some gets => if w.busy gets < b.1.busy b.2 then some (w, gets) else best
    | none, some gets => some (w, gets)
    | _, none => best
  best.map fun (w, gets) => { worker := w.id, gets := w.spare holds request (w.users gets) gets }

/-- On how many workers we look for devices to hold, at first. Once something leaves on another, we look there. -/
def MAX_AIMS : Nat := 8

/-- The workers that could run what a line asks for. -/
def Line.workers (l : Line) (workers : List Worker) : List Worker := workers.filter fun w => l.able.contains w.id

/-- Some of them, and first those where nothing is held. -/
def Line.targets (l : Line) (holds : List Hold) (workers : List Worker) : List Worker :=
  let (held, others) := (l.workers workers).partition fun w => holds.any (·.worker == w.id)
  (others ++ held).take MAX_AIMS

/-- Whether a request asks for devices of a kind, in any of its parts. -/
def asksFor (request : device_request) (kind : UInt32) : Bool :=
  Nat.any request.n_parts.toNat fun p _ => part_asks request.parts[p]! kind != 0

/-- Whether some devices of a worker have one among them of a kind that a request asks for. -/
def Worker.serves (w : Worker) (request : device_request) (gets : Array UInt32) : Bool :=
  Nat.any w.shape.n_devices.toNat fun d _ => gets[d]! != 0 && asksFor request w.shape.kinds[d]!

/-- Whether what is held is in the way of a line: it is on a worker that could run what the line asks for, and has a device of a kind
that the line asks for. -/
def Line.rival (l : Line) (workers : List Worker) (h : Hold) : Bool :=
  l.able.contains h.worker && workers.any fun w => w.id == h.worker && w.serves l.request h.gets

/-- Those of some holds that are in the way of the line. -/
def Line.rivals (l : Line) (holds : List Hold) (workers : List Worker) : List Hold := holds.filter (l.rival workers)

/-- Whether a worker takes no action with that claim now, for an action of that number: one with a claim of another key runs there, or
an older one with a claim of another key waits that this worker is able to run. It is closed to no action without a claim. -/
def Worker.closed (w : Worker) (lines : List Line) (action : Nat) (claim : Option Affinity.Key) : Bool :=
  match claim with
  | none => false
  | some key =>
    w.tenants.any (·.2 != key) || lines.any fun l => l.first < action && l.claim.any (· != key) && l.able.contains w.id

/-- The workers that take the first of a line now: all, if it has no claim. `stuck` are the lines that wait. -/
def Line.takers (l : Line) (stuck : List Line) (workers : List Worker) : List Worker :=
  match l.claim with
  | none => workers
  | some key =>
    let others := stuck.filter fun m => m.first < l.first && m.claim.any (· != key)
    workers.filter fun w => !(w.tenants.any (·.2 != key) || others.any (·.able.contains w.id))

/-- It holds devices if it was overtaken too often and does not yet: if we find some, others than those in `holds`, which are those of older
ones. It does not if `MAX_HOLDS` of these are in its way, by what the `workers` have. `takers` are the workers that take it now: it
begins to hold devices on one of these only, and so on none that is closed to it, where they would have nothing to do for long. -/
def Line.aimed (l : Line) (holds : List Hold) (workers takers : List Worker) : Line :=
  if !l.keeps || l.hold.isSome || (l.rivals holds workers).length ≥ MAX_HOLDS then l else
  let targets := l.targets holds takers
  { l with hold := aim l.request holds targets <|> aim l.request [] targets }

/-- The same, or holds others if fewer of them are busy. We look only at workers where some were `freed`, and that take it now. What an
older one no longer holds is thus found once something else leaves there. What it holds already is on a worker that takes it still:
`spec.claims.Schedule` says that none closes to an action that holds devices there. -/
def Line.settled (l : Line) (holds : List Hold) (freed : List Nat) (workers takers : List Worker) : Line :=
  match l.hold with
  | none => l.aimed holds workers takers
  | some h =>
    let now := h.busy workers
    if now ≤ 1 then l else
    match aim l.request holds ((l.workers takers).filter fun w => freed.contains w.id) with
    | some better => if better.busy workers < now then { l with hold := some better } else l
    | none => l

/-- An action that starts. -/
structure Start where
  action : Nat
  request : device_request
  /-- The key that it has its worker for among keys, if it says `exclusive`. -/
  claim : Option Affinity.Key
  /-- As it was before. -/
  worker : Worker
  /-- Its devices: `given` in `spec.requirements.Placement`. -/
  gets : Array UInt32

/-- Whether no device of a worker is free. -/
def Worker.full (w : Worker) : Bool := w.holders.all (·.isSome)

/-- Whether a worker need not be searched for a request: nothing is free there, and the request asks for something. Then `place` would
find nothing. Most workers are so when a platform is busy, and this is quicker to see than to search. -/
def Worker.skipped (w : Worker) (request : device_request) : Bool := w.full && request.n_parts != 0

/-- The first worker where the request leaves whole groups whole, or else the first with room, which is `best` if there was one before. -/
def find (request : device_request) (able : List Nat) (holds : List Hold) (best : Option (Worker × Array UInt32)) :
    List Worker → Option (Worker × Array UInt32)
  | [] => best
  | w :: workers =>
    if w.skipped request || !able.contains w.id then find request able holds best workers else
    let free := w.open holds
    match place w.shape free request with
    | none => find request able holds best workers
    | some gets =>
      if leavesWhole w.shape free request gets then some (w, gets)
      else find request able holds (best <|> some (w, gets)) workers

/-- Where an action starts, and with which devices: on its home, if that is one of the workers that are able to run it and has room among
what is open there, and else where `find` says. So it is none only if `find` finds none. -/
def choose (request : device_request) (able : List Nat) (holds : List Hold) (home : Option Nat) (workers : List Worker) :
    Option (Worker × Array UInt32) :=
  match home.bind fun id => workers.find? fun w => w.id == id && able.contains w.id with
  | none => find request able holds none workers
  | some w => match place w.shape (w.open holds) request with
    | none => find request able holds none workers
    | some gets => some (w, gets)

/-- For how many keys it is remembered where an action of them last started. -/
def maxHomes : Nat := 1000

/-- What is remembered once an action of a key started on a worker: that first, nothing else of that key, and no more than `maxHomes`. So
when there are too many, some are forgotten: here, those of which no action started for longest. -/
def homed (homes : List (Affinity.Key × Nat)) (key : Affinity.Key) (worker : Nat) : List (Affinity.Key × Nat) :=
  ((key, worker) :: homes.filter (·.1 != key)).take maxHomes

/-- Puts a line among others, which are sorted by who is first. -/
def insert (l : Line) : List Line → List Line
  | [] => [l]
  | m :: lines => if l.first < m.first then l :: m :: lines else m :: insert l lines

/-- What is held for the lines that are older than an action. -/
def holdsOf (lines : List Line) (action : Nat) : List Hold :=
  lines.filterMap fun l => if l.first < action then l.hold else none

/-- The workers once one of them has the action. -/
def started (workers : List Worker) (s : Start) : List Worker :=
  workers.map fun w => if w.id == s.worker.id then w.take s.action s.gets s.claim else w

/-- A line once a younger action started. `workers` and all that are `older` are as they are then. -/
def Line.passed (older : List Line) (workers : List Worker) (s : Start) (l : Line) : Line :=
  (l.overtaken s.action s.worker.id).aimed (holdsOf older l.first) workers (l.takers older workers)

/-- Lines once a younger action overtook them. The youngest is first. -/
def overtake (lines : List Line) (workers : List Worker) (s : Start) : List Line :=
  match lines with
  | [] => []
  | l :: older =>
    let older := overtake older workers s
    l.passed older workers s :: older

/-- What comes of a round. -/
structure Round where
  lines : List Line
  workers : List Worker
  starts : List Start

theorem Line.next_shorter {l l' : Line} (h : l.next = some l') : l'.waiting.length < l.waiting.length := by
  simp only [next, of] at h
  split at h
  · obtain rfl := Option.some.inj h; simp [waiting, *]
  · split at h
    · rename_i hb
      obtain rfl := Option.some.inj h
      simp [waiting, *]
    · simp at h

theorem insert_length (l : Line) (lines : List Line) :
    ((insert l lines).map (·.waiting.length)).sum = l.waiting.length + (lines.map (·.waiting.length)).sum := by
  induction lines with
  | nil => simp [insert]
  | cons m lines ih => simp only [insert]; split <;> simp_all; omega

/-- Where the first of a line starts: where `choose` says, of the workers that take it now. -/
def Line.place (l : Line) (home : Nat → Option Nat) (stuck : List Line) (workers : List Worker) : Option (Worker × Array UInt32) :=
  choose l.request l.able (holdsOf stuck l.first) (home l.first) (l.takers stuck workers)

/-- Starts what can start. `todo` are the lines to go through, sorted by who is first, and `stuck` those whose first fits nowhere, the
youngest first. All of these are older. `freed` are the workers that have had something freed since the last round, or came since, and
`home` says for an action where one of its key last started, as it was before the round. -/
def round (freed : List Nat) (home : Nat → Option Nat) (stuck : List Line) (workers : List Worker) (starts : List Start)
    (todo : List Line) : Round :=
  match todo with
  | [] => { lines := stuck, workers, starts }
  | l :: todo =>
    let holds := holdsOf stuck l.first
    match l.place home stuck workers with
    | none => round freed home (l.settled holds freed workers (l.takers stuck workers) :: stuck) workers starts todo
    | some (w, gets) =>
      let s := { action := l.first, request := l.request, claim := l.claim, worker := w, gets }
      match h : l.next with
      | none => round freed home (overtake stuck (started workers s) s) (started workers s) (s :: starts) todo
      | some l => round freed home (overtake stuck (started workers s) s) (started workers s) (s :: starts) (insert l todo)
termination_by (todo.map (·.waiting.length)).sum
decreasing_by
  · simp [Line.waiting]
  · simp [Line.waiting]
  · have := Line.next_shorter h; simp [insert_length]; omega

/-- The queue of one platform. -/
structure Queue where
  /-- Mostly sorted by who is first, so that sorting them takes no time. -/
  lines : List Line := []
  workers : List Worker := []
  /-- The workers where something left since the last round, and those that came since. -/
  freed : List Nat := []
  /-- The number for the next action, and for the next worker. -/
  nextAction : Nat := 0
  nextWorker : Nat := 0
  /-- The keys of the actions that wait and have one. -/
  keys : Std.TreeMap Nat Affinity.Key := ∅
  /-- For a key, the worker where an action of it last started, the latest first: at most `maxHomes`, and only workers that are there. -/
  homes : List (Affinity.Key × Nat) := []
deriving Inhabited

/-- The worker where an action of the key of this one last started, if the action waits with a key and that is remembered. -/
def Queue.home (q : Queue) (action : Nat) : Option Nat := q.keys[action]?.bind fun key => q.homes.lookup key

/-- What is remembered once these have started, the last of them first in the list: each that had a key is where its key last started. -/
def Queue.learned (q : Queue) (starts : List Start) : List (Affinity.Key × Nat) :=
  starts.foldr (init := q.homes) fun s homes => match q.keys[s.action]? with
    | some key => homed homes key s.worker.id
    | none => homes

/-- Starts what can start, the oldest first. What starts last comes first in the list. What started no longer waits, so its key is
forgotten, and where it started is remembered for its key. -/
def Queue.start (q : Queue) : Queue × List Start :=
  let r := round q.freed q.home [] q.workers [] (q.lines.foldr insert [])
  ({ q with lines := r.lines.reverse, workers := r.workers, freed := []
            homes := q.learned r.starts, keys := r.starts.foldl (fun keys s => keys.erase s.action) q.keys }, r.starts)

/-- Whether an action could run some time, on a worker that is there. -/
def Queue.accepts (q : Queue) (request : device_request) : Bool :=
  request_valid request && q.workers.any fun w => couldRun w.shape request

/-- Has an action wait, with the number `nextAction`, and with its key if it said one: in the line of those that ask for the same with
its claim, or without one. -/
def Queue.arrive (q : Queue) (request : device_request) (said : Option Affinity.Said) : Queue :=
  let action := q.nextAction
  let claim := Affinity.claimOf said
  let q := { q with nextAction := action + 1, keys := match said with | some said => q.keys.insert action said.key | none => q.keys }
  if q.lines.any (fun l => l.request == request && l.claim == claim) then
    { q with lines := q.lines.map fun l =>
        if l.request == request && l.claim == claim then { l with back := action :: l.back } else l }
  else
    let able := (q.workers.filter fun w => couldRun w.shape request).map (·.id)
    { q with lines := q.lines ++ [{ request, claim, first := action, able }] }

/-- An action no longer waits, nor runs. -/
def Queue.leave (q : Queue) (action : Nat) : Queue :=
  { q with
    lines := q.lines.filterMap (·.without action)
    keys := q.keys.erase action
    workers := q.workers.map (·.release action)
    freed := (q.workers.filter (·.holders.contains (some action))).map (·.id) ++ q.freed }

/-- All actions of some lines leave: gives their numbers, and the queue without these lines. For any queue that a history reaches, it is
the queue after `leave` for each of them, but takes one pass through the lines, however many they are: no other line has any of them,
and no worker, as they wait. -/
def Queue.remove (q : Queue) (which : Line → Bool) : List Nat × Queue :=
  let (gone, lines) := q.lines.partition which
  let actions := gone.flatMap (·.waiting)
  (actions, { q with lines, keys := actions.foldl (·.erase ·) q.keys })

/-- A worker comes, with the number `nextWorker`. -/
def Queue.join (q : Queue) (shape : worker_shape) : Queue :=
  let id := q.nextWorker
  { q with
    nextWorker := id + 1
    workers := q.workers ++ [Worker.new id shape]
    freed := id :: q.freed
    lines := q.lines.map fun l => if couldRun shape l.request then { l with able := id :: l.able } else l }

/-- A worker goes, with its tenants. What it ran is no longer known here, and has to `arrive` again. It is nobody's home any more. -/
def Queue.lose (q : Queue) (worker : Nat) : Queue :=
  { q with
    workers := q.workers.filter (·.id != worker)
    homes := q.homes.filter (·.2 != worker)
    lines := q.lines.map fun l =>
      { l with able := l.able.filter (· != worker), hold := l.hold.filter (·.worker != worker) } }

end Schedule
