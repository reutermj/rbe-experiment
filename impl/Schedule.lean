module

public import impl.Placement

/-! Which action runs next, and where: the queue of one platform. Nothing here knows of threads or
connections, and actions are numbers, given out in the order they came.

The oldest action that fits somewhere starts first. So a small one may overtake a large one that waits, but
only `MAX_OVERTAKEN` times on workers that could run the large one. From then on those are kept for it.

Actions that ask for the same are in one line: if the first one does not fit, then none of them does. So a
queue of thousands takes as long to look through as it has different requests. -/

public section

namespace Schedule

open Placement

/-- How many younger actions may start before an older one that could have had their worker. -/
def MAX_OVERTAKEN : Nat := 16

structure Worker where
  id : Nat
  shape : worker_shape
  /-- For each device, the action that has it, if any. -/
  holders : Array (Option Nat)

def Worker.new (id : Nat) (shape : worker_shape) : Worker :=
  { id, shape, holders := Array.replicate shape.n_devices.toNat none }

def Worker.free (w : Worker) : Array Bool := w.holders.map (·.isNone)

/-- Gives an action the devices that `gets` has for it: `given` in `server.Placement`. -/
def Worker.take (w : Worker) (action : Nat) (gets : Array UInt32) : Worker :=
  { w with holders := w.holders.mapIdx fun d h => if gets[d]! != 0 then some action else h }

/-- Takes back what an action has. -/
def Worker.release (w : Worker) (action : Nat) : Worker :=
  { w with holders := w.holders.map fun h => if h == some action then none else h }

/-- Whether a worker of a shape could run something, if it had nothing else to do. -/
def couldRun (shape : worker_shape) (request : device_request) : Bool :=
  (place shape (Array.replicate shape.n_devices.toNat true) request).isSome

/-- Actions that wait and ask for the same. There is always one. -/
structure Line where
  request : device_request
  /-- The oldest. -/
  first : Nat
  /-- Those after it, and then those in `back`, the youngest first. -/
  rest : List Nat := []
  back : List Nat := []
  /-- The workers that could run it, if they had nothing else to do. -/
  able : List Nat
  /-- The younger actions that started on one of these while `first` waited. For any other in the line, those
  that are younger than it are the ones that overtook it. -/
  overtakers : List Nat := []

def Line.waiting (l : Line) : List Nat := l.first :: (l.rest ++ l.back.reverse)

/-- A line of some actions, for the same as this one. -/
def Line.of (l : Line) (rest back : List Nat) : Option Line :=
  let starting (first : Nat) (rest : List Nat) (back : List Nat) : Line :=
    { l with first, rest, back, overtakers := l.overtakers.filter (· > first) }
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

/-- Whether its workers are kept for it. -/
def Line.keeps (l : Line) : Bool := l.overtakers.length ≥ MAX_OVERTAKEN

/-- A younger action starts on a worker. -/
def Line.overtaken (action worker : Nat) (l : Line) : Line :=
  if l.able.contains worker then { l with overtakers := action :: l.overtakers } else l

/-- An action that starts. -/
structure Start where
  action : Nat
  request : device_request
  /-- As it was before. -/
  worker : Worker
  /-- Its devices: `given` in `server.Placement`. -/
  gets : Array UInt32

/-- The first worker with room, but for those that are kept. -/
def find (request : device_request) (able : List Nat) (kept : Nat → Bool) : List Worker → Option (Worker × Array UInt32)
  | [] => none
  | w :: workers =>
    if !able.contains w.id || kept w.id then find request able kept workers else
    match place w.shape w.free request with
    | some gets => some (w, gets)
    | none => find request able kept workers

/-- Puts a line among others, which are sorted by who is first. -/
def insert (l : Line) : List Line → List Line
  | [] => [l]
  | m :: lines => if l.first < m.first then l :: m :: lines else m :: insert l lines

/-- Whether a worker is kept for one of some lines. -/
def kept (lines : List Line) (worker : Nat) : Bool := lines.any fun l => l.keeps && l.able.contains worker

/-- The workers once one of them has the action. -/
def started (workers : List Worker) (s : Start) : List Worker :=
  workers.map fun w => if w.id == s.worker.id then w.take s.action s.gets else w

/-- Older lines, once it overtook them. -/
def overtake (lines : List Line) (s : Start) : List Line := lines.map (·.overtaken s.action s.worker.id)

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

/-- Starts what can start. `todo` are the lines to go through, sorted by who is first, and `stuck` those whose
first fits nowhere. All of these are older. -/
def round (stuck : List Line) (workers : List Worker) (starts : List Start) (todo : List Line) : Round :=
  match todo with
  | [] => { lines := stuck, workers, starts }
  | l :: todo =>
    match find l.request l.able (kept stuck) workers with
    | none => round (l :: stuck) workers starts todo
    | some (w, gets) =>
      let s := { action := l.first, request := l.request, worker := w, gets }
      match h : l.next with
      | none => round (overtake stuck s) (started workers s) (s :: starts) todo
      | some l => round (overtake stuck s) (started workers s) (s :: starts) (insert l todo)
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
  /-- The number for the next action, and for the next worker. -/
  nextAction : Nat := 0
  nextWorker : Nat := 0
deriving Inhabited

/-- Starts what can start, the oldest first. What starts last comes first in the list. -/
def Queue.start (q : Queue) : Queue × List Start :=
  let r := round [] q.workers [] (q.lines.foldr insert [])
  ({ q with lines := r.lines.reverse, workers := r.workers }, r.starts)

/-- Whether an action could run some time. If there are no workers, one that could run it may yet come. -/
def Queue.accepts (q : Queue) (request : device_request) : Bool :=
  request_valid request && (q.workers.isEmpty || q.workers.any fun w => couldRun w.shape request)

/-- Has an action wait, with the number `nextAction`. -/
def Queue.arrive (q : Queue) (request : device_request) : Queue :=
  let action := q.nextAction
  let q := { q with nextAction := action + 1 }
  if q.lines.any (·.request == request) then
    { q with lines := q.lines.map fun l => if l.request == request then { l with back := action :: l.back } else l }
  else
    let able := (q.workers.filter fun w => couldRun w.shape request).map (·.id)
    { q with lines := q.lines ++ [{ request, first := action, able }] }

/-- An action no longer waits, nor runs. -/
def Queue.leave (q : Queue) (action : Nat) : Queue :=
  { q with lines := q.lines.filterMap (·.without action), workers := q.workers.map (·.release action) }

/-- A worker comes, with the number `nextWorker`. -/
def Queue.join (q : Queue) (shape : worker_shape) : Queue :=
  let id := q.nextWorker
  { q with
    nextWorker := id + 1
    workers := q.workers ++ [Worker.new id shape]
    lines := q.lines.map fun l => if couldRun shape l.request then { l with able := id :: l.able } else l }

/-- A worker goes. What it ran is no longer known here, and has to `arrive` again. -/
def Queue.lose (q : Queue) (worker : Nat) : Queue :=
  { q with
    workers := q.workers.filter (·.id != worker)
    lines := q.lines.map fun l => { l with able := l.able.filter (· != worker) } }

end Schedule
