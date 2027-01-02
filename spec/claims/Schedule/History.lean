module

public import impl.Schedule

/-! What happens to the queue of a platform, and what it did so far: what the claims about it are about. -/

public section

namespace Schedule

-- Two workers, two starts, two holds and two lines can be told apart, so that a statement can ask whether one is among some.
deriving instance DecidableEq for Worker, Hold, Start, Line

/-- A worker of a shape with nothing to do. -/
def allFree (shape : worker_shape) : Array Bool := Array.replicate shape.n_devices.toNat true

inductive Event where
  /-- An action comes, with what it said of its key if it has one. -/
  | arrive (request : device_request) (said : Option Affinity.Said)
  /-- An action is done, or nobody waits for it any more. -/
  | leave (action : Nat)
  | join (shape : worker_shape)
  | lose (worker : Nat)
  /-- What can start does. -/
  | start
deriving DecidableEq

structure History where
  queue : Queue := {}
  /-- All that ever came, with what they ask for. -/
  arrived : List (Nat × device_request) := []
  /-- All that ever came with a key, and the key. -/
  keyed : List (Nat × Affinity.Key) := []
  /-- All that ever came and said `exclusive`, and the key. -/
  claimed : List (Nat × Affinity.Key) := []
  /-- All that ever started, the latest first. -/
  starts : List Start := []
  /-- Those of them that have not left, and whose worker has not gone. -/
  running : List Start := []
  /-- Actions that left, of those that had come. -/
  left : List Nat := []
  /-- All workers that ever joined, with what they have. -/
  joined : List (Nat × worker_shape) := []
  /-- Workers that were lost, of those that had joined. -/
  lost : List Nat := []

def History.next (h : History) : Event → History
  | .arrive request said =>
    { h with
      queue := h.queue.arrive request said
      arrived := (h.queue.nextAction, request) :: h.arrived
      keyed := match said with | some said => (h.queue.nextAction, said.key) :: h.keyed | none => h.keyed
      claimed := match said with
        | some { key, mode := .exclusive } => (h.queue.nextAction, key) :: h.claimed
        | _ => h.claimed }
  | .leave action =>
    { h with
      queue := h.queue.leave action
      running := h.running.filter (·.action != action)
      left := if h.arrived.any (·.1 == action) then action :: h.left else h.left }
  | .join shape =>
    { h with queue := h.queue.join shape, joined := h.joined ++ [(h.queue.nextWorker, shape)] }
  | .lose worker =>
    { h with
      queue := h.queue.lose worker
      running := h.running.filter (·.worker.id != worker)
      lost := if h.joined.any (·.1 == worker) then worker :: h.lost else h.lost }
  | .start =>
    let (queue, starts) := h.queue.start
    { h with queue, starts := starts ++ h.starts, running := starts ++ h.running }

/-- What came of some events, one after the other. -/
def after (events : List Event) : History := events.foldl .next {}

/-- Whether an action waits, for that. -/
def History.waits (h : History) (action : Nat) (request : device_request) : Prop :=
  ∃ l ∈ h.queue.lines, action ∈ l.waiting ∧ l.request = request

/-- Whether an action that waits holds these devices. -/
def History.holds (h : History) (action : Nat) (hold : Hold) : Prop :=
  ∃ l ∈ h.queue.lines, l.first = action ∧ l.hold = some hold

end Schedule
