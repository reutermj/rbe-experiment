module

public import impl.Schedule

/-! What happens to the queue of a platform, and what it did so far: what the claims about it are about. -/

public section

namespace Schedule

inductive Event where
  | arrive (request : device_request)
  /-- An action is done, or nobody waits for it any more. -/
  | leave (action : Nat)
  | join (shape : worker_shape)
  | lose (worker : Nat)
  /-- What can start does. -/
  | start

structure History where
  queue : Queue := {}
  /-- All that ever came, with what they ask for. -/
  arrived : List (Nat × device_request) := []
  /-- All that ever started, the latest first. -/
  starts : List Start := []
  /-- Those of them that have not left, and whose worker has not gone. -/
  running : List Start := []
  left : List Nat := []

def History.next (h : History) : Event → History
  | .arrive request =>
    { h with queue := h.queue.arrive request, arrived := (h.queue.nextAction, request) :: h.arrived }
  | .leave action =>
    { h with
      queue := h.queue.leave action
      running := h.running.filter (·.action != action)
      left := action :: h.left }
  | .join shape => { h with queue := h.queue.join shape }
  | .lose worker =>
    { h with queue := h.queue.lose worker, running := h.running.filter (·.worker.id != worker) }
  | .start =>
    let (queue, starts) := h.queue.start
    { h with queue, starts := starts ++ h.starts, running := starts ++ h.running }

/-- What came of some events, one after the other. -/
def after (events : List Event) : History := events.foldl .next {}

/-- Whether an action waits, for that. -/
def History.waits (h : History) (action : Nat) (request : device_request) : Prop :=
  ∃ l ∈ h.queue.lines, action ∈ l.waiting ∧ l.request = request

end Schedule
