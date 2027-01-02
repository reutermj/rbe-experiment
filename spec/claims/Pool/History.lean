module

public import impl.Pool.Steps
public import spec.claims.Schedule.History

/-! What happens to the actions and workers of a platform, and what came of it so far: what the claims about `impl.Pool.Steps` are about. -/

@[expose] public section

namespace Pool.Steps

variable {J W : Type}

/-- A step that a thread may take. The numbers may be any, also of lines and jobs that are not there, and the times too: `now` is what the
clock said, in milliseconds, and nothing here needs it to go on. -/
inductive Step (J W : Type) where
  | arrive (to : J) (wanted : Platform.Wanted) (left : Bool)
  | withdraw (job : Nat)
  | join (token : ByteArray) (items : List Platform.Item)
  | look (line : Nat) (wake : W) (gone : Bool) (now : Nat)
  | finish (line : Nat) (performed : Execution.Performed)
  | fail (line : Nat) (began : Bool) (now : Nat)
  | expire (now grace : Nat)

/-- The step, without what it gives. -/
def Step.run (s : State J W) : Step J W → State J W
  | arrive to wanted left => (s.arrive to wanted left).2
  | withdraw job => s.withdraw job
  | join token items => (s.join token items).2
  | look line wake gone now => (s.look line wake gone now).2
  | finish line performed => s.finish line performed
  | fail line began now => s.fail line began now
  | expire now grace => s.expire now grace

/-- Where an action is that has a worker. -/
inductive Place where
  | line (number : Nat)
  | inbox
deriving DecidableEq

/-- Whether an action is there, at a worker. -/
def State.Has (s : State J W) (worker : Nat) : Place → Work → Prop
  | .line number, work => ∃ l, s.lines[number]? = some l ∧ l.worker = worker ∧ l.work = some work
  | .inbox, work => ∃ m, s.members[worker]? = some m ∧ work ∈ m.inbox

def Effect.answered : Effect J W → Option (Nat × J × Execution.Performed)
  | .answer job to performed => some (job, to, performed)
  | .wake _ => none

/-- What the worker of a line calls itself, if it was there and is not in the `next` state. -/
def State.lostWith (s next : State J W) (line : Nat) : Option ByteArray :=
  match s.lines[line]? with
  | none => none
  | some l => match s.members[l.worker]?, next.members[l.worker]? with
    | some member, none => some member.token
    | _, _ => none

/-- Whether a line waits to be woken, and how. -/
def State.Idle (s : State J W) (line : Nat) (wake : W) : Prop :=
  ∃ (worker : Nat) (member : Member W),
    s.members[worker]? = some member ∧ (line, wake) ∈ member.idle

/-- Whether a name of a kind or type is in use: a worker that is there has it, or an action without an answer asks for it, or a worker had
it that went of late and is remembered. -/
def State.Uses (s : State J W) (name : String) : Prop :=
  ∃ number, s.names.numbers[name]? = some number ∧
    ((∃ w ∈ s.queue.workers, number ∈ Platform.numbersOfShape w.shape) ∨
      (∃ (id : Nat) (job : Job J),
        s.jobs[id]? = some job ∧ number ∈ Platform.numbersOfRequest job.request) ∨
      ∃ g ∈ s.went, number ∈ Platform.numbersOfShape g.1)

structure World (J W : Type) where
  state : State J W := {}
  /-- All actions that ever came. -/
  arrived : List (Nat × J × Platform.Wanted) := []
  /-- All answers that were given, the latest first. -/
  answers : List (Nat × J × Execution.Performed) := []
  /-- For each time that a line failed with an action that may have begun, the action. -/
  failed : List Nat := []
  /-- The actions that whoever asked for has left. -/
  left : List Nat := []
  /-- What the workers that were lost called themselves, the last one first. -/
  lost : List ByteArray := []
  /-- All workers that ever joined, with what they have. -/
  joined : List (Nat × List Platform.Item) := []

/-- What a step does, with its effects. -/
def World.next (w : World J W) (step : Step J W) : World J W :=
  let (effects, state) := (step.run w.state).flush
  { state
    arrived := match step with
      | .arrive to wanted _ => (w.state.nextJob, to, wanted) :: w.arrived
      | _ => w.arrived
    answers := effects.reverse.filterMap Effect.answered ++ w.answers
    failed := match step with
      | .fail line true _ => ((w.state.lines[line]?.bind (·.work)).map (·.job)).toList ++ w.failed
      | _ => w.failed
    left := match step with
      | .arrive _ _ true => w.state.nextJob :: w.left
      | .withdraw job => if w.arrived.any (·.1 == job) then job :: w.left else w.left
      | _ => w.left
    lost := match step with
      | .fail line _ _ | .look line _ _ _ => (w.state.lostWith state line).toList ++ w.lost
      | _ => w.lost
    joined := match step with
      | .join _ items =>
        -- A worker joined if the queue has one after the step whose number none had before it.
        match state.queue.workers.find? (fun v => !w.state.queue.workers.any (·.id == v.id)) with
        | some v => (v.id, items) :: w.joined
        | none => w.joined
      | _ => w.joined }

/-- What came of some steps, one after the other. -/
def after (steps : List (Step J W)) : World J W := steps.foldl .next {}

end Pool.Steps
