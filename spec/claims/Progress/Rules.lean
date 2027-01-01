module

public import Init

/-! What whoever asked for an action is told of it before the answer: that it waits, and that it runs. REAPI's `Execute` answers with
`Operation`s, whose `ExecuteOperationMetadata` has a `stage`, and the last of them is done and has the answer. Here is what is told
before that one, and when. Nothing here knows of threads: `impl.Execution` takes each step with a lock.

- The queue says how far the action is, and the furthest that it said is kept: an action whose worker went away waits again, and is
  not said to wait again.
- The client is told when it can be sent something (`look`): the furthest stage that was heard, if it was not told that one or a
  later one before. So it is told each stage once at most, in order, and a stage that went by before anyone looked is left out.
- Once the answer is there, or whoever asked has left, nothing more is told.

Nothing is kept of what was heard but how far it is: so there is nothing that a client who does not read could make grow. -/

public section

namespace Progress

/-- How far an action is before it has its answer: it was let in and waits for a worker, or a worker has begun with it. These are
REAPI's `QUEUED` and `EXECUTING`. -/
inductive Stage where
  | queued
  | executing
deriving DecidableEq, Inhabited

/-- A later stage has the larger number, and none has 0. -/
def rank : Option Stage → Nat
  | none => 0
  | some .queued => 1
  | some .executing => 2

inductive Event where
  /-- The queue says how far the action is. -/
  | heard (stage : Stage)
  /-- The answer is there. -/
  | answered
  /-- Whoever asked has left. -/
  | left
  /-- The client can be sent something now. -/
  | look

structure State where
  /-- The furthest stage that was heard. -/
  heard : Option Stage := none
  /-- The furthest stage that the client was told. -/
  told : Option Stage := none
  /-- Whether the answer is there, or whoever asked has left. -/
  over : Bool := false
deriving Inhabited

/-- What an event does, and the stage that the client is to be told now, if any. -/
def State.step (s : State) : Event → State × Option Stage
  | .heard stage => (if rank s.heard < rank (some stage) then { s with heard := some stage } else s, none)
  | .answered => ({ s with over := true }, none)
  | .left => ({ s with over := true }, none)
  | .look => if !s.over && rank s.told < rank s.heard then ({ s with told := s.heard }, s.heard) else (s, none)

/-- What came of some events, and all that the client was told, in that order. -/
def after (events : List Event) : State × List Stage :=
  events.foldl (init := ({}, [])) fun (p : State × List Stage) e => ((p.1.step e).1, p.2 ++ (p.1.step e).2.toList)

/-- What whoever asked hears of the queue when their action has arrived there: that it waits, if it was let in. One that was
answered at once hears nothing but the answer. -/
def onArrival (letIn : Bool) : Option Stage := if letIn then some .queued else none

/-- What whoever asked hears when a line is told to run their action: that it runs. -/
def onTaken : Stage := .executing

/-- What whoever asked for an action on several machines hears when the machines are told to begin, or not to: that it runs, if
they begin. -/
def onBegin (go : Bool) : Option Stage := if go then some .executing else none

end Progress
