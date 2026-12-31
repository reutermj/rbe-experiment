module

public import Init

/-! One action on several machines: when it begins, when it is stopped, and when it has its answer. To the queue of the platform it is one
action for each machine (`impl.Pool`). What happens to these comes here as events, and what is to be done about it goes out as effects.
Nothing here knows of threads: `impl.Pool` takes each step with a lock.

- It begins on no machine before each has it, and then on all at once.
- If it cannot have all, it begins on none: a machine went away, whoever asked has left, or a machine said something before all had it,
  which can only be that it will not run there.
- Once it has begun, it is stopped where it still runs as soon as it fails on one machine, or one of the above happens.
- It has its answer once every machine has said something, and only then: so nothing of it runs any more. That is what the machines made of
  it if it began, no machine went away, and each ran it to an end. -/

public section

namespace Pool.Group

/-- What a machine says of the action in the end. -/
inductive Said where
  /-- It ran there: with exit code 0, or not, which is also if it was stopped. -/
  | succeeded
  | failed
  /-- It did not run there to its end, and will not: it was taken back, or its worker went away. -/
  | unwanted
deriving DecidableEq

/-- What the action is answered with. -/
inductive Final where
  /-- What all machines said of it, as one result: it ran on each. -/
  | all
  /-- Whoever asked has left before it began. -/
  | nobody
  /-- It did not run on all machines. The client may ask again. -/
  | lost
deriving DecidableEq, Inhabited

inductive Event where
  /-- A machine has the action, and waits to begin. -/
  | ready (rank : Nat)
  | said (rank : Nat) (what : Said)
  /-- One of its machines went away. -/
  | lost
  /-- Whoever asked has left. -/
  | left

inductive Effect where
  /-- The machines that wait may begin, or are not to. -/
  | begin (go : Bool)
  /-- Where it runs, it is to stop. -/
  | stop
  /-- Where it waits for a machine, it no longer does. -/
  | withdraw
  | answer (final : Final)
deriving DecidableEq

structure State where
  /-- On how many machines it runs. Their ranks are the numbers below this. -/
  count : Nat
  /-- The machines that have it. -/
  ready : List Nat := []
  /-- Whether it has begun, once that is decided. -/
  began : Option Bool := none
  stopping : Bool := false
  withdrawn : Bool := false
  said : List (Nat × Said) := []
  left : Bool := false
  /-- Whether a machine went away. -/
  lost : Bool := false
  final : Option Final := none
deriving Inhabited

/-- It cannot go on: it does not begin if it has not, and stops where it runs. -/
def State.callOff (s : State) : State × List Effect :=
  ({ s with began := some (s.began.getD false), stopping := true, withdrawn := true },
    (if s.began.isNone then [.begin false] else []) ++ (if s.stopping then [] else [.stop]) ++
      (if s.withdrawn then [] else [.withdraw]))

/-- Whether every machine has said something. -/
def State.allSaid (s : State) : Bool :=
  (List.range s.count).all fun rank => s.said.any (·.1 == rank)

/-- What it is answered with, once all have said something. -/
def State.verdict (s : State) : Final :=
  if s.began != some true then (if s.left then .nobody else .lost)
  else if s.lost || s.said.any (·.2 == .unwanted) then .lost else .all

/-- Gives the answer if it is time. -/
def State.finish (s : State) : State × List Effect :=
  if s.final.isNone && s.allSaid then ({ s with final := some s.verdict }, [.answer s.verdict])
  else (s, [])

/-- What an event does, before the answer. -/
def State.take (s : State) : Event → State × List Effect
  | .ready rank =>
    if s.began.isSome || rank ≥ s.count || s.ready.contains rank then (s, []) else
    let s := { s with ready := rank :: s.ready }
    if s.ready.length == s.count then ({ s with began := some true }, [.begin true]) else (s, [])
  | .said rank what =>
    if rank ≥ s.count || s.said.any (·.1 == rank) then (s, []) else
    let s := { s with said := (rank, what) :: s.said }
    if s.began != some true then s.callOff
    else if what != .succeeded && !s.stopping then ({ s with stopping := true }, [.stop])
    else (s, [])
  | .lost => { s with lost := true }.callOff
  | .left => { s with left := true }.callOff

def State.step (s : State) (e : Event) : State × List Effect :=
  let (s, first) := s.take e
  let (s, last) := s.finish
  (s, first ++ last)

/-- What came of some events, and all that was to be done, in that order. -/
def after (count : Nat) (events : List Event) : State × List Effect :=
  events.foldl (init := ({ count }, [])) fun (p : State × List Effect) e =>
    ((p.1.step e).1, p.2 ++ (p.1.step e).2)

/-- An event is that a machine says something for the first time, and what it says is such. -/
def First (s : State) (e : Event) (which : Said → Prop) : Prop :=
  ∃ rank what, e = .said rank what ∧ rank < s.count ∧ s.said.any (·.1 == rank) = false ∧ which what

/-- Whether the machines were told to begin, or not to, each time that they were told. -/
def begun (effects : List Effect) : List Bool := effects.filterMap fun
  | .begin go => some go
  | _ => none

/-- The answers that were given. -/
def answers (effects : List Effect) : List Final := effects.filterMap fun
  | .answer final => some final
  | _ => none

end Pool.Group
