module

public import impl.Nodes

/-! What happens to the machines of a platform: what the claims about them over time are about. -/

public section

namespace Nodes

inductive Event where
  /-- A machine comes, which is somebody's already if it says so. -/
  | join (name : String) (location : List String) (gang : Option Nat)
  | lose (name : String) (now : Nat)
  /-- A machine goes that is not remembered: one whose worker is refused. -/
  | remove (name : String)
  /-- Machines that went long enough ago are forgotten, and those that wait for them give up. -/
  | expire (now grace : Nat)
  /-- An action asks for machines. -/
  | arrive (count : Nat) (within : Option String)
  /-- Machines are given to those that can have them. -/
  | grant
  /-- An action is done, or not wanted any more. -/
  | release (id : Nat)
  /-- A number is taken that no action has, for a machine to be held with until its worker is there. -/
  | fresh

/-- A machine that is refused changes nothing. -/
def State.then (s : State) : Event → State
  | .join name location gang => match s.join name location gang with
    | .ok s => s
    | .error _ => s
  | .lose name now => (s.lose name now).2
  | .remove name => (s.remove name).2
  | .expire now grace => (s.expire now grace).2
  | .arrive count within => (s.arrive count within).2
  | .grant => s.grant.2
  | .release id => s.release id
  | .fresh => s.fresh.2

/-- What came of some events, one after the other. -/
def after (events : List Event) : State := events.foldl .then {}

end Nodes
