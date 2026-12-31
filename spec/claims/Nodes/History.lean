module

public import impl.Nodes

/-! What happens to the machines of a platform: what the claims about them over time are about. -/

public section

namespace Nodes

inductive Event where
  /-- A machine comes, which is somebody's already if it says so. -/
  | join (name : String) (location : List String) (gang : Option Nat)
  | lose (name : String)
  /-- An action asks for machines, at a time. -/
  | arrive (count : Nat) (within : Option String) (now : Nat)
  /-- It is looked at whether an action that waits is to give up. -/
  | look (id now wait : Nat)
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
  | .lose name => (s.lose name).2
  | .arrive count within now => (s.arrive count within now).2
  | .look id now wait => (s.look id now wait).2
  | .grant => s.grant.2
  | .release id => s.release id
  | .fresh => s.fresh.2

/-- What came of some events, one after the other. -/
def after (events : List Event) : State := events.foldl .then {}

end Nodes
