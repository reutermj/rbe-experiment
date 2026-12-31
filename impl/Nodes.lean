module

public import impl.Placement

/-! Machines for actions that run on several at once. Such an action has each of its machines to itself. Machines say where they are, the
largest place first:

    spine1/leaf3/ultra2

A place is of a type, which is its name without the digits at its end: `ultra2` is an `ultra`. An action asks for a number of machines, and
may ask that they are all in one place of a type.

This only says which machines an action is to have, and when. Each of them is then asked for in the queue of the platform like any devices
(`impl.Schedule`), and is the action's once nothing else runs there. To find machines we take them for the devices of one large worker, with
places for groups, and so `impl.Placement` finds them: it prefers places that are in use already, and leaves those whole that are.

The oldest action goes first, and none overtakes it. One for which there are not the machines, whoever has them, is refused when it
comes, and gives up if it waits when they go. -/

public section

namespace Nodes

open Placement

/-- The most machines of a platform, and the most places that one of them is in. -/
def maxNodes : Nat := 400
def maxDepth : Nat := 8

/-- The most actions that wait for machines. -/
def maxWaiting : Nat := 1000

structure Node where
  /-- What it calls itself, unlike any other. -/
  name : String
  /-- The places that it is in, the largest first. -/
  location : List String
  /-- The action that has it, if any. -/
  gang : Option Nat := none
deriving DecidableEq

/-- An action that waits for machines. -/
structure Gang where
  id : Nat
  count : Nat
  /-- The type of a place that has all of its machines. -/
  within : Option String
deriving DecidableEq

structure State where
  nodes : List Node := []
  /-- The oldest first. -/
  waiting : List Gang := []
  next : Nat := 0
deriving Inhabited

/-- The type of a place. -/
def typeOf (place : String) : String := String.ofList (place.toList.reverse.dropWhile Char.isDigit).reverse

/-- The places of machines that are there, each with all that it is in, and the larger ones first. -/
def places (locations : List (List String)) : List (List String) :=
  let all := locations.flatMap fun l => (List.range l.length).map fun i => l.take (i + 1)
  all.eraseDups.mergeSort fun a b => a.length ≤ b.length

/-- The number of a name among some, from 1 on: one more than there are for a name that is not there. -/
def numberOf [BEq α] (names : List α) (name : α) : UInt32 := (names.idxOf name + 1).toUInt32

/-- The types of some places. -/
def types (places : List (List String)) : List String := (places.filterMap (·.getLast?)).map typeOf |>.eraseDups

/-- The machines that are there as devices of one worker, all of one kind, in groups that are their places. -/
def shapeOf (locations : List (List String)) : worker_shape :=
  let places := places locations
  let types := types places
  { n_groups := (places.length + 1).toUInt32
    types := (WHOLE_WORKER :: places.map fun p => numberOf types (typeOf (p.getLast?.getD ""))).toArray
    parents := ((0 : UInt32) :: places.map fun p =>
      if p.length ≤ 1 then 0 else numberOf places p.dropLast).toArray
    n_devices := locations.length.toUInt32
    kinds := Array.replicate locations.length 1
    homes := (locations.map fun l => if l.isEmpty then 0 else numberOf places l).toArray }

/-- So many machines, in one place of a type if it says so. -/
def requestOf (locations : List (List String)) (count : Nat) (within : Option String) : device_request :=
  let type := match within with
    | none => WHOLE_WORKER
    | some t => numberOf (types (places locations)) t
  let demand := ((default : device_demand).modify_kind fun _ => 1).modify_count fun _ => count.toUInt32
  { within := WHOLE_WORKER, n_parts := 1, parts := #[{ type, n_demands := 1, demands := #[demand] }] }

/-- The names of the machines that are given: `gets` is `given` in `spec.requirements.Placement`. -/
def named (nodes : List Node) (gets : Array UInt32) : List String :=
  (nodes.zipIdx.filter fun (_, i) => gets[i]! != 0).map (·.1.name)

/-- The names of machines for an action, of those that `free` says may be taken, or none if there are not enough. -/
def find (nodes : List Node) (free : Node → Bool) (g : Gang) : Option (List String) :=
  let locations := nodes.map (·.location)
  if g.count = 0 || g.count > nodes.length then none else
  (place (shapeOf locations) (nodes.map free).toArray (requestOf locations g.count g.within)).map (named nodes)

/-- Whether an action could have machines, if no other had any. -/
def State.could (s : State) (g : Gang) : Bool := (find s.nodes (fun _ => true) g).isSome

/-- A machine once an action has those of some names, if nobody had it. -/
def Node.reserved (id : Nat) (names : List String) (n : Node) : Node :=
  if n.gang.isNone && names.contains n.name then { n with gang := some id } else n

/-- Gives an action machines. -/
def reserve (nodes : List Node) (id : Nat) (names : List String) : List Node := nodes.map (·.reserved id names)

/-- Gives machines to those that wait, the oldest first, until one has to wait for others to be done. -/
def grantAll (nodes : List Node) : List Gang → List Node × List Gang × List (Nat × List String)
  | [] => (nodes, [], [])
  | g :: rest =>
    match find nodes (·.gang.isNone) g with
    | some names =>
      let (nodes, waiting, granted) := grantAll (reserve nodes g.id names) rest
      (nodes, waiting, (g.id, names) :: granted)
    | none =>
      if (find nodes (fun _ => true) g).isSome then (nodes, g :: rest, []) else
      -- It fits nowhere at all, which is not proved never to be so of one that waits: it is in nobody's way then.
      let (nodes, waiting, granted) := grantAll nodes rest
      (nodes, g :: waiting, granted)

/-- The same, with the actions that have machines now, and their names. -/
def State.grant (s : State) : List (Nat × List String) × State :=
  let (nodes, waiting, granted) := grantAll s.nodes s.waiting
  (granted, { s with nodes, waiting })

/-- A machine comes. It may be somebody's from the start: `release` then makes it free for all. -/
def State.join (s : State) (name : String) (location : List String) (gang : Option Nat := none) :
    Except String State :=
  if s.nodes.any (·.name == name) then .error s!"there is a machine called {name} already"
  else if s.nodes.length ≥ maxNodes then .error s!"more than {maxNodes} machines"
  else if location.length > maxDepth then .error s!"a machine in more than {maxDepth} places"
  else .ok { s with nodes := s.nodes ++ [{ name, location, gang }] }

/-- A machine goes. The action that had it, if any, keeps its others until it is done. Actions that wait and for which there are no
longer the machines, even if no other had any, give up: their numbers are the second that is given, and they wait no more. -/
def State.lose (s : State) (name : String) : Option Nat × List Nat × State :=
  let t := { s with nodes := s.nodes.filter (·.name != name) }
  ((s.nodes.find? (·.name == name)).bind (·.gang), ((s.waiting.filter (!t.could ·)).map (·.id)),
    { t with waiting := s.waiting.filter (t.could ·) })

/-- A number that no action has. -/
def State.fresh (s : State) : Nat × State := (s.next, { s with next := s.next + 1 })

/-- An action asks for machines. If there are those that it asks for, whoever has them now, it waits and has a number. If not, it is
refused, and nothing changes: nothing tells machines that are yet to come from ones that never will. -/
def State.arrive (s : State) (count : Nat) (within : Option String) : Option Nat × State :=
  if s.could { id := s.next, count, within } then
    (some s.next, { s with next := s.next + 1, waiting := s.waiting ++ [{ id := s.next, count, within }] })
  else (none, s)

/-- An action is done, or no longer wanted: it neither waits nor has machines. -/
def State.release (s : State) (id : Nat) : State :=
  { s with
    waiting := s.waiting.filter (·.id != id)
    nodes := s.nodes.map fun n => if n.gang == some id then { n with gang := none } else n }

end Nodes
