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

The oldest action goes first, and none overtakes it, unless it waits for a machine that went, or one that came back in another place. One
for which there are not the machines, whoever has them, is refused when it comes. A machine that went counts as there for a while
(`grace`), as it may be back: after that, those give up that wait and cannot do without it. If more than `maxNodes` went, one is forgotten
before that, and the same is done at once (`State.leave`). -/

public section

namespace Nodes

open Placement

/-- The most machines of a platform, and the most places that one of them is in. -/
def maxNodes : Nat := 400
def maxDepth : Nat := 8

/-- The most actions that wait for machines. -/
def maxWaiting : Nat := 1000

/-- For how long a machine that went still counts for whether an action may wait for it, in milliseconds, if the server is not told
otherwise with `--grace`: a quarter of an hour, as Buildbarn keeps a platform whose workers went (`PlatformQueueWithNoWorkersTimeout`,
"Recommended value: 900s"). -/
def grace : Nat := 900000

/-- How often it is looked whether the time is over for a machine that went, in milliseconds, while any is remembered: a tenth of
that time, but every ten seconds at least, so that an action gives up so much late at most. -/
def forgetEvery (grace : Nat) : Nat := max 10 (min 10000 (grace / 10))

structure Node where
  /-- What it calls itself, unlike any other. -/
  name : String
  /-- The places that it is in, the largest first. -/
  location : List String
  /-- The action that has it, if any. -/
  gang : Option Nat := none
  /-- Where it was and when it went, if it was remembered as gone when it came: that is so again if its worker is refused (`remove`). -/
  went : Option (List String × Nat) := none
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
  /-- Machines that went, as they were but nobody's, each with the time that it went: what was put here last is first, and none is there. -/
  gone : List (Node × Nat) := []
deriving Inhabited

/-- The type of a place. -/
def typeOf (place : String) : String := String.ofList (place.toList.reverse.dropWhile Char.isDigit).reverse

/-- The most places that any of some machines is in. -/
def depth (locations : List (List String)) : Nat := locations.foldl (fun most l => max most l.length) 0

/-- The places that machines say which are in so many others, in the order of the machines: one for each that is in so many. -/
def placesAt (locations : List (List String)) (i : Nat) : List (List String) :=
  locations.filterMap fun l => if i < l.length then some (l.take (i + 1)) else none

/-- The places of machines that are there, each with all that it is in and each once: first those that are in no other, then those
that are in one, and so on. It is made so, and not sorted, so that Lean's kernel can run it for an example. -/
def places (locations : List (List String)) : List (List String) :=
  ((List.range (depth locations)).flatMap (placesAt locations)).eraseDups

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

/-- The same, if the machines that went of late were there too. -/
def State.couldSoon (s : State) (g : Gang) : Bool := (find (s.nodes ++ s.gone.map (·.1)) (fun _ => true) g).isSome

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
      -- It fits nowhere at all, which is not proved never to be so of one that waits: it is in nobody's way then. Usually it waits
      -- for a machine that went, and may have it when that is back.
      let (nodes, waiting, granted) := grantAll nodes rest
      (nodes, g :: waiting, granted)

/-- The same, with the actions that have machines now, and their names. -/
def State.grant (s : State) : List (Nat × List String) × State :=
  let (nodes, waiting, granted) := grantAll s.nodes s.waiting
  (granted, { s with nodes, waiting })

/-- A machine comes. It may be somebody's from the start: `release` then makes it free for all. If it had gone before, it is not among
those that went any more, so that it does not count twice, and says itself how it was (`Node.went`). -/
def State.join (s : State) (name : String) (location : List String) (gang : Option Nat := none) :
    Except String State :=
  if s.nodes.any (·.name == name) then .error s!"there is a machine called {name} already"
  else if s.nodes.length ≥ maxNodes then .error s!"more than {maxNodes} machines"
  else if location.length > maxDepth then .error s!"a machine in more than {maxDepth} places"
  else
    let went := (s.gone.find? (·.1.name == name)).map fun g => (g.1.location, g.2)
    .ok { s with nodes := s.nodes ++ [{ name, location, gang, went }], gone := s.gone.filter (·.1.name != name) }

/-- A machine goes, at a time. The action that had it, if any, keeps its others until it is done. Nobody gives up for that: the machine is
remembered as gone, and counts for a while for whether an action may wait for it. With `maxNodes` remembered already, one of
those is forgotten for it: `leave` has those give up that waited for that one. -/
def State.lose (s : State) (name : String) (now : Nat) : Option Nat × State :=
  match s.nodes.find? (·.name == name) with
  | none => (none, s)
  | some node => (node.gang, { s with
      nodes := s.nodes.filter (·.name != name)
      gone := (({ node with gang := none }, now) :: s.gone.filter (·.1.name != name)).take maxNodes })

/-- A machine goes whose worker is refused: it never was there for anybody, so nobody is to wait for it. If one of its name was
remembered as gone when it came, that one is again, as it was and since when it went: who waits for it waits on. What is remembered of
others stays as it is: if there is no room meanwhile, none of them is forgotten for this one. Gives the action that had it, if any. -/
def State.remove (s : State) (name : String) : Option Nat × State :=
  match s.nodes.find? (·.name == name) with
  | none => (none, s)
  | some node =>
    let again := if s.gone.length < maxNodes then node.went.toList.map fun (location, time) => ({ name, location }, time) else []
    (node.gang, { s with nodes := s.nodes.filter (·.name != name), gone := again ++ s.gone })

/-- Machines that went `grace` milliseconds ago or longer are forgotten. Actions that wait and for which there are then not the
machines, even with those that went of late and if no other had any, give up: their numbers are given, and they wait no more. -/
def State.expire (s : State) (now grace : Nat) : List Nat × State :=
  let t := { s with gone := s.gone.filter fun g => now < g.2 + grace }
  ((s.waiting.filter (!t.couldSoon ·)).map (·.id), { t with waiting := s.waiting.filter (t.couldSoon ·) })

/-- A machine goes, at a time, as `lose` says. If as many machines were remembered as may be, then one of them is forgotten early for
this one, and an action may have waited for that one: so it is looked at once as `expire` does, at a time at which none is forgotten
for its age, and those give up for which there are not the machines any more. Gives the action that had the machine, if any, and the
numbers of those that give up. -/
def State.leave (s : State) (name : String) (now : Nat) : Option Nat × List Nat × State :=
  let (gang, gone) := s.lose name now
  if s.gone.length < maxNodes then (gang, [], gone) else (gang, (gone.expire 0 1).1, (gone.expire 0 1).2)

/-- Whether nobody has to look again whether the time is over for a machine: none is remembered as gone. Right after `expire`, each
action that waits could have its machines with those that are remembered: so with none remembered, each could have them of those
that are there, and none waits in vain. It has to be asked of the state that `expire` gives, with the lock of that look: giving
machines in between does no harm, but a machine that comes back in another place is remembered no more, and what waited for it in
the old place gives up only at the next `expire`. -/
def State.quiet (s : State) : Bool := s.gone.isEmpty

/-- A number that no action has. -/
def State.fresh (s : State) : Nat × State := (s.next, { s with next := s.next + 1 })

/-- Whether an action that comes may wait: if there are the machines that it asks for, whoever has them now, and fewer than `maxWaiting`
wait. Machines that went of late count as there, as they may be back soon. -/
def State.mayWait (s : State) (count : Nat) (within : Option String) : Bool :=
  s.couldSoon { id := s.next, count, within } && s.waiting.length < maxWaiting

/-- An action asks for machines. If it may wait, it does, and has a number. If not, it is refused, and nothing changes: nothing tells
machines that are yet to come from ones that never will. -/
def State.arrive (s : State) (count : Nat) (within : Option String) : Option Nat × State :=
  if s.mayWait count within then
    (some s.next, { s with next := s.next + 1, waiting := s.waiting ++ [{ id := s.next, count, within }] })
  else (none, s)

/-- An action is done, or no longer wanted: it neither waits nor has machines. -/
def State.release (s : State) (id : Nat) : State :=
  { s with
    waiting := s.waiting.filter (·.id != id)
    nodes := s.nodes.map fun n => if n.gang == some id then { n with gang := none } else n }

end Nodes
