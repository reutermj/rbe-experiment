module

public import spec.model.service.Placement

/-! Finds devices for a request, if there are any that do: `spec.requirements.Placement` says which do.

What is left in a group once some parts have their devices there depends on which parts, and not on which devices. So for every group, from
the inner ones to the outer, it is enough to know which sets of parts fit into it. There are few parts, so there are few sets. Once every
part has a group, the parts of inner groups get their devices first, and then any device that is left in its group does for a part. -/

public section

namespace Placement

/-- What the search needs of a worker and a request. Groups, devices and parts are numbers. -/
structure Problem where
  groups : Nat
  /-- The group that a group is in directly. -/
  parent : Nat → Nat
  type : Nat → UInt32
  devices : Nat
  home : Nat → Nat
  kind : Nat → UInt32
  free : Nat → Bool
  parts : Nat
  partType : Nat → UInt32
  within : UInt32
  /-- The kinds asked for, each once. -/
  kinds : List UInt32
  /-- How many of a kind a part asks for. -/
  asks : Nat → UInt32 → Nat

/-- A group and all that it is in, from inner to outer. -/
def Problem.around (p : Problem) (group : Nat) : List Nat :=
  if group = 0 then [0] else group :: p.around (min (p.parent group) (group - 1))
termination_by group
decreasing_by omega

/-- For every group, how many of the devices are in it, directly or not. `arounds` has the groups that each device is in. -/
def Problem.count (p : Problem) (arounds : Array (List Nat)) (which : Nat → Bool) : Array Nat :=
  (List.range p.devices).foldl (init := Array.replicate p.groups 0) fun counts d =>
    if which d then arounds[d]!.foldl (init := counts) fun counts g => counts.modify g (· + 1) else counts

/-- A set of parts: bit `i` for part `i`. -/
abbrev Parts := Nat

/-- The set of the parts below `n` that satisfy `which`. -/
def setOf (which : Nat → Bool) : Nat → Parts
  | 0 => 0
  | n + 1 => if which n then setOf which n ||| 1 <<< n else setOf which n

/-- How to have a set of parts in a group. -/
structure Choice where
  /-- 0 if they do not fit, or 1 more than how many groups this breaks that were free as a whole, or nearly: if the parts placed at a group
  itself have to take from whole ones in it, that counts as breaking one of these, even if more. -/
  cost : Nat := 0
  /-- Parts, and the group that each has its devices in. -/
  places : List (Nat × Nat) := []
deriving Inhabited

/-- The same, but it breaks so many groups more. -/
def Choice.costing (c : Choice) (more : Nat) : Choice := if c.cost == 0 then c else { c with cost := c.cost + more }

/-- For each set of parts, the best way to have them in a group, with none for sets past the end. -/
abbrev Table := Array Choice

/-- How to have a set in the group. -/
@[inline] def Table.of (t : Table) (set : Parts) : Choice := t.getD set {}

/-- Of a group that no part can be in. -/
def Table.empty : Table := #[{ cost := 1 }]

/-- What is looked up for every set of parts. -/
structure Sets where
  parts : Nat
  /-- For each set, those in it. -/
  subsets : Array (Array Parts)
  /-- For each kind, how many each set of parts needs, and how many each group has. -/
  limits : List (Array Nat × Array Nat)
  /-- The same, but without what is in whole groups in the group. -/
  loose : List (Array Nat × Array Nat)
  /-- How many devices of each group are taken. -/
  taken : Array Nat

/-- For each kind, how many each set of parts needs, and how many free ones each group has. -/
def Problem.limits (p : Problem) (arounds : Array (List Nat)) : List (Array Nat × Array Nat) :=
  p.kinds.map fun k =>
    ((Array.range (2 ^ p.parts)).map fun set => (((List.range p.parts).filter set.testBit).map (p.asks · k)).sum,
      p.count arounds fun d => p.free d && p.kind d == k)

def Problem.sets (p : Problem) (arounds : Array (List Nat)) : Sets :=
  let taken := p.count arounds fun d => !p.free d
  { parts := p.parts
    subsets := (Array.range (2 ^ p.parts)).map fun set => (Array.range (set + 1)).filter fun t => t &&& set == t
    limits := p.limits arounds
    -- A device in a whole group counts only for the one that it is in directly: that is whole as well.
    loose := p.limits <| (Array.range p.devices).map fun d =>
      if taken[p.home d]! == 0 then [p.home d] else arounds[d]!
    taken }

/-- The candidate that costs least, with its cost, which is 0 if none is possible. -/
@[inline] def cheapest (candidates : Array Parts) (cost : Parts → Nat) : Parts × Nat :=
  candidates.foldl (init := (0, 0)) fun best t =>
    let c := cost t
    if c != 0 && (best.2 == 0 || c < best.2) then (t, c) else best

/-- Two groups side by side. -/
def Sets.beside (s : Sets) (a b : Table) : Table :=
  if b.size == 1 then a else
  s.subsets.mapIdx fun set subsets =>
    let (inB, cost) := cheapest subsets fun t =>
      let y := (b.of t).cost
      if y == 0 then 0 else
      let x := (a.of (set ^^^ t)).cost
      if x == 0 then 0 else x + y - 1
    if cost == 0 then {} else { cost, places := (b.of inB).places ++ (a.of (set ^^^ inB)).places }

/-- Some parts in a group, given how they fit in its inner groups. Those `among` a set may be spread over all of the group. -/
def Sets.fit (s : Sets) (group : Nat) (among : Parts) (inner : Table) (set : Parts) : Choice :=
  if !s.limits.all fun (needs, has) => needs[set]! ≤ has[group]! then {} else
  let (here, cost) := cheapest s.subsets[set]! fun t =>
    if t &&& among != t then 0 else
    let cost := (inner.of (set ^^^ t)).cost
    if cost == 0 || s.loose.all fun (needs, has) => needs[t]! ≤ has[group]! then cost else cost + 1
  if cost == 0 then {} else {
    cost := if set != 0 && s.taken[group]! == 0 then cost + 1 else cost
    places := ((List.range s.parts).filter here.testBit).map (·, group) ++ (inner.of (set ^^^ here)).places }

/-- Goes through the groups below `g`, from inner to outer, for the best way to have all parts together. `inner` has for each group what
fits into its inner groups that it has gone through. -/
def Problem.search (p : Problem) (s : Sets) : (g : Nat) → (inner : Array Table) → (best : Choice) → Choice
  | 0, _, best => best
  | g + 1, inner, best =>
    let best :=
      if p.type g != p.within then best else
      let types := (p.around g).map p.type
      let all := s.fit g (setOf (fun i => types.contains (p.partType i)) p.parts) inner[g]! (2 ^ p.parts - 1)
      -- What is whole around the group is broken, too.
      let all := all.costing <| ((p.around g).drop 1).countP fun g => s.taken[g]! == 0
      if all.cost != 0 && (best.cost == 0 || all.cost < best.cost) then all else best
    let among := setOf (fun i => p.partType i == p.type g) p.parts
    if among == 0 && inner[g]!.size == 1 then p.search s g inner best else
    let table := (Array.range (2 ^ p.parts)).map (s.fit g among inner[g]!)
    p.search s g (inner.modify (p.parent g) (s.beside · table)) best

/-- A device that a part is to get: one of a kind, in a group. -/
structure Want where
  part : Nat
  group : Nat
  kind : UInt32

/-- The first of `n` numbers that satisfies `ok` and that no other is better than. -/
@[inline] def pick (n : Nat) (ok : Nat → Bool) (better : Nat → Nat → Bool) : Option Nat :=
  (List.range n).foldl (init := none) fun best d =>
    if !ok d then best else
    match best with
    | none => some d
    | some b => if better d b then some d else best

/-- Gives a device for each want. Of those that do, it takes one that is in the fewest groups that are still whole, as it breaks them. If
that leaves several, then one whose groups have the fewest left, the innermost group first. `sizes` has how many devices are in each group,
and `left` how many of them are left. -/
def Problem.give (p : Problem) (arounds : Array (List Nat)) (sizes : Array Nat) :
    (wants : List Want) → (left : Array Nat) → (out : Array UInt32) → Array UInt32
  | [], _, out => out
  | w :: wants, left, out =>
    let ok (d : Nat) := p.free d && out[d]! == 0 && p.kind d == w.kind && arounds[d]!.contains w.group
    let fewest (d : Nat) := arounds[d]!.countP (fun g => left[g]! == sizes[g]!) :: arounds[d]!.map (left[·]!)
    match pick p.devices ok fun d b => fewest d < fewest b with
    | none => p.give arounds sizes wants left out
    | some d => p.give arounds sizes wants (arounds[d]!.foldl (init := left) fun left g => left.modify g (· - 1))
        (out.set! d (w.part + 1).toUInt32)

/-- What the parts want, those of inner groups first. -/
def Problem.wants (p : Problem) (places : List (Nat × Nat)) : List Want :=
  (places.mergeSort fun a b => b.2 ≤ a.2).flatMap fun (part, group) =>
    p.kinds.flatMap fun kind => List.replicate (p.asks part kind) { part, group, kind }

/-- Whether a part asks for more of a kind than are free. That takes less time to see than the search does. -/
def Problem.lacks (p : Problem) : Bool :=
  p.kinds.any fun k =>
    let free := (List.range p.devices).countP fun d => p.free d && p.kind d == k
    (List.range p.parts).any fun i => free < p.asks i k

def Problem.solve (p : Problem) : Option (Array UInt32) :=
  if p.lacks then none else
  let arounds := (Array.range p.devices).map fun d => p.around (p.home d)
  let best := p.search (p.sets arounds) p.groups (Array.replicate p.groups .empty) {}
  if best.cost == 0 then none else
  some (p.give arounds (p.count arounds fun _ => true) (p.wants best.places) (p.count arounds p.free) (Array.replicate p.devices 0))

def Problem.new (shape : worker_shape) (free : Array Bool) (request : device_request) : Problem where
  groups := shape.n_groups.toNat
  parent g := shape.parents[g]!.toNat
  type g := shape.types[g]!
  devices := shape.n_devices.toNat
  home d := shape.homes[d]!.toNat
  kind d := shape.kinds[d]!
  free d := free[d]!
  parts := request.n_parts.toNat
  partType i := request.parts[i]!.type
  within := request.within
  kinds := ((List.range request.n_parts.toNat).flatMap fun i =>
    (List.range request.parts[i]!.n_demands.toNat).map fun j => request.parts[i]!.demands[j]!.kind).eraseDups
  asks i k := (part_asks request.parts[i]! k).toNat

/-- Devices that do for a request, or `none` if there are none: `given` in `spec.requirements.Placement`. Also `none` for a request that is
not valid, which it does not tell apart: ask `request_valid` first. -/
def place (shape : worker_shape) (free : Array Bool) (request : device_request) : Option (Array UInt32) :=
  if !request_valid request || !shape_valid shape then none else (Problem.new shape free request).solve

/-- Whether an action that gets these devices leaves all groups whole that were: `Placement.breaks_no_group` in
`spec.requirements.Placement`. A device is in no whole group if the one that it is in directly is not whole, and only then. -/
def leavesWhole (shape : worker_shape) (free : Array Bool) (request : device_request) (gets : Array UInt32) : Bool :=
  let p := Problem.new shape free request
  let taken := p.count ((Array.range p.devices).map fun d => p.around (p.home d)) fun d => !p.free d
  (List.range p.devices).all fun d => gets[d]! == 0 || taken[p.home d]! != 0

end Placement
