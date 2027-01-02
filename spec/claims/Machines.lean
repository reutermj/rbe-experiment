module

public import CStyle
public import impl.Nodes
public import spec.claims.Platform
public import spec.claims.Waiting

/-! What is proved of which machines an action has that runs on several, and until when. And of how the machines of a platform are taken for
the devices of one large worker, and of what is asked of them for such an action: `Nodes.shapeOf` and `Nodes.requestOf` in `impl.Nodes`. A
machine says where it is, the largest place first:

    spine1/leaf3/ultra2

Each machine is one device. The places that machines say are the groups. If a machine says a place, it is in the group of that place, and
if it does not, it is not. An action for machines within a `leaf` asks for so many devices in one group of that type. So
`spec.requirements.Placement` says which machines do for it, and `machines_do` and `machines_are_found` in `spec.claims.Claims` that
those are found. The last property puts that together, without shapes: an action is given its machines if enough are free. The build
cannot run an example of it, as finding machines does not evaluate in Lean's kernel: `impl.NodesTest` has some.

A place is told from others by all that is said before it, with its own name: `spine1/leaf3` and `spine2/leaf3` are two places. The
groups are in the order of `Nodes.places`, of which the second property says what is in it and not in which order. The numbers of
the types are left open. What is said of them is that places of one type have one number, that places of different types do not, and
that a request has the number of its type. Which group is directly in which is left open too: what is said is which machines are in a
group, as nothing else is asked of groups.

Each property holds for every argument: the first lines say when it is about them. Those about numbers are about machines and places
that are fewer than a number of 32 bits can count. The first property after any history says that this is so of the
machines that are there then, with those that went: the server asks about these, or about some of them.

Not proved: that `impl.Pool` hands on the place that a worker says with `--location`, which it does on threads. The tests with Bazel have
machines in places. Nor that `impl.Pool` has machines given right after an action comes or is done, and after a machine comes or goes, which
it does with a lock. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

/-- A place with all that it is in, the largest first, which is also where a machine says it is. Then where each machine says it
is, in the order of the machines. -/
abbrev place_said := List String
abbrev locations_said := List place_said

namespace Machines

/-! ## What the properties ask of the Lean code -/

/-- How many machines there are, and where one says it is: nowhere if there is no such machine. The first is machine 0. -/
def machines_said (said : locations_said) : how_many := said.length
def location_of_machine (said : locations_said) (d : UInt32) : place_said := (said[d.toNat]?).getD []

/-- Whether the machines and all the places that they say are fewer than a number of 32 bits can count. -/
def can_be_counted (said : locations_said) : Bool := said.length + (said.map (·.length)).sum + 1 < UInt32.size

/-- Whether a machine that is at a location says a place: it is in it, so its location begins with the place. Then whether some
machine does. Nowhere is no place. -/
def says_place (location p : place_said) : Bool := p.isPrefixOf location
def is_said_by_machine (said : locations_said) (p : place_said) : Bool := !p.isEmpty && said.any fun l => says_place l p

/-- The places that the server has for machines: how many they are, and whether one is among them. -/
def places_there (said : locations_said) : how_many := (Nodes.places said).length
def is_among_places (said : locations_said) (p : place_said) : Bool := (Nodes.places said).contains p

/-- Whether a group is that of a place, and which place: the first place is group 1, as group 0 is all machines. Whether two
places are the same. -/
def is_group_of_place (said : locations_said) (g : UInt32) : Bool := 1 ≤ g.toNat && g.toNat ≤ (Nodes.places said).length
def place_with_number (said : locations_said) (g : UInt32) : place_said := ((Nodes.places said)[g.toNat - 1]?).getD []
def is_same_place (a b : place_said) : Bool := a == b

/-- The type of a name as the server has it, and of a place, which is that of its own name. -/
def type_of_name (name : text) : text := Nodes.typeOf name
def type_of_place (p : place_said) : text := type_of_name (p.getLast?.getD "")

/-- A name with one more character at its end, and whether a character is a digit. -/
def with_at_its_end (name : text) (c : character) : text := name.push c
def is_digit (c : character) : Bool := c.isDigit

/-- The shape that the server makes of machines, and the request for so many of them, within a place of a type if one is named. -/
def machines_shape (said : locations_said) : worker_shape := Nodes.shapeOf said
def machines_request (said : locations_said) (count : UInt32) (within : place_type) : device_request :=
  Nodes.requestOf said count.toNat within

/-- Where the machines say they are that are there after a history, and after them those that went and are remembered. -/
def locations_after (h : machines_history) : locations_said :=
  ((Nodes.after h).nodes ++ (Nodes.after h).gone.map (·.1)).map (·.location)

/-- The places that are to have all machines of an action: any of the type that it names which a machine says, or nowhere in particular,
which every location begins with. Then the machines in a place that are nobody's. -/
def places_asked_for (s : machines_state) (within : place_type) : List place_said := match within with
  | none => [[]]
  | some type => s.nodes.flatMap fun n =>
    ((List.range n.location.length).map fun i => n.location.take (i + 1)).filter (type_of_place · == type)
def free_machines_in (s : machines_state) (p : place_said) : List machine_name :=
  (s.nodes.filter fun n => n.gang.isNone && says_place n.location p).map (·.name)

/-- Whether as many machines are nobody's in one such place as an action asks for. -/
def has_enough_free (s : machines_state) (count : UInt32) (within : place_type) : Bool :=
  (places_asked_for s within).any fun p => count.toNat ≤ (free_machines_in s p).length

/-- The machines that an action has which comes, once machines are given. Whether they are none, and whether they are as many as it asks
for, each once, and were all nobody's in one such place. -/
def given_to_next (s : machines_state) (count : UInt32) (within : place_type) : List machine_name :=
  ((s.arrive count.toNat within).2.grant.1.filter (·.1 == s.next)).flatMap (·.2)
def is_given_none (s : machines_state) (count : UInt32) (within : place_type) : Bool := (given_to_next s count within).isEmpty
def is_given_what_it_asks_for (s : machines_state) (count : UInt32) (within : place_type) : Bool :=
  let names := given_to_next s count within
  names.length == count.toNat && names.Nodup && (places_asked_for s within).any fun p => names.all ((free_machines_in s p).contains ·)

/-- Whether a machine is some action's, and whether that action is done in some events, or no longer wanted. -/
def is_somebodys (whose : machine_owner) : Bool := whose.isSome
def is_done_in (events : machines_history) (whose : machine_owner) : Bool := events.any fun e => match e with
  | .release id => some id == whose
  | _ => false

/-- Whether no type is named, and whether this one is. -/
def says_no_type (within : place_type) : Bool := within.isNone
def says_type (within : place_type) (type : text) : Bool := within == some type

/-! ### Examples -/

/-- Four machines under two spines: two below one leaf, one below another, and one below a leaf that has the name of the first
but is at the other spine. -/
def example_machines : locations_said :=
  [["spine1", "leaf1", "ultra1"], ["spine1", "leaf1", "ultra2"], ["spine1", "leaf2", "ultra3"], ["spine2", "leaf1", "ultra4"]]
def example_spine1 : place_said := ["spine1"]
def example_leaf1 : place_said := ["spine1", "leaf1"]
def example_leaf2 : place_said := ["spine1", "leaf2"]
def example_other_leaf1 : place_said := ["spine2", "leaf1"]
def example_no_leaf : place_said := ["spine2", "leaf2"]
def example_ultra2_name : text := "ultra2"
def example_ultra : text := "ultra"
def example_r2d2 : text := "r2d2"
def example_r2d : text := "r2d"
def example_in_a_leaf : place_type := some "leaf"
def example_in_a_rack : place_type := some "rack"

end Machines

open Machines

/-! ## Places -/

-- The type of a place is its name without the digits at its end. For example, "ultra2" is an "ultra". So the type of a name that does not
-- end in a digit is the name, and a digit more at the end changes nothing. `c` is any character.
bool prop_the_type_of_a_place_is_its_name_without_the_digits_at_its_end(text name, character c) {
  if (!Platform.ends_in_digit(name) && !Affinity.is_same_text(type_of_name(name), name)) return false;
  if (!is_digit(c)) return true;
  return Affinity.is_same_text(type_of_name(with_at_its_end(name, c)), type_of_name(name));
}

bool witness_an_ultra2_is_an_ultra(void) {
  return Affinity.is_same_text(type_of_name(example_ultra2_name), example_ultra) && Affinity.is_same_text(type_of_name(example_r2d2),
      example_r2d);
}

-- If some machine says a place, it is among the places that the server has, and if none does, it is not. `p` is any place.
bool prop_the_places_are_those_that_machines_say(locations_said said, place_said p) {
  return is_among_places(said, p) == is_said_by_machine(said, p);
}

-- Each place is there once: so two machines that say the same place are in one group. `g` and `h` are any two groups.
bool prop_each_place_has_one_group(locations_said said, uint32_t g, uint32_t h) {
  if (!is_group_of_place(said, g) || !is_group_of_place(said, h) || g == h) return true;
  return !is_same_place(place_with_number(said, g), place_with_number(said, h));
}

/-! ## The machines as devices -/

-- The shape that is made of machines is a valid one. It has a device for each machine, and a group for each place, after group 0.
bool prop_machines_are_a_valid_shape(locations_said said) {
  if (!can_be_counted(said)) return true;
  worker_shape shape = machines_shape(said);
  if (!shape_valid(shape)) return false;
  return shape.n_groups == 1 + Platform.as_number(places_there(said)) && shape.n_devices == Platform.as_number(machines_said(said));
}

-- Every machine is in group 0, which is all machines. If it says a place, it is in the group of that place, and if it does not, it is not.
-- So a machine in a place is also in the groups of the places around it. `g` is any group, and `d` any machine.
bool prop_a_machine_is_in_the_groups_of_the_places_that_it_says(locations_said said, uint32_t g, uint32_t d) {
  worker_shape shape = machines_shape(said);
  if (!can_be_counted(said) || d >= shape.n_devices) return true;
  if (!in_group(shape, d, 0)) return false;
  if (!is_group_of_place(said, g)) return true;
  return in_group(shape, d, g) == says_place(location_of_machine(said, d), place_with_number(said, g));
}

-- If two places are of one type, their groups have one number for it, and if they are not, they have different ones. The number is never
-- that of all machines. `g` and `h` are any two groups of places.
bool prop_places_have_one_number_if_they_are_of_one_type(locations_said said, uint32_t g, uint32_t h) {
  if (!can_be_counted(said) || !is_group_of_place(said, g) || !is_group_of_place(said, h)) return true;
  worker_shape shape = machines_shape(said);
  if (shape.types[g] == WHOLE_WORKER) return false;
  bool one_type = Affinity.is_same_text(type_of_place(place_with_number(said, g)), type_of_place(place_with_number(said, h)));
  return (shape.types[g] == shape.types[h]) == one_type;
}

/-! ## What an action asks of them -/

-- The request for machines has one part, which asks for so many devices of the kind that every machine is. `d` is any machine.
bool prop_a_request_for_machines_asks_for_as_many_as_told(locations_said said, uint32_t count, place_type within, uint32_t d) {
  if (!can_be_counted(said)) return true;
  worker_shape shape = machines_shape(said);
  device_request request = machines_request(said, count, within);
  if (request.within != WHOLE_WORKER || request.n_parts != 1) return false;
  request_part part = request.parts[0];
  if (part.n_demands != 1 || part.demands[0].count != count) return false;
  return d >= shape.n_devices || part.demands[0].kind == shape.kinds[d];
}

-- If the action names no type of a place, its machines may be anywhere. If it names one, they are to be in one group whose type has a
-- certain number. The group of a place has that number if the place is of the type that is named, and if it is not, it has another.
-- So if there is no place of the type, no group will do. `g` is any group of a place.
bool prop_a_request_for_machines_asks_for_a_place_of_the_type_told(locations_said said, uint32_t count, place_type within, uint32_t g) {
  if (!can_be_counted(said)) return true;
  request_part part = machines_request(said, count, within).parts[0];
  if (says_no_type(within)) return part.type == WHOLE_WORKER;
  if (part.type == WHOLE_WORKER) return false;
  if (!is_group_of_place(said, g)) return true;
  return (part.type == machines_shape(said).types[g]) == says_type(within, type_of_place(place_with_number(said, g)));
}

/-! ## After any history -/

-- Whatever happened, the machines that are there and those that went are few enough to be counted, with their places: so the
-- properties above are about them.
bool prop_machines_can_be_counted_after_any_history(machines_history h) {
  return can_be_counted(locations_after(h));
}

-- Whatever happened, and whatever happens then, an action has its machine until it is done, or the machine goes. So no other is given it
-- meanwhile. `later` is any events after those of `h`, such as others that come, are given machines and are done.
--
-- Why: our choice. The README tells users that an action has each of its machines to itself.
bool prop_an_action_has_its_machine_until_it_is_done_after_any_history(
    machines_history h, machine_name name, machine_places location, machine_owner whose, machines_history later) {
  machines_state s = Waiting.after_history(h);
  if (!Waiting.is_there_as(s, name, location, whose) || !is_somebodys(whose)) return true;
  if (is_done_in(later, whose) || Waiting.goes_in(later, name)) return true;
  return Waiting.is_there_as(Waiting.after_events(s, later), name, location, whose);
}

-- Whatever happened, an action that comes when nobody waits is given machines, once machines are given, if as many are nobody's as it asks
-- for, in one place of the type that it names, or anywhere if it names none. Then it is given so many of them, all in one such place. If
-- there are fewer, it is given none.
--
-- Why: our choice. Otherwise an action would wait, or run on too few machines, though there are enough.
--
-- Not covered: an action for no machines, which is refused, and which ones it is given if more would do. Nor one that comes while others
-- wait, or that waits itself before it is given machines. Theorems in `spec.claims.Claims` are about those: `none_that_waits_is_forgotten`,
-- `machines_given_are_those_found` and `machines_do` say what it is given, and `machines_go_to_the_oldest` when it has to wait.
bool prop_an_action_is_given_machines_if_enough_are_free_after_any_history(machines_history h, uint32_t count, place_type within) {
  machines_state s = Waiting.after_history(h);
  if (!Waiting.has_nobody_waiting(s)) return true;
  if (!has_enough_free(s, count, within)) return is_given_none(s, count, within);
  return is_given_what_it_asks_for(s, count, within);
}

/-! ## Example -/

-- Of the four machines of the example, the third is device 2. There are nine places: two spines, three leaves as the leaf at the
-- other spine is another place, and four machines. No machine says the second leaf of the second spine, so that is no place.
-- The third machine is in the second leaf of the first spine and in that spine, and not in the first leaf, where the first
-- machine is. The fourth machine is in the leaf of that name at the other spine, and not in the first leaf of the first. The
-- three leaves have one number for their type, which is not that of the spine. A request for two machines within a `leaf` has
-- that number, and one within a `rack` a number that no group has.
bool witness_the_example_of_machines_is_in_its_places(void) {
  worker_shape shape = machines_shape(example_machines);
  if (!can_be_counted(example_machines) || shape.n_devices != 4 || shape.n_groups != 10) return false;
  if (!is_among_places(example_machines, example_other_leaf1) || is_among_places(example_machines, example_no_leaf)) return false;
  uint32_t spine = 0;
  uint32_t leaf1 = 0;
  uint32_t leaf2 = 0;
  uint32_t other = 0;
  for (uint32_t g = 1; g < shape.n_groups; g += 1) {
    if (is_same_place(place_with_number(example_machines, g), example_spine1)) spine = g;
    if (is_same_place(place_with_number(example_machines, g), example_leaf1)) leaf1 = g;
    if (is_same_place(place_with_number(example_machines, g), example_leaf2)) leaf2 = g;
    if (is_same_place(place_with_number(example_machines, g), example_other_leaf1)) other = g;
  }
  if (spine == 0 || leaf1 == 0 || leaf2 == 0 || other == 0) return false;
  if (!in_group(shape, 2, leaf2) || !in_group(shape, 2, spine) || in_group(shape, 2, leaf1)) return false;
  if (!in_group(shape, 0, leaf1) || in_group(shape, 0, leaf2) || !in_group(shape, 3, other) || in_group(shape, 3, leaf1)) return false;
  if (shape.types[leaf1] != shape.types[leaf2] || shape.types[leaf1] != shape.types[other]) return false;
  if (shape.types[spine] == shape.types[leaf1]) return false;
  device_request request = machines_request(example_machines, 2, example_in_a_leaf);
  if (request.parts[0].type != shape.types[leaf2] || request.parts[0].demands[0].count != 2) return false;
  uint32_t rack = machines_request(example_machines, 2, example_in_a_rack).parts[0].type;
  for (uint32_t g = 0; g < shape.n_groups; g += 1) {
    if (shape.types[g] == rack) return false;
  }
  return true;
}
