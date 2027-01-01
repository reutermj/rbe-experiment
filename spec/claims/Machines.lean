module

public import CStyle
public import impl.Nodes
public import spec.claims.Platform
public import spec.claims.Waiting

/-! What is proved of how the machines of a platform are taken for the devices of one large worker, and of what is asked of them for
an action that runs on several: `Nodes.shapeOf` and `Nodes.requestOf` in `impl.Nodes`. A machine says where it is, the largest place
first:

    spine1/leaf3/ultra2

Each machine is one device. The places that machines say are the groups, and a machine is in the group of a place just if it says
that place. An action for machines within a `leaf` asks for so many devices in one group of that type. So
`spec.requirements.Placement` says which machines do for it, and `machines_do` and `machines_are_found` in `spec.claims.Claims` that
those are found.

A place is told from others by all that is said before it, with its own name: `spine1/leaf3` and `spine2/leaf3` are two places. The
groups are in the order of `Nodes.places`, of which the second property says what is in it and not in which order. The numbers of
the types are left open: only that two places have one number just if they are of one type, and that a request has that number.
Which group is directly in which is left open too: what is said is which machines are in a group, as nothing else is asked of
groups.

Each property holds for every argument: the first lines say when it is about them. Those about numbers are about machines and places
that are fewer than a number of 32 bits can count. The last property says that this is so of the machines that are there after any
history, with those that went: the server asks about these, or about some of them.

Not proved: that `impl.Pool` hands on the place that a worker says with `--location`, which it does on threads. The tests with
Bazel have machines in places. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

/-! ## What the properties ask of the Lean code -/

/-- A place with all that it is in, the largest first, which is also where a machine says it is. Then where each machine says it
is, in the order of the machines. -/
abbrev place_said := List String
abbrev locations_said := List place_said

/-- How many machines there are, and where one says it is: nowhere if there is no such machine. The first is machine 0. -/
def machines_said (said : locations_said) : how_many := said.length
def location_of_machine (said : locations_said) (d : UInt32) : place_said := (said[d.toNat]?).getD []

/-- Whether the machines and all the places that they say are fewer than a number of 32 bits can count. -/
def can_be_counted (said : locations_said) : Bool := said.length + (said.map (·.length)).sum + 1 < UInt32.size

/-- Whether a machine that is at a location says a place: it is in it, so its location begins with the place. Then whether some
machine does. Nowhere is no place. -/
def says_place (location p : place_said) : Bool := p.isPrefixOf location
def is_said_by_a_machine (said : locations_said) (p : place_said) : Bool := !p.isEmpty && said.any fun l => says_place l p

/-- The places that the server has for machines: how many they are, and whether one is among them. -/
def places_there (said : locations_said) : how_many := (Nodes.places said).length
def is_among_the_places (said : locations_said) (p : place_said) : Bool := (Nodes.places said).contains p

/-- Whether a group is that of a place, and which place: the first place is group 1, as group 0 is all machines. Whether two
places are the same. -/
def is_group_of_a_place (said : locations_said) (g : UInt32) : Bool := 1 ≤ g.toNat && g.toNat ≤ (Nodes.places said).length
def place_with_number (said : locations_said) (g : UInt32) : place_said := ((Nodes.places said)[g.toNat - 1]?).getD []
def same_place (a b : place_said) : Bool := a == b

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

/-! ## Places -/

-- The type of a place is its name without the digits at its end: that of a name which does not end in a digit is the name, and
-- a digit more at the end changes nothing. `c` is any character.
bool prop_the_type_of_a_name_is_it_without_the_digits_at_its_end(text name, character c) {
  if (!ends_in_digit(name) && !same_text(type_of_name(name), name)) return false;
  if (!is_digit(c)) return true;
  return same_text(type_of_name(with_at_its_end(name, c)), type_of_name(name));
}

bool witness_an_ultra2_is_an_ultra(void) {
  return same_text(type_of_name(example_ultra2_name), example_ultra) && same_text(type_of_name(example_r2d2), example_r2d);
}

-- The places are just those that some machine says, each of them once: so two machines that say the same place are in one
-- place, and no place is there that no machine is in. `p` is any place, and `g` and `h` are any two groups.
bool prop_the_places_are_those_that_machines_say(locations_said said, place_said p, uint32_t g, uint32_t h) {
  if (is_among_the_places(said, p) != is_said_by_a_machine(said, p)) return false;
  if (!is_group_of_a_place(said, g) || !is_group_of_a_place(said, h) || g == h) return true;
  return !same_place(place_with_number(said, g), place_with_number(said, h));
}

/-! ## The machines as devices -/

-- The shape that is made of machines is a valid one, with a device for each machine, in their order, and a group for each place
-- after group 0. Every machine is in group 0, and in the group of a place just if it says that place: so the machines of a
-- group are those that are in its place, and those of a place in another are in the group of that one too. `g` is any group
-- and `d` any machine.
bool prop_a_machine_is_in_the_groups_of_the_places_that_it_says(locations_said said, uint32_t g, uint32_t d) {
  if (!can_be_counted(said)) return true;
  worker_shape shape = machines_shape(said);
  if (!shape_valid(shape)) return false;
  if (shape.n_groups != 1 + as_number(places_there(said)) || shape.n_devices != as_number(machines_said(said))) return false;
  if (d >= shape.n_devices) return true;
  if (!in_group(shape, d, 0)) return false;
  if (!is_group_of_a_place(said, g)) return true;
  return in_group(shape, d, g) == says_place(location_of_machine(said, d), place_with_number(said, g));
}

-- The group of a place has a number for its type, which is not that of all machines. Two places have one number just if they
-- are of one type. `g` and `h` are any two groups of places.
bool prop_places_have_one_number_just_if_they_are_of_one_type(locations_said said, uint32_t g, uint32_t h) {
  if (!can_be_counted(said) || !is_group_of_a_place(said, g) || !is_group_of_a_place(said, h)) return true;
  worker_shape shape = machines_shape(said);
  if (shape.types[g] == WHOLE_WORKER) return false;
  bool one_type = same_text(type_of_place(place_with_number(said, g)), type_of_place(place_with_number(said, h)));
  return (shape.types[g] == shape.types[h]) == one_type;
}

/-! ## What an action asks of them -/

-- The request for machines is one part, which asks for so many devices of the kind that every machine is. They may be anywhere
-- if the action names no type. If it names one, they are to be in one group of a number that is not that of all machines, and
-- that a place has just if it is of that type: so of no place, if there is none of the type. `g` is any group of a place and `d`
-- any machine.
bool prop_a_request_asks_for_machines_in_a_place_of_the_type(locations_said said, uint32_t count, place_type within,
    uint32_t g, uint32_t d) {
  if (!can_be_counted(said)) return true;
  worker_shape shape = machines_shape(said);
  device_request request = machines_request(said, count, within);
  if (request.within != WHOLE_WORKER || request.n_parts != 1) return false;
  request_part part = request.parts[0];
  if (part.n_demands != 1 || part.demands[0].count != count) return false;
  if (d < shape.n_devices && part.demands[0].kind != shape.kinds[d]) return false;
  if (says_no_type(within)) return part.type == WHOLE_WORKER;
  if (part.type == WHOLE_WORKER) return false;
  if (!is_group_of_a_place(said, g)) return true;
  return (part.type == shape.types[g]) == says_type(within, type_of_place(place_with_number(said, g)));
}

/-! ## After any history -/

-- Whatever happened, the machines that are there and those that went are few enough to be counted, with their places: so the
-- properties above are about them.
bool prop_machines_can_be_counted_after_any_history(machines_history h) {
  return can_be_counted(locations_after(h));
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
  if (!is_among_the_places(example_machines, example_other_leaf1) || is_among_the_places(example_machines, example_no_leaf)) return false;
  uint32_t spine = 0;
  uint32_t leaf1 = 0;
  uint32_t leaf2 = 0;
  uint32_t other = 0;
  for (uint32_t g = 1; g < shape.n_groups; g += 1) {
    if (same_place(place_with_number(example_machines, g), example_spine1)) spine = g;
    if (same_place(place_with_number(example_machines, g), example_leaf1)) leaf1 = g;
    if (same_place(place_with_number(example_machines, g), example_leaf2)) leaf2 = g;
    if (same_place(place_with_number(example_machines, g), example_other_leaf1)) other = g;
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
