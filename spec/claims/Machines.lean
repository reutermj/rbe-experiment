module

public import CStyle
public import impl.Nodes
public import spec.claims.Platform
public import spec.claims.Waiting

/-! What is proved of the machines of a platform, and of which an action has that runs on several, and until when. An action may ask for
several machines, each of which it has to itself, and that they are in one place of a type: `nodes` and `nodes-within` in Bazel's
`exec_properties`. A machine says where it is, the largest place first:

    spine1/leaf3/ultra2

Actions that ask for machines wait in the order in which they came, and have numbers in that order. `Nodes.State.grant` in `impl.Nodes`
gives machines to them, the oldest first. Which ones an action is given is said here by names and places. Who is let in to wait, and who
gives up, is in `spec.claims.Waiting`.

A place is told from others by all that is said before it, with its own name: `spine1/leaf3` and `spine2/leaf3` are two places.

How machines are found is left open: the server takes them for the devices of one large worker, whose groups are the places
(`Nodes.shapeOf` and `Nodes.requestOf` in `impl.Nodes`). What comes of that is said here in full, for all machines that can be there.

Each property holds for every argument: the first lines say when it is about them. A history is any events, one after the other: machines
that come and go, actions that ask for machines and are done, and machines being given.

The build cannot run an example of giving machines, as finding them does not evaluate in Lean's kernel: `impl.NodesTest` has some.

Not proved:

- That `impl.Pool` asks for the action on each of its machines with all of that machine's devices, so that nothing else runs there, as
  `spec.claims.Devices` and `spec.claims.Schedule` say of any devices: it does so on threads. That has tests, also with Bazel. What it asks
  with is all of the machine's devices: `spec.claims.Platform` says so. When it begins and stops, and what it ends with, is in
  `spec.claims.Group` and `spec.claims.Combine`.
- That an action which has its machines begins some time. On each machine it waits like any that asks for all devices, behind those that
  waited there before, and `spec.claims.Schedule` is about that. But while it waits for one machine it has the others, with nothing running
  there. What is held on other workers does not keep it from holding its last machine. What is left: while as many older actions hold
  devices of that very machine as keep one from starting to hold any, it holds nothing there, and small ones may go on to start on what
  those do not hold. That ends when one of the older ones starts, leaves, or no longer holds devices there, and not before.
- That a machine which went and came back is not given again before the action that had it is done: `impl.Pool` sees to that, and it is
  tested.
- That `impl.Pool` hands on the place that a worker says with `--location`, which it does on threads. The tests with Bazel have machines in
  places. Nor that `impl.Pool` has machines given right after an action comes or is done, and after a machine comes or goes, which it does
  with a lock.
- That an action which waits and could not have its machines, even if no other had any, waits for a machine that went. Usually it does. But
  one whose machine came back in another place waits too, until the next look at the time. Either is in nobody's way.
- That the machines which an action is given have little else to do. They are the first that do.
- Which places an action breaks up if it has to break up any. The server prefers to break up few, but in rare cases there is a better way
  that it does not find. Machines are found as devices are for a single part, of which `spec.claims.Devices` says the same. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

/-- A place with all that it is in, the largest first, which is also where a machine says it is. -/
abbrev place_said := List String

/-- Names of machines, and some machines of a platform. An action that asks for machines: its number, how many it asks for, and the type
of the place that is to have them all, if it names one. -/
abbrev machine_names := List machine_name
abbrev some_machines := List Nodes.Node
abbrev asking_action := Nodes.Gang

namespace Machines

/-! ## What the properties ask of the Lean code -/

/-- Whether a machine that is at a location says a place: it is in it, so its location begins with the place. -/
def says_place (location p : place_said) : Bool := p.isPrefixOf location

/-- The type of a name as the server has it, and of a place, which is that of its own name. -/
def type_of_name (name : text) : text := Nodes.typeOf name
def type_of_place (p : place_said) : text := type_of_name (p.getLast?.getD "")

/-- A name with one more character at its end, and whether a character is a digit. -/
def with_at_its_end (name : text) (c : character) : text := name.push c
def is_digit (c : character) : Bool := c.isDigit

/-- Whether no two machines that are there have one name. -/
def have_names_of_their_own (s : machines_state) : Bool := (s.nodes.map (·.name)).Nodup

/-- Whether a platform may have so many machines and no more, and whether a machine may be in so many places and no more. Whether no more
are there than may be, and whether none that is there, or went and is remembered, is in more places than it may be. -/
def may_be_there_at_most (machines : UInt32) : Bool := Nodes.maxNodes == machines.toNat
def may_be_in_at_most (places : UInt32) : Bool := Nodes.maxDepth == places.toNat
def are_no_more_than_may_be (s : machines_state) : Bool := s.nodes.length ≤ Nodes.maxNodes
def are_in_no_more_places_than_may_be (s : machines_state) : Bool := (s.nodes ++ s.gone.map (·.1)).all (·.location.length ≤ Nodes.maxDepth)

/-- Whether an event is a machine that comes or goes, its worker refused or not. -/
def is_coming_or_going (e : machines_event) : Bool := match e with
  | .join .. | .lose .. | .remove .. => true
  | _ => false

/-- Whether the same machines are there in both, each in the same places, whoever has it. -/
def are_same_machines (a b : machines_state) : Bool :=
  (a.nodes.map fun n => (n.name, n.location)).isPerm (b.nodes.map fun n => (n.name, n.location))

/-- Of some machines, the names of those in a place. Then the places that are to have all machines of an action: any of the type that it
names which one of the machines says, or nowhere in particular, which every location begins with. -/
def names_in (machines : some_machines) (p : place_said) : List machine_name :=
  (machines.filter fun n => says_place n.location p).map (·.name)
def places_asked_for (machines : some_machines) (within : place_type) : List place_said := match within with
  | none => [[]]
  | some type => machines.flatMap fun n =>
    ((List.range n.location.length).map fun i => n.location.take (i + 1)).filter (type_of_place · == type)

/-- Whether as many of some machines are in one such place as an action asks for, which is one or more. -/
def are_enough (machines : some_machines) (a : asking_action) : Bool :=
  1 ≤ a.count && (places_asked_for machines a.within).any fun p => a.count ≤ (names_in machines p).length

/-- The machines that are there, and with them those that went and are remembered, and only those that went of late. Those that are
nobody's. -/
def machines_there (s : machines_state) : some_machines := s.nodes
def machines_there_and_gone (s : machines_state) : some_machines := s.nodes ++ s.gone.map (·.1)
def machines_there_and_gone_of_late (s : machines_state) (now grace : UInt64) : some_machines :=
  s.nodes ++ (s.gone.filter fun m => Waiting.went_of_late m.2 now grace).map (·.1)
def free_machines (s : machines_state) : some_machines := s.nodes.filter (·.gang.isNone)

/-- An action that asks for so many machines. It is asked about as if it came, so its number does not matter. -/
def asking_for (count : UInt32) (within : place_type) : asking_action := { id := 0, count := count.toNat, within }

/-- Whether an action waits, for what it asks, and whether one with its number does, for whatever. Whether `a` is older than `b`. -/
def waits_for_machines (s : machines_state) (a : asking_action) : Bool := s.waiting.contains a
def has_number_of_one_that_waits (s : machines_state) (a : asking_action) : Bool := s.waiting.any (·.id == a.id)
def is_older (a b : asking_action) : Bool := a.id < b.id

/-- Whether an action older than `a` waits for which enough machines are there, whoever has them. -/
def waits_behind_one_that_could_have_machines (s : machines_state) (a : asking_action) : Bool :=
  s.waiting.any fun o => is_older o a && are_enough (machines_there s) o

/-- When machines are given next, whether an action is given any, which, and whether it is given this one. Whether anybody is. -/
def is_given_any (s : machines_state) (a : asking_action) : Bool := s.grant.1.any (·.1 == a.id)
def names_given (s : machines_state) (a : asking_action) : List machine_name := (s.grant.1.filter (·.1 == a.id)).flatMap (·.2)
def is_given (s : machines_state) (a : asking_action) (name : machine_name) : Bool := (names_given s a).contains name
def is_given_to_anybody (s : machines_state) (name : machine_name) : Bool := s.grant.1.any (·.2.contains name)

/-- Whether machines of some names are all in one place that an action asks for, and among some machines. -/
def are_in_one_place (machines : some_machines) (a : asking_action) (names : machine_names) : Bool :=
  (places_asked_for machines a.within).any fun p => names.all ((names_in machines p).contains ·)

/-- Whether an action is told once which machines it is given, and those are as many as it asks for, each once. Whether all of them were
nobody's and are in one place that it asks for. -/
def is_told_once_of_as_many_as_it_asks_for (s : machines_state) (a : asking_action) : Bool :=
  match s.grant.1.filter (·.1 == a.id) with
  | [(_, names)] => names.length == a.count && names.Nodup
  | _ => false
def is_given_free_ones_in_one_place (s : machines_state) (a : asking_action) : Bool :=
  are_in_one_place (free_machines s) a (names_given s a)

/-- Whether an action has a machine of that name. Whether it is the one that has a machine. -/
def has_machine (s : machines_state) (a : asking_action) (name : machine_name) : Bool :=
  s.nodes.any fun n => n.name == name && n.gang == some a.id
def is_of (whose : machine_owner) (a : asking_action) : Bool := whose == some a.id

/-- The machines that are left for an action: nobody's, and given to no older one just before. -/
def machines_left_for (s : machines_state) (a : asking_action) : some_machines :=
  (free_machines s).filter fun n => !s.grant.1.any fun (id, names) => id < a.id && names.contains n.name

/-- Whether an action could be given machines of some names instead: so many as it asks for, each once, all left for it, in one place that
it asks for. -/
def would_do (s : machines_state) (a : asking_action) (names : machine_names) : Bool :=
  names.length == a.count && names.Nodup && are_in_one_place (machines_left_for s a) a names

/-- Whether an action breaks up a place with machines of some names: one of them is in a place of which all machines were left for it. All
machines of the platform are such a place too: each location begins with no place at all. -/
def breaks_up_a_place (s : machines_state) (a : asking_action) (names : machine_names) : Bool :=
  (machines_there s).any fun n => names.contains n.name &&
    ((List.range (n.location.length + 1)).map n.location.take).any fun p =>
      (names_in (machines_there s) p).all ((names_in (machines_left_for s a) p).contains ·)

/-- No action: a machine that is nobody's has this one. Where a machine is that says no place. -/
def no_action : machine_owner := none
def nowhere : machine_places := []

/-- What is so once an action is done, or no longer wanted. -/
def after_done (s : machines_state) (a : asking_action) : machines_state := s.release a.id

/-- Whether a machine is some action's, and whether that action is done in some events, or no longer wanted. -/
def is_somebodys (whose : machine_owner) : Bool := whose.isSome
def is_done_in (events : machines_history) (whose : machine_owner) : Bool := events.any fun e => match e with
  | .release id => some id == whose
  | _ => false

/-! ### Examples -/

/-- Four machines under two spines: two below one leaf, one below another, and one below a leaf that has the name of the first
but is at the other spine. -/
def example_machines : some_machines := [
  { name := "a", location := ["spine1", "leaf1", "ultra1"], gang := none },
  { name := "b", location := ["spine1", "leaf1", "ultra2"], gang := none },
  { name := "c", location := ["spine1", "leaf2", "ultra3"], gang := none },
  { name := "d", location := ["spine2", "leaf1", "ultra4"], gang := none }]
def example_ultra2_name : text := "ultra2"
def example_ultra : text := "ultra"
def example_r2d2 : text := "r2d2"
def example_r2d : text := "r2d"
def example_in_a_spine : place_type := some "spine"
def example_in_a_leaf : place_type := some "leaf"
def example_in_a_rack : place_type := some "rack"
def example_anywhere : place_type := none

/-- Three machines in no place, of which the actions 1 and 2 have one each. One of these actions, and that it has a machine. -/
def example_first : machine_name := "a"
def example_second : machine_name := "b"
def example_third : machine_name := "c"
def example_action (id : UInt32) : asking_action := { id := id.toNat, count := 1, within := none }
def example_had_by (id : UInt32) : machine_owner := some id.toNat
def example_two_have_machines : machines_history := [.join "a" [] (some 1), .join "b" [] (some 2), .join "c" [] none]

/-- Two ultraservers of two machines each. One machine of the first is some action's. Names of one machine: the other of the first
ultraserver, and one of the second. -/
def example_one_of_four_is_taken : machines_history :=
  [.join "a" ["ultra1"] (some 1), .join "b" ["ultra1"] none, .join "c" ["ultra2"] none, .join "d" ["ultra2"] none]
def example_beside_the_one_taken : machine_names := ["b"]
def example_of_the_free_ultraserver : machine_names := ["c"]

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

-- Of the four machines of the example, two are in one leaf, and three are not, as the leaf at the other spine is another place, though it
-- has the name of the first. Three are in one spine, four are there, and none is in a rack.
bool witness_two_machines_are_in_one_leaf_and_three_in_one_spine(void) {
  if (!are_enough(example_machines, asking_for(2, example_in_a_leaf))) return false;
  if (are_enough(example_machines, asking_for(3, example_in_a_leaf))) return false;
  if (!are_enough(example_machines, asking_for(3, example_in_a_spine))) return false;
  if (are_enough(example_machines, asking_for(4, example_in_a_spine))) return false;
  if (!are_enough(example_machines, asking_for(4, example_anywhere))) return false;
  return !are_enough(example_machines, asking_for(5, example_anywhere)) && !are_enough(example_machines, asking_for(1, example_in_a_rack));
}

/-! ## The machines that are there -/

-- Whatever happened, no two machines have one name.
--
-- Why: an action is given machines by their names.
bool prop_no_two_machines_have_one_name_after_any_history(machines_history h) {
  return have_names_of_their_own(Waiting.after_history(h));
}

-- A platform may have 400 machines, each in 8 places.
--
-- Why: our choice. It is exact, as the README tells users.
bool prop_a_platform_may_have_400_machines_each_in_8_places(void) {
  return may_be_there_at_most(400) && may_be_in_at_most(8);
}

-- Whatever happened, no more machines are there than may be.
bool prop_no_more_machines_are_there_than_may_be_after_any_history(machines_history h) {
  return are_no_more_than_may_be(Waiting.after_history(h));
}

-- Whatever happened, none of them is in more places than it may be, nor is one that went and is remembered.
bool prop_no_machine_is_in_more_places_than_may_be_after_any_history(machines_history h) {
  return are_in_no_more_places_than_may_be(Waiting.after_history(h));
}

-- As long as no machine comes or goes, the same ones are there, each in its places. Only whose they are may change. `e` is any other event,
-- such as machines that are given.
bool prop_only_machines_that_come_or_go_change_which_are_there(machines_state s, machines_event e) {
  if (is_coming_or_going(e)) return true;
  return are_same_machines(s, Waiting.after_event(s, e));
}

/-! ## Whether there are machines for an action -/

-- Whatever happened, the server says that there are machines for an action if as many are there as it asks for, whoever has them, in one
-- place of the type that it names, or anywhere if it names none. If there are not so many, or it asks for none, it says that there are not.
--
-- Why: `spec.claims.Waiting` says who is let in and who gives up by what the server says.
bool prop_there_are_machines_if_some_place_has_enough_after_any_history(machines_history h, uint32_t count, place_type within) {
  machines_state s = Waiting.after_history(h);
  return Waiting.has_machines_for(s, count, within) == are_enough(machines_there(s), asking_for(count, within));
}

-- The same, of the machines that are there and those that went and are remembered.
bool prop_there_are_or_were_machines_if_some_place_has_enough_after_any_history(
    machines_history h, uint32_t count, place_type within) {
  machines_state s = Waiting.after_history(h);
  return Waiting.has_or_had_machines_for(s, count, within) == are_enough(machines_there_and_gone(s), asking_for(count, within));
}

-- The server says that an action which waits has machines left, if as many as it asks for are in one place that it asks for, of those that
-- are there and those that went of late: less than `grace` before `now`. If there are not so many, it says that it has none left. `id` is
-- any action, and `count` and `within` what it asks for.
--
-- Why: when the time is over for some machines, those give up that have none left, as `spec.claims.Waiting` says.
bool prop_an_action_has_machines_left_if_some_place_has_enough_after_any_history(
    machines_history h, uint64_t now, uint64_t grace, uint32_t id, uint32_t count, place_type within) {
  machines_state s = Waiting.after_history(h);
  if (!Waiting.asks_for(s, id, count, within)) return true;
  bool enough = are_enough(machines_there_and_gone_of_late(s, now, grace), asking_for(count, within));
  return Waiting.has_machines_left_for(s, now, grace, id) == enough;
}

-- The same as a machine goes, of those that are there and remembered after that. `name` is any machine.
--
-- Why: if another is forgotten early for it, those give up that have none left, as `spec.claims.Waiting` says.
bool prop_an_action_has_machines_left_as_one_goes_if_some_place_has_enough_after_any_history(
    machines_history h, machine_name name, uint64_t now, uint32_t id, uint32_t count, place_type within) {
  machines_state s = Waiting.after_history(h);
  if (!Waiting.asks_for(s, id, count, within)) return true;
  machines_state after = Waiting.after_going(s, name, now);
  return Waiting.has_machines_left_in(s, after, id) == are_enough(machines_there_and_gone(after), asking_for(count, within));
}

/-! ## Who is given machines

Here anything happened, and then machines are given. `s` is what is so before that, and `after` what is so then. -/

-- Only an action that waits is given machines.
--
-- Why: nobody else gives them back.
bool prop_only_an_action_that_waits_is_given_machines_after_any_history(machines_history h, asking_action a) {
  machines_state s = Waiting.after_history(h);
  return !is_given_any(s, a) || has_number_of_one_that_waits(s, a);
}

-- An action that waits is given machines or waits on, for what it asks, and not both.
--
-- Why: one that does neither is forgotten, and its client waits in vain.
bool prop_an_action_that_waits_is_given_machines_or_waits_on_after_any_history(machines_history h, asking_action a) {
  machines_state s = Waiting.after_history(h);
  if (!waits_for_machines(s, a)) return true;
  return waits_for_machines(Waiting.after_giving(s), a) == !is_given_any(s, a);
}

-- An action that is given machines is told so once, with as many as it asks for, each once.
--
-- Why: it begins on those that it is told of first. With some of them in a second answer it would run on too few.
bool prop_an_action_is_told_once_of_as_many_machines_as_it_asks_for_after_any_history(machines_history h, asking_action a) {
  machines_state s = Waiting.after_history(h);
  if (!waits_for_machines(s, a) || !is_given_any(s, a)) return true;
  return is_told_once_of_as_many_as_it_asks_for(s, a);
}

-- The machines that an action is given were all nobody's, in one place of the type that it names, or anywhere if it names none.
bool prop_an_action_is_given_free_machines_in_one_place_after_any_history(machines_history h, asking_action a) {
  machines_state s = Waiting.after_history(h);
  if (!waits_for_machines(s, a) || !is_given_any(s, a)) return true;
  return is_given_free_ones_in_one_place(s, a);
}

-- An action breaks up no place whose machines are all free, if it can do without. The platform is such a place too, and what older actions
-- are given just before is free no more. `other` is any machines that it could be given instead.
--
-- Why: our choice. A place that is whole is left for an action that needs all of it. For example, an action for one machine is given one of
-- an ultraserver that is partly taken, and not one of an ultraserver that is free.
bool prop_an_action_breaks_up_no_place_if_it_can_do_without_after_any_history(machines_history h, asking_action a, machine_names other) {
  machines_state s = Waiting.after_history(h);
  if (!waits_for_machines(s, a) || !is_given_any(s, a)) return true;
  if (!would_do(s, a, other) || breaks_up_a_place(s, a, other)) return true;
  return !breaks_up_a_place(s, a, names_given(s, a));
}

-- No action still waits though enough machines for it are nobody's after that, unless an older one waits that could have its machines if no
-- other had any.
--
-- Why: our choice. Otherwise an action would wait though it could run.
bool prop_no_action_waits_though_enough_machines_are_free_after_any_history(machines_history h, asking_action a) {
  machines_state after = Waiting.after_giving(Waiting.after_history(h));
  if (!waits_for_machines(after, a) || !are_enough(free_machines(after), a)) return true;
  return waits_behind_one_that_could_have_machines(after, a);
}

-- The oldest goes first, and none overtakes: if an action still waits that could have its machines if no other had any, no younger one is
-- given any. `b` is the younger one.
--
-- Why: our choice, as the README tells users. Small actions would keep a large one waiting for ever otherwise.
--
-- Not covered: one that could have no machines even so. It is in nobody's way.
bool prop_no_action_overtakes_one_that_could_have_machines_after_any_history(machines_history h, asking_action a, asking_action b) {
  machines_state s = Waiting.after_history(h);
  machines_state after = Waiting.after_giving(s);
  if (!waits_for_machines(after, a) || !are_enough(machines_there(after), a) || !is_older(a, b)) return true;
  return !is_given_any(s, b);
}

/-! ## Whose a machine is -/

-- A machine that is given to an action is that action's then.
--
-- Why: so none is given to two, as each has one name and is one action's at most.
bool prop_a_machine_that_is_given_is_that_actions_after_any_history(machines_history h, asking_action a, machine_name name) {
  machines_state s = Waiting.after_history(h);
  return !is_given(s, a, name) || has_machine(Waiting.after_giving(s), a, name);
}

-- A machine that is nobody's and is given to nobody is nobody's still. One that is somebody's is so still, as the next property says.
--
-- Why: no action would give back a machine that it was not given.
bool prop_a_machine_that_is_not_given_is_nobodys_still_after_any_history(machines_history h, machine_name name, machine_places location) {
  machines_state s = Waiting.after_history(h);
  if (!Waiting.is_there_as(s, name, location, no_action) || is_given_to_anybody(s, name)) return true;
  return Waiting.is_there_as(Waiting.after_giving(s), name, location, no_action);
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

-- The machines of an action that is done are nobody's then, each in its places. `name` is any machine, and `whose` who had it.
--
-- Why: nobody else gives them back.
bool prop_the_machines_of_an_action_that_is_done_are_nobodys(
    machines_state s, asking_action a, machine_name name, machine_places location, machine_owner whose) {
  if (!Waiting.is_there_as(s, name, location, whose) || !is_of(whose, a)) return true;
  return Waiting.is_there_as(after_done(s, a), name, location, no_action);
}

-- The machines that are not its are whose they were.
bool prop_an_action_that_is_done_gives_back_only_its_machines(
    machines_state s, asking_action a, machine_name name, machine_places location, machine_owner whose) {
  if (!Waiting.is_there_as(s, name, location, whose) || is_of(whose, a)) return true;
  return Waiting.is_there_as(after_done(s, a), name, location, whose);
}

/-! ## Examples -/

-- Two actions have a machine each, and a third machine is nobody's. When the first action is done, its machine is nobody's, the second one
-- has its machine, and the third is nobody's still.
bool witness_an_action_that_is_done_gives_back_its_machine(void) {
  machines_state s = Waiting.after_history(example_two_have_machines);
  if (!Waiting.is_there_as(s, example_first, nowhere, example_had_by(1))) return false;
  if (!Waiting.is_there_as(s, example_second, nowhere, example_had_by(2))) return false;
  machines_state after = after_done(s, example_action(1));
  return Waiting.is_there_as(after, example_first, nowhere, no_action)
      && Waiting.is_there_as(after, example_second, nowhere, example_had_by(2))
      && Waiting.is_there_as(after, example_third, nowhere, no_action);
}

-- Of two ultraservers with two machines each, one machine is taken. An action for one machine breaks up the other ultraserver with a
-- machine of that, and nothing with the one beside that which is taken. Either would do.
bool witness_a_machine_of_a_broken_ultraserver_breaks_up_no_place(void) {
  machines_state s = Waiting.after_history(example_one_of_four_is_taken);
  asking_action a = example_action(2);
  if (!would_do(s, a, example_beside_the_one_taken) || !would_do(s, a, example_of_the_free_ultraserver)) return false;
  return breaks_up_a_place(s, a, example_of_the_free_ultraserver) && !breaks_up_a_place(s, a, example_beside_the_one_taken);
}
