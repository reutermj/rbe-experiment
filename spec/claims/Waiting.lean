module

public import CStyle
public import spec.claims.Nodes.History
public import impl.Pool.Steps
public import spec.external.bazel.Execution

/-! What is proved of the machines of a platform at first and when one comes, and of actions that ask for machines which are not there.
One for machines that are not there, nor were of late, is refused at once: as one for a platform without workers if the platform has no
machine at all, there or remembered, and else with a status after which Bazel asks again. A machine that goes is remembered for a while,
a quarter of an hour, as it may be back: meanwhile actions may wait for it, and after that those give up that cannot do without it. That
is how Buildbarn treats a platform whose workers went. `Nodes.State.join`, `arrive`, `lose` and `expire` in `impl.Nodes` decide it. Each
property holds for every argument.

Not proved: that `impl.Pool` has machines forgotten when the time is over, which it does with a thread that looks every now and then
while any is remembered; that it remembers them for the time that a property here has (`Pool.new` is given `Nodes.grace`, and tests
less); that it has a machine forgotten at once whose worker is refused, and then has those give up who cannot do without it; and
that its clock does not go back. Nor that no machine is held with the number that is taken for an action without machines to wait
for: a machine comes with the number that `impl.Pool` says.

Left unproved though it could be proved: that a machine which is there, and nobody's, is given to an action that asks for one, as
one statement. The properties here say that it is among the machines, in its places, `spec.claims.Machines` that it is a device in
the groups of those places, and `machines_do` and `machines_are_found` in `spec.claims.Claims` that machines which do for an action
are found. No property puts these together.

The witness about an action has no machines: the build cannot run one with machines, as finding them does not evaluate in Lean's
kernel. So the properties that are about actions for which there are the machines have no example that is run. `impl.NodesTest` has
them: an action that waits for a machine that went, and gives up when the time is over, and actions that wait while others have
their machines. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

/-- The machines of a platform, and the actions that wait for some: any state, also ones that never come about. What happens to
them, one thing after the other from when there was nothing, is a history. -/
abbrev machines_state := Nodes.State
abbrev machines_event := Nodes.Event
abbrev machines_history := List Nodes.Event

/-- The type of a place that is to have all machines of an action, if it asks for one. The name of a machine. -/
abbrev place_type := Option String
abbrev machine_name := String

/-- The places that a machine is in, the largest first. The action that has a machine, if any has. -/
abbrev machine_places := List String
abbrev machine_owner := Option Nat

/-! ## What the properties ask of the Lean code -/

/-- With what status an action is told that there are not its machines, nor were of late, on a platform with these machines.
Whether the platform has a machine at all, there or remembered. Whether the action is answered as one that comes for a platform
without workers is: with that status, in those words, with no result, no blob named and nothing to cache. -/
def status_without_the_machines (s : Nodes.State) : rpc_code := (Pool.Steps.withoutMachines s).executed.status
def has_or_remembers_a_machine (s : Nodes.State) : Bool := !s.nodes.isEmpty || !s.gone.isEmpty
def is_refused_as_without_workers (s : Nodes.State) : Bool :=
  let p := Pool.Steps.withoutMachines s
  Pool.Steps.isRefusal Pool.Steps.noWorkers p && p.executed.result.isEmpty && !p.executed.cached && p.ran.isNone
    && p.executed.missing.isEmpty && !p.succeeded

/-- For how long a machine that went is remembered, in milliseconds. -/
def usual_grace : UInt64 := Nodes.grace.toUInt64

/-- Whether a machine went less than `grace` before `now`. -/
def went_of_late (went : Nat) (now grace : UInt64) : Bool := now.toNat < went + grace.toNat

/-- Whether an action would be given so many machines, in such a place, if no action had any and those that are remembered as gone
were there: by `Nodes.find`, which is what gives them. Then the same for an action that waits, with only those that went of late. -/
def there_are_or_were_the_machines (s : machines_state) (count : UInt32) (within : place_type) : Bool :=
  (Nodes.find ((s.nodes ++ s.gone.map (·.1)).map fun n => { n with gang := none }) (·.gang.isNone)
    { id := 0, count := count.toNat, within }).isSome
def machines_remain_for (s : machines_state) (now grace : UInt64) (id : UInt32) : Bool :=
  (s.waiting.find? (·.id == id.toNat)).any fun g =>
    (Nodes.find ((s.nodes ++ (s.gone.filter fun m => went_of_late m.2 now grace).map (·.1)).map fun n => { n with gang := none })
      (·.gang.isNone) g).isSome

/-- Whether an action would be given so many machines, in such a place, of those that are there, if no action had any: by
`Nodes.find`. -/
def there_are_the_machines (s : machines_state) (count : UInt32) (within : place_type) : Bool :=
  (Nodes.find (s.nodes.map fun n => { n with gang := none }) (·.gang.isNone) { id := 0, count := count.toNat, within }).isSome

/-- Whether a machine is there, and whether it is remembered in `b` as gone at a time, as it was in `a` but nobody's. -/
def is_there (s : machines_state) (name : machine_name) : Bool := s.nodes.any (·.name == name)
def is_gone_since (a b : machines_state) (name : machine_name) (time : UInt64) : Bool :=
  b.gone.any fun m => m.2 == time.toNat && a.nodes.any fun n => n.name == name && m.1 == { n with gang := none }

/-- Whether the same machines are remembered as gone, since the same times, in any order: all, and all but those of one name.
Then whether there is room to remember one more, and whether no more are remembered than a platform may have machines. -/
def same_remembered (a b : machines_state) : Bool := a.gone.isPerm b.gone
def same_remembered_but (a b : machines_state) (name : machine_name) : Bool :=
  (a.gone.filter (·.1.name != name)).isPerm (b.gone.filter (·.1.name != name))
def has_room_to_remember (s : machines_state) : Bool := s.gone.length < Nodes.maxNodes
def remembers_few (s : machines_state) : Bool := s.gone.length ≤ Nodes.maxNodes

/-- No events. Whether there is no machine, whether nobody waits, and whether no machine is remembered as gone. -/
def no_history : machines_history := []
def has_no_machines (s : machines_state) : Bool := s.nodes.isEmpty
def nobody_waits (s : machines_state) : Bool := s.waiting.isEmpty
def remembers_nothing (s : machines_state) : Bool := s.gone.isEmpty

/-- That a machine comes, in some places, which is some action's already if it says so. Whether it is taken then. -/
def coming (name : machine_name) (location : machine_places) (whose : machine_owner) : machines_event := .join name location whose
def is_taken (s : machines_state) (name : machine_name) (location : machine_places) (whose : machine_owner) : Bool :=
  (s.join name location whose).toBool

/-- Whether there is room for one more machine, and whether a machine is in no more places than one may be in. -/
def has_room_for_a_machine (s : machines_state) : Bool := s.nodes.length < Nodes.maxNodes
def is_in_few_places (location : machine_places) : Bool := location.length ≤ Nodes.maxDepth

/-- Whether a machine of that name is there, in those places, and that action's or nobody's. -/
def is_there_as (s : machines_state) (name : machine_name) (location : machine_places) (whose : machine_owner) : Bool :=
  s.nodes.any fun n => n.name == name && n.location == location && n.gang == whose

/-- Whether an event is a machine of that name that comes, wherever it is and whoever has it. -/
def is_coming_of (e : machines_event) (name : machine_name) : Bool := match e with
  | .join n .. => n == name
  | _ => false

/-- Whether an event is about a machine: one comes, one goes, one is forgotten, or the time is over for some. -/
def is_about_machines (e : machines_event) : Bool := match e with
  | .join .. | .lose .. | .forget .. | .expire .. => true
  | _ => false

/-- Whether just those machines are remembered in `b` that were in `a` and went of late, in any order. -/
def remembers_what_went_of_late (a b : machines_state) (now grace : UInt64) : Bool :=
  b.gone.isPerm (a.gone.filter fun m => went_of_late m.2 now grace)

/-- Whether no machine is remembered twice, and none that is there, so that none counts twice. -/
def none_is_there_and_gone (s : machines_state) : Bool :=
  (s.gone.map (·.1.name)).Nodup && s.gone.all fun m => !s.nodes.any (·.name == m.1.name)

/-- Whether an action waits for machines, and whether it asks for so many, in such a place. -/
def waits (s : machines_state) (id : UInt32) : Bool := s.waiting.any (·.id == id.toNat)
def asks_for (s : machines_state) (id : UInt32) (count : UInt32) (within : place_type) : Bool :=
  (s.waiting.find? (·.id == id.toNat)).any fun g => g.count == count.toNat && g.within == within

/-- Whether an action that comes is let in to wait, what is so after it came, and its number, which fits if `numbers_fit`. -/
def is_let_in (s : machines_state) (count : UInt32) (within : place_type) : Bool := (s.arrive count.toNat within).1.isSome
def after_arrival (s : machines_state) (count : UInt32) (within : place_type) : machines_state := (s.arrive count.toNat within).2
def number_of_arrival (s : machines_state) : UInt32 := s.next.toUInt32

/-- What is so after a machine went, at a time. -/
def after_loss (s : machines_state) (name : machine_name) (now : UInt64) : machines_state := (s.lose name now.toNat).2

/-- Whether an action gives up when the machines that went `grace` ago are forgotten, and what is so after that. -/
def gives_up (s : machines_state) (now grace : UInt64) (id : UInt32) : Bool := (s.expire now.toNat grace.toNat).1.contains id.toNat
def after_forgetting (s : machines_state) (now grace : UInt64) : machines_state := (s.expire now.toNat grace.toNat).2

/-- Whether no action that waits has the next number or a later one, and whether no two have one number. Both are so after any
history, as a property says. -/
def waiting_numbers_are_old (s : machines_state) : Bool := s.waiting.all (·.id < s.next)
def each_waits_once (s : machines_state) : Bool := (s.waiting.map (·.id)).Nodup
def numbers_fit (s : machines_state) : Bool := s.next < UInt32.size && waiting_numbers_are_old s

/-- What is so after an action is done, after machines are given to those that wait, after one more event, and after a history. -/
def after_release (s : machines_state) (id : UInt32) : machines_state := s.release id.toNat
def after_giving (s : machines_state) : machines_state := s.grant.2
def after_event (s : machines_state) (e : machines_event) : machines_state := s.then e
def after_history (h : machines_history) : machines_state := Nodes.after h

/-- Whether an event is a machine that comes, goes or is forgotten, or a number that is taken for an action that asks for no
machines. -/
def comes_goes_or_takes_a_number (e : machines_event) : Bool := match e with
  | .join .. | .lose .. | .forget .. | .fresh => true
  | _ => false

/-- What is so after a machine that went is forgotten before its time, and whether one of a name is remembered as gone. -/
def after_forgetting_one (s : machines_state) (name : machine_name) : machines_state := s.forgotten name
def is_remembered (s : machines_state) (name : machine_name) : Bool := s.gone.any (·.1.name == name)

/-- Whether the number that is taken for an action without machines to wait for is that of one that waits, and whether the next
number is a later one once it is taken. -/
def taken_number_waits (s : machines_state) : Bool := s.waiting.any (·.id == s.fresh.1)
def next_is_after_the_taken (s : machines_state) : Bool := s.fresh.1 < s.fresh.2.next

/-- Whether an event takes a number: an action that comes without machines to wait for, or one for machines that is let in. -/
def takes_a_number (s : machines_state) (e : machines_event) : Bool := match e with
  | .fresh => true
  | .arrive count within => (s.arrive count within).1.isSome
  | _ => false

/-- Whether the machines are the same, in the same places and with the same actions: all, and all but those of one name. -/
def same_machines (a b : machines_state) : Bool := a.nodes == b.nodes
def same_machines_but (a b : machines_state) (name : machine_name) : Bool := a.nodes.filter (·.name != name) == b.nodes

/-- Whether the next number is the same, and whether it is a later one. -/
def same_next_number (a b : machines_state) : Bool := a.next == b.next
def next_number_is_later (a b : machines_state) : Bool := a.next < b.next

/-- Whether the same actions wait in the same order, each for what it asked: all, and all but one. -/
def same_waiting (a b : machines_state) : Bool := a.waiting == b.waiting
def same_others (a b : machines_state) (id : UInt32) : Bool :=
  a.waiting.filter (·.id != id.toNat) == b.waiting.filter (·.id != id.toNat)

/-- Whether those that wait in `b` waited in `a`, in that order, each for what it asked. -/
def still_waiting_in_order (a b : machines_state) : Bool := b.waiting.Sublist a.waiting

/-- A machine for the examples: its name, in no place, and nobody's. -/
def some_machine : machine_name := "a"
def in_no_place : machine_places := []
def nobodys : machine_owner := none

/-- Nothing: no machines, and no action that waits. No place that the machines are to be in. -/
def nothing_there : machines_state := {}
def anywhere : place_type := none

/-! ## At first -/

-- Before anything happened there is no machine, nobody waits, and no machine is remembered as gone.
bool prop_nothing_is_there_at_first(void) {
  machines_state s = after_history(no_history);
  return has_no_machines(s) && nobody_waits(s) && remembers_nothing(s);
}

/-! ## A machine comes -/

-- A machine that comes is taken just if none of its name is there, there is room for one more, and it is in few places.
bool prop_a_machine_is_taken_just_if_it_is_new_and_there_is_room(
    machines_state s, machine_name name, machine_places location, machine_owner whose) {
  bool may = !is_there(s, name) && has_room_for_a_machine(s) && is_in_few_places(location);
  return is_taken(s, name, location, whose) == may;
}

-- One that is taken is there afterwards, in its places, and is whose it says or nobody's. The other machines are as they were,
-- each in its places and with its action.
bool prop_a_machine_that_is_taken_is_there(machines_state s, machine_name name, machine_places location, machine_owner whose) {
  if (!is_taken(s, name, location, whose)) return true;
  machines_state after = after_event(s, coming(name, location, whose));
  return is_there_as(after, name, location, whose) && same_machines_but(after, s, name);
}

-- One that is not taken changes nothing of the machines, nor of what is remembered.
bool prop_a_machine_that_is_not_taken_changes_nothing(
    machines_state s, machine_name name, machine_places location, machine_owner whose) {
  if (is_taken(s, name, location, whose)) return true;
  machines_state after = after_event(s, coming(name, location, whose));
  return same_machines(s, after) && same_remembered(s, after);
}

/-! ## An action comes -/

-- An action is let in to wait just if there are the machines that it asks for, whoever has them now, or were until of late.
bool prop_refused_just_if_the_machines_are_not_there(machines_state s, uint32_t count, place_type within) {
  return is_let_in(s, count, within) == there_are_or_were_the_machines(s, count, within);
}

-- One that is refused changes nothing.
bool prop_who_is_refused_changes_nothing(machines_state s, uint32_t count, place_type within) {
  if (is_let_in(s, count, within)) return true;
  machines_state after = after_arrival(s, count, within);
  return same_machines(s, after) && same_waiting(s, after) && same_next_number(s, after);
}

-- One that is let in waits, for what it asks. Nothing else changes: the machines are whose they were, and the others wait as
-- before.
bool prop_who_is_let_in_waits(machines_state s, uint32_t count, place_type within) {
  if (!is_let_in(s, count, within) || !numbers_fit(s)) return true;
  uint32_t id = number_of_arrival(s);
  machines_state after = after_arrival(s, count, within);
  if (waits(s, id) || !same_machines(s, after) || !same_others(s, after, id)) return false;
  return waits(after, id) && asks_for(after, id, count, within);
}

-- One that is refused while its platform has a machine, there or remembered, is told so with `UNAVAILABLE`, after which Bazel
-- asks again: the machines that it asks for may be there by then. If the platform has no machine at all, nothing could run the
-- action, and it is answered as one that comes for a platform without workers: `spec.claims.Statuses` says with what, by how
-- long the server has been up.
bool prop_who_is_refused_is_told_unavailable_if_the_platform_has_a_machine(machines_state s) {
  if (!has_or_remembers_a_machine(s)) return is_refused_as_without_workers(s);
  return status_without_the_machines(s) == RPC_UNAVAILABLE && bazel_asks_again_after(status_without_the_machines(s));
}

/-! ## A machine goes -/

-- A machine that goes is remembered as gone since then, as it was. Nobody gives up yet: the same actions wait, the other
-- machines are whose they were, and the next number is what it was. The others that went are remembered still, while there is
-- room: in which order they are remembered is left open. A machine that is not there changes nothing.
bool prop_nobody_gives_up_when_a_machine_goes(machines_state s, machine_name name, uint64_t now) {
  machines_state after = after_loss(s, name, now);
  if (!same_machines_but(s, after, name) || !same_waiting(s, after) || !same_next_number(s, after)) return false;
  if (!is_there(s, name)) return same_remembered(s, after);
  if (has_room_to_remember(s) && !same_remembered_but(s, after, name)) return false;
  return is_gone_since(s, after, name, now);
}

-- A machine that comes changes nothing of what is remembered of the others.
bool prop_a_machine_that_comes_leaves_the_others_remembered(machines_state s, machines_event e, machine_name name) {
  if (!is_coming_of(e, name)) return true;
  return same_remembered_but(s, after_event(s, e), name);
}

-- The time for which the server remembers a machine, `Nodes.grace`, is a quarter of an hour, as Buildbarn recommends for a
-- platform whose workers went (`PlatformQueueWithNoWorkersTimeout`, "Recommended value: 900s"). It is exact, as the README tells
-- users how long an action waits. This is about the number alone: that the server uses it is not proved, as the top of the
-- file says.
bool prop_the_usual_grace_is_a_quarter_of_an_hour() {
  return usual_grace == 900000;
}

-- When the time is over for some machines, an action that waits gives up just if there are not the machines for it, with those
-- that went of late. So it never gives up while others only have its machines, as a property at the end says for any history,
-- or while one of them may still be back.
bool prop_gives_up_just_if_its_machines_are_gone_for_long(machines_state s, uint64_t now, uint64_t grace, uint32_t id) {
  if (!each_waits_once(s)) return true;
  return gives_up(s, now, grace, id) == (waits(s, id) && !machines_remain_for(s, now, grace, id));
}

-- One that gives up waits no more, and so is not given machines later. One that does not waits as before.
bool prop_who_gives_up_waits_no_more(machines_state s, uint64_t now, uint64_t grace, uint32_t id) {
  if (!each_waits_once(s)) return true;
  if (gives_up(s, now, grace, id)) return !waits(after_forgetting(s, now, grace), id);
  return waits(after_forgetting(s, now, grace), id) == waits(s, id);
}

-- Nothing else changes then: the machines that are there are whose they were, those that went of late are remembered still
-- and the others forgotten, those that still wait do so in their order and for what they asked, and the next number is what
-- it was.
bool prop_forgetting_changes_nothing_else(machines_state s, uint64_t now, uint64_t grace) {
  machines_state after = after_forgetting(s, now, grace);
  if (!same_machines(s, after) || !remembers_what_went_of_late(s, after, now, grace)) return false;
  return still_waiting_in_order(s, after) && same_next_number(s, after);
}

-- A machine that went is forgotten before its time if its worker is refused: then it is remembered no more. Nothing else
-- changes: the others are remembered still, the machines that are there are whose they were, the same actions wait, and the next
-- number is what it was.
bool prop_a_machine_that_is_forgotten_is_remembered_no_more(machines_state s, machine_name name) {
  machines_state after = after_forgetting_one(s, name);
  if (is_remembered(after, name) || !same_remembered_but(s, after, name)) return false;
  return same_machines(s, after) && same_waiting(s, after) && same_next_number(s, after);
}

/-! ## What else happens -/

-- A machine that comes, goes or is forgotten, and a number that is taken, change nothing of who waits.
bool prop_machines_that_come_and_go_change_no_waiting(machines_state s, machines_event e) {
  if (!comes_goes_or_takes_a_number(e)) return true;
  return same_waiting(s, after_event(s, e));
}

-- An action that is done waits no more. The others wait as before, and the next number is what it was.
bool prop_who_is_done_waits_no_more(machines_state s, uint32_t id) {
  machines_state after = after_release(s, id);
  return !waits(after, id) && same_others(s, after, id) && same_next_number(s, after);
}

-- When machines are given, those that wait still waited before, in that order, each for what it asked. That each of the
-- others was given machines is `none_that_waits_is_forgotten` in `spec.claims.Claims`.
bool prop_giving_machines_leaves_the_others_waiting(machines_state s) {
  machines_state after = after_giving(s);
  return still_waiting_in_order(s, after) && same_next_number(s, after);
}

-- A number is taken by an action that comes and is let in, for machines or without, and by nothing else: the next is a later one
-- then, so that no number is taken twice, and the same after all else. By how much it is later is left open.
bool prop_only_an_action_that_is_let_in_takes_a_number(machines_state s, machines_event e) {
  if (takes_a_number(s, e)) return next_number_is_later(s, after_event(s, e));
  return same_next_number(s, after_event(s, e));
}

-- What is remembered of machines changes only when one comes, goes or is forgotten, or when the time is over for some.
bool prop_only_machines_change_what_is_remembered(machines_state s, machines_event e) {
  if (is_about_machines(e)) return true;
  return same_remembered(s, after_event(s, e));
}

/-! ## After any history -/

-- Whatever happened, no two actions that wait have one number, and none has the next number or a later one: one that comes is
-- new.
bool prop_numbers_are_of_one_action_after_any_history(machines_history h) {
  return each_waits_once(after_history(h)) && waiting_numbers_are_old(after_history(h));
}

-- And no machine is remembered as gone twice, or while it is there: so none counts twice for whether an action may wait. No
-- more are remembered than a platform may have machines.
bool prop_no_machine_counts_twice_after_any_history(machines_history h) {
  return none_is_there_and_gone(after_history(h)) && remembers_few(after_history(h));
}

-- The number that is taken for an action without machines to wait for is that of no action that waits, and the next number is a
-- later one then: so no action that comes later has it.
bool prop_a_number_that_is_taken_is_of_no_action_that_waits_after_any_history(machines_history h) {
  machines_state s = after_history(h);
  return !taken_number_waits(s) && next_is_after_the_taken(s);
}

-- An action for which there are the machines, if no action had any, is let in when it comes: those that went of late count as
-- there too, and more machines never make fewer do.
bool prop_who_could_have_machines_is_let_in_after_any_history(machines_history h, uint32_t count, place_type within) {
  machines_state s = after_history(h);
  if (!there_are_the_machines(s, count, within)) return true;
  return is_let_in(s, count, within);
}

-- And one that waits for such machines does not give up when the time is over for others: so none gives up while others only
-- have its machines. `id` is any action, and `count` and `within` what it asks for.
bool prop_who_could_have_machines_does_not_give_up_after_any_history(machines_history h, uint64_t now, uint64_t grace,
    uint32_t id, uint32_t count, place_type within) {
  machines_state s = after_history(h);
  if (!asks_for(s, id, count, within) || !there_are_the_machines(s, count, within)) return true;
  return !gives_up(s, now, grace, id);
}

/-! ## Examples -/

-- Where there are no machines, an action for two is refused, and nothing waits.
bool witness_it_is_refused_without_machines(void) {
  if (is_let_in(nothing_there, 2, anywhere)) return false;
  return !waits(after_arrival(nothing_there, 2, anywhere), 0);
}

-- Where there is nothing, a machine that comes is taken, and is there afterwards.
bool witness_a_machine_is_taken(void) {
  if (!is_taken(nothing_there, some_machine, in_no_place, nobodys)) return false;
  return is_there(after_event(nothing_there, coming(some_machine, in_no_place, nobodys)), some_machine);
}
