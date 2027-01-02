module

public import CStyle
public import spec.claims.Nodes.History
public import impl.Pool.Steps
public import spec.external.bazel.Execution

/-! What is proved of the machines of a platform at first and when one comes, and of actions that ask for machines which are not there. One
for machines that are not there, nor were of late, is refused at once: as one for a platform without workers if the platform has no machine
at all, there or remembered, and else with a status after which Bazel asks again. A machine that goes is remembered for a while, a quarter
of an hour unless the server is told otherwise, as it may be back: meanwhile actions may wait for it, and after that those give up that
cannot do without it. That is how Buildbarn treats a platform whose workers went. No more than 400 that went are remembered, which is our
choice: when one more goes, one of those is forgotten early, and those give up at once that cannot do without it. No more than 1000 actions
wait for machines, which is our choice too: one more is refused, with a status after which Bazel asks again. `Nodes.State.join`, `arrive`,
`lose`, `leave`, `remove`, `expire` and `quiet` in `impl.Nodes` decide it. Each property holds for every argument. In a history, a machine
that goes without room to remember it is two events: that it goes, and a look at the time, as a property says.

Not proved: that `impl.Pool` has machines forgotten when the time is over, which it does with a thread that looks every now and then while
any is remembered; that it remembers them for as long as the server is told (`impl.Main` gives `Pool.new` the time that
`spec.claims.Listening` is about, and tests give a shorter one); that it has a machine whose worker is refused go as
`Nodes.State.remove` says, and then has those give up who cannot do without it; that it tells those who give up as a machine goes
(`Nodes.State.leave` says who); that the thread which looks asks whether it may end right after a look, with the lock of that look; and
that its clock does not go back. Nor that no machine is held with the number that is taken for an action without machines to wait for: a
machine comes with the number that `impl.Pool` says.

The witness about an action has no machines: the build cannot run one with machines, as finding them does not evaluate in Lean's
kernel. So the properties that are about actions for which there are the machines have no example that is run. `impl.NodesTest` has
them: an action that waits for a machine that went, and gives up when the time is over, one that gives up as its machine is forgotten
early, as many actions that wait as may, and one more that is refused, and actions that wait while others have their machines. -/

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

namespace Waiting

/-! ## What the properties ask of the Lean code -/

/-- With what status an action for so many machines, in such a place, is told that it is not let in, on a platform with these machines.
Whether the platform has a machine at all, there or remembered. Whether the action is answered as one that comes for a platform
without workers is: with that status, in those words, with no result, no blob named and nothing to cache. -/
def status_of_refusal (s : Nodes.State) (count : UInt32) (within : Option String) : rpc_code :=
  (Pool.Steps.notLetIn s count.toNat within).executed.status
def has_or_remembers_machine (s : Nodes.State) : Bool := !s.nodes.isEmpty || !s.gone.isEmpty
def is_refused_as_without_workers (s : Nodes.State) (count : UInt32) (within : Option String) : Bool :=
  let p := Pool.Steps.notLetIn s count.toNat within
  Pool.Steps.isRefusal Pool.Steps.noWorkers p && p.executed.result.isEmpty && !p.executed.cached && p.ran.isNone
    && p.executed.missing.isEmpty && !p.succeeded

/-- Whether a machine went less than `grace` before `now`. -/
def went_of_late (went : Nat) (now grace : UInt64) : Bool := now.toNat < went + grace.toNat

/-- Whether an action would be given so many machines, in such a place, if no action had any and those that are remembered as gone
were there: by `Nodes.find`, which is what gives them. Then the same for an action that waits, with only those that went of late. -/
def has_or_had_machines_for (s : machines_state) (count : UInt32) (within : place_type) : Bool :=
  (Nodes.find ((s.nodes ++ s.gone.map (·.1)).map fun n => { n with gang := none }) (·.gang.isNone)
    { id := 0, count := count.toNat, within }).isSome
def has_machines_left_for (s : machines_state) (now grace : UInt64) (id : UInt32) : Bool :=
  (s.waiting.find? (·.id == id.toNat)).any fun g =>
    (Nodes.find ((s.nodes ++ (s.gone.filter fun m => went_of_late m.2 now grace).map (·.1)).map fun n => { n with gang := none })
      (·.gang.isNone) g).isSome

/-- Whether an action would be given so many machines, in such a place, of those that are there, if no action had any: by
`Nodes.find`. -/
def has_machines_for (s : machines_state) (count : UInt32) (within : place_type) : Bool :=
  (Nodes.find (s.nodes.map fun n => { n with gang := none }) (·.gang.isNone) { id := 0, count := count.toNat, within }).isSome

/-- Whether fewer actions wait than may, whether no more do, and whether so many may. -/
def has_room_to_wait (s : machines_state) : Bool := s.waiting.length < Nodes.maxWaiting
def has_few_waiting (s : machines_state) : Bool := s.waiting.length ≤ Nodes.maxWaiting
def may_wait_at_most (n : UInt32) : Bool := Nodes.maxWaiting == n.toNat

/-- Whether a machine is there, and whether it is remembered in `b` as gone at a time, from where it was in `a` and as
nobody's. -/
def is_there (s : machines_state) (name : machine_name) : Bool := s.nodes.any (·.name == name)
def is_gone_since (a b : machines_state) (name : machine_name) (time : UInt64) : Bool :=
  b.gone.any fun m => m.2 == time.toNat && m.1.name == name && m.1.gang.isNone &&
    a.nodes.any fun n => n.name == name && n.location == m.1.location

/-- Whether the same machines are remembered as gone, since the same times, in any order: all, and all but those of one name.
Then whether there is room to remember one more, and whether no more are remembered than a platform may have machines. -/
def remembers_same (a b : machines_state) : Bool := a.gone.isPerm b.gone
def remembers_same_but (a b : machines_state) (name : machine_name) : Bool :=
  (a.gone.filter (·.1.name != name)).isPerm (b.gone.filter (·.1.name != name))
def has_room_to_remember (s : machines_state) : Bool := s.gone.length < Nodes.maxNodes
def remembers_few (s : machines_state) : Bool := s.gone.length ≤ Nodes.maxNodes

/-- No events. Whether there is no machine, whether nobody waits, and whether no machine is remembered as gone. -/
def no_history : machines_history := []
def has_no_machines (s : machines_state) : Bool := s.nodes.isEmpty
def has_nobody_waiting (s : machines_state) : Bool := s.waiting.isEmpty
def remembers_nothing (s : machines_state) : Bool := s.gone.isEmpty

/-- That a machine comes, in some places, which is some action's already if it says so. Whether it is taken then. -/
def coming (name : machine_name) (location : machine_places) (whose : machine_owner) : machines_event := .join name location whose
def is_taken (s : machines_state) (name : machine_name) (location : machine_places) (whose : machine_owner) : Bool :=
  (s.join name location whose).toBool

/-- Whether there is room for one more machine, and whether a machine is in no more places than one may be in. -/
def has_room_for_machine (s : machines_state) : Bool := s.nodes.length < Nodes.maxNodes
def is_in_few_places (location : machine_places) : Bool := location.length ≤ Nodes.maxDepth

/-- Whether a machine of that name is there, in those places, and that action's or nobody's. -/
def is_there_as (s : machines_state) (name : machine_name) (location : machine_places) (whose : machine_owner) : Bool :=
  s.nodes.any fun n => n.name == name && n.location == location && n.gang == whose

/-- Whether an event is a machine of that name that comes, wherever it is and whoever has it. -/
def is_coming_of (e : machines_event) (name : machine_name) : Bool := match e with
  | .join n .. => n == name
  | _ => false

/-- Whether an event is about a machine: one comes, one goes, its worker refused or not, or the time is over for some. -/
def is_about_machines (e : machines_event) : Bool := match e with
  | .join .. | .lose .. | .remove .. | .expire .. => true
  | _ => false

/-- Whether `b` remembers the machines that `a` did and that went of late, in any order, and no others. -/
def remembers_what_went_of_late (a b : machines_state) (now grace : UInt64) : Bool :=
  b.gone.isPerm (a.gone.filter fun m => went_of_late m.2 now grace)

/-- Whether no machine is remembered twice, and none that is there, so that none counts twice. -/
def counts_no_machine_twice (s : machines_state) : Bool :=
  (s.gone.map (·.1.name)).Nodup && s.gone.all fun m => !s.nodes.any (·.name == m.1.name)

/-- Whether an action waits for machines, and whether it asks for so many, in such a place. -/
def waits (s : machines_state) (id : UInt32) : Bool := s.waiting.any (·.id == id.toNat)
def asks_for (s : machines_state) (id : UInt32) (count : UInt32) (within : place_type) : Bool :=
  (s.waiting.find? (·.id == id.toNat)).any fun g => g.count == count.toNat && g.within == within

/-- Whether an action that comes is let in to wait, and what is so after it came. The number that it is told, as far as that fits, and
whether it is told this one. -/
def is_let_in (s : machines_state) (count : UInt32) (within : place_type) : Bool := (s.arrive count.toNat within).1.isSome
def after_arrival (s : machines_state) (count : UInt32) (within : place_type) : machines_state := (s.arrive count.toNat within).2
def number_told (s : machines_state) (count : UInt32) (within : place_type) : UInt32 :=
  ((s.arrive count.toNat within).1.getD 0).toUInt32
def is_told_number (s : machines_state) (count : UInt32) (within : place_type) (id : UInt32) : Bool :=
  (s.arrive count.toNat within).1 == some id.toNat

/-- What is so once a machine went, at a time, and before anybody gives up for it. -/
def after_loss (s : machines_state) (name : machine_name) (now : UInt64) : machines_state := (s.lose name now.toNat).2

/-- Whether an action gives up in the step in which a machine goes, and what is so after that step. -/
def gives_up_as_it_goes (s : machines_state) (name : machine_name) (now : UInt64) (id : UInt32) : Bool :=
  (s.leave name now.toNat).2.1.contains id.toNat
def after_going (s : machines_state) (name : machine_name) (now : UInt64) : machines_state := (s.leave name now.toNat).2.2

/-- That a machine goes, and a look at which machines went `grace` ago. Whether all is the same in two states. -/
def going (name : machine_name) (now : UInt64) : machines_event := .lose name now.toNat
def look (now grace : UInt64) : machines_event := .expire now.toNat grace.toNat
def is_same_state (a b : machines_state) : Bool :=
  a.nodes == b.nodes && a.waiting == b.waiting && a.next == b.next && a.gone == b.gone

/-- Whether an action that waits in `s` would be given its machines in `after`, if no action had any and those that are remembered
there as gone were there: by `Nodes.find`, which is what gives them. -/
def has_machines_left_in (s after : machines_state) (id : UInt32) : Bool :=
  (s.waiting.find? (·.id == id.toNat)).any fun g =>
    (Nodes.find ((after.nodes ++ after.gone.map (·.1)).map fun n => { n with gang := none }) (·.gang.isNone) g).isSome

/-- Whether so many machines that went are remembered at most. -/
def remembers_at_most (n : UInt32) : Bool := Nodes.maxNodes == n.toNat

/-- Whether an action gives up when the machines that went `grace` ago are forgotten, and what is so after that. -/
def gives_up (s : machines_state) (now grace : UInt64) (id : UInt32) : Bool := (s.expire now.toNat grace.toNat).1.contains id.toNat
def after_forgetting (s : machines_state) (now grace : UInt64) : machines_state := (s.expire now.toNat grace.toNat).2

/-- Whether nobody has to look again whether the time is over for a machine, as the server says. -/
def needs_no_more_looks (s : machines_state) : Bool := s.quiet

/-- Whether no action that waits has the next number or a later one, and whether no two have one number. Both are so after any
history, as a property says. -/
def has_only_old_numbers (s : machines_state) : Bool := s.waiting.all (·.id < s.next)
def has_each_number_once (s : machines_state) : Bool := (s.waiting.map (·.id)).Nodup
def has_numbers_that_fit (s : machines_state) : Bool := s.next < UInt32.size && has_only_old_numbers s

/-- What is so after an action is done, after machines are given to those that wait, after one more event, and after a history. -/
def after_release (s : machines_state) (id : UInt32) : machines_state := s.release id.toNat
def after_giving (s : machines_state) : machines_state := s.grant.2
def after_event (s : machines_state) (e : machines_event) : machines_state := s.then e
def after_history (h : machines_history) : machines_state := Nodes.after h

/-- Whether an event is a machine that comes or goes, its worker refused or not, or a number that is taken for an action that asks for no
machines. -/
def comes_goes_or_takes_number (e : machines_event) : Bool := match e with
  | .join .. | .lose .. | .remove .. | .fresh => true
  | _ => false

/-- What is so after a machine went whose worker is refused, and after some events more. -/
def after_refusal (s : machines_state) (name : machine_name) : machines_state := (s.remove name).2
def after_events (s : machines_state) (events : machines_history) : machines_state := events.foldl .then s

/-- Whether a machine of that name goes in some events, its worker refused or not. -/
def goes_in (events : machines_history) (name : machine_name) : Bool := events.any fun e => match e with
  | .lose n _ | .remove n => n == name
  | _ => false

/-- Whether the machine of that name is remembered as gone in both, from the same places and since the same time, or in neither. -/
def remembers_one_alike (a b : machines_state) (name : machine_name) : Bool :=
  let went (s : machines_state) := (s.gone.filter (·.1.name == name)).map fun m => (m.1.location, m.2)
  went a == went b

/-- Whether the number that is taken for an action without machines to wait for is that of one that waits, and whether the next
number is a later one once it is taken. -/
def takes_number_that_waits (s : machines_state) : Bool := s.waiting.any (·.id == s.fresh.1)
def goes_on_after_number_taken (s : machines_state) : Bool := s.fresh.1 < s.fresh.2.next

/-- Whether an event takes a number: an action that comes without machines to wait for, or one for machines that is let in. -/
def takes_number (s : machines_state) (e : machines_event) : Bool := match e with
  | .fresh => true
  | .arrive count within => (s.arrive count within).1.isSome
  | _ => false

/-- Whether the machines are the same, in the same places and with the same actions: all, and all but those of one name. -/
def has_same_machines (a b : machines_state) : Bool := a.nodes == b.nodes
def has_same_machines_but (a b : machines_state) (name : machine_name) : Bool := a.nodes.filter (·.name != name) == b.nodes

/-- Whether the next number is the same, and whether it is a later one. -/
def has_same_next_number (a b : machines_state) : Bool := a.next == b.next
def has_later_next_number (a b : machines_state) : Bool := a.next < b.next

/-- Whether the same actions wait in the same order, each for what it asked: all, and all but one. -/
def has_same_waiting (a b : machines_state) : Bool := a.waiting == b.waiting
def has_same_waiting_but (a b : machines_state) (id : UInt32) : Bool :=
  a.waiting.filter (·.id != id.toNat) == b.waiting.filter (·.id != id.toNat)

/-- Whether those that wait in `b` waited in `a`, in that order, each for what it asked. -/
def keeps_order_of_waiting (a b : machines_state) : Bool := b.waiting.Sublist a.waiting

/-- A machine for the examples: its name, in no place, and nobody's. -/
def some_machine : machine_name := "a"
def in_no_place : machine_places := []
def nobodys : machine_owner := none

/-- That this machine came, and went. -/
def came_and_went : machines_history := [.join some_machine in_no_place nobodys, .lose some_machine 5]

/-- Nothing: no machines, and no action that waits. No place that the machines are to be in. -/
def nothing_there : machines_state := {}
def anywhere : place_type := none

end Waiting

open Waiting

/-! ## At first -/

-- Before anything happened there is no machine, nobody waits, and no machine is remembered as gone.
bool prop_no_machine_and_no_waiting_action_is_there_at_first(void) {
  machines_state s = after_history(no_history);
  return has_no_machines(s) && has_nobody_waiting(s) && remembers_nothing(s);
}

/-! ## A machine comes -/

-- A machine that comes is taken if all of this is so, and not if one is not:
-- 1. None of its name is there.
-- 2. There is room for one more.
-- 3. It is in no more places than a machine may be in.
bool prop_a_machine_is_taken_if_it_is_new_and_there_is_room(
    machines_state s, machine_name name, machine_places location, machine_owner whose) {
  bool may = !is_there(s, name) && has_room_for_machine(s) && is_in_few_places(location);
  return is_taken(s, name, location, whose) == may;
}

-- One that is taken is there afterwards, in its places, and is the action's that it says, or nobody's. The other machines are as they were,
-- each in its places and with its action.
bool prop_a_machine_that_is_taken_is_there(machines_state s, machine_name name, machine_places location, machine_owner whose) {
  if (!is_taken(s, name, location, whose)) return true;
  machines_state after = after_event(s, coming(name, location, whose));
  return is_there_as(after, name, location, whose) && has_same_machines_but(after, s, name);
}

-- One that is not taken changes nothing of the machines, nor of what is remembered.
bool prop_a_machine_that_is_not_taken_changes_nothing(
    machines_state s, machine_name name, machine_places location, machine_owner whose) {
  if (is_taken(s, name, location, whose)) return true;
  machines_state after = after_event(s, coming(name, location, whose));
  return has_same_machines(s, after) && remembers_same(s, after);
}

/-! ## An action comes -/

-- If the machines that an action asks for are there, or were until of late, it is let in to wait, whoever has them now, unless as many wait
-- as may. If they are not and were not, it is refused.
--
-- Why: our choice, and Buildbarn's for the machines: no worker that is known could ever run one that is refused for want of them.
bool prop_an_action_is_let_in_if_its_machines_are_or_were_there_and_there_is_room(
    machines_state s, uint32_t count, place_type within) {
  return is_let_in(s, count, within) == (has_or_had_machines_for(s, count, within) && has_room_to_wait(s));
}

-- 1000 actions may wait for machines.
--
-- Why: our choice. It is exact, as the README tells users.
bool prop_1000_actions_may_wait_for_machines(void) {
  return may_wait_at_most(1000);
}

-- One that is refused changes nothing: not the machines, nor who waits, nor the next number.
bool prop_an_action_that_is_refused_changes_nothing(machines_state s, uint32_t count, place_type within) {
  if (is_let_in(s, count, within)) return true;
  machines_state after = after_arrival(s, count, within);
  return has_same_machines(s, after) && has_same_waiting(s, after) && has_same_next_number(s, after);
}

-- One that is let in waits, for what it asks, under the number that it is told, which nobody had who waited. Nothing else changes: the
-- machines are whose they were, and the others wait as before.
--
-- Why: it is told by this number that it has machines. Under another it would wait for ever, or be given those of another action.
bool prop_an_action_that_is_let_in_waits(machines_state s, uint32_t count, place_type within) {
  if (!is_let_in(s, count, within) || !has_numbers_that_fit(s)) return true;
  uint32_t id = number_told(s, count, within);
  if (!is_told_number(s, count, within, id)) return false;
  machines_state after = after_arrival(s, count, within);
  if (waits(s, id) || !has_same_machines(s, after) || !has_same_waiting_but(s, after, id)) return false;
  return waits(after, id) && asks_for(after, id, count, within);
}

-- One that is refused as too many wait, and not for want of machines, is told so with `RESOURCE_EXHAUSTED`, after which Bazel asks again.
--
-- Why: our choice. Fewer may wait by then.
bool prop_an_action_refused_as_too_many_wait_is_RESOURCE_EXHAUSTED(machines_state s, uint32_t count, place_type within) {
  if (is_let_in(s, count, within) || !has_or_had_machines_for(s, count, within)) return true;
  rpc_code status = status_of_refusal(s, count, within);
  return status == RPC_RESOURCE_EXHAUSTED && bazel_asks_again_after(status);
}

-- One that is refused for want of machines while its platform has one, there or remembered, is told so with `UNAVAILABLE`, after which
-- Bazel asks again.
--
-- Why: our choice. The machines that it asks for may be there by then.
bool prop_an_action_refused_by_a_platform_with_a_machine_is_UNAVAILABLE(machines_state s, uint32_t count, place_type within) {
  if (!has_or_remembers_machine(s) || has_or_had_machines_for(s, count, within)) return true;
  rpc_code status = status_of_refusal(s, count, within);
  return status == RPC_UNAVAILABLE && bazel_asks_again_after(status);
}

-- If its platform has no machine at all, it is answered as one that comes for a platform without workers: `spec.claims.Statuses` says with
-- what, by how long the server has been up.
bool prop_an_action_refused_by_a_platform_without_machines_has_no_workers(machines_state s, uint32_t count, place_type within) {
  if (has_or_remembers_machine(s)) return true;
  return is_refused_as_without_workers(s, count, within);
}

/-! ## A machine goes -/

-- When a machine goes, nobody gives up for that: the same actions wait. Nothing else changes either: the other machines are whose they
-- were, and the next number is what it was. This is of what is so before it is looked who gives up because no more can be remembered:
-- see the end of this section.
bool prop_no_action_gives_up_when_a_machine_goes(machines_state s, machine_name name, uint64_t now) {
  machines_state after = after_loss(s, name, now);
  return has_same_waiting(s, after) && has_same_machines_but(s, after, name) && has_same_next_number(s, after);
}

-- A machine that goes is remembered as gone since then, in its places and as nobody's.
bool prop_a_machine_that_goes_is_remembered(machines_state s, machine_name name, uint64_t now) {
  if (!is_there(s, name)) return true;
  return is_gone_since(s, after_loss(s, name, now), name, now);
}

-- The others that went are remembered still when a machine goes, as long as there is room. If the machine was not there, nothing of what is
-- remembered changes.
--
-- Not covered: which ones are forgotten when there is no more room, and in which order they are remembered.
bool prop_machines_that_went_are_remembered_when_another_goes(machines_state s, machine_name name, uint64_t now) {
  machines_state after = after_loss(s, name, now);
  if (!is_there(s, name)) return remembers_same(s, after);
  return !has_room_to_remember(s) || remembers_same_but(s, after, name);
}

-- A machine that comes changes nothing of what is remembered of the others. `e` is its coming, wherever it is and whoever has it.
bool prop_a_machine_that_comes_leaves_the_others_remembered(machines_state s, machines_event e, machine_name name) {
  if (!is_coming_of(e, name)) return true;
  return remembers_same_but(s, after_event(s, e), name);
}

-- While there is room to remember one more machine, no action gives up in the step in which a machine goes. `id` is any action.
bool prop_no_action_gives_up_as_a_machine_goes_while_there_is_room(machines_state s, machine_name name, uint64_t now, uint32_t id) {
  if (!has_room_to_remember(s)) return true;
  return !gives_up_as_it_goes(s, name, now, id);
}

-- When a machine goes while as many are remembered as may be, one of those is forgotten before its time, and an action may have waited
-- for that one. So an action gives up in that step if it waits and the machines that it asks for are not among those that are there
-- and those that are remembered after the step. If they are, it waits on. `id` is any action.
--
-- Why: our choice. Otherwise such an action would wait in vain until the next look at the time.
bool prop_an_action_that_waits_in_vain_gives_up_as_a_machine_goes_without_room(
    machines_state s, machine_name name, uint64_t now, uint32_t id) {
  if (has_room_to_remember(s) || !has_each_number_once(s)) return true;
  return gives_up_as_it_goes(s, name, now, id) == (waits(s, id) && !has_machines_left_in(s, after_going(s, name, now), id));
}

-- One that gives up as a machine goes waits no more, and one that does not waits as before. `id` is any action.
bool prop_an_action_that_gives_up_as_a_machine_goes_waits_no_more(machines_state s, machine_name name, uint64_t now, uint32_t id) {
  if (!has_each_number_once(s)) return true;
  if (gives_up_as_it_goes(s, name, now, id)) return !waits(after_going(s, name, now), id);
  return waits(after_going(s, name, now), id) == waits(s, id);
}

-- Nothing else changes for those that give up as a machine goes: the machines are there and remembered as the properties above say of
-- one that goes, those that still wait do so in their order, each for what it asked, and the next number is what it was.
bool prop_giving_up_as_a_machine_goes_changes_nothing_else(machines_state s, machine_name name, uint64_t now) {
  machines_state gone = after_loss(s, name, now);
  machines_state after = after_going(s, name, now);
  if (!has_same_machines(gone, after) || !remembers_same(gone, after)) return false;
  return keeps_order_of_waiting(s, after) && has_same_next_number(s, after);
}

-- What is so after a machine went, with those that give up for it, is so after one event or two: that the machine goes, and if there is no
-- room to remember it, a look at a time at which no machine is forgotten for its age.
--
-- Why: then whatever is so after any history is so also in the server, which takes this step and not those events.
bool prop_a_machine_that_goes_is_one_event_or_two(machines_state s, machine_name name, uint64_t now) {
  machines_state gone = after_event(s, going(name, now));
  if (has_room_to_remember(s)) return is_same_state(after_going(s, name, now), gone);
  return is_same_state(after_going(s, name, now), after_event(gone, look(0, 1)));
}

-- No more than 400 machines that went are remembered.
--
-- Why: our choice. It is exact, as the README tells users.
bool prop_400_machines_that_went_are_remembered(void) {
  return remembers_at_most(400);
}

-- When the time is over for some machines, an action that waits gives up if the machines that it asks for are not among those that are
-- there and those that went of late. If they are, it waits on. So it never gives up because others have its machines, as a property at the
-- end says for any history, nor while one of them may still be back.
bool prop_an_action_gives_up_if_its_machines_are_gone_for_long(machines_state s, uint64_t now, uint64_t grace, uint32_t id) {
  if (!has_each_number_once(s)) return true;
  return gives_up(s, now, grace, id) == (waits(s, id) && !has_machines_left_for(s, now, grace, id));
}

-- One that gives up waits no more, and so is not given machines later. One that does not waits as before. `id` is any action.
bool prop_an_action_that_gives_up_waits_no_more(machines_state s, uint64_t now, uint64_t grace, uint32_t id) {
  if (!has_each_number_once(s)) return true;
  if (gives_up(s, now, grace, id)) return !waits(after_forgetting(s, now, grace), id);
  return waits(after_forgetting(s, now, grace), id) == waits(s, id);
}

-- Nothing else changes when the time is over for some machines:
-- - The machines that are there are whose they were.
-- - Those that went of late are remembered still, and the others are forgotten.
-- - Those that still wait do so in their order, each for what it asked.
-- - The next number is what it was.
bool prop_forgetting_machines_leaves_the_others_as_they_were(machines_state s, uint64_t now, uint64_t grace) {
  machines_state after = after_forgetting(s, now, grace);
  if (!has_same_machines(s, after) || !remembers_what_went_of_late(s, after, now, grace)) return false;
  return keeps_order_of_waiting(s, after) && has_same_next_number(s, after);
}

-- Once it was looked whether the time is over, and the server says that nobody has to look again, no action waits in vain: each that
-- waits would be given its machines of those that are there, if no action had any. So whoever looks every now and then may stop
-- after such a look, until a machine goes again. `id` is any action, and `count` and `within` what it asks for.
--
-- Not covered: any later time. A machine that comes back in another place is remembered no more, and what waited for it in the old
-- place waits until the next look: `impl.Pool` asks right after a look, with the lock of it, which is not proved.
bool prop_nobody_waits_in_vain_once_a_look_leaves_no_machine_remembered(
    machines_state s, uint64_t now, uint64_t grace, uint32_t id, uint32_t count, place_type within) {
  machines_state after = after_forgetting(s, now, grace);
  if (!needs_no_more_looks(after) || !asks_for(after, id, count, within)) return true;
  return has_machines_for(after, count, within);
}

-- While a machine is remembered as gone, somebody has to look again, or it would count for longer than it is to be remembered.
bool prop_somebody_has_to_look_while_a_machine_is_remembered(machines_state s) {
  return !needs_no_more_looks(s) || remembers_nothing(s);
}

-- A machine whose worker is refused goes. The other machines are whose they were, and it is not among them. What is remembered of others
-- that went stays as it was: so none of them is forgotten for this one, however many are remembered, and nobody gives up for that. The
-- same actions wait, and the next number is what it was.
bool prop_a_machine_whose_worker_is_refused_has_no_other_forgotten(machines_state s, machine_name name) {
  machines_state after = after_refusal(s, name);
  if (!has_same_machines_but(s, after, name) || !remembers_same_but(s, after, name)) return false;
  return has_same_waiting(s, after) && has_same_next_number(s, after);
}

-- A machine whose worker is refused is remembered as gone if it was before it came, from the same places and since the same time, and if it
-- was not, it is not. `h` is what happened before it came, and `between` what happened until its worker was refused.
--
-- Why: our choice. Whoever waits for the one that went may go on waiting for it, as another worker may still bring it back in time.
--
-- Not covered: that it is remembered if as many others are as may be by then. Nor what is so before its worker is refused: it counts as
-- there then, in the places that it says now.
bool prop_a_machine_whose_worker_is_refused_is_remembered_as_before_it_came(
    machines_history h, machine_name name, machine_places location, machine_owner whose, machines_history between) {
  machines_state s = after_history(h);
  if (!is_taken(s, name, location, whose) || goes_in(between, name)) return true;
  machines_state held = after_events(after_event(s, coming(name, location, whose)), between);
  return !has_room_to_remember(held) || remembers_one_alike(s, after_refusal(held, name), name);
}

-- A machine that comes or goes, its worker refused or not, and a number that is taken, change nothing of who waits.
bool prop_machines_that_come_and_go_change_no_waiting(machines_state s, machines_event e) {
  if (!comes_goes_or_takes_number(e)) return true;
  return has_same_waiting(s, after_event(s, e));
}

-- An action that is done waits no more. The others wait as before, and the next number is what it was.
bool prop_an_action_that_is_done_waits_no_more(machines_state s, uint32_t id) {
  machines_state after = after_release(s, id);
  return !waits(after, id) && has_same_waiting_but(s, after, id) && has_same_next_number(s, after);
}

-- When machines are given, those that wait afterwards waited before, in that order, each for what it asked.
--
-- Not covered: that each of the others was given machines. That is
-- `prop_an_action_that_waits_is_given_machines_or_waits_on_after_any_history` in `spec.claims.Machines`.
bool prop_giving_machines_leaves_the_others_waiting(machines_state s) {
  machines_state after = after_giving(s);
  return keeps_order_of_waiting(s, after) && has_same_next_number(s, after);
}

-- An action that comes and is let in takes a number, for machines or without: the next number is a later one then, so none is taken twice.
-- Nothing else takes one: the next number stays the same.
--
-- Not covered: by how much it is later.
bool prop_only_an_action_that_is_let_in_takes_a_number(machines_state s, machines_event e) {
  if (takes_number(s, e)) return has_later_next_number(s, after_event(s, e));
  return has_same_next_number(s, after_event(s, e));
}

-- What is remembered of machines changes only when one comes or goes, or when the time is over for some.
bool prop_only_machines_change_what_is_remembered(machines_state s, machines_event e) {
  if (is_about_machines(e)) return true;
  return remembers_same(s, after_event(s, e));
}

/-! ## After any history -/

-- Whatever happened, no two actions that wait have one number, and none has the next number or a later one. So one that comes is new.
bool prop_numbers_are_of_one_action_after_any_history(machines_history h) {
  return has_each_number_once(after_history(h)) && has_only_old_numbers(after_history(h));
}

-- Whatever happened, no more actions wait for machines than may.
bool prop_no_more_actions_wait_than_may_after_any_history(machines_history h) {
  return has_few_waiting(after_history(h));
}

-- Whatever happened, no machine is remembered as gone twice, or while it is there. So none counts twice for whether an action may wait. And
-- no more are remembered than a platform may have machines.
bool prop_no_machine_counts_twice_after_any_history(machines_history h) {
  return counts_no_machine_twice(after_history(h)) && remembers_few(after_history(h));
}

-- Whatever happened, the number that is taken for an action without machines to wait for is that of no action that waits. The next number
-- is a later one then, so no action that comes later has it.
bool prop_a_number_that_is_taken_is_of_no_action_that_waits_after_any_history(machines_history h) {
  machines_state s = after_history(h);
  return !takes_number_that_waits(s) && goes_on_after_number_taken(s);
}

-- Whatever happened, an action is let in if there would be machines for it, had no action any, and there is room to wait. So that some
-- machines are remembered as gone never makes the server refuse what it would let in without them.
bool prop_an_action_that_could_have_machines_is_let_in_after_any_history(machines_history h, uint32_t count, place_type within) {
  machines_state s = after_history(h);
  if (!has_machines_for(s, count, within) || !has_room_to_wait(s)) return true;
  return is_let_in(s, count, within);
}

-- Nor does one that waits for such machines give up when the time is over for others. So none gives up only because others have its
-- machines. `id` is any action, and `count` and `within` what it asks for.
bool prop_an_action_that_could_have_machines_does_not_give_up_after_any_history(machines_history h, uint64_t now, uint64_t grace,
    uint32_t id, uint32_t count, place_type within) {
  machines_state s = after_history(h);
  if (!asks_for(s, id, count, within) || !has_machines_for(s, count, within)) return true;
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

-- A machine that went comes back, and its worker is refused: it is not there, and is remembered as gone, as it was.
bool witness_a_machine_whose_worker_is_refused_is_remembered_still(void) {
  machines_state s = after_history(came_and_went);
  machines_state after = after_refusal(after_event(s, coming(some_machine, in_no_place, nobodys)), some_machine);
  return !remembers_nothing(s) && has_no_machines(after) && remembers_same(s, after);
}
