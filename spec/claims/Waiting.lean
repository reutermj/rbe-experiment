module

public import CStyle
public import spec.claims.Nodes.History
public import impl.Pool.Steps
public import spec.external.bazel.Execution

/-! What is proved of actions that ask for machines which are not there: they are refused at once, and one that waits gives up when
a machine goes that it cannot do without. `Nodes.State.arrive` and `Nodes.State.lose` in `impl.Nodes` decide that. Each property
holds for every argument.

Not proved: that there are the machines for each action that waits after any history. Machines that come would have to take none
away for that, which is so, but is a statement about finding machines that nobody has written down. An action that waits without
its machines is in nobody's way (`impl.Nodes.grantAll`), and gives up when the next machine goes. Nor that the number which is
taken for an action without machines to wait for (`Nodes.State.fresh`) is the next one.

The witness at the end has no machines: the build cannot run one with machines, as finding them does not evaluate in Lean's
kernel. `impl.NodesTest` has that example: an action that is let in, waits, and gives up when a machine goes. -/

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

/-! ## What the properties ask of the Lean code -/

/-- With what status an action is told that there are not its machines, and that its platform has no worker. -/
def status_without_machines : rpc_code := Pool.Steps.noMachines.executed.status
def status_without_workers : rpc_code := Pool.Steps.noWorkers.executed.status

/-- Whether an action would be given so many machines, in such a place, if no action had any: by `Nodes.find`, which is what gives
them. Then the same for an action that waits, and for it once a machine is gone. -/
def there_are_the_machines (s : machines_state) (count : UInt32) (within : place_type) : Bool :=
  (Nodes.find (s.nodes.map fun n => { n with gang := none }) (·.gang.isNone) { id := 0, count := count.toNat, within }).isSome
def there_are_machines_for (s : machines_state) (id : UInt32) : Bool :=
  (s.waiting.find? (·.id == id.toNat)).any fun g =>
    (Nodes.find (s.nodes.map fun n => { n with gang := none }) (·.gang.isNone) g).isSome
def machines_remain_for (s : machines_state) (name : machine_name) (id : UInt32) : Bool :=
  (s.waiting.find? (·.id == id.toNat)).any fun g =>
    (Nodes.find ((s.nodes.filter (·.name != name)).map fun n => { n with gang := none }) (·.gang.isNone) g).isSome

/-- Whether an action waits for machines, and whether it asks for so many, in such a place. -/
def waits (s : machines_state) (id : UInt32) : Bool := s.waiting.any (·.id == id.toNat)
def asks_for (s : machines_state) (id : UInt32) (count : UInt32) (within : place_type) : Bool :=
  (s.waiting.find? (·.id == id.toNat)).any fun g => g.count == count.toNat && g.within == within

/-- Whether an action that comes is let in to wait, what is so after it came, and its number, which fits if `numbers_fit`. -/
def is_let_in (s : machines_state) (count : UInt32) (within : place_type) : Bool := (s.arrive count.toNat within).1.isSome
def after_arrival (s : machines_state) (count : UInt32) (within : place_type) : machines_state := (s.arrive count.toNat within).2
def number_of_arrival (s : machines_state) : UInt32 := s.next.toUInt32

/-- Whether an action gives up when a machine goes, and what is so after that. -/
def gives_up (s : machines_state) (name : machine_name) (id : UInt32) : Bool := (s.lose name).2.1.contains id.toNat
def after_loss (s : machines_state) (name : machine_name) : machines_state := (s.lose name).2.2

/-- Whether no action that waits has the next number or a later one, and whether no two have one number. Both are so after any
history, as the last property says. -/
def waiting_numbers_are_old (s : machines_state) : Bool := s.waiting.all (·.id < s.next)
def each_waits_once (s : machines_state) : Bool := (s.waiting.map (·.id)).Nodup
def numbers_fit (s : machines_state) : Bool := s.next < UInt32.size && waiting_numbers_are_old s

/-- What is so after an action is done, after machines are given to those that wait, after one more event, and after a history. -/
def after_release (s : machines_state) (id : UInt32) : machines_state := s.release id.toNat
def after_giving (s : machines_state) : machines_state := s.grant.2
def after_event (s : machines_state) (e : machines_event) : machines_state := s.then e
def after_history (h : machines_history) : machines_state := Nodes.after h

/-- Whether an event is a machine that comes, or a number that is taken for an action that asks for no machines. -/
def comes_or_takes_a_number (e : machines_event) : Bool := match e with
  | .join .. | .fresh => true
  | _ => false

/-- Whether an event takes a number: an action that comes without machines to wait for, or one for machines that is let in. -/
def takes_a_number (s : machines_state) (e : machines_event) : Bool := match e with
  | .fresh => true
  | .arrive count within => (s.arrive count within).1.isSome
  | _ => false

/-- Whether the machines are the same, in the same places and with the same actions: all, and all but those of one name. -/
def same_machines (a b : machines_state) : Bool := a.nodes == b.nodes
def same_machines_but (a b : machines_state) (name : machine_name) : Bool := a.nodes.filter (·.name != name) == b.nodes

/-- Whether the next number is the same, and whether it is one more. -/
def same_next_number (a b : machines_state) : Bool := a.next == b.next
def next_number_is_one_more (a b : machines_state) : Bool := b.next == a.next + 1

/-- Whether the same actions wait in the same order, each for what it asked: all, and all but one. -/
def same_waiting (a b : machines_state) : Bool := a.waiting == b.waiting
def same_others (a b : machines_state) (id : UInt32) : Bool :=
  a.waiting.filter (·.id != id.toNat) == b.waiting.filter (·.id != id.toNat)

/-- Whether those that wait in `b` waited in `a`, in that order, each for what it asked. -/
def still_waiting_in_order (a b : machines_state) : Bool := b.waiting.Sublist a.waiting

/-- Nothing: no machines, and no action that waits. No place that the machines are to be in. -/
def nothing_there : machines_state := {}
def anywhere : place_type := none

/-! ## Coming -/

-- An action is let in to wait just if there are the machines that it asks for, whoever has them now.
bool prop_refused_just_if_the_machines_are_not_there(machines_state s, uint32_t count, place_type within) {
  return is_let_in(s, count, within) == there_are_the_machines(s, count, within);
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

-- One that is refused is told so with `UNAVAILABLE`, after which Bazel asks again: the machines may be there by then. It is
-- the same for an action without machines whose platform has no worker, which `refused_without_workers` in
-- `spec.claims.Claims` is about.
bool prop_who_is_refused_is_told_unavailable() {
  if (status_without_workers != RPC_UNAVAILABLE) return false;
  return status_without_machines == RPC_UNAVAILABLE && bazel_asks_again_after(status_without_machines);
}

/-! ## A machine goes -/

-- When a machine goes, an action that waits gives up just if there are no longer the machines for it. So it never gives up
-- while others only have its machines.
bool prop_gives_up_just_if_its_machines_are_gone(machines_state s, machine_name name, uint32_t id) {
  if (!each_waits_once(s)) return true;
  return gives_up(s, name, id) == (waits(s, id) && !machines_remain_for(s, name, id));
}

-- One that gives up waits no more, and so is not given machines later. One that does not waits as before.
bool prop_who_gives_up_waits_no_more(machines_state s, machine_name name, uint32_t id) {
  if (!each_waits_once(s)) return true;
  if (gives_up(s, name, id)) return !waits(after_loss(s, name), id);
  return waits(after_loss(s, name), id) == waits(s, id);
}

-- Nothing else changes: the machine is gone and the others are whose they were, those that still wait do so in their order and
-- for what they asked, and the next number is what it was.
bool prop_a_machine_that_goes_changes_nothing_else(machines_state s, machine_name name) {
  machines_state after = after_loss(s, name);
  return same_machines_but(s, after, name) && still_waiting_in_order(s, after) && same_next_number(s, after);
}

/-! ## What else happens -/

-- A machine that comes, and a number that is taken, change nothing of who waits.
bool prop_machines_that_come_change_no_waiting(machines_state s, machines_event e) {
  if (!comes_or_takes_a_number(e)) return true;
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

-- A number is taken by an action that comes and is let in, for machines or without, and by nothing else: the next is one more
-- then, and the same after all else.
bool prop_numbers_are_taken_one_at_a_time(machines_state s, machines_event e) {
  if (takes_a_number(s, e)) return next_number_is_one_more(s, after_event(s, e));
  return same_next_number(s, after_event(s, e));
}

/-! ## After any history -/

-- Whatever happened, no two actions that wait have one number, and none has the next number or a later one: one that comes is
-- new.
bool prop_numbers_are_of_one_action_after_any_history(machines_history h) {
  return each_waits_once(after_history(h)) && waiting_numbers_are_old(after_history(h));
}

/-! ## Example -/

-- Where there are no machines, an action for two is refused, and nothing waits.
bool witness_it_is_refused_without_machines(void) {
  if (is_let_in(nothing_there, 2, anywhere)) return false;
  return !waits(after_arrival(nothing_there, 2, anywhere), 0);
}
