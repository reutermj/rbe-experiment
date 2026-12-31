module

public import CStyle
public import spec.claims.Nodes.History
public import impl.Pool.Steps
public import spec.external.bazel.Execution

/-! What is proved of how long an action waits for machines that are not there: `Nodes.State.look` in `impl.Nodes`, which `impl.Pool`
asks every now and then while the action waits. Each property holds for every argument.

Times are in milliseconds. Not proved: that the clock which `impl.Pool` reads does not go back, and that it asks. `impl.NodesTest`
has an example with machines, which the build cannot run as a witness here: finding machines takes Lean's kernel too long. The witness
below has none. Also not proved: that the number which is taken for an action without machines to wait for (`Nodes.State.fresh`) is the
next one, as it is for one that comes; and which clock it is. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

/-- The machines of a platform, and the actions that wait for some: any state, also ones that never come about. What happens to
them, one thing after the other from when there was nothing, is a history. -/
abbrev machines_state := Nodes.State
abbrev machines_event := Nodes.Event
abbrev machines_history := List Nodes.Event

/-- The type of a place that is to have all machines of an action, if it asks for one. -/
abbrev place_type := Option String

/-! ## What the properties ask of the Lean code -/

/-- How long an action waits for machines that are not there, in milliseconds: tests wait less. -/
def usual_wait : UInt64 := Nodes.usualWait.toUInt64

/-- The time between two looks at an action that waits so long, whether a look is due if the last was at `looked`, and whether one is
due if there was none. Then for how long it sleeps before it asks again whether it has its machines. -/
def time_between_looks (wait : UInt64) : UInt64 := (Nodes.lookEvery wait.toNat).toUInt64
def look_is_due (looked now wait : UInt64) : Bool := Nodes.lookDue (some looked.toNat) now.toNat wait.toNat
def first_look_is_due (now wait : UInt64) : Bool := Nodes.lookDue none now.toNat wait.toNat
def nap_between_asking : UInt64 := Nodes.nap.toUInt64

/-- Whether a time is far enough from the largest number for a second to be added. -/
def time_fits (time : UInt64) : Bool := time.toNat + 1000 < UInt64.size

/-- Nothing: no machines, and no action that waits. No place that the machines are to be in. -/
def nothing_there : machines_state := {}
def anywhere : place_type := none

/-- With what status an action is told that it gave up. -/
def status_when_given_up : rpc_code := Pool.Steps.noMachines.executed.status

/-- Whether an action waits for machines. -/
def waits (s : machines_state) (id : UInt32) : Bool := s.waiting.any (·.id == id.toNat)

/-- Whether an action that waits would be given its machines if no action had any: by `Nodes.find`, which is what gives them. -/
def there_are_machines_for (s : machines_state) (id : UInt32) : Bool :=
  (s.waiting.find? (·.id == id.toNat)).any fun g =>
    (Nodes.find (s.nodes.map fun n => { n with gang := none }) (·.gang.isNone) g).isSome

/-- Whether `time` is when there last were the machines for an action that waits, or when it came. -/
def since_is (s : machines_state) (id : UInt32) (time : UInt64) : Bool :=
  (s.waiting.find? (·.id == id.toNat)).any (·.since == time.toNat)

/-- Whether an action that waits asks for so many machines, in such a place. -/
def asks_for (s : machines_state) (id : UInt32) (count : UInt32) (within : place_type) : Bool :=
  (s.waiting.find? (·.id == id.toNat)).any fun g => g.count == count.toNat && g.within == within

/-- Whether `now` is `wait` or more after that. -/
def has_waited (s : machines_state) (id : UInt32) (now wait : UInt64) : Bool :=
  (s.waiting.find? (·.id == id.toNat)).any (·.since + wait.toNat ≤ now.toNat)

/-- Whether an action gives up when it is looked at, and what is so after that. -/
def gives_up (s : machines_state) (id : UInt32) (now wait : UInt64) : Bool := (s.look id.toNat now.toNat wait.toNat).1
def after_look (s : machines_state) (id : UInt32) (now wait : UInt64) : machines_state := (s.look id.toNat now.toNat wait.toNat).2

/-- What is so once an action has come for so many machines, and its number, which fits if `numbers_fit`. -/
def after_arrival (s : machines_state) (count : UInt32) (within : place_type) (now : UInt64) : machines_state :=
  (s.arrive count.toNat within now.toNat).2
def number_of_arrival (s : machines_state) : UInt32 := s.next.toUInt32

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

/-- Whether an event is a machine that comes or goes, or a number that is taken for an action that asks for no machines. -/
def comes_goes_or_takes_a_number (e : machines_event) : Bool := match e with
  | .join .. | .lose .. | .fresh => true
  | _ => false

/-- Whether an event is an action that comes, for machines or for a number alone. -/
def takes_a_number (e : machines_event) : Bool := match e with
  | .arrive .. | .fresh => true
  | _ => false

/-- Whether the next number is one more. -/
def next_number_is_one_more (a b : machines_state) : Bool := b.next == a.next + 1

/-- Whether the machines are the same, in the same places and with the same actions. -/
def same_machines (a b : machines_state) : Bool := a.nodes == b.nodes

/-- Whether the next number is the same. -/
def same_next_number (a b : machines_state) : Bool := a.next == b.next

/-- Whether the same actions wait in the same order, each for what it asked and since when it did: all, and all but one. -/
def same_waiting (a b : machines_state) : Bool := a.waiting == b.waiting
def same_others (a b : machines_state) (id : UInt32) : Bool :=
  a.waiting.filter (·.id != id.toNat) == b.waiting.filter (·.id != id.toNat)

/-- The same, whatever the times are since when they wait. -/
def same_waiting_but_times (a b : machines_state) : Bool :=
  a.waiting.map (fun g => { g with since := 0 }) == b.waiting.map (fun g => { g with since := 0 })

/-- Whether those that wait in `b` waited in `a`, in that order, each for what it asked and since when it did. -/
def still_waiting_in_order (a b : machines_state) : Bool := b.waiting.Sublist a.waiting

/-! ## Coming -/

-- An action that comes waits, for what it asks and since it came. Nothing else changes: the machines are whose they were, and
-- the others wait as before.
bool prop_waits_from_when_it_comes(machines_state s, uint32_t count, place_type within, uint64_t now) {
  if (!numbers_fit(s)) return true;
  uint32_t id = number_of_arrival(s);
  machines_state after = after_arrival(s, count, within, now);
  if (waits(s, id) || !same_machines(s, after) || !same_others(s, after, id)) return false;
  return waits(after, id) && since_is(after, id, now) && asks_for(after, id, count, within);
}

/-! ## Giving up -/

-- The time to wait is a minute. An action that waits asks every 20 milliseconds whether it has its machines.
bool prop_the_wait_is_a_minute() {
  return usual_wait == 60000 && nap_between_asking == 20;
}

-- It is looked at, for whether to give up, a quarter of the time to wait after the last look: but after 10 milliseconds at least,
-- and after a second at most. So it gives up that much late at most, and by the time between two askings.
bool prop_the_time_between_looks(uint64_t wait) {
  uint64_t between = time_between_looks(wait);
  if (wait < 40) return between == 10;
  if (wait > 4000) return between == 1000;
  return between == wait / 4;
}

-- A look is due at first, and then just once that time has passed since the last.
bool prop_a_look_is_due_in_time(uint64_t looked, uint64_t now, uint64_t wait) {
  if (!first_look_is_due(now, wait)) return false;
  if (!time_fits(looked)) return true;
  return look_is_due(looked, now, wait) == (now >= looked + time_between_looks(wait));
}

-- An action gives up just if it waits, there are not the machines for it, and it has waited the time for them since
-- there last were, or since it came. So it never gives up while others only have its machines.
bool prop_gives_up_only_after_the_wait(machines_state s, uint32_t id, uint64_t now, uint64_t wait) {
  bool due = waits(s, id) && !there_are_machines_for(s, id) && has_waited(s, id, now, wait);
  return gives_up(s, id, now, wait) == due;
}

-- One that gives up waits no more, and so is not given machines later. One that does not waits as before.
bool prop_who_gives_up_waits_no_more(machines_state s, uint32_t id, uint64_t now, uint64_t wait) {
  if (gives_up(s, id, now, wait)) return !waits(after_look(s, id, now, wait), id);
  return waits(after_look(s, id, now, wait), id) == waits(s, id);
}

-- When there are the machines for it, that is remembered as of now. Else what was remembered stays.
bool prop_machines_are_remembered(machines_state s, uint32_t id, uint64_t now, uint64_t wait, uint64_t time) {
  if (!waits(s, id) || gives_up(s, id, now, wait)) return true;
  if (there_are_machines_for(s, id)) return since_is(after_look(s, id, now, wait), id, now);
  return since_is(after_look(s, id, now, wait), id, time) == since_is(s, id, time);
}

-- A look changes nothing else. The machines are whose they were and the next number is what it was. The other actions wait as
-- before: in their order, for what they asked, since when they did. The action itself, unless it gives up, keeps its place and
-- what it asked for.
bool prop_a_look_changes_nothing_else(machines_state s, uint32_t id, uint64_t now, uint64_t wait) {
  machines_state after = after_look(s, id, now, wait);
  if (!same_machines(s, after) || !same_next_number(s, after) || !same_others(s, after, id)) return false;
  return gives_up(s, id, now, wait) || same_waiting_but_times(s, after);
}

-- One that gave up is told so with `UNAVAILABLE`, after which Bazel asks again: the machines may be there by then. Each time
-- it waits as long again, also if there never could be such machines, as nothing tells those that are yet to come from those
-- that never will.
bool prop_who_gives_up_is_told_unavailable() {
  return status_when_given_up == RPC_UNAVAILABLE && bazel_asks_again_after(status_when_given_up);
}

/-! ## What else happens -/

-- A machine that comes or goes, and a number that is taken, change nothing of who waits or since when.
bool prop_machines_that_come_and_go_change_no_waiting(machines_state s, machines_event e) {
  if (!comes_goes_or_takes_a_number(e)) return true;
  return same_waiting(s, after_event(s, e));
}

-- An action that is done waits no more. The others wait as before, and the next number is what it was.
bool prop_who_is_done_waits_no_more(machines_state s, uint32_t id) {
  machines_state after = after_release(s, id);
  return !waits(after, id) && same_others(s, after, id) && same_next_number(s, after);
}

-- When machines are given, those that wait still waited before, in that order, each for what it asked and since when it did.
-- That each of the others was given machines is `none_that_waits_is_forgotten` in `spec.claims.Claims`.
bool prop_giving_machines_leaves_the_others_waiting(machines_state s) {
  machines_state after = after_giving(s);
  return still_waiting_in_order(s, after) && same_next_number(s, after);
}

-- A number is taken by an action that comes, for machines or without, and by nothing else: the next is one more then, and the
-- same after all else.
bool prop_numbers_are_taken_one_at_a_time(machines_state s, machines_event e) {
  if (takes_a_number(e)) return next_number_is_one_more(s, after_event(s, e));
  return same_next_number(s, after_event(s, e));
}

/-! ## After any history -/

-- Whatever happened, no two actions that wait have one number, and none has the next number or a later one: a look is about
-- one action, and one that comes is new.
bool prop_numbers_are_of_one_action_after_any_history(machines_history h) {
  return each_waits_once(after_history(h)) && waiting_numbers_are_old(after_history(h));
}

/-! ## Example -/

-- An action comes for two machines where there are none. It waits, and gives up once it has waited the time, and not before.
bool witness_it_gives_up_without_machines(void) {
  machines_state s = after_arrival(nothing_there, 2, anywhere, 1000);
  if (!waits(s, 0) || !asks_for(s, 0, 2, anywhere) || gives_up(s, 0, 6999, 6000)) return false;
  if (!waits(after_look(s, 0, 6999, 6000), 0)) return false;
  return gives_up(s, 0, 7000, 6000) && !waits(after_look(s, 0, 7000, 6000), 0);
}
