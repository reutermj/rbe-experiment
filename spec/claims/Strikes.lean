module

public import CStyle
public import impl.Pool.Steps
public import spec.external.bazel.Execution

/-! What is proved of the actions under which machines went away: `impl.Strikes`, which counts them, so that an action that takes
machines down is not run again and again. Each property holds for every argument: the first lines say when it is about them.

Times are in milliseconds. Not proved: that `impl.Pool` says how each run ended and asks before each run, which is tested
(`not-again` in `spec/tested/Pool.md`), and that its clock, which it reads with the lock, does not go back. Nor that what is read
from a worker never says that workers went: `impl.Workers` makes such answers without that field, which is there to read. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

/-- What is known of machines that went away, and what an action is known by: the bytes of its hash. Any of each, also what never
comes about. -/
abbrev strikes_state := Strikes
abbrev action_key := ByteArray

/-- How a run of an action ended, and strikes one after the other from when nothing was known: each is an action, how many machines
went, and when. -/
abbrev run_end := Strikes.Ended
abbrev strikes_history := List (action_key × UInt64 × UInt64)

/-! ## What the properties ask of the Lean code -/

/-- Nothing is known. -/
def nothing_struck : strikes_state := {}

/-- How many machines may go away under an action before it is not run any more, after how long they are forgotten, and of how
many actions something is kept. -/
def strikes_allowed : UInt64 := Strikes.most.toUInt64
def strikes_window : UInt64 := Strikes.window.toUInt64
def strikes_kept : UInt64 := Strikes.maxKept.toUInt64

/-- Whether an action is not to run now. -/
def not_to_run (s : strikes_state) (key : action_key) (now : UInt64) : Bool := s.out key now.toNat

/-- What is known once so many machines went away under an action. -/
def after_strikes (s : strikes_state) (key : action_key) (count now : UInt64) : strikes_state := s.add key count.toNat now.toNat

/-- Whether so many machines are known to have gone away under an action of late: 0 if none are, or if it is too long ago. -/
def has_strikes (s : strikes_state) (key : action_key) (now strikes : UInt64) : Bool :=
  (((s.entries.find? fun e => e.key == key && e.fresh now.toNat).map (·.count)).getD 0) == strikes.toNat

/-- Whether `time` is when the last machine went away under an action. False if nothing is known of it. -/
def last_was (s : strikes_state) (key : action_key) (time : UInt64) : Bool := (s.entries.find? (·.key == key)).any (·.last == time.toNat)

/-- Whether no action is there twice, which is so of all that comes about: the last property says so. -/
def each_once (s : strikes_state) : Bool := (s.entries.map (·.key)).Nodup

/-- Whether something is known of fewer actions than are kept, so that there is room for one more, and of no more than are kept. -/
def has_room (s : strikes_state) : Bool := s.entries.length < strikes_kept.toNat
def within_kept (s : strikes_state) : Bool := s.entries.length ≤ strikes_kept.toNat

/-- What is known of the actions other than one, the newest first. Then what of that counts at a time, the newest first, and no
more than `most` of them. -/
abbrev strikes_list := List Strikes.Entry
def known_of_others (s : strikes_state) (key : action_key) : strikes_list := s.entries.filter (·.key != key)
def newest_of_others (s : strikes_state) (key : action_key) (now most : UInt64) : strikes_list :=
  ((known_of_others s key).filter fun e => now.toNat < e.last + strikes_window.toNat).take most.toNat
def same_list (a b : strikes_list) : Bool := a == b

/-- Whether an action is the first, and so the newest, of what is known. -/
def is_newest (s : strikes_state) (key : action_key) : Bool := (s.entries.head?.map (·.key)) == some key

/-- An answer to an action, any at all. How a run on a single worker ended that was answered so, whether the answer says that workers
went too often, and the server's answer for that. -/
abbrev action_answer := Execution.Performed
def run_end_of (p : action_answer) : run_end := Pool.Steps.endedWith p
def says_that_workers_went (p : action_answer) : Bool := p.workersWent
def answer_that_workers_went : action_answer := Pool.Steps.tooManyLost MAX_LOST_WORKERS.toNat

/-- Whether the same is known. -/
def same_strikes (a b : strikes_state) : Bool := a == b

/-- What is known after a history. -/
def after_all_strikes (h : strikes_history) : strikes_state := h.foldl (fun s e => s.add e.1 e.2.1.toNat e.2.2.toNat) {}

/-- Whether a run ended with its worker gone as often as an action is tried, and whether with a machine of several gone after the
action had begun there. -/
def worker_went_too_often (e : run_end) : Bool := match e with
  | .workerWentTooOften => true
  | _ => false
def machine_went_after_it_began (e : run_end) : Bool := match e with
  | .machineWent true => true
  | _ => false

/-- How many machines a run counts for, and what is known after it. -/
def strikes_counted (e : run_end) : UInt64 := (Strikes.counted e).toUInt64
def after_run (s : strikes_state) (key : action_key) (e : run_end) (now : UInt64) : strikes_state := s.ended key e now.toNat

/-- With what status an action is told that it is not run. -/
def status_when_not_run : rpc_code := Pool.Steps.notAgain.executed.status

/-- An action, for an example. -/
def example_action (n : UInt8) : action_key := ⟨#[n]⟩

/-- Whether adding does not go beyond the largest number. -/
def adds_up (a b : UInt64) : Bool := a.toNat + b.toNat < UInt64.size

/-! ## The numbers -/

-- Three machines may go away under an action. They are forgotten ten minutes after the last, and something is kept of a thousand
-- actions. Three, as that is how often an action is tried on single workers before it is given up (`MAX_LOST_WORKERS`), and one
-- machine may go for a reason of its own. Ten minutes, as Bazel has given up asking again long before.
bool prop_three_strikes_in_ten_minutes() {
  return strikes_allowed == 3 && strikes_window == 600000 && strikes_kept == 1000;
}

/-! ## Counting -/

-- At first nothing is known of any action, and it may run.
bool prop_nothing_is_struck_at_first(action_key key, uint64_t now) {
  return each_once(nothing_struck) && has_strikes(nothing_struck, key, now, 0) && !not_to_run(nothing_struck, key, now);
}

-- An action is not to run just if as many machines as are allowed went away under it of late, or more.
bool prop_not_run_once_struck_out(strikes_state s, action_key key, uint64_t now, uint64_t strikes) {
  if (!each_once(s) || !has_strikes(s, key, now, strikes)) return true;
  return not_to_run(s, key, now) == (strikes >= strikes_allowed);
}

-- Machines that go away under an action are added to those that went before, at the time they go.
bool prop_strikes_add_up(strikes_state s, action_key key, uint64_t count, uint64_t now, uint64_t strikes) {
  if (!each_once(s) || !has_strikes(s, key, now, strikes) || !adds_up(strikes, count)) return true;
  strikes_state after = after_strikes(s, key, count, now);
  return has_strikes(after, key, now, strikes + count) && last_was(after, key, now) && each_once(after);
}

-- They are none for another action: of that no more is known than before.
bool prop_strikes_are_for_one_action(strikes_state s, action_key key, action_key other, uint64_t count, uint64_t now,
    uint64_t strikes) {
  if (!each_once(s) || key == other || strikes == 0) return true;
  if (!has_strikes(after_strikes(s, key, count, now), other, now, strikes)) return true;
  return has_strikes(s, other, now, strikes);
}

-- The action is the newest of what is known after that. What is known of the others is what was known of them and still counts,
-- as it was and the newest first: all of it if there is room, and else as much as there is room for beside this one. So those
-- struck longest ago are forgotten, and never the one that was struck just now.
bool prop_the_oldest_are_forgotten_when_full(strikes_state s, action_key key, uint64_t count, uint64_t now) {
  strikes_state after = after_strikes(s, key, count, now);
  return is_newest(after, key) && same_list(known_of_others(after, key), newest_of_others(s, key, now, strikes_kept - 1));
}

-- So what was known of another action stays as it was, while there is room: as many machines, the last at the same time.
bool prop_strikes_of_others_are_kept(strikes_state s, action_key key, action_key other, uint64_t count, uint64_t now,
    uint64_t strikes, uint64_t last) {
  if (!each_once(s) || key == other || strikes == 0 || !has_room(s)) return true;
  if (!has_strikes(s, other, now, strikes) || !last_was(s, other, last)) return true;
  strikes_state after = after_strikes(s, key, count, now);
  return has_strikes(after, other, now, strikes) && last_was(after, other, last);
}

-- They count for as long as the window is, from when the last machine went, and are forgotten then: the action may run.
bool prop_strikes_are_forgotten(strikes_state s, action_key key, uint64_t last, uint64_t now, uint64_t later,
    uint64_t strikes) {
  if (!each_once(s) || !last_was(s, key, last) || !has_strikes(s, key, now, strikes)) return true;
  if (!adds_up(last, strikes_window) || later < now) return true;
  if (later < last + strikes_window) return has_strikes(s, key, later, strikes);
  return has_strikes(s, key, later, 0) && !not_to_run(s, key, later);
}

-- An action that is not run is told so with `INTERNAL`, as the server is what keeps it from running. Bazel asks again after that,
-- a few times: it is told the same each time, at once, and nothing runs.
bool prop_who_is_not_run_is_told_internal() {
  return status_when_not_run == RPC_INTERNAL && bazel_asks_again_after(status_when_not_run);
}

-- A run on a single worker ended with its worker gone too often just if the answer says so, whatever else the answer has, and
-- never with a machine of several gone. The server's answer for workers that went says so.
bool prop_a_run_ended_as_its_answer_says(action_answer p) {
  if (!says_that_workers_went(answer_that_workers_went)) return false;
  return worker_went_too_often(run_end_of(p)) == says_that_workers_went(p) && !machine_went_after_it_began(run_end_of(p));
}

/-! ## What a run counts -/

-- A run counts for as many machines as are allowed if its worker went away as often as an action is tried, for one if a machine
-- of several went after the action had begun there, and for none else: so not if the machine went before.
bool prop_what_a_run_counts(run_end e) {
  if (worker_went_too_often(e)) return strikes_counted(e) == strikes_allowed;
  if (machine_went_after_it_began(e)) return strikes_counted(e) == 1;
  return strikes_counted(e) == 0;
}

-- After a run, what is known is what is known after so many machines went. If it counts for none, nothing changes: neither what
-- is known nor the time of it.
bool prop_a_run_that_counts_for_none_changes_nothing(strikes_state s, action_key key, run_end e, uint64_t now) {
  if (strikes_counted(e) == 0) return same_strikes(after_run(s, key, e, now), s);
  return same_strikes(after_run(s, key, e, now), after_strikes(s, key, strikes_counted(e), now));
}

/-! ## After any history -/

-- Whatever happened, no action is there twice, and something is known of no more actions than are kept.
bool prop_each_action_once_after_any_history(strikes_history h) {
  return each_once(after_all_strikes(h)) && within_kept(after_all_strikes(h));
}

/-! ## Example -/

-- Three machines go under one action, and it is not run. Another action is. Ten minutes after the third, so is the first.
bool witness_three_strikes_and_out(void) {
  action_key first = example_action(1);
  action_key other = example_action(2);
  strikes_state s = after_strikes(after_strikes(nothing_struck, first, 1, 1000), first, 1, 2000);
  if (not_to_run(s, first, 2000) || !has_strikes(s, first, 2000, 2)) return false;
  s = after_strikes(s, first, 1, 3000);
  if (!not_to_run(s, first, 3000) || not_to_run(s, other, 3000)) return false;
  return not_to_run(s, first, 602999) && !not_to_run(s, first, 603000);
}

-- What is known of another action stays when machines go under this one.
bool witness_another_action_keeps_its_strikes(void) {
  action_key first = example_action(1);
  action_key other = example_action(2);
  strikes_state s = after_strikes(after_strikes(nothing_struck, other, 2, 1000), first, 1, 2000);
  return has_strikes(s, other, 2000, 2) && last_was(s, other, 1000) && has_strikes(s, first, 2000, 1);
}
