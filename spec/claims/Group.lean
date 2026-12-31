module

public import CStyle
public import spec.claims.Pool.Group

/-! What is proved of one action on its machines: `Pool.Group` in `spec.claims.Pool.Group`, which says when the action begins on its
machines, when it is stopped, and when it has its answer. Each property holds for every argument: the first lines say when it is about
them.

A history is what happened to the action so far, on `count` machines, whose ranks are the numbers below that. Each property says what
is so after any history, or what one more event does then.

Not proved: `group-driver`, `group-events` and `group-machines` in `spec/NOT_PROVED.md`. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

-- What a machine says of the action in the end: that it ran there with exit code 0, or not, or that it did not run there to
-- its end and will not.
enum said_what { SAID_SUCCEEDED, SAID_FAILED, SAID_UNWANTED };

-- What the action is answered with: what all machines made of it, that nobody wants it any more, or that it did not run on
-- all machines and the client may ask again.
enum answer_kind { ANSWER_ALL, ANSWER_NOBODY, ANSWER_LOST };

-- A machine has the action and waits to begin, a machine says what came of it, a machine went away, or whoever asked left.
enum event_kind { EVENT_READY, EVENT_SAID, EVENT_LOST, EVENT_LEFT };

-- `rank` is of the machine, for the first two kinds, and `what` is what it said.
typedef struct {
  enum event_kind kind;
  uint32_t rank;
  enum said_what what;
} group_event;

typedef lean struct {
  uint32_t count;
  group_event events[];
} group_history;

/-! ## What the properties ask of the Lean code -/

namespace Pool.Group

def Said.ofC (what : said_what) : Said :=
  if what == SAID_SUCCEEDED then .succeeded else if what == SAID_FAILED then .failed else .unwanted

def Final.ofC (answer : answer_kind) : Final :=
  if answer == ANSWER_ALL then .all else if answer == ANSWER_NOBODY then .nobody else .lost

def Event.ofC (e : group_event) : Event :=
  if e.kind == EVENT_READY then .ready e.rank.toNat else if e.kind == EVENT_SAID then .said e.rank.toNat (.ofC e.what)
  else if e.kind == EVENT_LOST then .lost else .left

/-- The state after a history. -/
def stateOf (h : group_history) : State := (after h.count.toNat (h.events.toList.map .ofC)).1

/-- What one more event has done. -/
def effectsOf (h : group_history) (e : group_event) : List Effect := ((stateOf h).step (.ofC e)).2

end Pool.Group

open Pool.Group

/-- The history with one more event. -/
def and_then (h : group_history) (e : group_event) : group_history := { h with events := h.events.push e }

/-- What is so after a history. -/
def has_begun (h : group_history) : Bool := (stateOf h).began == some true
def will_not_begin (h : group_history) : Bool := (stateOf h).began == some false
def is_ready (h : group_history) (rank : UInt32) : Bool := (stateOf h).ready.contains rank.toNat
def ready_count (h : group_history) : UInt32 := (stateOf h).ready.length.toUInt32
def has_said (h : group_history) (rank : UInt32) : Bool := (stateOf h).said.any (·.1 == rank.toNat)
def said (h : group_history) (rank : UInt32) (what : said_what) : Bool := (stateOf h).said.contains (rank.toNat, .ofC what)
def knows_lost (h : group_history) : Bool := (stateOf h).lost
def knows_left (h : group_history) : Bool := (stateOf h).left
def told_to_stop (h : group_history) : Bool := (stateOf h).stopping
def taken_back (h : group_history) : Bool := (stateOf h).withdrawn
def was_answered (h : group_history) : Bool := (stateOf h).final.isSome
def answer_was (h : group_history) (answer : answer_kind) : Bool := (stateOf h).final == some (.ofC answer)
def all_have_said (h : group_history) : Bool := (stateOf h).allSaid
def verdict_is (h : group_history) (answer : answer_kind) : Bool := (stateOf h).verdict == .ofC answer

/-- What one more event has done. -/
def tells_to_begin (h : group_history) (e : group_event) : Bool := (effectsOf h e).contains (.begin true)
def tells_not_to_begin (h : group_history) (e : group_event) : Bool := (effectsOf h e).contains (.begin false)
def tells_to_stop (h : group_history) (e : group_event) : Bool := (effectsOf h e).contains .stop
def takes_back (h : group_history) (e : group_event) : Bool := (effectsOf h e).contains .withdraw
def answers_with (h : group_history) (e : group_event) (answer : answer_kind) : Bool :=
  (effectsOf h e).contains (.answer (.ofC answer))

/-- A machine that has said nothing yet, or `count` if all have, and one that said that it did not run there, or `count`. -/
def one_that_is_silent (h : group_history) : UInt32 :=
  (((List.range h.count.toNat).find? fun rank => !(stateOf h).said.any (·.1 == rank)).getD h.count.toNat).toUInt32
def one_that_was_unwanted (h : group_history) : UInt32 :=
  ((((stateOf h).said.find? (·.2 == .unwanted)).map (·.1)).getD h.count.toNat).toUInt32

/-! ## Machines that are ready, and when it begins -/

-- The numbers are ones that have a name above. The properties are about such events, answers and things said alone.
bool event_valid(group_event e) {
  return e.kind <= EVENT_LEFT && e.what <= SAID_UNWANTED;
}

-- Nothing is decided: it has not begun, and it is not so that it will not.
bool undecided(group_history h) {
  return !has_begun(h) && !will_not_begin(h);
}

-- A machine is ready from when it says so, if nothing is decided yet.
bool prop_ready_is_known(group_history h, uint32_t rank) {
  if (rank >= h.count || !undecided(h)) return true;
  group_event e = { .kind = EVENT_READY, .rank = rank };
  return is_ready(and_then(h, e), rank);
}

-- No machine becomes ready in another way.
bool prop_only_what_says_so_is_ready(group_history h, group_event e, uint32_t rank) {
  if (!event_valid(e)) return true;
  if (!is_ready(and_then(h, e), rank) || is_ready(h, rank)) return true;
  return e.kind == EVENT_READY && e.rank == rank && rank < h.count && undecided(h);
}

-- How many are ready: one more with each that becomes so.
bool prop_ready_are_counted(group_history h, group_event e) {
  if (!event_valid(e)) return true;
  bool one_more = e.kind == EVENT_READY && e.rank < h.count && undecided(h) && !is_ready(h, e.rank);
  return ready_count(and_then(h, e)) == ready_count(h) + (one_more ? 1 : 0);
}

-- It is told to begin just when the last machine becomes ready, and nothing was decided before.
bool prop_begins_with_the_last_machine(group_history h, group_event e) {
  if (!event_valid(e)) return true;
  bool last = e.kind == EVENT_READY && e.rank < h.count && undecided(h) && !is_ready(h, e.rank)
      && ready_count(h) + 1 == h.count;
  return tells_to_begin(h, e) == last;
}

-- So it has begun only with as many machines ready as it has.
bool prop_begun_with_all_machines(group_history h) {
  if (!has_begun(h)) return true;
  return ready_count(h) == h.count;
}

-- It has begun just if it had, or is told to now. And it will not begin just if that was so, or it is told so now.
bool prop_what_is_decided_stays(group_history h, group_event e) {
  if (!event_valid(e)) return true;
  if (has_begun(and_then(h, e)) != (has_begun(h) || tells_to_begin(h, e))) return false;
  return will_not_begin(and_then(h, e)) == (will_not_begin(h) || tells_not_to_begin(h, e));
}

/-! ## What machines say, and when it is called off -/

-- A machine of the action says something for the first time.
bool says_first(group_history h, group_event e) {
  return e.kind == EVENT_SAID && e.rank < h.count && !has_said(h, e.rank);
}

-- What a machine says first is what is known of it, and nothing else is.
bool prop_what_is_said_is_known(group_history h, group_event e, uint32_t rank, enum said_what what) {
  if (!event_valid(e) || what > SAID_UNWANTED) return true;
  bool now = says_first(h, e) && e.rank == rank && e.what == what;
  return said(and_then(h, e), rank, what) == (said(h, rank, what) || now);
}

-- That a machine went, or whoever asked left, is known from then on.
bool prop_lost_and_left_are_known(group_history h, group_event e) {
  if (!event_valid(e)) return true;
  if (knows_lost(and_then(h, e)) != (knows_lost(h) || e.kind == EVENT_LOST)) return false;
  return knows_left(and_then(h, e)) == (knows_left(h) || e.kind == EVENT_LEFT);
}

-- It is told not to begin just if nothing was decided, and a machine goes, whoever asked leaves, or a machine says
-- something already: that can only be that it will not run there.
bool prop_called_off_for_a_reason(group_history h, group_event e) {
  if (!event_valid(e)) return true;
  bool reason = e.kind == EVENT_LOST || e.kind == EVENT_LEFT || says_first(h, e);
  return tells_not_to_begin(h, e) == (undecided(h) && reason);
}

-- It is told to stop, once, for the same, or if a machine says anything but that it succeeded.
bool prop_stopped_for_a_reason(group_history h, group_event e) {
  if (!event_valid(e)) return true;
  bool reason = e.kind == EVENT_LOST || e.kind == EVENT_LEFT
      || (says_first(h, e) && (!has_begun(h) || e.what != SAID_SUCCEEDED));
  if (tells_to_stop(h, e) != (!told_to_stop(h) && reason)) return false;
  return told_to_stop(and_then(h, e)) == (told_to_stop(h) || reason);
}

-- It is taken back from where it waits, once, if a machine goes, whoever asked leaves, or a machine says something
-- before it has begun.
bool prop_taken_back_for_a_reason(group_history h, group_event e) {
  if (!event_valid(e)) return true;
  bool reason = e.kind == EVENT_LOST || e.kind == EVENT_LEFT || (says_first(h, e) && !has_begun(h));
  if (takes_back(h, e) != (!taken_back(h) && reason)) return false;
  return taken_back(and_then(h, e)) == (taken_back(h) || reason);
}

/-! ## The answer -/

-- All have said something just if each machine has.
bool prop_all_have_said_means_each(group_history h, uint32_t rank) {
  if (all_have_said(h)) return rank >= h.count || has_said(h, rank);
  uint32_t silent = one_that_is_silent(h);
  return silent < h.count && !has_said(h, silent);
}

-- It is answered just when the last machine has said something, if it was not answered before, with the verdict.
bool prop_answered_when_all_have_said(group_history h, group_event e, enum answer_kind answer) {
  if (!event_valid(e) || answer > ANSWER_LOST) return true;
  bool due = !was_answered(h) && all_have_said(and_then(h, e)) && verdict_is(and_then(h, e), answer);
  return answers_with(h, e, answer) == due;
}

-- An answer is remembered, and so there is one at most.
bool prop_one_answer(group_history h, group_event e, enum answer_kind answer) {
  if (!event_valid(e) || answer > ANSWER_LOST) return true;
  if (answer_was(and_then(h, e), answer) != (answer_was(h, answer) || answers_with(h, e, answer))) return false;
  if (was_answered(h) && answers_with(h, e, answer)) return false;
  return !answer_was(h, answer) || was_answered(h);
}

-- The verdict is what the machines made of it just if it began, no machine went away, and none said that it did not run
-- there.
bool prop_the_result_only_if_it_ran_on_all(group_history h, uint32_t rank) {
  if (verdict_is(h, ANSWER_ALL)) return has_begun(h) && !knows_lost(h) && !said(h, rank, SAID_UNWANTED);
  if (!has_begun(h) || knows_lost(h)) return true;
  return said(h, one_that_was_unwanted(h), SAID_UNWANTED);
}

-- It is that nobody wants it just if it had not begun when whoever asked left. Else the client may ask again.
bool prop_nobody_only_if_they_left(group_history h) {
  if (verdict_is(h, ANSWER_NOBODY) != (!has_begun(h) && knows_left(h))) return false;
  return verdict_is(h, ANSWER_ALL) || verdict_is(h, ANSWER_NOBODY) || verdict_is(h, ANSWER_LOST);
}
