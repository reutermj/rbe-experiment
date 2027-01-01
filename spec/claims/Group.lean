module

public import CStyle
public import spec.claims.Pool.Group

/-! What is proved of one action on its machines: `Pool.Group` in `spec.claims.Pool.Group`, which says when the action begins on its
machines, when it is stopped, and when it has its answer. Each property holds for every argument: the first lines say when it is about
them.

A history is what happened to the action so far, on `count` machines, whose ranks are the numbers below that. The properties say what
is so at first, what one more event does after any history, and what is so after any history for that.

What is asked of the Lean code is in the functions of the next section: a property that calls `has_begun(h)` is about whatever that
function says. They are one line each, and say what the state after a history has, or what one more event had done.

Not proved: that `impl.Pool` takes each step with a lock and does what the effects say, which `impl.Driver` is for and
`spec/tested/Pool.md` tests; that the events are true, such as that `lost` comes for each machine that goes; and that a machine which
is told to begin runs the action, and one that is told to stop ends it. -/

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

-- A `lean struct` is one of Lean's, which may have an array of any length: here the events, the oldest first.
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

/-- Whether nothing has happened yet. -/
def nothing_happened (h : group_history) : Bool := h.events.isEmpty

/-- What is so after a history: that it was told to begin, or not to, which machines are ready and how many, which have said something and
what, that a machine went or whoever asked left, that it was told to stop and taken back, and that it was answered, and with what.
`all_have_said` and `verdict_is` are what the answer waits for and what it would be, which the sections on the verdict and on the answer are
about. -/
def has_begun (h : group_history) : Bool := (stateOf h).began == some true
def will_not_begin (h : group_history) : Bool := (stateOf h).began == some false
def is_ready (h : group_history) (rank : UInt32) : Bool := (stateOf h).ready.contains rank.toNat
def ready_count (h : group_history) : UInt32 := (stateOf h).ready.length.toUInt32
def has_said (h : group_history) (rank : UInt32) : Bool := (stateOf h).said.any (·.1 == rank.toNat)
def said_that (h : group_history) (rank : UInt32) (what : said_what) : Bool := (stateOf h).said.contains (rank.toNat, .ofC what)
def knows_lost (h : group_history) : Bool := (stateOf h).lost
def knows_left (h : group_history) : Bool := (stateOf h).left
def told_to_stop (h : group_history) : Bool := (stateOf h).stopping
def taken_back (h : group_history) : Bool := (stateOf h).withdrawn
def was_answered (h : group_history) : Bool := (stateOf h).final.isSome
def answer_was (h : group_history) (answer : answer_kind) : Bool := (stateOf h).final == some (.ofC answer)
def all_have_said (h : group_history) : Bool := (stateOf h).allSaid
def verdict_is (h : group_history) (answer : answer_kind) : Bool := (stateOf h).verdict == .ofC answer

/-- What one more event has done: each is one thing that is told to somebody, and `told_count` is how many things were. -/
def told_count (h : group_history) (e : group_event) : UInt32 := (effectsOf h e).length.toUInt32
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

-- At first nothing is decided, told or known, and no machine is ready or has said anything.
bool prop_nothing_has_happened_at_first(uint32_t count, uint32_t rank) {
  group_history h = { .count = count };
  if (!nothing_happened(h) || !undecided(h) || told_to_stop(h) || taken_back(h)) return false;
  if (knows_lost(h) || knows_left(h) || was_answered(h)) return false;
  return ready_count(h) == 0 && !is_ready(h, rank) && !has_said(h, rank);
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

-- A machine that is ready stays so.
bool prop_ready_stays(group_history h, group_event e, uint32_t rank) {
  if (!event_valid(e) || !is_ready(h, rank)) return true;
  return is_ready(and_then(h, e), rank);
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

-- So it has begun only with every one of its machines ready.
bool prop_begun_with_all_machines(group_history h, uint32_t rank) {
  if (!has_begun(h)) return true;
  return ready_count(h) == h.count && (rank >= h.count || is_ready(h, rank));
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
  return said_that(and_then(h, e), rank, what) == (said_that(h, rank, what) || now);
}

-- A machine has said something just if it said one of the three things.
bool prop_said_is_one_of_three(group_history h, uint32_t rank) {
  bool one = said_that(h, rank, SAID_SUCCEEDED) || said_that(h, rank, SAID_FAILED) || said_that(h, rank, SAID_UNWANTED);
  return has_said(h, rank) == one;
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

-- It is told to stop, if it was not before, when a machine goes, whoever asked leaves, a machine says something before it has
-- begun, or a machine says anything but that it succeeded.
bool prop_stopped_for_a_reason(group_history h, group_event e) {
  if (!event_valid(e)) return true;
  bool reason = e.kind == EVENT_LOST || e.kind == EVENT_LEFT
      || (says_first(h, e) && (!has_begun(h) || e.what != SAID_SUCCEEDED));
  if (tells_to_stop(h, e) != (!told_to_stop(h) && reason)) return false;
  return told_to_stop(and_then(h, e)) == (told_to_stop(h) || reason);
}

-- It is taken back from where it waits, if it was not before, when a machine goes, whoever asked leaves, or a machine says
-- something before it has begun.
bool prop_taken_back_for_a_reason(group_history h, group_event e) {
  if (!event_valid(e)) return true;
  bool reason = e.kind == EVENT_LOST || e.kind == EVENT_LEFT || (says_first(h, e) && !has_begun(h));
  if (takes_back(h, e) != (!taken_back(h) && reason)) return false;
  return taken_back(and_then(h, e)) == (taken_back(h) || reason);
}

-- Each thing is told once: an event has told as many things as there are kinds of them that it told.
bool prop_each_thing_is_told_once(group_history h, group_event e) {
  if (!event_valid(e)) return true;
  bool answers = answers_with(h, e, ANSWER_ALL) || answers_with(h, e, ANSWER_NOBODY) || answers_with(h, e, ANSWER_LOST);
  uint32_t kinds = (tells_to_begin(h, e) ? 1 : 0) + (tells_not_to_begin(h, e) ? 1 : 0) + (tells_to_stop(h, e) ? 1 : 0)
      + (takes_back(h, e) ? 1 : 0) + (answers ? 1 : 0);
  return told_count(h, e) == kinds;
}

-- Once a machine went or whoever asked left, it was told to stop, was taken back, and has begun or will not.
bool prop_lost_or_left_calls_it_off(group_history h) {
  if (!knows_lost(h) && !knows_left(h)) return true;
  return told_to_stop(h) && taken_back(h) && !undecided(h);
}

/-! ## The verdict: what the answer would be -/

-- The verdict is what the machines made of it just if it began, no machine went away, and none said that it did not run
-- there. `one_that_was_unwanted` is how "there is a machine that said so" is written: the property says that it is one.
bool prop_the_verdict_is_the_result_just_if_it_ran_on_all(group_history h, uint32_t rank) {
  if (verdict_is(h, ANSWER_ALL)) return has_begun(h) && !knows_lost(h) && !said_that(h, rank, SAID_UNWANTED);
  if (!has_begun(h) || knows_lost(h)) return true;
  return said_that(h, one_that_was_unwanted(h), SAID_UNWANTED);
}

-- It is that nobody wants it just if it had not begun when whoever asked left. Else the client may ask again: it is always
-- one of the three.
bool prop_the_verdict_is_nobody_just_if_they_left_before_it_began(group_history h) {
  if (verdict_is(h, ANSWER_NOBODY) != (!has_begun(h) && knows_left(h))) return false;
  return verdict_is(h, ANSWER_ALL) || verdict_is(h, ANSWER_NOBODY) || verdict_is(h, ANSWER_LOST);
}

/-! ## The answer -/

-- All have said something just if each machine has. `one_that_is_silent` is how "there is a machine that has not" is written.
bool prop_all_have_said_means_each(group_history h, uint32_t rank) {
  if (all_have_said(h)) return rank >= h.count || has_said(h, rank);
  uint32_t silent = one_that_is_silent(h);
  return silent < h.count && !has_said(h, silent);
}

-- An event answers just when with it the last machine has said something, if it was not answered before, and with the verdict
-- that there is then.
bool prop_answered_when_all_have_said(group_history h, group_event e, enum answer_kind answer) {
  if (!event_valid(e) || answer > ANSWER_LOST) return true;
  bool due = !was_answered(h) && all_have_said(and_then(h, e)) && verdict_is(and_then(h, e), answer);
  return answers_with(h, e, answer) == due;
}

-- An answer is remembered, and one that was answered is not answered again. It was answered just if with one of the three.
bool prop_an_action_is_answered_once_and_that_is_remembered(group_history h, group_event e, enum answer_kind answer) {
  if (!event_valid(e) || answer > ANSWER_LOST) return true;
  if (answer_was(and_then(h, e), answer) != (answer_was(h, answer) || answers_with(h, e, answer))) return false;
  if (was_answered(h) && answers_with(h, e, answer)) return false;
  return was_answered(h) == (answer_was(h, ANSWER_ALL) || answer_was(h, ANSWER_NOBODY) || answer_was(h, ANSWER_LOST));
}

-- So, once anything has happened, it has its answer just when every machine has said something: nothing of it runs any more
-- then, and it does not wait once they have.
bool prop_answered_just_when_all_have_said(group_history h) {
  if (nothing_happened(h)) return true;
  return was_answered(h) == all_have_said(h);
}

-- And its answer is what the machines made of it only if it began, and each machine said how it ended there.
bool prop_a_result_means_it_ran_on_all(group_history h, uint32_t rank) {
  if (!answer_was(h, ANSWER_ALL) || rank >= h.count) return true;
  return has_begun(h) && (said_that(h, rank, SAID_SUCCEEDED) || said_that(h, rank, SAID_FAILED));
}

/-! ## Examples -/

-- On two machines it begins with the second that is ready, and is answered with the second that says it succeeded.
bool witness_it_runs_on_two_machines(void) {
  group_history h = { .count = 2 };
  group_event ready0 = { .kind = EVENT_READY, .rank = 0 };
  group_event ready1 = { .kind = EVENT_READY, .rank = 1 };
  group_event done0 = { .kind = EVENT_SAID, .rank = 0, .what = SAID_SUCCEEDED };
  group_event done1 = { .kind = EVENT_SAID, .rank = 1, .what = SAID_SUCCEEDED };
  if (tells_to_begin(h, ready0) || !tells_to_begin(and_then(h, ready0), ready1)) return false;
  h = and_then(and_then(h, ready0), ready1);
  if (!has_begun(h) || told_count(h, done0) != 0 || was_answered(and_then(h, done0))) return false;
  h = and_then(h, done0);
  return answers_with(h, done1, ANSWER_ALL) && told_count(h, done1) == 1 && !told_to_stop(and_then(h, done1));
}

-- If it fails on one machine, the other is told to stop, and the answer waits for it. The answer is still what the machines made
-- of it: `spec.claims.Combine` says that this is a failure.
bool witness_a_failure_stops_the_other(void) {
  group_history h = { .count = 2 };
  group_event ready0 = { .kind = EVENT_READY, .rank = 0 };
  group_event ready1 = { .kind = EVENT_READY, .rank = 1 };
  group_event failed0 = { .kind = EVENT_SAID, .rank = 0, .what = SAID_FAILED };
  group_event failed1 = { .kind = EVENT_SAID, .rank = 1, .what = SAID_FAILED };
  h = and_then(and_then(h, ready0), ready1);
  if (!tells_to_stop(h, failed0) || takes_back(h, failed0) || was_answered(and_then(h, failed0))) return false;
  h = and_then(h, failed0);
  return answers_with(h, failed1, ANSWER_ALL) && !tells_to_stop(h, failed1);
}

-- A machine that goes before it has begun calls it off: it is told not to begin and to stop, and is taken back, which is three
-- things. Once the machines have said that it did not run, the client may ask again.
bool witness_a_lost_machine_calls_it_off(void) {
  group_history h = { .count = 2 };
  group_event ready0 = { .kind = EVENT_READY, .rank = 0 };
  group_event lost = { .kind = EVENT_LOST };
  group_event unwanted0 = { .kind = EVENT_SAID, .rank = 0, .what = SAID_UNWANTED };
  group_event unwanted1 = { .kind = EVENT_SAID, .rank = 1, .what = SAID_UNWANTED };
  h = and_then(h, ready0);
  if (!tells_not_to_begin(h, lost) || !tells_to_stop(h, lost) || !takes_back(h, lost) || told_count(h, lost) != 3) return false;
  h = and_then(and_then(h, lost), unwanted0);
  return will_not_begin(h) && answers_with(h, unwanted1, ANSWER_LOST);
}
