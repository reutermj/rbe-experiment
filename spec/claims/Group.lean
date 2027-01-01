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

namespace Pool.Group

/-! ## What the properties ask of the Lean code -/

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

/-- The history with one more event. -/
def and_then (h : group_history) (e : group_event) : group_history := { h with events := h.events.push e }

/-- Whether nothing has happened yet. -/
def has_no_events (h : group_history) : Bool := h.events.isEmpty

/-- What is so after a history. That the action was told to begin, or not to. Which machines are ready, and how many. Which have said
something, and what. That a machine went, or whoever asked left. That it was told to stop, and was taken back from where it waited.
That it was answered, and with what. That all machines have said something, which the answer waits for, and what the answer would be
then, its verdict. -/
def has_begun (h : group_history) : Bool := (stateOf h).began == some true
def will_not_begin (h : group_history) : Bool := (stateOf h).began == some false
def is_ready (h : group_history) (rank : UInt32) : Bool := (stateOf h).ready.contains rank.toNat
def ready_count (h : group_history) : UInt32 := (stateOf h).ready.length.toUInt32
def has_said (h : group_history) (rank : UInt32) : Bool := (stateOf h).said.any (·.1 == rank.toNat)
def said_that (h : group_history) (rank : UInt32) (what : said_what) : Bool := (stateOf h).said.contains (rank.toNat, .ofC what)
def knows_lost (h : group_history) : Bool := (stateOf h).lost
def knows_left (h : group_history) : Bool := (stateOf h).left
def told_to_stop (h : group_history) : Bool := (stateOf h).stopping
def was_taken_back (h : group_history) : Bool := (stateOf h).withdrawn
def was_answered (h : group_history) : Bool := (stateOf h).final.isSome
def was_answered_with (h : group_history) (answer : answer_kind) : Bool := (stateOf h).final == some (.ofC answer)
def has_heard_all (h : group_history) : Bool := (stateOf h).allSaid
def has_verdict (h : group_history) (answer : answer_kind) : Bool := (stateOf h).verdict == .ofC answer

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

end Pool.Group

open Pool.Group

/-! ## Machines that are ready, and when it begins -/

namespace Pool.Group

-- Whether an event is one that can come: its numbers have a name above. The properties are about such events, answers and things said
-- alone.
bool is_event(group_event e) {
  return e.kind <= EVENT_LEFT && e.what <= SAID_UNWANTED;
}

-- Whether nothing is decided yet: it has not begun, and was not told that it will not.
bool is_undecided(group_history h) {
  return !has_begun(h) && !will_not_begin(h);
}

end Pool.Group

-- At first nothing is decided, told or known. No machine is ready or has said anything: `rank` is any machine.
bool prop_nothing_is_known_of_an_action_on_machines_at_first(uint32_t count, uint32_t rank) {
  group_history h = { .count = count };
  if (!has_no_events(h) || !is_undecided(h) || told_to_stop(h) || was_taken_back(h)) return false;
  if (knows_lost(h) || knows_left(h) || was_answered(h)) return false;
  return ready_count(h) == 0 && !is_ready(h, rank) && !has_said(h, rank);
}

-- If a machine says that it is ready, and nothing is decided yet, it counts as ready from then on.
bool prop_a_machine_that_says_it_is_ready_is_known_to_be(group_history h, uint32_t rank) {
  if (rank >= h.count || !is_undecided(h)) return true;
  group_event e = { .kind = EVENT_READY, .rank = rank };
  return is_ready(and_then(h, e), rank);
}

-- No machine becomes ready in another way: not by what another says, nor once it is decided.
bool prop_a_machine_is_ready_only_if_it_says_so(group_history h, group_event e, uint32_t rank) {
  if (!is_event(e)) return true;
  if (!is_ready(and_then(h, e), rank) || is_ready(h, rank)) return true;
  return e.kind == EVENT_READY && e.rank == rank && rank < h.count && is_undecided(h);
}

-- A machine that is ready stays so.
bool prop_a_machine_that_is_ready_stays_ready(group_history h, group_event e, uint32_t rank) {
  if (!is_event(e) || !is_ready(h, rank)) return true;
  return is_ready(and_then(h, e), rank);
}

namespace Pool.Group

-- Whether an event makes a machine ready that was not: one of the action's machines says so, and nothing is decided yet.
bool makes_ready(group_history h, group_event e) {
  return e.kind == EVENT_READY && e.rank < h.count && is_undecided(h) && !is_ready(h, e.rank);
}

end Pool.Group

-- The number of machines that are ready goes up by one with each that becomes so, and changes with nothing else.
bool prop_machines_that_are_ready_are_counted(group_history h, group_event e) {
  if (!is_event(e)) return true;
  return ready_count(and_then(h, e)) == ready_count(h) + (makes_ready(h, e) ? 1 : 0);
}

-- It is told to begin by the event that makes its last machine ready, and by no other.
--
-- Why: our choice. The processes of such an action wait for one another, so one that began alone would hold its machine for nothing.
bool prop_an_action_on_machines_begins_with_the_last_that_is_ready(group_history h, group_event e) {
  if (!is_event(e)) return true;
  return tells_to_begin(h, e) == (makes_ready(h, e) && ready_count(h) + 1 == h.count);
}

-- So if it has begun, every one of its machines is ready. `rank` is any machine.
bool prop_an_action_on_machines_that_has_begun_has_all_of_them_ready(group_history h, uint32_t rank) {
  if (!has_begun(h)) return true;
  return ready_count(h) == h.count && (rank >= h.count || is_ready(h, rank));
}

-- It has begun from when it is told to, and that does not change any more. Nothing else makes it so.
bool prop_an_action_on_machines_has_begun_from_when_it_is_told_to(group_history h, group_event e) {
  if (!is_event(e)) return true;
  return has_begun(and_then(h, e)) == (has_begun(h) || tells_to_begin(h, e));
}

-- The same if it is told not to begin: it will not from then on.
bool prop_an_action_on_machines_will_not_begin_from_when_it_is_told_not_to(group_history h, group_event e) {
  if (!is_event(e)) return true;
  return will_not_begin(and_then(h, e)) == (will_not_begin(h) || tells_not_to_begin(h, e));
}

/-! ## What machines say, and when it is called off -/

namespace Pool.Group

-- Whether a machine of the action says something for the first time.
bool says_first(group_history h, group_event e) {
  return e.kind == EVENT_SAID && e.rank < h.count && !has_said(h, e.rank);
}

end Pool.Group

-- What a machine says first is what is known of it from then on, and nothing else is. What it says after that is ignored. `rank` is any
-- machine, and `what` any of the three things that it may say.
bool prop_what_a_machine_says_first_is_known(group_history h, group_event e, uint32_t rank, enum said_what what) {
  if (!is_event(e) || what > SAID_UNWANTED) return true;
  bool now = says_first(h, e) && e.rank == rank && e.what == what;
  return said_that(and_then(h, e), rank, what) == (said_that(h, rank, what) || now);
}

-- If a machine has said something, it is one of the three things. If it has not, none of them is known of it.
bool prop_what_a_machine_says_is_one_of_three(group_history h, uint32_t rank) {
  bool one = said_that(h, rank, SAID_SUCCEEDED) || said_that(h, rank, SAID_FAILED) || said_that(h, rank, SAID_UNWANTED);
  return has_said(h, rank) == one;
}

-- Once one of its machines goes away, that is known from then on.
bool prop_that_a_machine_of_an_action_went_is_known(group_history h, group_event e) {
  if (!is_event(e)) return true;
  return knows_lost(and_then(h, e)) == (knows_lost(h) || e.kind == EVENT_LOST);
}

-- Once whoever asked leaves, that is known from then on.
bool prop_that_whoever_asked_for_an_action_on_machines_left_is_known(group_history h, group_event e) {
  if (!is_event(e)) return true;
  return knows_left(and_then(h, e)) == (knows_left(h) || e.kind == EVENT_LEFT);
}

namespace Pool.Group

-- Whether an event calls the action off, so that it cannot run on all its machines any more, or nobody wants it. One of these happens:
-- 1. One of its machines goes away.
-- 2. Whoever asked leaves.
-- 3. A machine says something before the action has begun. That can only be that it will not run there.
bool calls_off(group_history h, group_event e) {
  return e.kind == EVENT_LOST || e.kind == EVENT_LEFT || (says_first(h, e) && !has_begun(h));
}

end Pool.Group

-- It is told not to begin by an event that calls it off while nothing is decided, and by no other.
bool prop_an_action_on_machines_is_called_off_for_a_reason(group_history h, group_event e) {
  if (!is_event(e)) return true;
  return tells_not_to_begin(h, e) == (is_undecided(h) && calls_off(h, e));
}

-- It is told to stop by the first event that calls it off, or with which a machine says anything but that it succeeded. No other event
-- tells it to, so it is told once at most.
--
-- Why: our choice. What is left of the action cannot change that it failed, and its machines are wanted by others.
bool prop_an_action_on_machines_is_stopped_for_a_reason(group_history h, group_event e) {
  if (!is_event(e)) return true;
  bool fails = says_first(h, e) && e.what != SAID_SUCCEEDED;
  return tells_to_stop(h, e) == (!told_to_stop(h) && (calls_off(h, e) || fails));
}

-- That it was told to stop is known from then on.
bool prop_that_an_action_on_machines_was_told_to_stop_is_known(group_history h, group_event e) {
  if (!is_event(e)) return true;
  return told_to_stop(and_then(h, e)) == (told_to_stop(h) || tells_to_stop(h, e));
}

-- It is taken back from where it waits for machines by the first event that calls it off, and by no other.
bool prop_an_action_on_machines_is_taken_back_for_a_reason(group_history h, group_event e) {
  if (!is_event(e)) return true;
  return takes_back(h, e) == (!was_taken_back(h) && calls_off(h, e));
}

-- That it was taken back is known from then on.
bool prop_that_an_action_on_machines_was_taken_back_is_known(group_history h, group_event e) {
  if (!is_event(e)) return true;
  return was_taken_back(and_then(h, e)) == (was_taken_back(h) || takes_back(h, e));
}

-- One event tells nothing twice. An event may tell to begin, not to begin, to stop, to take back, and an answer. It has told as many
-- things as it has told different ones of these.
bool prop_an_event_tells_an_action_on_machines_nothing_twice(group_history h, group_event e) {
  if (!is_event(e)) return true;
  bool answers = answers_with(h, e, ANSWER_ALL) || answers_with(h, e, ANSWER_NOBODY) || answers_with(h, e, ANSWER_LOST);
  uint32_t kinds = (tells_to_begin(h, e) ? 1 : 0) + (tells_not_to_begin(h, e) ? 1 : 0) + (tells_to_stop(h, e) ? 1 : 0)
      + (takes_back(h, e) ? 1 : 0) + (answers ? 1 : 0);
  return told_count(h, e) == kinds;
}

-- So after a machine went or whoever asked left, the action was told to stop, was taken back, and it is decided whether it begins: it has
-- begun before, or it will not.
bool prop_an_action_on_machines_is_called_off_if_one_went_or_whoever_asked_left(group_history h) {
  if (!knows_lost(h) && !knows_left(h)) return true;
  return told_to_stop(h) && was_taken_back(h) && !is_undecided(h);
}

/-! ## The verdict: what the answer would be -/

-- If the action began, no machine went away, and none said that it did not run there, the verdict is what the machines made of it. If one
-- of these is not so, it is not.
--
-- `rank` is any machine, for "none said so". `one_that_was_unwanted` is how "there is a machine that said so" is written: if the verdict
-- is another, and the other two are so, this machine is one that said it.
bool prop_the_verdict_on_an_action_is_its_result_if_it_ran_on_all_machines(group_history h, uint32_t rank) {
  if (has_verdict(h, ANSWER_ALL)) return has_begun(h) && !knows_lost(h) && !said_that(h, rank, SAID_UNWANTED);
  if (!has_begun(h) || knows_lost(h)) return true;
  return said_that(h, one_that_was_unwanted(h), SAID_UNWANTED);
}

-- If whoever asked left before it began, the verdict is that nobody wants it. If not, it is another.
bool prop_the_verdict_on_an_action_is_nobody_if_whoever_asked_left_before_it_began(group_history h) {
  return has_verdict(h, ANSWER_NOBODY) == (!has_begun(h) && knows_left(h));
}

-- The verdict is always one of the three. So if it is neither of the two above, the client may ask again.
bool prop_the_verdict_on_an_action_is_one_of_three(group_history h) {
  return has_verdict(h, ANSWER_ALL) || has_verdict(h, ANSWER_NOBODY) || has_verdict(h, ANSWER_LOST);
}

/-! ## The answer -/

-- If all have said something, each machine has: `rank` is any. If not, there is a machine that has not: `one_that_is_silent` is one.
bool prop_all_machines_have_said_something_if_each_has(group_history h, uint32_t rank) {
  if (has_heard_all(h)) return rank >= h.count || has_said(h, rank);
  uint32_t silent = one_that_is_silent(h);
  return silent < h.count && !has_said(h, silent);
}

-- The event with which the last machine has said something gives the answer, if there was none before. The answer is the verdict that there
-- is then. No other event gives one.
bool prop_an_action_on_machines_is_answered_when_all_have_said(group_history h, group_event e, enum answer_kind answer) {
  if (!is_event(e) || answer > ANSWER_LOST) return true;
  bool due = !was_answered(h) && has_heard_all(and_then(h, e)) && has_verdict(and_then(h, e), answer);
  return answers_with(h, e, answer) == due;
}

-- What it was answered with is known from then on.
bool prop_the_answer_of_an_action_on_machines_is_known(group_history h, group_event e, enum answer_kind answer) {
  if (!is_event(e) || answer > ANSWER_LOST) return true;
  return was_answered_with(and_then(h, e), answer) == (was_answered_with(h, answer) || answers_with(h, e, answer));
}

-- An action that was answered is not answered again.
bool prop_an_action_on_machines_is_answered_once(group_history h, group_event e, enum answer_kind answer) {
  if (!is_event(e) || answer > ANSWER_LOST || !was_answered(h)) return true;
  return !answers_with(h, e, answer);
}

-- If it was answered, that was with one of the three answers. If it was not, it was with none of them.
bool prop_an_action_on_machines_is_answered_with_one_of_three(group_history h) {
  return was_answered(h) == (was_answered_with(h, ANSWER_ALL) || was_answered_with(h, ANSWER_NOBODY) || was_answered_with(h, ANSWER_LOST));
}

-- So, once anything has happened: if every machine has said something, the action has its answer, and if one has not, it has none yet.
--
-- Why: an answer does not wait longer than it has to, and nothing of the action runs any more when it is given.
bool prop_an_action_on_machines_has_its_answer_once_all_have_said(group_history h) {
  if (has_no_events(h)) return true;
  return was_answered(h) == has_heard_all(h);
}

-- So if its answer is what the machines made of it, it began, and each machine said how it ended there. `rank` is any machine.
bool prop_an_action_that_has_a_result_ran_on_all_machines(group_history h, uint32_t rank) {
  if (!was_answered_with(h, ANSWER_ALL) || rank >= h.count) return true;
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
