module

public import CStyle
public import spec.claims.Progress.Rules

/-! What is proved of what whoever asked for an action is told before the answer: `Progress` in `spec.claims.Progress.Rules`, which
says when a client is told that its action waits, and that it runs. Each property holds for every argument: the first lines say
when it is about them.

A history is what happened to one call so far. The properties say what is so at first, what one more event does after any history,
and what is so after any history for that.

What is asked of the Lean code is in the functions of the next section: a property that calls `told_stage(h)` is about whatever
that function says. They are one line each.

What a client can rely on, of these: it is told a stage only if the queue said so, each stage once at most and never an earlier one
after a later, at most two in all, and nothing once its answer is there or it has left. Whether it is told that its action waits
is open: a stage that went by before the client could be sent anything is left out. Bazel does nothing with that stage, and shows
an action as running once it is told so (`ExecutingStatusReporter` in remote/RemoteSpawnRunner.java).

Not proved, as it is about threads and sockets:

- That `impl.Execution` takes each step with a lock (`impl.Driver`), that the connection's thread is woken to look when something
  was heard, and that `impl.Grpc` sends what a `look` tells, in that order, before the answer, which is the last message and the
  only one that is done. The answer is made as before, and nothing here is
  about it.
- That the events are true. `impl.Pool` has whoever asked hear that their action waits when the step in which it arrived says that
  it was let in (`who_arrives_hears_that_it_waits_unless_answered` in `spec.claims.Claims`), and one for several machines when
  it was let in to wait for them, which `impl.Pool` says with its lock held and no theorem is about; and that it runs when a line
  is told to run it (`lines_run_what_they_were_given` there, and `Progress.onTaken`), and one for several machines when the
  machines are told to begin (`prop_begins_with_the_last_machine` in `spec.claims.Group`). `answered` comes when the answer is
  made, and `left` when the client gives the call up or its connection ends.
- That a client decodes the messages to what was encoded: `impl.ExecutionMessages` has tests alone.

`spec/tested/Progress.md` says what tests check of these. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

-- How far an action is said to be: nothing was said, it waits, or it runs. A later one has the larger number.
enum stage_told { STAGE_NONE, STAGE_QUEUED, STAGE_EXECUTING };

-- The queue says how far the action is, the answer is there, whoever asked has left, or the client can be sent something now.
enum progress_kind { PROGRESS_HEARD, PROGRESS_ANSWERED, PROGRESS_LEFT, PROGRESS_LOOK };

-- `stage` is what the queue says, for the first kind.
typedef struct {
  enum progress_kind kind;
  enum stage_told stage;
} progress_event;

-- A `lean struct` is one of Lean's, which may have an array of any length: here the events, the oldest first.
typedef lean struct {
  progress_event events[];
} progress_history;

/-! ## What the properties ask of the Lean code -/

namespace Progress

def Event.ofC (e : progress_event) : Event :=
  if e.kind == PROGRESS_HEARD then .heard (if e.stage == STAGE_QUEUED then .queued else .executing)
  else if e.kind == PROGRESS_ANSWERED then .answered else if e.kind == PROGRESS_LEFT then .left else .look

/-- A stage, or none, as its number. -/
def toC (stage : Option Stage) : stage_told := (rank stage).toUInt32

/-- The state after a history, and all that the client was told. -/
def stateOf (h : progress_history) : State := (after (h.events.toList.map .ofC)).1
def toldOf (h : progress_history) : List Stage := (after (h.events.toList.map .ofC)).2

end Progress

open Progress

/-- The history with one more event. -/
def with_event (h : progress_history) (e : progress_event) : progress_history := { h with events := h.events.push e }

/-- Whether nothing has happened yet. -/
def nothing_yet (h : progress_history) : Bool := h.events.isEmpty

/-- What is so after a history: the furthest stage that the queue said, the furthest that the client was told, how many times it
was told one, and whether it is over. -/
def heard_stage (h : progress_history) : stage_told := toC (stateOf h).heard
def told_stage (h : progress_history) : stage_told := toC (stateOf h).told
def times_told (h : progress_history) : UInt32 := (toldOf h).length.toUInt32
def is_over (h : progress_history) : Bool := (stateOf h).over

/-- What the client is told with one more event: a stage, or `STAGE_NONE` for nothing. -/
def tells_stage (h : progress_history) (e : progress_event) : stage_told := toC ((stateOf h).step (.ofC e)).2

/-- What whoever asked hears when their action has arrived in the queue, given whether it was let in, when a line is told to run
it, and when the machines of an action for several are told to begin, or not to: a stage, or `STAGE_NONE` for nothing. -/
def heard_on_arrival (let_in : Bool) : stage_told := toC (onArrival let_in)
def heard_on_taking : stage_told := toC (some onTaken)
def heard_on_begin (go : Bool) : stage_told := toC (onBegin go)

/-! ## What is heard, and when it is over -/

-- The numbers are ones that have a name above, and what the queue says is a stage. The properties are about such events alone.
bool progress_valid(progress_event e) {
  return e.kind <= PROGRESS_LOOK && (e.kind != PROGRESS_HEARD || e.stage == STAGE_QUEUED || e.stage == STAGE_EXECUTING);
}

-- At first nothing was heard or told, and it is not over.
bool prop_nothing_is_heard_or_told_at_first(void) {
  progress_history h = {};
  if (!nothing_yet(h) || is_over(h)) return false;
  return heard_stage(h) == STAGE_NONE && told_stage(h) == STAGE_NONE && times_told(h) == 0;
}

-- The furthest stage that the queue said is known, and nothing else changes it: an action that is said to wait after it ran is
-- still one that ran. Once it is over nobody is told of it, and it is open what is kept.
bool prop_the_furthest_stage_heard_is_known(progress_history h, progress_event e) {
  if (!progress_valid(e) || is_over(h)) return true;
  bool further = e.kind == PROGRESS_HEARD && e.stage > heard_stage(h);
  return heard_stage(with_event(h, e)) == (further ? e.stage : heard_stage(h));
}

-- It is over from when the answer is there or whoever asked has left, and not before.
bool prop_it_is_over_once_answered_or_left(progress_history h, progress_event e) {
  if (!progress_valid(e)) return true;
  return is_over(with_event(h, e)) == (is_over(h) || e.kind == PROGRESS_ANSWERED || e.kind == PROGRESS_LEFT);
}

/-! ## What the client is told -/

-- The client is told a stage just when it can be sent something, it is not over, and the queue said a later stage than the
-- client was told: then that one.
bool prop_a_look_tells_the_furthest_stage_if_it_is_new(progress_history h, progress_event e) {
  if (!progress_valid(e)) return true;
  bool news = e.kind == PROGRESS_LOOK && !is_over(h) && heard_stage(h) > told_stage(h);
  return tells_stage(h, e) == (news ? heard_stage(h) : STAGE_NONE);
}

-- What it is told is the furthest that it was told from then on, and is counted.
bool prop_what_is_told_is_known(progress_history h, progress_event e) {
  if (!progress_valid(e)) return true;
  bool told = tells_stage(h, e) != STAGE_NONE;
  if (times_told(with_event(h, e)) != times_told(h) + (told ? 1 : 0)) return false;
  return told_stage(with_event(h, e)) == (told ? tells_stage(h, e) : told_stage(h));
}

-- So a client is told no stage twice, and none after a later one.
bool prop_stages_are_told_in_order(progress_history h, progress_event e) {
  if (!progress_valid(e) || tells_stage(h, e) == STAGE_NONE) return true;
  return tells_stage(h, e) > told_stage(h);
}

-- And nothing once it is over, nor by the event with which it is.
bool prop_nothing_is_told_once_it_is_over(progress_history h, progress_event e) {
  if (!progress_valid(e) || !is_over(with_event(h, e))) return true;
  return tells_stage(h, e) == STAGE_NONE;
}

-- After any history, the client was told only what the queue said: that its action runs only if a worker began with it.
bool prop_only_what_was_heard_is_told(progress_history h) {
  return told_stage(h) <= heard_stage(h);
}

-- And it was told something twice at most: once for each stage that it was told of, up to the furthest.
bool prop_a_client_is_told_twice_at_most(progress_history h) {
  return times_told(h) <= told_stage(h) && told_stage(h) <= STAGE_EXECUTING;
}

-- A look that tells something is one of an action that is heard of and not over: so the properties above are about real cases.
bool witness_a_client_is_told_that_its_action_runs(void) {
  progress_event waits = { .kind = PROGRESS_HEARD, .stage = STAGE_QUEUED };
  progress_event runs = { .kind = PROGRESS_HEARD, .stage = STAGE_EXECUTING };
  progress_event look = { .kind = PROGRESS_LOOK };
  progress_event answered = { .kind = PROGRESS_ANSWERED };
  progress_history h = {};
  h = with_event(h, waits);
  if (tells_stage(h, look) != STAGE_QUEUED) return false;
  h = with_event(with_event(h, look), runs);
  if (tells_stage(h, look) != STAGE_EXECUTING || tells_stage(with_event(h, look), look) != STAGE_NONE) return false;
  if (tells_stage(with_event(h, answered), look) != STAGE_NONE) return false;
  return progress_valid(waits) && progress_valid(look) && progress_valid(answered);
}

/-! ## What the queue is heard to say -/

-- Whoever asked hears that their action waits just if it was let in.
bool prop_who_is_let_in_hears_that_it_waits(bool let_in) {
  return heard_on_arrival(let_in) == (let_in ? STAGE_QUEUED : STAGE_NONE);
}

-- Whoever asked hears that their action runs when a line is told to run it.
bool prop_an_action_that_a_line_takes_is_heard_to_run(void) {
  return heard_on_taking() == STAGE_EXECUTING;
}

-- Whoever asked for an action on several machines hears that it runs just if the machines are told to begin.
bool prop_machines_that_begin_are_heard_to_run(bool go) {
  return heard_on_begin(go) == (go ? STAGE_EXECUTING : STAGE_NONE);
}
