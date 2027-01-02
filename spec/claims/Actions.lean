module

public import CStyle
public import spec.claims.Queued
public import spec.claims.Refused
public import spec.claims.Statuses

/-! What is proved of an action from when it comes to a platform until it is answered: it is always somewhere, in one place alone, it gets
one answer, which goes to whoever asked for it, and there is a reason for each answer that it gets. `spec.claims.Queued` says what the steps
are that this is about, and what is not proved of how the server takes them.

What an answer says is not here: `spec.claims.Refused`, `spec.claims.Statuses` and `spec.claims.Lost` have the status of each, and
`spec.claims.WhyNoWorker` the words in which a client reads some. Who may wait is in `spec.claims.Admitted`, and when names are too many in
`spec.claims.Lines`. What whoever asked is told before the answer is in `spec.claims.Progress`, and here only that it hears that its action
waits.

An action on several machines is an action here on each of them: `spec.claims.Group` and `spec.claims.Combine` put these together.

Not proved:

- That an action is answered in the end. That takes more than these steps have: each action that runs ends, workers are not lost all the
  time, a line that is woken looks again and a worker has as many lines as it can have actions, and `expire` is taken every now and then,
  with a clock that goes on. For one on several machines its machines have to come together too, and begin. The steps here may be any,
  also none of these for ever, and say nothing of time. `spec.claims.Schedule` says for what an action waits, and argues in words that
  this comes to an end, which is no property there either.

There is no example here that is run, as the build cannot run one: `spec.claims.Queued` says why, and which tests have such states. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

/-- Whoever asks for an action: here, a number. What they want: the devices that the action asks for, and what it says of a key. -/
abbrev caller := Nat
abbrev action_wanted := Platform.Wanted

/-- All actions that came, with who asked for each and what they wanted. All answers, with the action and who each went to. The latest comes
first in both. -/
abbrev all_that_came := List (Nat × Nat × Platform.Wanted)
abbrev all_answers := List (Nat × Nat × Execution.Performed)

namespace Actions

/-! ## What the properties ask of the Lean code -/

/-- The step in which an action comes. `left` is whether whoever asked has left by then. The number that the action gets in it, and whether
whoever asked hears then that it waits, or nothing. -/
def coming (c : caller) (wanted : action_wanted) (left : Bool) : pool_step := .arrive c wanted left
def id_given (s : pool_steps) (c : caller) (wanted : action_wanted) (left : Bool) : action_id :=
  ((Queued.state_after s).arriveAndHear c wanted left).1.1
def hears_that_it_waits (s : pool_steps) (c : caller) (wanted : action_wanted) (left : Bool) : Bool :=
  ((Queued.state_after s).arriveAndHear c wanted left).1.2 == some .queued
def hears_nothing (s : pool_steps) (c : caller) (wanted : action_wanted) (left : Bool) : Bool :=
  ((Queued.state_after s).arriveAndHear c wanted left).1.2.isNone

/-- The actions that came in some steps, and those with one more. Whether that one came, and how many came with its number. -/
def what_came (s : pool_steps) : all_that_came := (Pool.Steps.after s).arrived
def with_another (all : all_that_came) (a : action_id) (c : caller) (wanted : action_wanted) : all_that_came := (a, c, wanted) :: all
def has_come (s : pool_steps) (a : action_id) (c : caller) (wanted : action_wanted) : Bool := (what_came s).contains (a, c, wanted)
def times_came (s : pool_steps) (a : action_id) : how_many := (what_came s).countP (·.1 == a)

/-- The answers that were given in some steps, and those with one more. Whether that one was given, whether an action has one, and how many
it has. -/
def what_was_answered (s : pool_steps) : all_answers := (Pool.Steps.after s).answers
def with_answer (all : all_answers) (a : action_id) (c : caller) (p : action_answer) : all_answers := (a, c, p) :: all
def was_answered_with (s : pool_steps) (a : action_id) (c : caller) (p : action_answer) : Bool := (what_was_answered s).contains (a, c, p)
def is_answered (s : pool_steps) (a : action_id) : Bool := (what_was_answered s).any (·.1 == a)
def is_answered_to (s : pool_steps) (a : action_id) (c : caller) : Bool := (what_was_answered s).any fun x => x.1 == a && x.2.1 == c
def times_answered (s : pool_steps) (a : action_id) : how_many := (what_was_answered s).countP (·.1 == a)

/-- Whether some action that came with that number was asked for by that caller. -/
def was_asked_for_by (s : pool_steps) (a : action_id) (c : caller) : Bool := (what_came s).any fun x => x.1 == a && x.2.1 == c

/-- Whether an action has no answer yet, and the server knows who asked for it, and what they wanted. -/
def is_for (s : pool_steps) (a : action_id) (c : caller) : Bool := (Queued.what_is_of s a).any (·.to == c)
def is_wanted_as (s : pool_steps) (a : action_id) (wanted : action_wanted) : Bool := (Queued.what_is_of s a).any (·.wanted == wanted)

/-- Whether some worker has an action, on a line or in its inbox. -/
def is_at_a_worker (s : pool_steps) (a : action_id) : Bool :=
  ((Queued.state_after s).lines.toList.any fun (_, l) => l.work.any (·.job == a)) ||
    (Queued.state_after s).members.toList.any fun (_, m) => m.inbox.any (·.job == a)

/-- The line of a number, as a place where a worker has an action. The step in which that line says what came of its action. -/
def on_line (line : line_number) : place_at_worker := .line line
def finishing (line : line_number) (p : action_answer) : pool_step := .finish line p

/-- Whether whoever asked for an action has left. How often a line failed that had the action and may have begun with it, and how often that
may be. -/
def has_been_left (s : pool_steps) (a : action_id) : Bool := (Pool.Steps.after s).left.contains a
def times_lost (s : pool_steps) (a : action_id) : how_many := (Pool.Steps.after s).failed.count a
def most_times_lost : how_many := MAX_LOST_WORKERS.toNat

/-- The answers that the server gives by itself: that nobody waits for the action, that too many workers went away with it, that no worker
is there, that none could run it, that none is left that could, and that too many wait. -/
def answer_to_nobody : action_answer := Pool.Steps.abandoned
def answer_after_too_many_lost : action_answer := Pool.Steps.tooManyLost MAX_LOST_WORKERS.toNat
def answer_without_any_worker : action_answer := Pool.Steps.noWorkers
def answer_if_none_could_run_it : action_answer := Pool.Steps.fitsNowhere
def answer_if_none_is_left : action_answer := Pool.Steps.workersWent
def answer_if_too_many_wait : action_answer := Pool.Steps.tooManyDifferent

/-- Whether an answer has words. -/
def has_words (p : action_answer) : Bool := !p.executed.message.isEmpty

/-- Whether an answer is there after a step and was not before it. -/
def is_new_answer (s : pool_steps) (next : pool_step) (a : action_id) (c : caller) (p : action_answer) : Bool :=
  was_answered_with (Queued.and_then_step s next) a c p && !was_answered_with s a c p

/-- Whether a step is that a line which has the action says that this came of it. -/
def is_said_by_its_line (s : pool_steps) (next : pool_step) (a : action_id) (p : action_answer) : Bool := match next with
  | .finish line q => q == p && ((Queued.state_after s).lines[line]?.bind (·.work)).any (·.job == a)
  | _ => false

/-- Whether a step is that an action of this caller comes. The number that the next action gets. The request that is made of what the action
asks for in that step, with new names if it needs some: none if they are too many. -/
def is_coming_of (next : pool_step) (c : caller) : Bool := match next with
  | .arrive d _ _ => d == c
  | _ => false
def next_id (s : pool_steps) : action_id := (Queued.state_after s).nextJob
def request_that_comes (s : pool_steps) (next : pool_step) : request_made := match next with
  | .arrive _ wanted _ => (Queued.state_after s).named wanted.asked.request Pool.Steps.maxAskedNames
  | _ => .error "nothing comes"

/-- Whether an answer is a refusal with `RESOURCE_EXHAUSTED`, and says why there is no request. -/
def is_told_why_no_request (p : action_answer) (made : request_made) : Bool := match made with
  | .ok _ => false
  | .error why => p == { executed := { status := RPC_RESOURCE_EXHAUSTED, message := why } }

/-- Whether no worker is there, and none that went is remembered. Whether some worker that is there, or that went and is remembered, could
run a request that makes sense, with nothing else to do. How many lines wait, each of actions that ask for the same with one claim, and
how many may. -/
def has_no_worker (s : pool_steps) : Bool := (Queued.state_after s).queue.workers.isEmpty && (Queued.state_after s).went.isEmpty
def some_worker_could_run (s : pool_steps) (r : device_request) : Bool :=
  request_valid r && ((Queued.queue_of s).workers.any (fun w => Schedule.could_run w.shape r) ||
    (Queued.state_after s).went.any fun g => Schedule.could_run g.1 r)
def lines_that_wait (s : pool_steps) : how_many := (Queued.state_after s).queue.lines.length
def most_lines_that_wait : how_many := Pool.Steps.maxDifferent

/-- Whether a step looks whether the time is over for which workers are remembered. Whether it is that a line fails, or is found gone when
it looks for an action: its worker is lost then. -/
def is_look_at_the_time (next : pool_step) : Bool := next matches .expire _ _
def line_that_goes (next : pool_step) : Option Nat := match next with
  | .fail line _ _ => some line
  | .look line _ true _ => some line
  | _ => none
def has_a_line_go (next : pool_step) : Bool := (line_that_goes next).isSome

/-- Whether the worker of the line that goes in a step has an action, on any of its lines or in its inbox. -/
def is_at_worker_that_goes (s : pool_steps) (next : pool_step) (a : action_id) : Bool :=
  match (line_that_goes next).bind ((Queued.state_after s).lines[·]?) with
  | none => false
  | some l => ((Queued.state_after s).lines.toList.any fun (_, k) => k.worker == l.worker && k.work.any (·.job == a)) ||
      (Queued.state_after s).members[l.worker]?.any fun m => m.inbox.any (·.job == a)

/-- What an action without an answer asks for. Whether as many workers that went are remembered as may be. -/
def request_of (s : pool_steps) (a : action_id) : device_request :=
  ((Queued.what_is_of s a).map (·.request)).getD { within := 0, n_parts := 0, parts := #[] }
def remembers_as_many_as_may_be (s : pool_steps) : Bool := Pool.Steps.maxGone ≤ (Queued.state_after s).went.length

end Actions

open Queued Actions

/-! ## An action comes -/

-- An action that comes is one more that came, with the number that it gets, whoever asked for it, and what they wanted.
--
-- Why: whoever asked has that number, and nothing else, to say that they leave.
bool prop_an_action_that_comes_gets_its_number(pool_steps steps, caller c, action_wanted wanted, bool left) {
  return what_came(and_then_step(steps, coming(c, wanted, left)))
      == with_another(what_came(steps), id_given(steps, c, wanted, left), c, wanted);
}

-- No two actions get one number.
bool prop_no_two_actions_get_one_number(pool_steps steps, action_id a) {
  return times_came(steps, a) <= 1;
}

-- Whoever asks for an action hears that it waits, unless it is answered in the same step: as it was refused, or nobody wanted it any more
-- when it came. Then they hear nothing before the answer.
--
-- Why: an action that is let in may start at once, and is then said to run right after. One that is refused never waited.
bool prop_an_action_is_heard_to_wait_unless_it_is_answered(pool_steps steps, caller c, action_wanted wanted, bool left) {
  bool answered = is_answered(and_then_step(steps, coming(c, wanted, left)), id_given(steps, c, wanted, left));
  return answered ? hears_nothing(steps, c, wanted, left) : hears_that_it_waits(steps, c, wanted, left);
}

/-! ## An action is in one place until it is answered -/

-- No action is lost: each that came is answered, to who asked for it, or it waits in the queue, or a worker has it. While it is not
-- answered, the server knows who asked and what they wanted.
bool prop_every_action_is_answered_or_waits_or_is_at_a_worker(pool_steps steps, action_id a, caller c, action_wanted wanted) {
  if (!has_come(steps, a, c, wanted) || is_answered_to(steps, a, c)) return true;
  if (!is_for(steps, a, c) || !is_wanted_as(steps, a, wanted)) return false;
  return waits(steps, a) || is_at_a_worker(steps, a);
}

-- An action that a worker has neither waits nor is answered.
--
-- Why: else another worker would run it too, or nobody would want what comes of it.
bool prop_an_action_at_a_worker_neither_waits_nor_is_answered(pool_steps steps, worker_number w, place_at_worker p, action_at_worker a) {
  if (!has(steps, w, p, a)) return true;
  return is_unanswered(steps, id_of(a)) && !waits(steps, id_of(a));
}

-- No action is in two places: if two workers have it, they are one worker, which has it once, from one start.
bool prop_no_action_is_at_two_workers(pool_steps steps, worker_number w, place_at_worker p, action_at_worker a, worker_number v,
    place_at_worker q, action_at_worker b) {
  if (!has(steps, w, p, a) || !has(steps, v, q, b) || id_of(a) != id_of(b)) return true;
  return w == v && is_same_place(p, q) && is_same_at_worker(a, b);
}

/-! ## The answer -/

-- Once an action is answered, be it done, refused or given up, the server no longer has who asked for it and what they wanted.
--
-- Why: else each would take memory for ever, and the names that it asked with would count as used for ever.
bool prop_an_action_that_is_answered_is_forgotten(pool_steps steps, action_id a) {
  return !is_answered(steps, a) || !is_unanswered(steps, a);
}

-- No action is answered twice.
bool prop_no_action_is_answered_twice(pool_steps steps, action_id a) {
  return times_answered(steps, a) <= 1;
}

-- An answer goes to whoever asked for that action.
bool prop_an_answer_goes_to_who_asked(pool_steps steps, action_id a, caller c) {
  return !is_answered_to(steps, a, c) || was_asked_for_by(steps, a, c);
}

-- When a line says what came of its action, whoever asked for that action gets it, and nobody else gets anything.
--
-- Why: what a worker said is not changed on its way, and is given even if the worker was lost by then.
bool prop_what_a_line_says_goes_to_who_asked(pool_steps steps, worker_number w, line_number line, action_at_worker a, caller c,
    action_answer p) {
  if (!has(steps, w, on_line(line), a) || !is_for(steps, id_of(a), c)) return true;
  return what_was_answered(and_then_step(steps, finishing(line, p))) == with_answer(what_was_answered(steps), id_of(a), c, p);
}

-- An action takes at most `MAX_LOST_WORKERS` workers with it, however often workers go away: then it is not tried again.
--
-- Why: REAPI leaves it open, and the number is our choice. It may be the action that ends them, such as by taking all their memory.
bool prop_no_action_takes_many_workers_with_it(pool_steps steps, action_id a) {
  return times_lost(steps, a) <= most_times_lost;
}

-- An action that whoever asked for has left does not wait, also if the worker that had it is lost: it is answered, or a worker has it.
--
-- Why: a worker would run it for nobody. One that runs goes on, as what comes of it is cached, for the next who asks.
bool prop_an_action_that_nobody_wants_does_not_wait(pool_steps steps, action_id a) {
  return !has_been_left(steps, a) || !waits(steps, a);
}

/-! ## The reason for an answer -/

-- Whether an action is refused as it comes, and is told why:
--
-- 1. The names that it asks with are too many.
-- 2. No worker is there, and none that went is remembered.
-- 3. What it asks for makes no sense, or no worker could ever run it, of those that are there and those that are remembered.
-- 4. As many lines wait as may, each for another request or with another claim.
bool is_refused_as_it_comes(pool_steps steps, pool_step next, action_id a, caller c, action_answer p) {
  if (!is_coming_of(next, c) || a != next_id(steps)) return false;
  request_made made = request_that_comes(steps, next);
  if (Platform.is_no_request(made)) return is_told_why_no_request(p, made);
  if (p == answer_without_any_worker) return has_no_worker(steps);
  if (p == answer_if_none_could_run_it) return !some_worker_could_run(steps, Platform.request_in(made));
  return p == answer_if_too_many_wait && lines_that_wait(steps) >= most_lines_that_wait;
}

-- Whether no worker is left after a step that could run an action, of those that are there and those that are remembered, and the action is
-- told so. It has to be one of these:
--
-- 1. The action waited, and the step looked whether the time is over for workers that went.
-- 2. A worker went in the step, and had the action.
-- 3. A worker went in the step, the action waited, and as many workers were remembered as may be. One of these is forgotten early then,
--    and what waited for it alone is told so at once.
bool is_told_that_no_worker_is_left(pool_steps steps, pool_step next, action_id a, caller c, action_answer p) {
  if (p != answer_if_none_is_left || !is_for(steps, a, c)) return false;
  if (some_worker_could_run(and_then_step(steps, next), request_of(steps, a))) return false;
  if (is_look_at_the_time(next)) return waits(steps, a);
  if (!has_a_line_go(next)) return false;
  return is_at_worker_that_goes(steps, next, a) || (remembers_as_many_as_may_be(steps) && waits(steps, a));
}

-- Each answer that a step gives has one of these reasons:
--
-- 1. Whoever asked has left.
-- 2. `MAX_LOST_WORKERS` workers went away while they ran the action.
-- 3. A line that had it said what came of it, and that is the answer.
-- 4. It had just come, and was refused, as `is_refused_as_it_comes` says.
-- 5. No worker is left that could run it, as `is_told_that_no_worker_is_left` says.
--
-- Why: so no action that another worker has is told that no worker is left when a worker goes, and while fewer workers are remembered than
-- may be, none that waits.
bool prop_every_answer_has_a_reason(pool_steps steps, pool_step next, action_id a, caller c, action_answer p) {
  pool_steps then = and_then_step(steps, next);
  if (!is_new_answer(steps, next, a, c, p)) return true;
  if (p == answer_to_nobody && has_been_left(then, a)) return true;
  if (p == answer_after_too_many_lost && times_lost(then, a) == most_times_lost) return true;
  return is_said_by_its_line(steps, next, a, p) || is_refused_as_it_comes(steps, next, a, c, p)
      || is_told_that_no_worker_is_left(steps, next, a, c, p);
}

-- An answer that no line gave has words.
--
-- Why: our choice. They say what the action may be missing, to whoever reads that a build failed.
--
-- Not covered: what the words say. `spec.claims.WhyNoWorker` has that for those about workers.
bool prop_an_answer_of_the_server_has_words(pool_steps steps, pool_step next, action_id a, caller c, action_answer p) {
  return !is_new_answer(steps, next, a, c, p) || is_said_by_its_line(steps, next, a, p) || has_words(p);
}
