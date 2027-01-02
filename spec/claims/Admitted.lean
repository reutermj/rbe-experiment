module

public import CStyle
public import spec.claims.Lines

/-! What is proved of which actions a platform lets in to wait, and for how long they wait for a worker that went. An action waits only for
what some worker could do: one that is there, or one that went of late and may be back. Any other is refused, or told that no such worker is
left, so that nobody waits in vain. `spec.claims.Queued` says what the steps are that this is about, and what is not proved of how the
server takes them.

With which status each is answered is in `spec.claims.Statuses` and `spec.claims.Refused`, and in which words in `spec.claims.WhyNoWorker`.
That nobody is told any of it for another reason is `prop_every_answer_has_a_reason` in `spec.claims.Actions`. An action on several machines
also waits for machines that went: `spec.claims.Waiting` has that.

A worker that comes back is another worker here, with another number, and what is remembered of the one that went stays until its time is
over: that is a choice. So a worker may count twice for a while for whether an action may wait, which lets nothing in that it could not run.

Not proved:

- That `impl.Pool` takes the step `expire` every now and then while a worker that went is remembered, which it does with a thread for each
  platform; that it remembers them for as long as the server is told (`impl.Main` gives `Pool.new` the time that `spec.claims.Listening` is
  about, and tests give a shorter one); and that its clock does not go back. These are about threads and the clock, of which Lean proves
  nothing. The time of a step is read just before its lock is taken: so the times of two steps may be the other way round than the steps,
  by as long as one waited for the lock. No property here needs them in order. The thread ends when nothing is remembered:
  `prop_an_action_that_waits_could_run` says that nothing waits in vain then.

There is no example here that is run, as the build cannot run one: `spec.claims.Queued` says why, and which tests have such states. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

/-- The shape of a worker that may not be there, and a time that a step may not have. Workers that went, each with its shape and the time
when it went: the one that went last comes first. -/
abbrev shape_or_none := Option worker_shape
abbrev time_or_none := Option Nat
abbrev workers_that_went := List (worker_shape × Nat)

namespace Admitted

/-! ## What the properties ask of the Lean code -/

/-- The request that is made of what an action asks for, if it comes now. -/
def request_if_it_comes (s : pool_steps) (wanted : action_wanted) : request_made := Lines.request_that_is_asked s wanted.asked

/-- Whether an action that comes now is let in, if whoever asked has not left by then: it is there after the step in which it comes, without
an answer, for whoever asked and with what they want. -/
def is_let_in (s : pool_steps) (c : caller) (wanted : action_wanted) : Bool :=
  let next := Queued.and_then_step s (Actions.coming c wanted false)
  Actions.is_for next (Actions.next_id s) c && Actions.is_wanted_as next (Actions.next_id s) wanted

/-- Whether an action that comes now is answered with that in the same step, and nobody else is answered in it. -/
def is_all_that_is_answered (s : pool_steps) (c : caller) (wanted : action_wanted) (left : Bool) (p : action_answer) : Bool :=
  Actions.what_was_answered (Queued.and_then_step s (Actions.coming c wanted left)) ==
    Actions.with_answer (Actions.what_was_answered s) (Actions.next_id s) c p

/-- The key that an action says `exclusive` with, or none. Whether some line of the queue is of actions that wait for this request, and
whether one is of those that wait for it and say `exclusive` with that key. -/
def claim_of_wanted (wanted : action_wanted) : key_or_none := Affinity.claimOf wanted.said
def says_exclusive (claim : key_or_none) : Bool := claim.isSome
def a_line_waits_for (s : pool_steps) (r : device_request) : Bool := (Queued.queue_of s).lines.any (·.request == r)
def a_line_waits_with (s : pool_steps) (r : device_request) (claim : key_or_none) : Bool :=
  (Queued.queue_of s).lines.any fun l => l.request == r && l.claim == claim

/-- No steps. The shape of a worker that is there, as the queue has it. The time of a step, if a worker can go in it. -/
def no_steps : pool_steps := []
def shape_of_worker (s : pool_steps) (w : worker_number) : shape_or_none := ((Queued.queue_of s).workers.find? (·.id == w)).map (·.shape)
def time_of_going (next : pool_step) : time_or_none := match next with
  | .fail _ _ now => some now
  | .look _ _ true now => some now
  | _ => none

/-- The workers that went and are remembered. Whether one with that shape is, which went at that time, and whether that is the one that went
first. Whether the one that went last has this shape and time, which may not be there. How many are remembered, and how many may be, for a
platform. -/
def remembered (s : pool_steps) : workers_that_went := (Queued.state_after s).went
def remembers (s : pool_steps) (shape : worker_shape) (time : clock_time) : Bool := (remembered s).contains (shape, time)
def is_first_that_went (s : pool_steps) (shape : worker_shape) (time : clock_time) : Bool := (remembered s).getLast? == some (shape, time)
def is_last_that_went (s : pool_steps) (shape : shape_or_none) (time : time_or_none) : Bool := match remembered s, shape, time with
  | last :: _, some shape, some time => last == (shape, time)
  | _, _, _ => false
def how_many_are_remembered (s : pool_steps) : how_many := (remembered s).length
def most_workers_remembered : how_many := Pool.Steps.maxGone

/-- No workers. Some without the one that went last. Whether some are among others, in the same order. -/
def no_workers : workers_that_went := []
def without_the_last (went : workers_that_went) : workers_that_went := went.tail
def are_among_in_order (some others : workers_that_went) : Bool := some.isSublist others

/-- Whether a worker goes in a step: it is there before, and not after. Whether some worker does, and whether one with that shape does, at
that time. -/
def goes (s : pool_steps) (next : pool_step) (w : worker_number) : Bool :=
  Queued.is_there s w && !Queued.is_there (Queued.and_then_step s next) w
def a_worker_goes (s : pool_steps) (next : pool_step) : Bool := (Queued.queue_of s).workers.any fun w => goes s next w.id
def one_goes_with (s : pool_steps) (next : pool_step) (shape : worker_shape) (time : clock_time) : Bool :=
  time_of_going next == some time && (Queued.queue_of s).workers.any fun w => w.shape == shape && goes s next w.id

/-- The step in which it is looked at the time `now` for which workers the time is over: those that went `grace` ago or longer. Whether a
step is that, and the time is over for one that went at `time`. -/
def looking_at_the_time (now : clock_time) (grace : milliseconds) : pool_step := .expire now grace
def is_over (time now : clock_time) (grace : milliseconds) : Bool := time + grace ≤ now
def has_its_time_over (next : pool_step) (time : clock_time) : Bool := match next with
  | .expire now grace => is_over time now grace
  | _ => false

end Admitted

open Queued Actions Lines Admitted

/-! ## Who is let in

An action whose names of kinds and types are too many has no request, and is refused: `spec.claims.Lines` says when they are. -/

-- An action that some worker could run is let in while fewer lines wait than may. A line is of actions that ask for the same with one
-- claim.
--
-- Why: a worker that went may be back. A build then only takes longer.
bool prop_an_action_that_some_worker_could_run_is_let_in(pool_steps steps, caller c, action_wanted wanted) {
  request_made made = request_if_it_comes(steps, wanted);
  if (Platform.is_no_request(made) || !some_worker_could_run(steps, Platform.request_in(made))) return true;
  return lines_that_wait(steps) >= most_lines_that_wait || is_let_in(steps, c, wanted);
}

-- Whether a line waits for the same as an action: for one that says `exclusive`, a line of those that say it with its key, and for any
-- other a line of whatever claim.
bool is_waited_for_already(pool_steps steps, device_request request, key_or_none claim) {
  return says_exclusive(claim) ? a_line_waits_with(steps, request, claim) : a_line_waits_for(steps, request);
}

-- It is let in however many lines wait if one waits for the same already.
--
-- Why: what takes time is how many lines there are, as each is looked at whenever something starts. One that does not say `exclusive` may
-- so be the first of a line though as many wait as may: so at most twice as many lines are let in. Actions whose worker went wait again
-- beside these.
bool prop_an_action_is_let_in_if_a_line_waits_for_the_same(pool_steps steps, caller c, action_wanted wanted) {
  request_made made = request_if_it_comes(steps, wanted);
  if (Platform.is_no_request(made) || !some_worker_could_run(steps, Platform.request_in(made))) return true;
  return !is_waited_for_already(steps, Platform.request_in(made), claim_of_wanted(wanted)) || is_let_in(steps, c, wanted);
}

-- If none does, and as many lines wait as may, it is told that too many do.
--
-- Why: else the lines are as many as clients ask for, and the server takes longer and longer to start anything.
bool prop_an_action_is_told_if_too_many_lines_wait(pool_steps steps, caller c, action_wanted wanted, bool left) {
  request_made made = request_if_it_comes(steps, wanted);
  if (Platform.is_no_request(made) || !some_worker_could_run(steps, Platform.request_in(made))) return true;
  if (lines_that_wait(steps) < most_lines_that_wait) return true;
  return is_waited_for_already(steps, Platform.request_in(made), claim_of_wanted(wanted))
      || is_all_that_is_answered(steps, c, wanted, left, answer_if_too_many_wait);
}

-- Too many are 600 lines or more that wait on a platform.
--
-- Why: our choice. It is exact, as the README tells users.
bool prop_600_lines_may_wait(void) {
  return most_lines_that_wait() == 600;
}

-- An action that comes while no worker is there, and none that went is remembered, is told that none is there, whatever it asks for.
bool prop_an_action_is_told_if_no_worker_is_there(pool_steps steps, caller c, action_wanted wanted, bool left) {
  if (Platform.is_no_request(request_if_it_comes(steps, wanted)) || !has_no_worker(steps)) return true;
  return is_all_that_is_answered(steps, c, wanted, left, answer_without_any_worker);
}

-- An action that comes and that no worker could run is told so at once, if any worker is there or remembered.
--
-- Why: else it would wait for a worker that nobody may ever start, and the build with it.
bool prop_an_action_is_told_if_no_worker_could_run_it(pool_steps steps, caller c, action_wanted wanted, bool left) {
  request_made made = request_if_it_comes(steps, wanted);
  if (Platform.is_no_request(made) || some_worker_could_run(steps, Platform.request_in(made)) || has_no_worker(steps)) return true;
  return is_all_that_is_answered(steps, c, wanted, left, answer_if_none_could_run_it);
}

-- After any steps, each action that waits could run on a worker that is there or is remembered, with nothing else to do.
--
-- Why: so when no worker is remembered, each could run on one that is there, and nobody has to look for such that wait in vain. That is so
-- also when as many are remembered as may be and one more goes, so that one is forgotten early: what waited for that one alone gives up in
-- the same step.
bool prop_an_action_that_waits_could_run(pool_steps steps, action_id a) {
  return !waits(steps, a) || some_worker_could_run(steps, request_of(steps, a));
}

/-! ## Workers that went -/

-- Nothing is remembered at first.
bool prop_nothing_is_remembered_at_first(void) {
  return remembered(no_steps) == no_workers;
}

-- A worker that goes is remembered after it, with what it had and the time of the step in which it went, as the one that went last.
bool prop_a_worker_that_goes_is_remembered(pool_steps steps, pool_step next, worker_number w) {
  if (!is_there(steps, w) || is_there(and_then_step(steps, next), w)) return true;
  return is_last_that_went(and_then_step(steps, next), shape_of_worker(steps, w), time_of_going(next));
}

-- All others that are remembered after a step were so before, in the same order.
--
-- Why: so the order is that in which they went, and the one that went first is the last of them.
bool prop_workers_that_went_stay_in_order(pool_steps steps, pool_step next) {
  workers_that_went then = remembered(and_then_step(steps, next));
  return are_among_in_order(then, remembered(steps)) || are_among_in_order(without_the_last(then), remembered(steps));
}

-- Only a worker that goes in a step is remembered after it that was not before. So what is remembered is of workers that went.
bool prop_only_workers_that_went_are_remembered(pool_steps steps, pool_step next, worker_shape shape, clock_time time) {
  if (!remembers(and_then_step(steps, next), shape, time) || remembers(steps, shape, time)) return true;
  return one_goes_with(steps, next, shape, time);
}

-- A worker that went stays remembered, whatever else happens, until it is looked whether its time is over, and it is. Only when as many are
-- remembered as may be and one more goes, the one that went first is forgotten early.
bool prop_a_worker_stays_remembered_until_its_time_is_over(pool_steps steps, pool_step next, worker_shape shape, clock_time time) {
  if (!remembers(steps, shape, time) || remembers(and_then_step(steps, next), shape, time)) return true;
  if (has_its_time_over(next, time)) return true;
  return a_worker_goes(steps, next) && remembers_as_many_as_may_be(steps) && is_first_that_went(steps, shape, time);
}

-- No more workers that went are remembered than may be.
--
-- Why: else the memory that they take grows for as long as workers come and go.
bool prop_no_more_are_remembered_than_may_be(pool_steps steps) {
  return how_many_are_remembered(steps) <= most_workers_remembered();
}

-- As many as a thousand may be, for a platform.
--
-- Why: our choice. It is exact, as the README tells users.
bool prop_a_thousand_workers_that_went_are_remembered(void) {
  return most_workers_remembered() == 1000;
}

/-! ## The time is over for workers that went

Nothing else changes then. `spec.claims.Lines` says of every step when a line, a worker, or an action of a worker goes, and this step is not
among these. Those that wait and do not give up may start, as what gave up may have been in their way. -/

-- When it is looked whether their time is over, those are forgotten for which it is, and the others are remembered still.
bool prop_workers_are_forgotten_when_their_time_is_over(pool_steps steps, clock_time now, milliseconds grace, worker_shape shape,
    clock_time time) {
  return remembers(and_then_step(steps, looking_at_the_time(now, grace)), shape, time)
      == (remembers(steps, shape, time) && !is_over(time, now, grace));
}

-- An action gives up then if it waited and no worker could run it, of those that are there and those that are remembered still, and not
-- otherwise.
--
-- Why: none gives up while others only have its worker's devices, or while its worker may still be back.
bool prop_an_action_gives_up_if_no_worker_is_left(pool_steps steps, clock_time now, milliseconds grace, action_id a) {
  pool_steps then = and_then_step(steps, looking_at_the_time(now, grace));
  if (!is_unanswered(steps, a)) return true;
  return is_unanswered(then, a) == (!waits(steps, a) || some_worker_could_run(then, request_of(steps, a)));
}

-- Whoever asked for one that gives up is told that no worker is left, and nobody else is told anything. That they are told once is
-- `prop_no_action_is_answered_twice` in `spec.claims.Actions`.
bool prop_who_gives_up_is_told_that_no_worker_is_left(pool_steps steps, clock_time now, milliseconds grace, action_id a, caller c,
    action_answer p) {
  pool_steps then = and_then_step(steps, looking_at_the_time(now, grace));
  bool gave_up = is_for(steps, a, c) && !is_unanswered(then, a);
  return was_answered_with(then, a, c, p) == (was_answered_with(steps, a, c, p) || (gave_up && p == answer_if_none_is_left));
}
