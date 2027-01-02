module

public import CStyle
public import spec.claims.Platform
public import spec.claims.Pool.History
public import spec.claims.Schedule

/-! What is proved of how the actions and workers of a platform are in its queue. `spec.claims.Schedule` says of the queue which action
starts next and where, after anything that may happen to it: actions that come or leave, workers that join or are lost, and starts. The
server has more than a queue: it has whoever asked for an action, the lines of each worker, and what each is told. So what is said here is
that its queue is always one of those, and that it has the actions, the workers and the requests that the server has.

`impl.Pool.Steps` has what the server does, as steps from one state to the next, and `spec.claims.Pool.History` what came of some steps, one
after the other from when there was nothing:

- an action comes, or whoever asked for it leaves;
- a line of a worker joins, looks for an action, says what came of it, or fails;
- it is looked whether the time is over for which workers that went are remembered.

Each step is taken with the platform's lock held, so whatever the server's threads do is some such steps, in the order in which they got
the lock. The steps here may be any, also ones that `impl.Pool` never takes, and at any times.

Each property holds for every argument: the first lines say when it is about them. Whoever asks for an action, and what wakes a line, are
numbers here, and are whatever the threads know them by in the server. The steps do not look at either, and `impl.proofs.Pool` proves what
these files say of steps for any type of them.

There is no example here that is run, as the build cannot run one: Lean's kernel runs neither a round of the queue nor the table of names.
`//impl:pool_test` has stories in which actions wait, start, and lose their worker, `//impl:pool_fuzz_test` takes many steps at random, and
`//impl:schedule_test` has the queue alone. A server that lets no action in, or forgets those that come, would follow these rules: that none
is lost is `prop_every_action_is_answered_or_waits_or_is_at_a_worker` in `spec.claims.Actions`, and that who is let in stays is
`who_is_let_in_stays` in `spec.claims.Claims`.

Proved elsewhere: what `Platform.Asked.request` and `Platform.shapeOf` make of what was asked for and of what a worker has, which are used
here as they are, and that `Platform.deviceNames` has the names in the order of the devices of the shape, is in `spec.claims.Platform`.

Not proved:

- That `Pool.Site.step` takes each step with the lock, does what is in `out`, and has let nobody in before that is done. And that the lock,
  promises and wakers do what Lean and `socket.c` say. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

/-- What the actions and workers of a platform did, one step after the other from when there was nothing, and one step. -/
abbrev pool_steps := List (Pool.Steps.Step Nat Nat)
abbrev pool_step := Pool.Steps.Step Nat Nat

/-- The number of an action, from when it comes until it is answered. It is another number than the one that it has in the queue, which is
an `action_number`: that one it has while it waits, and it gets another if it waits again after its worker went. -/
abbrev action_id := Nat

/-- The number of a line of a worker, which runs one action at a time. -/
abbrev line_number := Nat

/-- An action that a worker has, with how it started, and where the worker has it: on a line of a number, which runs it, or in its inbox,
until a line of it takes it. -/
abbrev action_at_worker := Pool.Steps.Work
abbrev place_at_worker := Pool.Steps.Place

/-- The queue of a platform: the actions that wait, and the workers with what each of their devices does. -/
abbrev pool_queue := Schedule.Queue

namespace Queued

/-! ## What the properties ask of the Lean code -/

/-- Some steps with one more after them. -/
def and_then_step (s : pool_steps) (next : pool_step) : pool_steps := s ++ [next]

/-- What the server has after some steps, and its queue. Whether two queues are the same: in all that they have. -/
def state_after (s : pool_steps) : Pool.Steps.State Nat Nat := (Pool.Steps.after s).state
def queue_of (s : pool_steps) : pool_queue := (state_after s).queue
def is_same_queue (q r : pool_queue) : Bool :=
  q.lines == r.lines && q.workers == r.workers && q.freed == r.freed && q.nextAction == r.nextAction && q.nextWorker == r.nextWorker &&
    q.keys.toList == r.keys.toList && q.homes == r.homes

/-- What happened to the queue in some steps: `queued` in `spec.claims.Pool.History`. The queue after a history. -/
def happened_to_queue (s : pool_steps) : queue_history := (Pool.Steps.after s).queued
def queue_after (h : queue_history) : pool_queue := (Schedule.after h).queue

/-- Whether the last of a history is that all start that can. Whether a history goes on from another: it begins with all of that. -/
def ends_with_start (h : queue_history) : Bool := h.getLast?.any Schedule.is_starting
def goes_on_from (h before : queue_history) : Bool := before.isPrefixOf h

/-- What the server has of an action without an answer: none if there is no such action. -/
def what_is_of (s : pool_steps) (a : action_id) : Option (Pool.Steps.Job Nat) := (state_after s).jobs[a]?
def is_unanswered (s : pool_steps) (a : action_id) : Bool := (what_is_of s a).isSome

/-- Whether an action waits in the queue, and whether it waits there with that number. Whether some action does, with that request. -/
def waits (s : pool_steps) (a : action_id) : Bool := (what_is_of s a).any (·.number.isSome)
def waits_with_number (s : pool_steps) (a : action_id) (n : action_number) : Bool := (what_is_of s a).any (·.number == some n)
def some_action_waits_with (s : pool_steps) (n : action_number) (r : device_request) : Bool :=
  (state_after s).jobs.toList.any fun (_, job) => job.number == some n && job.request == r

/-- Whether a worker of that number is there, and whether one is in a queue after a history. -/
def is_there (s : pool_steps) (w : worker_number) : Bool := (state_after s).members.contains w
def is_in_queue (h : queue_history) (w : worker_number) : Bool := (Schedule.after h).queue.workers.any (·.id == w)

/-- Whether a worker has an action, in that place. The action of it, and how it started. Whether two places are the same, and two actions
that workers have. -/
def has (s : pool_steps) (w : worker_number) (p : place_at_worker) (a : action_at_worker) : Bool := match p with
  | .line line => (state_after s).lines[line]?.any fun l => l.worker == w && l.work == some a
  | .inbox => (state_after s).members[w]?.any (·.inbox.contains a)
def id_of (a : action_at_worker) : action_id := a.job
def start_of (a : action_at_worker) : queue_start := a.start
def is_same_place (p q : place_at_worker) : Bool := p == q
def is_same_at_worker (a b : action_at_worker) : Bool := a == b

/-- Whether the worker on which an action started has it from that start: on any of its lines, or in its inbox. -/
def is_had_from (s : pool_steps) (start : queue_start) : Bool :=
  ((state_after s).lines.toList.any fun (_, l) => l.worker == start.worker.id && l.work.any (·.start == start)) ||
    (state_after s).members[start.worker.id]?.any (·.inbox.any (·.start == start))

/-- The key that an action said, whichever way it wants it used, or none. And the key that it says `exclusive` with, or none. They are
`Pool.Steps.keyOf`, and `claimOf` in `impl.Affinity`. -/
def key_wanted (s : pool_steps) (a : action_id) : key_or_none := (what_is_of s a).bind fun job => Pool.Steps.keyOf job.wanted
def exclusive_key_wanted (s : pool_steps) (a : action_id) : key_or_none :=
  (what_is_of s a).bind fun job => Affinity.claimOf job.wanted.said

/-- Whether a key that may be none is that key. The claim with which an action started. -/
def is_key (said : key_or_none) (k : shared_key) : Bool := said == some k
def claim_of (start : queue_start) : key_or_none := start.claim

/-- The key that the queue has for an action that waits, or none. Whether an action waits in a line with that claim: a line is of actions
that say `exclusive` with one key, or of some that do not say it, and then it has no claim. -/
def key_in_queue (s : pool_steps) (a : action_id) : key_or_none :=
  (what_is_of s a).bind fun job => job.number.bind fun n => (queue_of s).keys[n]?
def is_in_line_with_claim (s : pool_steps) (a : action_id) (claim : key_or_none) : Bool :=
  ((what_is_of s a).bind (·.number)).any fun n => (queue_of s).lines.any fun l => l.waiting.contains n && l.claim == claim

/-- The names of kinds and types that have numbers. Whether a shape, or a request, is made of something without a new name: then each name
in it has its number already. -/
def names_known (s : pool_steps) : known_names := (state_after s).names
def is_made_without_new_names {α : Type} [BEq α] (made : Except String (α × known_names)) (a : α) (names : known_names) : Bool :=
  match made with
  | .ok (got, after) => got == a && after.numbers.toList == names.numbers.toList
  | .error _ => false

/-- Whether an action without an answer has that request. Whether its request is made of what it asked for, by the names that are known. -/
def has_request (s : pool_steps) (a : action_id) (r : device_request) : Bool := (what_is_of s a).any (·.request == r)
def has_request_of_what_it_asked (s : pool_steps) (a : action_id) : Bool :=
  (what_is_of s a).any fun job =>
    is_made_without_new_names (Platform.request_with job.wanted.asked (names_known s)) job.request (names_known s)

/-- Whether a shape is made of what a worker said that it has when it joined, by the names that are known: the worker of that number, and
then any worker. -/
def is_shape_of_joined (s : pool_steps) (w : worker_number) (shape : worker_shape) : Bool :=
  (Pool.Steps.after s).joined.any fun (n, items) =>
    n == w && is_made_without_new_names (Platform.shape_with items (names_known s)) shape (names_known s)
def is_shape_of_any_joined (s : pool_steps) (shape : worker_shape) : Bool :=
  (Pool.Steps.after s).joined.any fun (_, items) =>
    is_made_without_new_names (Platform.shape_with items (names_known s)) shape (names_known s)

/-- Whether a worker with that shape went, and is remembered. -/
def is_remembered (s : pool_steps) (shape : worker_shape) : Bool := (state_after s).went.any (·.1 == shape)

end Queued

open Queued

/-! ## What happened to the queue -/

-- After any steps, the queue of the platform is that after what happened to it: a history of `spec.claims.Schedule`.
--
-- Why: so all that `spec.claims.Schedule` says of every history is so of the queue that the server has. The history is written down in
-- `spec.claims.Pool.History`. Nobody has to trust that one: whatever it names, it is a history, and the queue is the one after it.
bool prop_the_queue_is_that_after_what_happened_to_it(pool_steps steps) {
  return is_same_queue(queue_of(steps), queue_after(happened_to_queue(steps)));
}

-- One more step only adds to what happened to the queue.
--
-- Why: so what `spec.claims.Schedule` says of all that ever started is said of all steps together, such as how many overtook an action.
bool prop_what_happened_to_the_queue_stays(pool_steps steps, pool_step next) {
  return goes_on_from(happened_to_queue(and_then_step(steps, next)), happened_to_queue(steps));
}

-- After each step, the last that happened to the queue is that all start that can.
--
-- Why: so an action that waits has a reason to, as `spec.claims.Schedule` says of what waits after a start.
bool prop_what_can_start_does_in_each_step(pool_steps steps) {
  return ends_with_start(happened_to_queue(steps));
}

/-! ## The actions and workers in it -/

-- What waits in the queue are the actions without an answer that the server has wait, by their number in the queue and with their request.
-- `n` is any number, and `r` any request.
bool prop_the_queue_has_the_actions_that_wait(pool_steps steps, action_number n, device_request r) {
  return Schedule.waits_for(happened_to_queue(steps), n, r) == some_action_waits_with(steps, n, r);
}

-- The workers in the queue are those that are there.
bool prop_the_queue_has_the_workers_that_are_there(pool_steps steps, worker_number w) {
  return is_in_queue(happened_to_queue(steps), w) == is_there(steps, w);
}

-- What runs, as the queue has it, a worker has: the one on which it started, on a line or in its inbox.
--
-- Why: so a device is free again once its action is done. If the queue had one run that no worker has, its devices would be taken for ever.
bool prop_what_runs_in_the_queue_is_at_its_worker(pool_steps steps, queue_start start) {
  return !Schedule.runs_as(happened_to_queue(steps), start) || is_had_from(steps, start);
}

-- What a worker has did start, as the queue has it, also if it is a line of a worker that was lost.
bool prop_what_a_worker_has_did_start(pool_steps steps, worker_number w, place_at_worker p, action_at_worker a) {
  return !has(steps, w, p, a) || Schedule.has_started_as(happened_to_queue(steps), start_of(a));
}

-- What a worker has started on that worker, and no other.
--
-- Why: its devices are those of that worker.
bool prop_what_a_worker_has_started_there(pool_steps steps, worker_number w, place_at_worker p, action_at_worker a) {
  return !has(steps, w, p, a) || Schedule.number_of(Schedule.its_worker(start_of(a))) == w;
}

-- What a worker has runs, as the queue has it, while the worker is there.
--
-- Why: so a device is not free before its action is done, and no other action is given it.
bool prop_what_a_worker_has_runs_while_the_worker_is_there(pool_steps steps, worker_number w, place_at_worker p, action_at_worker a) {
  return !has(steps, w, p, a) || !is_there(steps, w) || Schedule.runs_as(happened_to_queue(steps), start_of(a));
}

-- No two actions that a worker has share a device, while the worker is there. `d` is any device of the worker.
bool prop_no_two_actions_of_a_worker_share_a_device(pool_steps steps, worker_number w, place_at_worker p, action_at_worker a,
    place_at_worker q, action_at_worker b, uint32_t d) {
  if (!is_there(steps, w) || !has(steps, w, p, a) || !has(steps, w, q, b)) return true;
  if (is_same_place(p, q) && is_same_at_worker(a, b)) return true;
  if (!Schedule.is_device_of(Schedule.its_worker(start_of(a)), d)) return true;
  return !Schedule.is_given(start_of(a), d) || !Schedule.is_given(start_of(b), d);
}

-- An action keeps its place in the queue: whatever happens, its number there is the same until it waits no more.
--
-- Why: older actions have smaller numbers, and go first. With a new one it would be the youngest again.
bool prop_an_action_keeps_its_place_while_it_waits(pool_steps steps, pool_step next, action_id a, action_number n) {
  if (!waits_with_number(steps, a, n) || !waits(and_then_step(steps, next), a)) return true;
  return waits_with_number(and_then_step(steps, next), a, n);
}

/-! ## The keys of actions -/

-- The queue has for each action that waits the key that the action said, whichever way it wants it used, and none if it said none. So also
-- when it waits again after its worker went.
--
-- Why: so what `spec.claims.Schedule` says of an action's key is said of that one.
bool prop_the_queue_has_the_key_that_an_action_said(pool_steps steps, action_id a) {
  return !waits(steps, a) || key_in_queue(steps, a) == key_wanted(steps, a);
}

-- An action that waits is in a line whose claim is the key that it says `exclusive` with. If it says `preferred`, or has no key, it is in
-- a line without a claim.
--
-- Why: so what `spec.claims.Schedule` says of an action that says `exclusive` is said of those that do, and of no others.
bool prop_an_action_waits_in_a_line_with_its_claim(pool_steps steps, action_id a) {
  return !waits(steps, a) || is_in_line_with_claim(steps, a, exclusive_key_wanted(steps, a));
}

-- What a worker has came to the queue with the key that the action said, and with none if it said none. `k` is any key.
--
-- Why: so what `spec.claims.Schedule` says of a key's home, and of what runs with a key, is said of the action that runs, and not of
-- another that asks for the same devices.
bool prop_an_action_starts_with_the_key_that_it_said(pool_steps steps, worker_number w, place_at_worker p, action_at_worker a,
    shared_key k) {
  if (!has(steps, w, p, a)) return true;
  return Schedule.came_with_key(happened_to_queue(steps), Schedule.its_action(start_of(a)), k) == is_key(key_wanted(steps, id_of(a)), k);
}

-- What a worker has started with the claim of its action: the key that it says `exclusive` with, and else none.
--
-- Why: while it runs, its worker is closed to those that say `exclusive` with another key. With the claim of another action it would be
-- closed to the wrong ones.
bool prop_an_action_starts_with_its_claim(pool_steps steps, worker_number w, place_at_worker p, action_at_worker a) {
  return !has(steps, w, p, a) || claim_of(start_of(a)) == exclusive_key_wanted(steps, id_of(a));
}

/-! ## What they said

The queue has numbers for the names of kinds and types. Names come and go with the actions and workers that use them. Yet all in the queue
have the same numbers for the same names, those that are known now. -/

-- The request of an action is what it asked for, by the names that are known now.
bool prop_the_request_of_an_action_is_what_it_asked_for(pool_steps steps, action_id a) {
  return !is_unanswered(steps, a) || has_request_of_what_it_asked(steps, a);
}

-- An action that a worker has started with its own request.
bool prop_an_action_starts_with_its_request(pool_steps steps, worker_number w, place_at_worker p, action_at_worker a) {
  return !has(steps, w, p, a) || has_request(steps, id_of(a), Schedule.its_request(start_of(a)));
}

-- The shape of a worker in the queue is made of what it said that it has when it joined, by the names that are known now.
bool prop_a_worker_in_the_queue_has_what_it_said(pool_steps steps, queue_worker w) {
  if (!Schedule.is_worker(happened_to_queue(steps), w)) return true;
  return is_shape_of_joined(steps, Schedule.number_of(w), Schedule.shape_of(w));
}

-- Each shape that is remembered of a worker that went is made of what some worker said that it has when it joined, by the names that are
-- known now.
--
-- Why: an action waits for such a worker, as it may be back.
bool prop_a_worker_that_went_is_remembered_with_what_it_said(pool_steps steps, worker_shape shape) {
  return !is_remembered(steps, shape) || is_shape_of_any_joined(steps, shape);
}

-- No two names have one number.
--
-- Why: an action for one kind of device would else get the other.
bool prop_no_two_names_have_one_number(pool_steps steps, text a, text b, uint32_t n) {
  known_names names = names_known(steps);
  if (!Platform.is_number_of(names, a, n) || !Platform.is_number_of(names, b, n)) return true;
  return a == b;
}

-- No name has the number that stands for a whole worker.
--
-- Why: a part that names a type of group would else be met by any devices of the worker.
bool prop_no_name_has_the_number_of_a_whole_worker(pool_steps steps, text a) {
  return !Platform.is_number_of(names_known(steps), a, WHOLE_WORKER);
}
