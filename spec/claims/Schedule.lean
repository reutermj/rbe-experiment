module

public import CStyle
public import spec.claims.Platform
public import spec.claims.Schedule.History
public import spec.requirements.Placement

/-! What is proved of which action runs next, and where: the queue of one platform, `impl.Schedule`. A history is what happened to the
queue so far, one event after the other: actions that arrive or leave, workers that join or are lost, and `start`, which has all actions
start that can. The server calls the same functions with a lock held, and `start` after each of the others. Actions have numbers, in the
order they came: so of two actions, the one with the smaller number is the older. `spec.claims.Schedule.History` says what is
remembered of a history: what came, what started, what runs, what left, and the workers that joined and were lost.

Each property holds for every argument: the first lines say when it is about them. What is asked of the Lean code is in the
functions of the next section: a property that calls `waits(h, a)` is about whatever that function says. They say what the queue
has after a history.

Small actions would keep a large one waiting for ever if they took each device that becomes free. So an action that was overtaken 16
times holds devices on one worker, which younger ones do not get, unless eight older ones hold some already on workers that could
run it. Younger ones still get all others, and may go on to overtake it with these. What is held on workers that could not run an
action does not keep it from holding devices. So an action that one worker alone could run, as each of those is that an action on
several machines is for its machines (`impl.Pool`), holds devices there once it was overtaken so often, unless eight older ones hold
devices of that very worker, which go first there in any case. Its other machines wait for that one with nothing to do, so it is not
to wait for what others hold elsewhere: `impl.ScheduleTest` has that as a story.

No action that some worker could run waits for ever, if each that runs ends some time and workers are not lost all the time. That is
not a property here, but follows from those of the sections "Devices that are held" and "What is held becomes free". Take the oldest
action that some worker could run:

- If it holds nothing, then it was overtaken fewer than 16 times. So it holds devices after some more, or no more start on workers
  that could run it, and once one of these is empty, it has no reason to wait.
- If it holds devices, then no step has more of them busy, and fewer are once an action that has some is done. It changes to others
  only if fewer of those are busy, so that it cannot go back and forth.
- With none busy, it starts. Then another is the oldest.

If the worker is lost, then the action starts elsewhere or holds others with the next `start`, if some worker could still run it. If
one joins that could run an older action, then that is the oldest now. But only so many are older.

Not proved: that `impl.Pool.Steps` calls these functions as a history does, which `pool_follows_the_queue` in `spec.claims.Claims`
says. That what is held has the fewest busy devices that there could be, which it often has not, as we look at few workers: that has
tests. Two actions may hold the same devices: if we find no others for the younger one, or if the older one comes to hold them
later. Then the older one gets them first. Which whole groups an action takes devices from, but for what the property about a
single part says, and that `round` calls `find` with the devices that are open: that is there to read. And that an action on several
machines begins in the end: its machines run nothing of it until each has it, so "each that runs ends" is not so of them.

The one example is of a queue without workers: the build cannot run one in which an action starts, as a round of the queue does not
evaluate in Lean's kernel. So the properties that say nothing of some arguments have no example here that gets past their first
lines. `impl.ScheduleTest` has them as stories that run: actions that start, wait, are overtaken, hold devices and start then. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

/-- What happened to the queue of a platform, one event after the other from when there was nothing, and one event. -/
abbrev queue_history := List Schedule.Event
abbrev queue_event := Schedule.Event

/-- The number of an action, and that of a worker. Each is given in the order they came, so the smaller is the older. -/
abbrev action_number := Nat
abbrev worker_number := Nat

/-- A worker: its number, what it has, and for each device the action that has it, if any. -/
abbrev queue_worker := Schedule.Worker

/-- An action that starts: its number, what it asks for, its worker as it was just before, and its devices. -/
abbrev queue_start := Schedule.Start
abbrev queue_starts := List Schedule.Start

/-- Devices of one worker that are held for an action that waits. -/
abbrev devices_held := Schedule.Hold
abbrev all_held := List Schedule.Hold

/-- For each device of a worker, the part of a request that it is given to, from 1 on, or 0: `given` in `spec.requirements.Placement`. -/
abbrev devices_given := Array UInt32

/-- Workers, and the numbers of some. -/
abbrev queue_workers := List Schedule.Worker
abbrev worker_numbers := List Nat

namespace Schedule

/-! ## What the properties ask of the Lean code -/

/-- No events, and a history with one more event. -/
def no_events : queue_history := []
def and_then (h : queue_history) (e : queue_event) : queue_history := h ++ [e]

/-- The event that has all actions start that can, and that of an action which is done, or which nobody waits for any more. -/
def starting : queue_event := .start
def leaving (a : action_number) : queue_event := .leave a

/-- Whether an event is that one, that of this action leaving, and that of this worker being lost. -/
def is_starting (e : queue_event) : Bool := e matches .start
def is_leaving_of (e : queue_event) (a : action_number) : Bool := match e with
  | .leave b => b == a
  | _ => false
def is_losing_of (e : queue_event) (w : worker_number) : Bool := match e with
  | .lose v => v == w
  | _ => false

/-- Whether one action is older than another, and whether two numbers are of one action. -/
def is_older (a b : action_number) : Bool := a < b
def is_same_action (a b : action_number) : Bool := a == b

/-- Whether an action waits, and whether it waits for that. -/
def waits (h : queue_history) (a : action_number) : Bool := (after h).queue.lines.any fun l => l.waiting.contains a
def waits_for (h : queue_history) (a : action_number) (r : device_request) : Bool :=
  (after h).queue.lines.any fun l => l.waiting.contains a && l.request == r

/-- Whether an action came with that request, and how many came with its number. Whether it was said to have left. -/
def came_with (h : queue_history) (a : action_number) (r : device_request) : Bool := (after h).arrived.contains (a, r)
def times_came (h : queue_history) (a : action_number) : how_many := (after h).arrived.countP (·.1 == a)
def has_left (h : queue_history) (a : action_number) : Bool := (after h).left.contains a

/-- Whether an action has started, and how often. Whether a count is one at most. -/
def has_started (h : queue_history) (a : action_number) : Bool := (after h).starts.any (·.action == a)
def times_started (h : queue_history) (a : action_number) : how_many := (after h).starts.countP (·.action == a)
def is_once_at_most (n : how_many) : Bool := n ≤ 1

/-- Whether an action started so at some time, whether it runs so now, and whether it starts so with the next `start`. Whether that
one has an action start at all. -/
def has_started_as (h : queue_history) (s : queue_start) : Bool := (after h).starts.contains s
def runs_as (h : queue_history) (s : queue_start) : Bool := (after h).running.contains s
def starts_next_as (h : queue_history) (s : queue_start) : Bool := (after h).queue.start.2.contains s
def starts_next (h : queue_history) (a : action_number) : Bool := (after h).queue.start.2.any (·.action == a)

/-- Whether all that starts with the next `start` is these: `later`, then `s`, then `earlier`. What started last comes first. -/
def starts_next_in_order (h : queue_history) (later : queue_starts) (s : queue_start) (earlier : queue_starts) : Bool :=
  (after h).queue.start.2 == later ++ s :: earlier

/-- The action of a start, what it asks for, and its worker as it was just before. -/
def its_action (s : queue_start) : action_number := s.action
def its_request (s : queue_start) : device_request := s.request
def its_worker (s : queue_start) : queue_worker := s.worker

/-- Whether a start gives the action the device of that number. Whether two starts are on one worker. -/
def is_given (s : queue_start) (d : UInt32) : Bool := s.gets[d.toNat]! != 0
def is_on_one_worker (r s : queue_start) : Bool := r.worker.id == s.worker.id

/-- Whether the devices of a start would do for it on a worker of that shape with nothing else to do: `is_good` in
`spec.requirements.Placement`. -/
def gets_what_does (s : queue_start) : Bool := Placement.is_good s.worker.shape (allFree s.worker.shape) s.request s.gets

/-- Whether a worker is there. Its number, and what it has. -/
def is_worker (h : queue_history) (w : queue_worker) : Bool := (after h).queue.workers.contains w
def number_of (w : queue_worker) : worker_number := w.id
def shape_of (w : queue_worker) : worker_shape := w.shape

/-- The number and the shape of the worker at a place among those that are there, if there are so many. The same of the workers that
joined and were not lost, in the order they joined. Whether the two are the same: both the same worker, or both none. -/
def worker_at (h : queue_history) (i : how_many) : Option (Nat × worker_shape) := ((after h).queue.workers[i]?).map fun w => (w.id, w.shape)
def joined_and_stayed_at (h : queue_history) (i : how_many) : Option (Nat × worker_shape) :=
  ((after h).joined.filter fun p => !(after h).lost.contains p.1)[i]?
def is_same_worker_or_none (a b : Option (Nat × worker_shape)) : Bool := a == b

/-- Whether a worker joined with that number and shape, and whether one of that number was lost. -/
def joined_as (h : queue_history) (w : queue_worker) : Bool := (after h).joined.contains (w.id, w.shape)
def was_lost (h : queue_history) (w : queue_worker) : Bool := (after h).lost.contains w.id

/-- Whether a worker has a device of that number, whether no action has it, and whether an action that runs has it. -/
def is_device_of (w : queue_worker) (d : UInt32) : Bool := d < w.shape.n_devices
def is_free (w : queue_worker) (d : UInt32) : Bool := w.free[d.toNat]!
def is_taken_by_running (h : queue_history) (w : queue_worker) (d : UInt32) : Bool :=
  (after h).running.any fun r => r.worker.id == w.id && r.gets[d.toNat]! != 0

/-- Whether one of these starts, or an action that runs, has that device of the worker of `s`. -/
def is_taken_before (h : queue_history) (earlier : queue_starts) (s : queue_start) (d : UInt32) : Bool :=
  (earlier ++ (after h).running).any fun r => r.worker.id == s.worker.id && r.gets[d.toNat]! != 0

/-- Whether these devices would do for a request on a worker, of those that no action has there: `is_good` in
`spec.requirements.Placement`. -/
def would_do_now (w : queue_worker) (r : device_request) (gets : devices_given) : Bool := Placement.is_good w.shape w.free r gets

/-- Whether a worker of a shape could run something, as the server says, and the devices that it finds for it on one with nothing else
to do: none if it finds none. Whether these devices would do on such a worker. -/
def could_run (shape : worker_shape) (r : device_request) : Bool := couldRun shape r
def found_with_nothing_to_do (shape : worker_shape) (r : device_request) : devices_given :=
  (Placement.place shape (allFree shape) r).getD #[]
def would_do_with_nothing_to_do (shape : worker_shape) (r : device_request) (gets : devices_given) : Bool :=
  Placement.is_good shape (allFree shape) r gets

/-- Whether an action is let in, as the server says, and whether some worker that is there could run it. -/
def is_let_in (h : queue_history) (r : device_request) : Bool := (after h).queue.accepts r
def some_worker_could_run (h : queue_history) (r : device_request) : Bool := (after h).queue.workers.any fun w => couldRun w.shape r

/-- Whether an action that waits holds devices: these, or any. It holds them as the first of those that ask for the same. -/
def holds (h : queue_history) (a : action_number) (k : devices_held) : Bool :=
  (after h).queue.lines.any fun l => l.first == a && l.hold == some k
def holds_some (h : queue_history) (a : action_number) : Bool := (after h).queue.lines.any fun l => l.first == a && l.hold.isSome

/-- The number of the worker whose devices are held, and whether a device is among them. -/
def worker_held (k : devices_held) : worker_number := k.worker
def is_held (k : devices_held) (d : UInt32) : Bool := k.gets[d.toNat]! != 0

/-- Whether what is held is on a worker, and has one of these devices of it. Then whether an action that is older than `a` holds
such devices. -/
def has_one_of (k : devices_held) (w : queue_worker) (gets : devices_given) : Bool :=
  k.worker == w.id && (List.range w.shape.n_devices.toNat).any fun d => gets[d]! != 0 && k.gets[d]! != 0
def older_holds_one_of (h : queue_history) (a : action_number) (w : queue_worker) (gets : devices_given) : Bool :=
  (after h).queue.lines.any fun l => l.first < a && l.hold.any fun k => has_one_of k w gets

/-- Whether what is held is on the worker of a start, and whether the start has one of the devices that are held. -/
def is_held_on_worker_of (k : devices_held) (s : queue_start) : Bool := k.worker == s.worker.id
def has_one_that_is_held (s : queue_start) (k : devices_held) : Bool :=
  (List.range s.worker.shape.n_devices.toNat).any fun d => s.gets[d]! != 0 && k.gets[d]! != 0

/-- How often an action may be overtaken before it holds devices, and how many older ones that hold devices keep it from that. -/
def most_overtaken : UInt32 := MAX_OVERTAKEN.toUInt32
def most_older_holders : UInt32 := MAX_HOLDS.toUInt32

/-- Whether so many younger actions started, on workers that could run what this one asks for, as it may be overtaken. -/
def was_overtaken_often (h : queue_history) (a : action_number) (r : device_request) : Bool :=
  MAX_OVERTAKEN ≤ (after h).starts.countP fun s => a < s.action && couldRun s.worker.shape r

/-- Whether an action that asks for the same and is not younger holds devices: the oldest of those, which goes first. -/
def oldest_of_its_request_holds (h : queue_history) (a : action_number) (r : device_request) : Bool :=
  (after h).queue.lines.any fun l => l.request == r && l.first ≤ a && l.hold.isSome

/-- Whether what is held is on a worker that is there and could run a request, and whether an action holds such devices. -/
def is_held_where_could_run (h : queue_history) (k : devices_held) (r : device_request) : Bool :=
  (after h).queue.workers.any fun w => w.id == k.worker && couldRun w.shape r
def holds_where_could_run (h : queue_history) (o : action_number) (r : device_request) : Bool :=
  (after h).queue.lines.any fun l => l.first == o && l.hold.any fun k => is_held_where_could_run h k r

/-- How many actions that are older than `a` hold such devices, and whether they are as many as keep one from holding any. -/
def older_holders_where_it_could_run (h : queue_history) (a : action_number) (r : device_request) : how_many :=
  (List.range a).countP fun o => holds_where_could_run h o r
def many_older_hold_where_it_could_run (h : queue_history) (a : action_number) (r : device_request) : Bool :=
  MAX_HOLDS ≤ older_holders_where_it_could_run h a r

/-- Whether what is held is devices of a worker that is there and could run the request, which would do for it there if the worker
had nothing else to do: `is_good` in `spec.requirements.Placement`. -/
def held_would_do (h : queue_history) (k : devices_held) (r : device_request) : Bool :=
  (after h).queue.workers.any fun w =>
    w.id == k.worker && couldRun w.shape r && Placement.is_good w.shape (allFree w.shape) r k.gets

/-- How many of the devices that are held some action has, as the server counts them. The same, counted on a worker: those that are
held and not free there. -/
def busy_of (h : queue_history) (k : devices_held) : how_many := k.busy (after h).queue.workers
def held_and_not_free (w : queue_worker) (k : devices_held) : how_many :=
  (List.range w.shape.n_devices.toNat).countP fun d => k.gets[d]! != (0 : UInt32) && !w.free[d]!

/-- Whether no worker that is there could run any action that waits and is older than `a`. -/
def no_older_could_run (h : queue_history) (a : action_number) : Bool :=
  (after h).queue.lines.all fun l => l.waiting.all fun o => !(o < a) || (after h).queue.workers.all fun w => !couldRun w.shape l.request

/-- Whether a request asks for a single part. -/
def asks_for_one_part (r : device_request) : Bool := r.n_parts == 1

/-- Whether the server chooses that worker and those devices for a request, of the workers whose numbers are in `able`, with `holds`
the devices that are held for older actions: `find` in `impl.Schedule`. -/
def is_chosen (r : device_request) (able : worker_numbers) (holds : all_held) (workers : queue_workers) (w : queue_worker)
    (gets : devices_given) : Bool :=
  (find r able holds none workers).any fun p => p.1 == w && p.2 == gets

/-- Whether a worker is among some, and its number among some numbers. -/
def is_among (w : queue_worker) (workers : queue_workers) : Bool := workers.contains w
def is_able (able : worker_numbers) (w : queue_worker) : Bool := able.contains w.id

/-- Whether a device of a worker is open, as the server says: it is free and not held. Whether it is held by one of these. Whether
the worker has, for each of its devices, who has it: so it is of every worker after any history. -/
def is_open (w : queue_worker) (holds : all_held) (d : UInt32) : Bool := (w.open holds)[d.toNat]!
def is_held_by_one_of (holds : all_held) (w : queue_worker) (d : UInt32) : Bool :=
  holds.any fun k => k.worker == w.id && k.gets[d.toNat]! != 0
def says_who_has_each_device (w : queue_worker) : Bool := w.holders.size == w.shape.n_devices.toNat

/-- Whether devices would do for a request on a worker, of those that are open there, and whether they leave whole every group of
which all is open: `is_good` and `breaks_no_group` in `spec.requirements.Placement`. -/
def would_do_where_open (w : queue_worker) (holds : all_held) (r : device_request) (gets : devices_given) : Bool :=
  Placement.is_good w.shape (w.open holds) r gets
def leaves_groups_whole (w : queue_worker) (holds : all_held) (gets : devices_given) : Bool :=
  Placement.breaks_no_group w.shape (w.open holds) gets

end Schedule

open Schedule

/-! ## At first -/

-- Before anything happened, no action waits or has started, and no worker is there. `a` is any action, and `w` any worker.
bool prop_the_queue_has_nothing_at_first(action_number a, queue_worker w) {
  return !waits(no_events, a) && !has_started(no_events, a) && !is_worker(no_events, w);
}

/-! ## What waits and what starts -/

-- What waits for something came with that request.
bool prop_what_waits_came_with_its_request(queue_history h, action_number a, device_request r) {
  if (!waits_for(h, a, r)) return true;
  return came_with(h, a, r);
}

-- What waits has not left, and has not started: so nothing holds up others that nobody wants any more.
bool prop_what_waits_has_neither_left_nor_started(queue_history h, action_number a) {
  if (!waits(h, a)) return true;
  return !has_left(h, a) && !has_started(h, a);
}

-- Whatever came waits for what it came with, or has started, or was said to have left.
bool prop_no_action_is_forgotten(queue_history h, action_number a, device_request r) {
  if (!came_with(h, a, r)) return true;
  return waits_for(h, a, r) || has_started(h, a) || has_left(h, a);
}

-- No two actions have one number. `a` is any number.
bool prop_no_two_actions_have_one_number(queue_history h, action_number a) {
  return is_once_at_most(times_came(h, a));
}

-- No action starts twice.
bool prop_no_action_starts_twice(queue_history h, action_number a) {
  return is_once_at_most(times_started(h, a));
}

-- What starts next waited until then. So it has not left, as a property above says of what waits.
bool prop_what_starts_waited_until_then(queue_history h, queue_start s) {
  if (!starts_next_as(h, s)) return true;
  return waits(h, its_action(s));
}

-- What starts next does so on a worker that joined as the start says, and was not lost.
bool prop_what_starts_has_a_worker_that_is_there(queue_history h, queue_start s) {
  if (!starts_next_as(h, s)) return true;
  return joined_as(h, its_worker(s)) && !was_lost(h, its_worker(s));
}

-- What started came with the request that its start names.
bool prop_what_started_came_with_its_request(queue_history h, queue_start s) {
  if (!has_started_as(h, s)) return true;
  return came_with(h, its_action(s), its_request(s));
}

-- What started got devices of its worker that do for what it asked.
--
-- Not covered: that they were free then. The properties about devices that are free say so.
bool prop_what_started_got_devices_that_do_for_it(queue_history h, queue_start s) {
  if (!has_started_as(h, s)) return true;
  return gets_what_does(s);
}

/-! ## Workers and their devices -/

-- The workers are those that joined, with the devices they had then, but for those that were lost, in the order they joined. `i` is any
-- place among them.
bool prop_the_workers_are_those_that_joined_and_were_not_lost(queue_history h, how_many i) {
  return is_same_worker_or_none(worker_at(h, i), joined_and_stayed_at(h, i));
}

-- If no action that runs has a device of a worker, it is free, and if one has, it is not.
bool prop_a_device_is_free_if_no_action_that_runs_has_it(queue_history h, queue_worker w, uint32_t d) {
  if (!is_worker(h, w) || !is_device_of(w, d)) return true;
  return is_free(w, d) == !is_taken_by_running(h, w, d);
}

-- No device is for two actions that run on one worker, whatever came before.
bool prop_no_device_is_for_two_actions_that_run(queue_history h, queue_start r, queue_start s, uint32_t d) {
  if (!runs_as(h, r) || !runs_as(h, s) || !is_on_one_worker(r, s)) return true;
  if (!is_device_of(its_worker(r), d) || !is_given(r, d) || !is_given(s, d)) return true;
  return is_same_action(its_action(r), its_action(s));
}

-- What a start says of its worker is so: a device was free then if nothing had it that ran already, or that started earlier in the same
-- round, and not if one of those had it.
bool prop_a_start_says_what_was_free_on_its_worker(
    queue_history h, queue_starts later, queue_start s, queue_starts earlier, uint32_t d) {
  if (!starts_next_in_order(h, later, s, earlier) || !is_device_of(its_worker(s), d)) return true;
  return is_free(its_worker(s), d) == !is_taken_before(h, earlier, s, d);
}

/-! ## Who is let in -/

-- An action is let in if its request is valid and some worker that is there could run it, and not otherwise.
bool prop_an_action_is_let_in_if_some_worker_could_run_it(queue_history h, device_request r) {
  return is_let_in(h, r) == (request_valid(r) && some_worker_could_run(h, r));
}

-- If the server says that a worker could run something, then it finds devices for it there that do, when the worker has nothing else to
-- do.
bool prop_a_worker_that_could_run_something_has_devices_for_it(worker_shape shape, device_request r) {
  if (!shape_valid(shape) || !request_valid(r) || !could_run(shape, r)) return true;
  return would_do_with_nothing_to_do(shape, r, found_with_nothing_to_do(shape, r));
}

-- And if any devices would do for it there, then the server says that the worker could run it. `gets` is any devices.
bool prop_a_worker_with_devices_for_something_could_run_it(worker_shape shape, device_request r, devices_given gets) {
  if (!shape_valid(shape) || !request_valid(r) || !would_do_with_nothing_to_do(shape, r, gets)) return true;
  return could_run(shape, r);
}

/-! ## The oldest goes first -/

-- After a `start`, an action waits, though there are devices that do for it on a worker, only if some of these are held for an older one.
-- `gets` is any devices.
bool prop_nothing_waits_without_a_reason(queue_history h, action_number a, device_request r, queue_worker w, devices_given gets) {
  queue_history now = and_then(h, starting);
  if (!waits_for(now, a, r) || !is_worker(now, w)) return true;
  if (!request_valid(r) || !shape_valid(shape_of(w)) || !would_do_now(w, r, gets)) return true;
  return older_holds_one_of(now, a, w, gets);
}

-- The oldest goes first. If an action still waits once a younger one started, then what was free on that worker did not do for it, or only
-- with devices that are held for one that is older still. `gets` is any devices.
bool prop_the_oldest_goes_first(queue_history h, queue_start s, action_number a, device_request r, devices_given gets) {
  queue_history now = and_then(h, starting);
  if (!starts_next_as(h, s) || !is_older(a, its_action(s)) || !waits_for(now, a, r)) return true;
  if (!request_valid(r) || !shape_valid(shape_of(its_worker(s))) || !would_do_now(its_worker(s), r, gets)) return true;
  return older_holds_one_of(now, a, its_worker(s), gets);
}

/-! ## Devices that are held -/

-- An action that waits and was overtaken so often that it may hold devices does so after a `start`, if a worker is there that could run it.
-- Or the oldest of those that ask for the same does, which goes first. Or as many older ones do as keep it from that, each on a worker that
-- could run this one. So the oldest that some worker could run holds some itself, and so does one for which fewer older ones hold devices
-- where it could run, whatever is held elsewhere.
--
-- Why: our choice. Small actions would keep a large one waiting for ever otherwise.
bool prop_what_is_overtaken_often_holds_devices(queue_history h, action_number a, device_request r, queue_worker w) {
  queue_history now = and_then(h, starting);
  if (!waits_for(now, a, r) || !was_overtaken_often(now, a, r)) return true;
  if (!is_worker(now, w) || !could_run(shape_of(w), r)) return true;
  return oldest_of_its_request_holds(now, a, r) || many_older_hold_where_it_could_run(now, a, r);
}

-- Only what was overtaken that often holds devices: so nothing is kept from younger ones before.
bool prop_only_what_is_overtaken_often_holds_devices(queue_history h, action_number a, device_request r) {
  if (!holds_some(h, a) || !waits_for(h, a, r)) return true;
  return was_overtaken_often(h, a, r);
}

-- An action is overtaken 16 times before it holds devices.
--
-- Why: our choice. It is exact, as the README tells users when an action holds devices.
bool prop_an_action_is_overtaken_16_times_before_it_holds_devices(void) {
  return most_overtaken == 16;
}

-- Eight older actions that hold devices, on workers that could run it, keep an action from holding any.
--
-- Why: our choice. It keeps more for those that fit, and a round takes less time. It is exact, as the README tells users.
bool prop_eight_older_actions_that_hold_devices_keep_one_from_holding_any(void) {
  return most_older_holders == 8;
}

-- Only the oldest of those that ask for the same holds devices. So no more actions hold devices than different requests wait, of which
-- `impl.Pool.Steps` lets in 600 (`answers_have_a_reason` in `spec.claims.Claims`). `b` is any other action that waits for the same.
bool prop_only_the_oldest_of_a_request_holds_devices(queue_history h, action_number a, action_number b, device_request r) {
  if (!holds_some(h, a) || !waits_for(h, a, r) || !waits_for(h, b, r)) return true;
  return !is_older(b, a);
}

-- What holds devices waits.
bool prop_what_holds_devices_waits(queue_history h, action_number a) {
  if (!holds_some(h, a)) return true;
  return waits(h, a);
}

-- What an action holds is devices of a worker that is there and could run it, and they would do for it if they were free.
bool prop_what_is_held_would_do_if_it_were_free(queue_history h, action_number a, devices_held k, device_request r) {
  if (!holds(h, a, k) || !waits_for(h, a, r)) return true;
  return held_would_do(h, k, r);
}

-- No younger action gets a device that is held. This is for one that was overtaken often enough before this `start`: if it is so only
-- during it, then younger ones may have started just before. `d` is any device.
bool prop_younger_ones_do_not_get_what_is_held(
    queue_history h, action_number a, device_request r, devices_held k, queue_start s, uint32_t d) {
  queue_history now = and_then(h, starting);
  if (!holds(now, a, k) || !waits_for(now, a, r) || !was_overtaken_often(h, a, r)) return true;
  if (!starts_next_as(h, s) || !is_older(a, its_action(s)) || !is_held_on_worker_of(k, s)) return true;
  if (!is_device_of(its_worker(s), d) || !is_held(k, d)) return true;
  return !is_given(s, d);
}

/-! ## What is held becomes free -/

-- If an action holds devices, and no worker could run any older one that waits, then with a `start` it starts, or it holds devices still.
bool prop_the_oldest_starts_or_holds_devices_still(queue_history h, action_number a) {
  if (!holds_some(h, a) || !no_older_could_run(h, a)) return true;
  return starts_next(h, a) || holds_some(and_then(h, starting), a);
}

-- If it holds devices still, it waits for some of them: an action has them.
bool prop_the_oldest_waits_only_for_what_it_holds(queue_history h, action_number a, devices_held now) {
  queue_history after = and_then(h, starting);
  if (!holds_some(h, a) || !no_older_could_run(h, a) || !holds(after, a, now)) return true;
  return Platform.is_less(0, busy_of(after, now));
}

-- And what it holds then is the same as before, with as much of it busy, or it is something else, of which less is busy. So what the
-- oldest waits for never becomes more.
bool prop_the_oldest_waits_for_no_more(queue_history h, action_number a, devices_held before, devices_held now) {
  queue_history after = and_then(h, starting);
  if (!holds(h, a, before) || !no_older_could_run(h, a) || !holds(after, a, now)) return true;
  if (Platform.is_less(busy_of(after, now), busy_of(h, before))) return true;
  return now == before && Platform.is_same_count(busy_of(after, now), busy_of(h, before));
}

-- With all else that may happen, an action holds the same, unless the action leaves or the worker is lost. `e` is any event but a `start`.
bool prop_what_is_held_stays_held(queue_history h, queue_event e, action_number a, devices_held k) {
  if (!holds(h, a, k) || is_starting(e) || is_leaving_of(e, a) || is_losing_of(e, worker_held(k))) return true;
  return holds(and_then(h, e), a, k);
}

-- And no more of it is busy then.
bool prop_no_more_of_what_is_held_becomes_busy(queue_history h, queue_event e, action_number a, devices_held k) {
  if (!holds(h, a, k) || is_starting(e) || is_leaving_of(e, a) || is_losing_of(e, worker_held(k))) return true;
  return Platform.is_at_most(busy_of(and_then(h, e), k), busy_of(h, k));
}

-- Less of it is busy once an action that has some of it is done. `s` is such an action, as it runs.
bool prop_less_of_what_is_held_is_busy_once_an_action_is_done(queue_history h, action_number a, devices_held k, queue_start s) {
  if (!holds(h, a, k) || !runs_as(h, s) || is_same_action(its_action(s), a)) return true;
  if (!is_held_on_worker_of(k, s) || !has_one_that_is_held(s, k)) return true;
  return Platform.is_less(busy_of(and_then(h, leaving(its_action(s))), k), busy_of(h, k));
}

-- How much of what is held is busy is how many of those devices are not free on their worker.
bool prop_what_is_busy_is_held_and_not_free(queue_history h, devices_held k, queue_worker w) {
  if (!is_worker(h, w) || number_of(w) != worker_held(k)) return true;
  return Platform.is_same_count(busy_of(h, k), held_and_not_free(w, k));
}

/-! ## Where an action goes -/

-- An action that asks for a single part goes to a worker where all groups that are whole stay so, if there is one. The server chooses `w`
-- and `gets`, of the workers that are `able` to run it. A device is open if it is free and not in `holds`, which are those of older
-- actions, and a group is whole here if all of it is open. `v` is any worker, and `other` any devices.
--
-- Not covered: that the server chooses with these, as the top of the file says.
bool prop_one_part_goes_where_groups_stay_whole(device_request r, worker_numbers able, all_held holds, queue_workers workers,
    queue_worker w, devices_given gets, queue_worker v, devices_given other) {
  if (!asks_for_one_part(r) || !is_chosen(r, able, holds, workers, w, gets)) return true;
  if (!is_among(v, workers) || !is_able(able, v) || !shape_valid(shape_of(v))) return true;
  if (!would_do_where_open(v, holds, r, other) || !leaves_groups_whole(v, holds, other)) return true;
  return leaves_groups_whole(w, holds, gets);
}

-- A device is open if it is free and none of these holds it, and not otherwise.
bool prop_a_device_is_open_if_it_is_free_and_not_held(queue_worker w, all_held holds, uint32_t d) {
  if (!says_who_has_each_device(w) || !is_device_of(w, d)) return true;
  return is_open(w, holds, d) == (is_free(w, d) && !is_held_by_one_of(holds, w, d));
}

/-! ## Examples -/

-- Where there is nothing, no action is let in, whatever it asks for: here, for nothing at all.
bool witness_nothing_is_let_in_without_workers(void) {
  device_request nothing = {0};
  return !is_let_in(no_events, nothing);
}
