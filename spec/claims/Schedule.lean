module

public import CStyle
public import spec.claims.Platform
public import spec.claims.Schedule.History
public import spec.requirements.Placement

/-! What is proved of which action runs next, and where: the queue of one platform, `impl.Schedule`. A history is what happened to the queue
so far, one event after the other: actions that arrive or leave, workers that join or are lost, and `start`, which has all actions start
that can. The server calls the same functions with a lock held, and `start` after each of the others. Only where whole lines give up does it
have all of their actions leave in one pass: the queue is then that of a history in which each left by itself (`pool_follows_the_queue` in
`spec.claims.Claims`). Actions have numbers, in the order they came: so of two actions, the one with the smaller number is the older.
`spec.claims.Schedule.History` says what is remembered of a history: what came, what started, what runs, what left, and the workers that
joined and were lost.

Each property holds for every argument: the first lines say when it is about them. What is asked of the Lean code is in the
functions of the next section: a property that calls `waits(h, a)` is about whatever that function says. They say what the queue
has after a history.

Small actions would keep a large one waiting for ever if they took each device that becomes free. So an action that was overtaken 16
times holds devices on one worker, which younger ones do not get, unless eight older ones hold some already of a kind that it asks
for, on workers that could run it. Then it does not start to hold any, and what it holds already it keeps. Younger ones still get all
others, and may go on to overtake it with these. What is held on workers that could not run an action does not keep it from holding
devices, and neither do devices of kinds that it does not ask for: one that asks for FPGAs alone holds some, however many older ones
hold cores for a GPU. One that asks for FPGAs and a core does not while eight hold cores, though it may wait for the FPGAs alone: one
kind in common is enough. So an action that one worker alone could run, as each of those is that an action on several machines is
for its machines (`impl.Pool`), holds devices there once it was overtaken so often, unless eight older ones hold devices of that very
worker, of kinds that it asks for. If it wants all devices of the worker, as one for a machine does, those go first there in any
case. If it could do with others of such a kind than they hold, they do not: then it starts to hold nothing until one of them
starts, leaves, or holds devices elsewhere, and younger ones may overtake it with the devices that it waits for, as often as they
come. Its other machines wait for that one with nothing to do, so it is not to wait for what others hold elsewhere.
`impl.ScheduleTest` has two stories: of the last machine of such an action, and of one that asks for FPGAs alone.

No action that some worker could run waits for ever, if each that runs ends some time and workers are not lost all the time. That is
not a property here, but follows from those of the sections "Devices that are held" and "What is held becomes free". Take the oldest
action that some worker could run:

- If it holds nothing, then it was overtaken fewer than 16 times, or it says `exclusive` and each worker that could run it is
  closed to it, which ends (see that section). So it holds devices after some more, or no more start on workers that could run
  it, and once one of these is empty, it has no reason to wait.
- If it holds devices, then no step has more of them busy, and fewer are once an action that has some is done. It changes to others
  only if fewer of those are busy, so that it cannot go back and forth.
- With none busy, it starts. Then another is the oldest.

If the worker is lost, then the action starts elsewhere or holds others with the next `start`, if some worker could still run it. If
one joins that could run an older action, then that is the oldest now. But only so many are older.

That is about the oldest alone. One that is not the oldest may hold nothing for as long as eight older ones hold devices of a kind
that it asks for, on workers that could run it, whatever they wait for and though it may want none of what they hold, such as GPUs
of another board: it is overtaken without a limit meanwhile, and waits for as long as they do. It does not wait for ever, as each of
them is the oldest some time, if each that runs ends.

Proved in `spec.claims.Claims`, and not here: that `impl.Pool.Steps` calls these functions as a history does
(`pool_follows_the_queue`), that an action waits with the key that is wanted of it (`the_queue_has_the_key_that_is_wanted`), and
in a line of those that say `exclusive` with that key just if that is wanted of it (`the_queue_has_the_claim_that_is_wanted`).

Not proved: that `impl.Pool` hands on what was read of an action's key, which it does on threads: `impl.PoolTest` has that. That what
is held has the fewest busy devices that there could be, which it often has not, as we look at few workers: that has tests. Two
actions may hold the same devices: if we find no others for the younger one, or if the older one comes to hold them later. Then the
older one gets them first. Which whole groups an action takes devices from, but for what the property about a single part says, and
that `round` has `find` choose among the devices that are open, for an action whose key has no home or no room there, and of the
workers that are not closed to it if it says `exclusive`: that is there to read. And that an action on several machines begins in
the end: its machines run nothing of it until each has it, so "each that runs ends" is not so of them.

The one example is of a queue without workers: the build cannot run one in which an action starts, as a round of the queue does not
evaluate in Lean's kernel. So the properties that say nothing of some arguments have no example here that gets past their first
lines. `impl.ScheduleTest` has them as stories that run: actions that start, wait, are overtaken, hold devices and start then, and
those that say `exclusive` with three keys on two workers. -/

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

/-- The key of actions that share a setup, and the number of a worker, or none. -/
abbrev shared_key := Affinity.Key
abbrev key_or_none := Option Affinity.Key

/-- What an action said of its key, if it has one: the key, and whether it is `preferred` or `exclusive`. -/
abbrev said_or_none := Option Affinity.Said
abbrev worker_or_none := Option Nat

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

/-- The number that the next action gets, and the event of an action that comes, with what it said of a key or nothing. -/
def next_number (h : queue_history) : action_number := (after h).queue.nextAction
def arriving (r : device_request) (said : said_or_none) : queue_event := .arrive r said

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

/-- Whether a worker of that number and shape is there, and how many workers of that number are. Whether one joined so, and
whether one of that number was lost. -/
def is_there_with (h : queue_history) (w : worker_number) (shape : worker_shape) : Bool :=
  (after h).queue.workers.any fun v => v.id == w && v.shape == shape
def workers_numbered (h : queue_history) (w : worker_number) : how_many := (after h).queue.workers.countP (·.id == w)
def joined_with (h : queue_history) (w : worker_number) (shape : worker_shape) : Bool := (after h).joined.contains (w, shape)
def was_lost_number (h : queue_history) (w : worker_number) : Bool := (after h).lost.contains w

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
def most_overtaken : how_many := MAX_OVERTAKEN
def most_older_holders : how_many := MAX_HOLDS

/-- Whether so many younger actions started, on workers that could run what this one asks for, as it may be overtaken. First counted
with some starts that the history does not have yet, those that come `earlier` in the next `start`, and then without any. -/
def was_overtaken_often_with (h : queue_history) (earlier : queue_starts) (a : action_number) (r : device_request) : Bool :=
  MAX_OVERTAKEN ≤ (earlier ++ (after h).starts).countP fun s => a < s.action && couldRun s.worker.shape r
def was_overtaken_often (h : queue_history) (a : action_number) (r : device_request) : Bool := was_overtaken_often_with h [] a r

/-- Whether the oldest of those that wait in one line with an action holds devices, which goes first. Those wait in one line that
ask for the same, and say `exclusive` with the same key or do not say it. -/
def oldest_of_its_line_holds (h : queue_history) (a : action_number) : Bool :=
  (after h).queue.lines.any fun l => l.waiting.contains a && l.hold.isSome

/-- Whether a request asks for devices of a kind, in any of its parts: `part_asks` in `spec.model.service.Placement`. Then whether
what is held has a device of such a kind, on a worker. -/
def asks_for_kind (r : device_request) (kind : UInt32) : Bool := (List.range r.n_parts.toNat).any fun p => part_asks r.parts[p]! kind != 0
def has_one_of_a_kind_asked_for (k : devices_held) (w : queue_worker) (r : device_request) : Bool :=
  (List.range w.shape.n_devices.toNat).any fun d => k.gets[d]! != 0 && asks_for_kind r w.shape.kinds[d]!

/-- Whether what is held has a device of a kind that a request asks for, on a worker that is there and could run the request. Then
whether an action holds such devices. -/
def has_a_kind_asked_for_where_it_could_run (h : queue_history) (k : devices_held) (r : device_request) : Bool :=
  (after h).queue.workers.any fun w => w.id == k.worker && couldRun w.shape r && has_one_of_a_kind_asked_for k w r
def holds_a_kind_asked_for_where_it_could_run (h : queue_history) (o : action_number) (r : device_request) : Bool :=
  (after h).queue.lines.any fun l => l.first == o && l.hold.any fun k => has_a_kind_asked_for_where_it_could_run h k r

/-- How many actions that are older than `a` hold such devices, and whether they are as many as keep one from holding any. -/
def older_holders_of_a_kind_it_asks_for (h : queue_history) (a : action_number) (r : device_request) : how_many :=
  (List.range a).countP fun o => holds_a_kind_asked_for_where_it_could_run h o r
def many_older_hold_a_kind_it_asks_for (h : queue_history) (a : action_number) (r : device_request) : Bool :=
  MAX_HOLDS ≤ older_holders_of_a_kind_it_asks_for h a r

/-- Whether what is held is devices of a worker that is there and could run the request, which would do for it there if the worker
had nothing else to do: `is_good` in `spec.requirements.Placement`. -/
def held_would_do (h : queue_history) (k : devices_held) (r : device_request) : Bool :=
  (after h).queue.workers.any fun w =>
    w.id == k.worker && couldRun w.shape r && Placement.is_good w.shape (allFree w.shape) r k.gets

/-- How many of the devices that are held are not free on a worker. Then the same on the worker that they are of: none if it is not
there. -/
def held_and_not_free (w : queue_worker) (k : devices_held) : how_many :=
  (List.range w.shape.n_devices.toNat).countP fun d => k.gets[d]! != (0 : UInt32) && !w.free[d]!
def busy_of (h : queue_history) (k : devices_held) : how_many :=
  match (after h).queue.workers.find? (·.id == k.worker) with
  | some w => held_and_not_free w k
  | none => 0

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

/-- For each device of a worker, whether it is open: it is free, and none of these holds it. -/
def what_is_open (w : queue_worker) (holds : all_held) : Array Bool :=
  (Array.range w.shape.n_devices.toNat).map fun d => w.free[d]! && !holds.any fun k => k.worker == w.id && k.gets[d]! != 0

/-- Whether devices would do for a request on a worker, of those that are open there, and whether they leave whole every group of
which all is open: `is_good` and `breaks_no_group` in `spec.requirements.Placement`. -/
def would_do_where_open (w : queue_worker) (holds : all_held) (r : device_request) (gets : devices_given) : Bool :=
  Placement.is_good w.shape (what_is_open w holds) r gets
def leaves_groups_whole (w : queue_worker) (holds : all_held) (gets : devices_given) : Bool :=
  Placement.breaks_no_group w.shape (what_is_open w holds) gets

/-- Whether an action waits with that key in the queue, whether it waits with any, and whether it came with that key. -/
def has_key (h : queue_history) (a : action_number) (k : shared_key) : Bool := (after h).queue.keys[a]? == some k
def has_some_key (h : queue_history) (a : action_number) : Bool := (after h).queue.keys[a]?.isSome
def came_with_key (h : queue_history) (a : action_number) (k : shared_key) : Bool := (after h).keyed.contains (a, k)

/-- Whether a worker of that number is the home of a key: where an action of it last started, as the queue remembers. -/
def is_home_of (h : queue_history) (k : shared_key) (w : worker_number) : Bool := (after h).queue.homes.lookup k == some w

/-- Whether an action is sent to that worker if it has room: the home with which the queue looks where the action is to start. -/
def is_sent_home_to (h : queue_history) (a : action_number) (w : worker_number) : Bool := (after h).queue.home a == some w

/-- For how many keys a home is remembered, and for how many it may be. Whether a worker of that number is there. -/
def homes_remembered (h : queue_history) : how_many := (after h).queue.homes.length
def most_homes : how_many := maxHomes
def is_number_of_worker (h : queue_history) (w : worker_number) : Bool := (after h).queue.workers.any (·.id == w)

/-- Whether a start is on that worker. -/
def is_on_worker (s : queue_start) (w : queue_worker) : Bool := s.worker.id == w.id

/-- What is held for the actions that are older than `a`. Then whether these devices would do for a request on a worker, of those
that are free there and not held for such an action: `is_good` in `spec.requirements.Placement`. -/
def held_for_older (h : queue_history) (a : action_number) : all_held :=
  (after h).queue.lines.filterMap fun l => if l.first < a then l.hold else none
def would_do_but_for_older (h : queue_history) (a : action_number) (w : queue_worker) (r : device_request) (gets : devices_given) :
    Bool :=
  would_do_where_open w (held_for_older h a) r gets

/-- Whether none of some starts is of an action that waits with that key, and the same of all that start next. -/
def none_has_key (h : queue_history) (starts : queue_starts) (k : shared_key) : Bool :=
  starts.all fun s => (after h).queue.keys[s.action]? != some k
def none_that_starts_has_key (h : queue_history) (k : shared_key) : Bool := none_has_key h (after h).queue.start.2 k

/-- Whether some starts are fewer than the keys that a home is remembered for. Whether there is room to remember a home for each
action that starts next, with those that are remembered. -/
def are_fewer_than_homes (starts : queue_starts) : Bool := starts.length < maxHomes
def has_room_for_all_that_start (h : queue_history) : Bool :=
  (after h).queue.homes.length + (after h).queue.start.2.length ≤ maxHomes

/-- Whether the server chooses that worker and those devices for a request of an action whose key has that home, or none:
`choose` in `impl.Schedule`, with the rest as for `is_chosen`. No home. -/
def is_chosen_with_home (r : device_request) (able : worker_numbers) (holds : all_held) (home : worker_or_none)
    (workers : queue_workers) (w : queue_worker) (gets : devices_given) : Bool :=
  (choose r able holds home workers).any fun p => p.1 == w && p.2 == gets

/-- Whether an action has a home that is one of the workers which are able to run it, with room for it among what is open there. -/
def has_room_at_home (r : device_request) (able : worker_numbers) (holds : all_held) (home : worker_or_none)
    (workers : queue_workers) : Bool :=
  (home.bind fun id => workers.find? fun w => w.id == id && able.contains w.id).any fun w =>
    (Placement.place w.shape (what_is_open w holds) r).isSome

/-- Whether an action waits and says `exclusive` with that key, whether it waits and says `exclusive` at all, and whether it came
saying so with that key. -/
def waits_exclusive_with (h : queue_history) (a : action_number) (k : shared_key) : Bool :=
  (after h).queue.lines.any fun l => l.waiting.contains a && l.claim == some k
def waits_exclusive (h : queue_history) (a : action_number) : Bool :=
  (after h).queue.lines.any fun l => l.waiting.contains a && l.claim.isSome
def came_exclusive_with (h : queue_history) (a : action_number) (k : shared_key) : Bool := (after h).claimed.contains (a, k)

/-- Whether a start is of an action that says `exclusive` with that key, and whether two keys are one. -/
def starts_exclusive_with (s : queue_start) (k : shared_key) : Bool := s.claim == some k
def is_same_key (k k2 : shared_key) : Bool := k == k2

/-- Whether an action runs on a worker and says `exclusive` with another key than `k`. Whether it waits for what that worker
could run and says `exclusive` with another key than `k`. -/
def runs_exclusive_with_another_key_on (h : queue_history) (b : action_number) (k : shared_key) (w : queue_worker) : Bool :=
  (after h).running.any fun s => s.action == b && s.worker.id == w.id && s.claim.any (· != k)
def waits_exclusive_with_another_key_for (h : queue_history) (b : action_number) (k : shared_key) (w : queue_worker) : Bool :=
  (after h).queue.lines.any fun l => l.waiting.contains b && l.claim.any (· != k) && couldRun w.shape l.request

/-- Whether an action `b` is before an action `a` that says `exclusive` with the key `k`, on a worker: `b` says `exclusive` with
another key, and runs there, or is older than `a` and waits for what that worker could run. -/
def is_before_on (h : queue_history) (b a : action_number) (k : shared_key) (w : queue_worker) : Bool :=
  runs_exclusive_with_another_key_on h b k w || (b < a && waits_exclusive_with_another_key_for h b k w)

/-- Whether a worker is closed to an action that says `exclusive` with a key: some action that came is before it there. Then
whether it is closed to an action that waits, and to one that starts: these say `exclusive` with a key that it is closed to. So
no worker is closed to an action that does not say `exclusive`. -/
def is_closed_to_key (h : queue_history) (a : action_number) (k : shared_key) (w : queue_worker) : Bool :=
  (after h).arrived.any fun p => is_before_on h p.1 a k w
def is_closed_to (h : queue_history) (a : action_number) (w : queue_worker) : Bool :=
  (after h).queue.lines.any fun l => l.waiting.contains a && l.claim.any fun k => is_closed_to_key h a k w
def is_closed_to_start (h : queue_history) (s : queue_start) (w : queue_worker) : Bool :=
  s.claim.any fun k => is_closed_to_key h s.action k w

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

-- An action that comes has the next number, which is larger than that of each that came before: so of two actions, the one with the
-- smaller number is the older, which is what "older" means here. `a` is any action that came before, and `r2` what it asked for.
bool prop_what_comes_later_has_a_larger_number(
    queue_history h, device_request r, said_or_none said, action_number a, device_request r2) {
  if (!came_with(and_then(h, arriving(r, said)), next_number(h), r)) return false;
  return !came_with(h, a, r2) || is_older(a, next_number(h));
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

-- Each worker that joined and was not lost is there, with the devices that it had then, and no other is. `w` is any number of a
-- worker, and `shape` any shape.
--
-- Not covered: in which order the queue has them.
bool prop_the_workers_are_those_that_joined_and_were_not_lost(queue_history h, worker_number w, worker_shape shape) {
  return is_there_with(h, w, shape) == (joined_with(h, w, shape) && !was_lost_number(h, w));
}

-- No two workers have one number: each is there once.
bool prop_no_two_workers_have_one_number(queue_history h, worker_number w) {
  return is_once_at_most(workers_numbered(h, w));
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

-- If any devices would do for a request on a worker with nothing else to do, then the server says that it could run it. `gets` is
-- any devices.
bool prop_a_worker_with_devices_for_something_could_run_it(worker_shape shape, device_request r, devices_given gets) {
  if (!shape_valid(shape) || !request_valid(r) || !would_do_with_nothing_to_do(shape, r, gets)) return true;
  return could_run(shape, r);
}

/-! ## The oldest goes first -/

-- After a `start`, an action waits, though there are devices that do for it on a worker, only if some of these are held for an older one,
-- or the worker is closed to it, which it is only to an action that says `exclusive`: see "Actions that say `exclusive`" below.
-- `gets` is any devices. It is about valid requests and shapes, as the server lets in and takes no others (`spec.claims.Platform`).
bool prop_nothing_waits_without_a_reason(queue_history h, action_number a, device_request r, queue_worker w, devices_given gets) {
  queue_history now = and_then(h, starting);
  if (!waits_for(now, a, r) || !is_worker(now, w)) return true;
  if (!request_valid(r) || !shape_valid(shape_of(w)) || !would_do_now(w, r, gets)) return true;
  return older_holds_one_of(now, a, w, gets) || is_closed_to(now, a, w);
}

-- The oldest goes first. If an action still waits once a younger one started, then what was free on that worker did not do for it, or only
-- with devices that are held for one that is older still, or that worker was closed to it, which it is only to an action that says
-- `exclusive`. `gets` is any devices. It is about valid requests and shapes, as the server lets in and takes no others.
bool prop_the_oldest_goes_first(queue_history h, queue_start s, action_number a, device_request r, devices_given gets) {
  queue_history now = and_then(h, starting);
  if (!starts_next_as(h, s) || !is_older(a, its_action(s)) || !waits_for(now, a, r)) return true;
  if (!request_valid(r) || !shape_valid(shape_of(its_worker(s))) || !would_do_now(its_worker(s), r, gets)) return true;
  return older_holds_one_of(now, a, its_worker(s), gets) || is_closed_to(now, a, its_worker(s));
}

/-! ## Devices that are held -/

-- An action that waits and was overtaken so often that it may hold devices does so after a `start`, if a worker is there that could run it.
-- Or the oldest of those that wait in one line with it does, which goes first. Or as many older ones as keep it from that hold devices
-- of a kind that it asks for, each on a worker that could run it. Or that worker is closed to it, which it is only to an action that
-- says `exclusive`: it begins to hold devices on no worker that is closed to it, as they would have nothing to do until the worker
-- opens. So the oldest that some worker could run and takes now holds some itself, and so does one for which fewer older ones hold
-- such devices, whatever is held elsewhere or is of kinds that it does not ask for. `w` is any worker that could run it.
--
-- Why: our choice. Small actions would keep a large one waiting for ever otherwise.
--
-- Not covered: an action for which as many older ones hold devices of one kind that it asks for. It may hold nothing, though it waits
-- for another kind alone, or for devices of a group in which they hold none.
bool prop_what_is_overtaken_often_holds_devices(queue_history h, action_number a, device_request r, queue_worker w) {
  queue_history now = and_then(h, starting);
  if (!waits_for(now, a, r) || !was_overtaken_often(now, a, r)) return true;
  if (!is_worker(now, w) || !could_run(shape_of(w), r)) return true;
  return oldest_of_its_line_holds(now, a) || many_older_hold_a_kind_it_asks_for(now, a, r) || is_closed_to(now, a, w);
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
  return Platform.is_same_count(most_overtaken, 16);
}

-- One older action that holds devices does not keep another from that: it takes more than one.
--
-- Why: our choice. Otherwise only the oldest of those that a worker could run would ever hold devices there.
--
-- Not covered: how many it takes, which no user is told. And that an action does not start to hold then: without the limit every
-- property here would stay true.
bool prop_one_older_action_that_holds_devices_keeps_none_from_it(void) {
  return Platform.is_less(1, most_older_holders);
}

-- Only the oldest of those that wait in one line holds devices: of those that ask for the same, and say `exclusive` with the same key
-- or do not say it. So no more actions hold devices than there are such lines: see `joins` in `impl.Pool.Steps` for how many are let
-- in. `b` is any other action that waits for the same, and `k` any key.
bool prop_only_the_oldest_of_a_request_holds_devices(
    queue_history h, action_number a, action_number b, device_request r, shared_key k) {
  if (!holds_some(h, a) || !waits_for(h, a, r) || !waits_for(h, b, r)) return true;
  bool both_with_k = waits_exclusive_with(h, a, k) && waits_exclusive_with(h, b, k);
  bool neither = !waits_exclusive(h, a) && !waits_exclusive(h, b);
  if (!both_with_k && !neither) return true;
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

-- Once 16 younger actions have started on workers that could run an older one, no further one gets a device that the older one holds.
-- Those that started before this `start` count, and so do those that start earlier in it. So if forty small actions could start at once,
-- those after the sixteenth get nothing of what the large one holds when the `start` is over.
--
-- `a` is the older one: it waits for `r` and holds `k` after this `start`. `s` is one of those that start. What starts last comes first
-- in the list: `earlier` are those that start before `s`, and `later` those after it. `d` is any device.
bool prop_younger_ones_do_not_get_what_is_held(queue_history h, queue_starts later, queue_start s, queue_starts earlier,
    action_number a, device_request r, devices_held k, uint32_t d) {
  queue_history now = and_then(h, starting);
  if (!starts_next_in_order(h, later, s, earlier) || !holds(now, a, k) || !waits_for(now, a, r)) return true;
  if (!was_overtaken_often_with(h, earlier, a, r) || !is_older(a, its_action(s)) || !is_held_on_worker_of(k, s)) return true;
  if (!is_device_of(its_worker(s), d) || !is_held(k, d)) return true;
  return !is_given(s, d);
}

/-! ## What is held becomes free -/

-- If an action holds devices, and no worker could run any older one that waits, then with a `start` it starts, or it holds devices still.
bool prop_the_oldest_starts_or_holds_devices_still(queue_history h, action_number a) {
  if (!holds_some(h, a) || !no_older_could_run(h, a)) return true;
  return starts_next(h, a) || holds_some(and_then(h, starting), a);
}

-- If the oldest action that some worker could run holds devices before and after a `start`, then some of what it holds after is busy:
-- otherwise it would have started.
bool prop_the_oldest_waits_only_for_what_it_holds(queue_history h, action_number a, devices_held held) {
  queue_history after = and_then(h, starting);
  if (!holds_some(h, a) || !no_older_could_run(h, a) || !holds(after, a, held)) return true;
  return Platform.is_less(0, busy_of(after, held));
}

-- With a `start`, the oldest action that some worker could run keeps what it holds, with as much of it busy, or changes to devices of
-- which fewer are busy. `before` and `now` are what it holds before and after.
bool prop_the_oldest_waits_for_no_more(queue_history h, action_number a, devices_held before, devices_held now) {
  queue_history after = and_then(h, starting);
  if (!holds(h, a, before) || !no_older_could_run(h, a) || !holds(after, a, now)) return true;
  if (Platform.is_less(busy_of(after, now), busy_of(h, before))) return true;
  return now == before && Platform.is_same_count(busy_of(after, now), busy_of(h, before));
}

-- With any event but a `start`, an action holds the same devices still, unless it leaves or their worker is lost.
bool prop_what_is_held_stays_held(queue_history h, queue_event e, action_number a, devices_held k) {
  if (!holds(h, a, k) || is_starting(e) || is_leaving_of(e, a) || is_losing_of(e, worker_held(k))) return true;
  return holds(and_then(h, e), a, k);
}

-- With any event but a `start`, no more of the devices that an action holds become busy, unless it leaves or their worker is lost.
bool prop_no_more_of_what_is_held_becomes_busy(queue_history h, queue_event e, action_number a, devices_held k) {
  if (!holds(h, a, k) || is_starting(e) || is_leaving_of(e, a) || is_losing_of(e, worker_held(k))) return true;
  return Platform.is_at_most(busy_of(and_then(h, e), k), busy_of(h, k));
}

-- Fewer of the devices that an action holds are busy once another action that has some of them is done. `s` is that other action,
-- as it runs.
bool prop_less_of_what_is_held_is_busy_once_an_action_is_done(queue_history h, action_number a, devices_held k, queue_start s) {
  if (!holds(h, a, k) || !runs_as(h, s) || is_same_action(its_action(s), a)) return true;
  if (!is_held_on_worker_of(k, s) || !has_one_that_is_held(s, k)) return true;
  return Platform.is_less(busy_of(and_then(h, leaving(its_action(s))), k), busy_of(h, k));
}

/-! ## Where an action goes -/

-- An action that asks for a single part goes to a worker where all groups that are whole stay so, if there is one. The server chooses `w`
-- and `gets`, of the workers that are `able` to run it. A device is open if it is free and not in `holds`, which are those of older
-- actions, and a group is whole here if all of it is open. `v` is any worker, and `other` any devices.
--
-- Not covered: that the server chooses with these, as the top of the file says. For an action that says `exclusive`, `workers` are
-- those not closed to it. And an action whose key has a home with room, which goes there though it may break up a group.
bool prop_one_part_goes_where_groups_stay_whole(device_request r, worker_numbers able, all_held holds, queue_workers workers,
    queue_worker w, devices_given gets, queue_worker v, devices_given other) {
  if (!asks_for_one_part(r) || !is_chosen(r, able, holds, workers, w, gets)) return true;
  if (!is_among(v, workers) || !is_able(able, v) || !shape_valid(shape_of(v))) return true;
  if (!would_do_where_open(v, holds, r, other) || !leaves_groups_whole(v, holds, other)) return true;
  return leaves_groups_whole(w, holds, gets);
}

/-! ## Where an action with a key goes

An action may come with a key, which it shares with those that use the same setup on a machine. For each key the queue remembers
where an action of it last started, its home, and an action goes there if it can start there now. If it cannot, it goes where it
would go without a key. So a key that is `preferred` never keeps the action itself from starting: the properties above about who
waits, who starts and who goes first are about actions with keys as well, and for one that does not say `exclusive` they name no
reason that has to do with a key. It may make others wait that need what it takes: at its home it may break up a group that would
have stayed whole, or take what a later action needs.

The home of a key is what it was before a round: two actions of a key that start in one round do not know of each other. So if the
key had no home, or no room there, each of them goes where it would without a key, which need not be one worker.

An action that says `exclusive` has a home like any with a key, and goes there if it can start there: the next section says when
a worker is closed to it.

Not covered: which home is forgotten when there are more keys than are remembered. And that an action goes where one of its key
started earlier in the same round: the homes are those from before the round. -/

-- At first no home is remembered. `k` is any key, and `w` any number of a worker.
bool prop_no_home_is_remembered_at_first(shared_key k, worker_number w) {
  return !is_home_of(no_events, k, w);
}

-- An action that waits has in the queue the key that it came with, and no other. `k` is any key.
bool prop_an_action_that_waits_has_the_key_that_it_came_with(queue_history h, action_number a, shared_key k) {
  if (!waits(h, a)) return true;
  return has_key(h, a, k) == came_with_key(h, a, k);
}

-- Only an action that waits has a key in the queue: so no more keys are kept than actions wait.
bool prop_only_an_action_that_waits_has_a_key(queue_history h, action_number a, shared_key k) {
  if (waits(h, a)) return true;
  return !has_key(h, a, k);
}

-- An action with a key is sent to the home of that key, and to no other worker.
bool prop_an_action_is_sent_to_the_home_of_its_key(queue_history h, action_number a, shared_key k, worker_number w) {
  if (!has_key(h, a, k)) return true;
  return is_sent_home_to(h, a, w) == is_home_of(h, k, w);
}

-- An action without a key is sent to no home: it goes where it would if there were no keys.
bool prop_an_action_without_a_key_is_sent_to_no_home(queue_history h, action_number a, worker_number w) {
  if (has_some_key(h, a)) return true;
  return !is_sent_home_to(h, a, w);
}

-- A home is remembered for no more keys than may be.
bool prop_few_homes_are_remembered(queue_history h) {
  return Platform.is_at_most(homes_remembered(h), most_homes);
}

-- A home is remembered for 1000 keys.
--
-- Why: our choice. It is exact, as the README tells users.
bool prop_a_home_is_remembered_for_1000_keys(void) {
  return Platform.is_same_count(most_homes, 1000);
}

-- A home is a worker that is there: so a worker that goes is nobody's home any more, and no action is sent to it.
bool prop_a_home_is_a_worker_that_is_there(queue_history h, shared_key k, worker_number w) {
  if (!is_home_of(h, k, w)) return true;
  return is_number_of_worker(h, w);
}

-- An action that starts does so at the home of its key, if that has room for it. If it starts elsewhere, then on its home what is free
-- after the round did not do for it, or only with devices that are held for an older one, or the home is closed to it, which it is only
-- to an action that says `exclusive`. `w` is the home as it is after the round, and `gets` any devices. `k` is its key, and the home is
-- that from before the round.
--
-- Why: our choice. The setup that actions of its key share is there.
bool prop_an_action_starts_at_the_home_of_its_key_if_it_has_room_there(
    queue_history h, queue_start s, shared_key k, queue_worker w, devices_given gets) {
  queue_history now = and_then(h, starting);
  if (!starts_next_as(h, s) || !has_key(h, its_action(s), k) || !is_home_of(h, k, number_of(w)) || !is_worker(now, w)) return true;
  if (!shape_valid(shape_of(w)) || !request_valid(its_request(s))) return true;
  if (!would_do_but_for_older(now, its_action(s), w, its_request(s), gets) || is_closed_to_start(now, s, w)) return true;
  return is_on_worker(s, w);
}

-- Where an action of a key starts is the home of that key afterwards, if no action of that key starts after it in the same round, and
-- fewer start after it than homes are remembered. What starts last comes first: `later` are those after `s`.
bool prop_where_an_action_of_a_key_starts_is_its_home(
    queue_history h, queue_starts later, queue_start s, queue_starts earlier, shared_key k) {
  if (!starts_next_in_order(h, later, s, earlier) || !has_key(h, its_action(s), k)) return true;
  if (!none_has_key(h, later, k) || !are_fewer_than_homes(later)) return true;
  return is_home_of(and_then(h, starting), k, number_of(its_worker(s)));
}

-- A home is remembered until its worker goes, whatever else happens. `e` is any event but a `start`.
bool prop_a_home_is_remembered_until_its_worker_goes(queue_history h, queue_event e, shared_key k, worker_number w) {
  if (!is_home_of(h, k, w) || is_starting(e) || is_losing_of(e, w)) return true;
  return is_home_of(and_then(h, e), k, w);
}

-- A `start` leaves a home as it is if no action of that key starts, while there is room to remember one for each action that starts.
--
-- Not covered: which are forgotten when there is no room.
bool prop_a_start_leaves_the_homes_of_other_keys(queue_history h, shared_key k, worker_number w) {
  if (!is_home_of(h, k, w) || !none_that_starts_has_key(h, k) || !has_room_for_all_that_start(h)) return true;
  return is_home_of(and_then(h, starting), k, w);
}

-- If an action has no home, or its home is not among the workers that are able to run it, or has no room for it among what is open, it
-- is given the worker and the devices that one without a key is. `home` is its home, or none.
bool prop_an_action_without_room_at_home_goes_where_one_without_a_key_does(device_request r, worker_numbers able, all_held holds,
    worker_or_none home, queue_workers workers, queue_worker w, devices_given gets) {
  if (has_room_at_home(r, able, holds, home, workers)) return true;
  return is_chosen_with_home(r, able, holds, home, workers, w, gets) == is_chosen(r, able, holds, workers, w, gets);
}

/-! ## Actions that say `exclusive`

An action that says `exclusive` with its key wants no action that says so with another key on its worker while it runs, so that
actions of two keys do not run on one worker at once. What the first key set up is still there until the user's script removes
it. Actions that say `preferred`, or have no key, run beside it as ever, and so do those that say `exclusive` with the same key,
on this worker and on others: one key may have several workers at a time.

So such an action may wait, though there is room for it. A worker is closed to it for as long as some action is before it there:
one that says `exclusive` with another key and runs there, or one that is older, says `exclusive` with another key, and waits for
what that worker could run. The second is so that no key keeps a worker for ever while its actions keep coming: between keys,
the oldest goes first. An action that does not say `exclusive` is before nobody, and no worker is closed to it.

No action waits for ever for a key, if each that runs ends and workers are not lost all the time. That is not a property here,
but follows from two that are. Take an action that says `exclusive` and waits, and a worker that could run it. An event puts
nobody before it there who was not before it already: those before it are the ones that ran there when it came, and the ones
that are older, and there are only so many. Each of them that runs there is done some time, and is before nobody then. Each that
waits is older, so the same holds of it first: by the age of the action, each starts some time, here or elsewhere. Once nobody is
before it on a worker, that worker is not closed to it, and it waits for devices alone, as an action without a key does: then
the sections above say when it starts.

An action that waits long enough holds devices, as any does, but it begins to hold them only on a worker that is not closed to
it: on one that is, they would have nothing to do until the other key is done there, and others would wait for them. So while
every worker that could run it is closed to it, it holds nothing, and once one opens, it holds devices there with the next
`start`, if it was overtaken often enough. No worker closes to an action that holds devices there, as nobody new comes before
it.

Not covered: that an action which waits again, as its worker went, is the youngest then, also among keys. And actions on several
machines, which have each of their machines to themselves in any case, and come without a key. -/

-- At first no worker is closed to any action, whatever key it says. `a` is any action, `k` any key, and `w` any worker.
bool prop_no_worker_is_closed_at_first(action_number a, shared_key k, queue_worker w) {
  return !is_closed_to_key(no_events, a, k, w);
}

-- An action that waits says `exclusive` with a key if it came saying so with that key, and not otherwise. `k` is any key.
bool prop_an_action_waits_as_exclusive_if_it_came_so(queue_history h, action_number a, shared_key k) {
  if (!waits(h, a)) return true;
  return waits_exclusive_with(h, a, k) == came_exclusive_with(h, a, k);
}

-- What started says `exclusive` with a key if its action came saying so with that key, and not otherwise. `k` is any key.
bool prop_what_started_is_exclusive_if_it_came_so(queue_history h, queue_start s, shared_key k) {
  if (!has_started_as(h, s)) return true;
  return starts_exclusive_with(s, k) == came_exclusive_with(h, its_action(s), k);
}

-- A worker runs actions that say `exclusive` with one key only, whatever came before. `r` and `s` are two that run on one worker.
--
-- Why: our choice. So actions of two keys do not run on one worker at once. What the first key set up is still there until the user's
-- script removes it.
bool prop_a_worker_runs_exclusive_actions_of_one_key(queue_history h, queue_start r, queue_start s, shared_key k, shared_key k2) {
  if (!runs_as(h, r) || !runs_as(h, s) || !is_on_one_worker(r, s)) return true;
  if (!starts_exclusive_with(r, k) || !starts_exclusive_with(s, k2)) return true;
  return is_same_key(k, k2);
}

-- No action that says `exclusive` starts on a worker that could run an older one which still waits and says `exclusive` with
-- another key: between keys, the oldest goes first. `a` is the older one, `r` what it asks for, and `k2` its key.
--
-- Why: our choice. Otherwise the actions of one key could keep a worker for ever, while one of another key waits for it.
bool prop_no_exclusive_action_starts_before_an_older_one_of_another_key(
    queue_history h, queue_start s, shared_key k, action_number a, device_request r, shared_key k2) {
  queue_history now = and_then(h, starting);
  if (!starts_next_as(h, s) || !starts_exclusive_with(s, k) || !is_older(a, its_action(s))) return true;
  if (!waits_for(now, a, r) || !waits_exclusive_with(now, a, k2) || is_same_key(k, k2)) return true;
  return !could_run(shape_of(its_worker(s)), r);
}

-- No event puts an action before one that waits and says `exclusive`, on a worker that could run it: whoever is before it there
-- after the event, was before it already. So those before it only become fewer. `b` is any action, and `e` any event.
bool prop_nobody_comes_before_an_exclusive_action_that_waits(queue_history h, queue_event e, action_number a, device_request r,
    shared_key k, queue_worker w, action_number b) {
  queue_history now = and_then(h, e);
  if (!waits_for(h, a, r) || !waits_exclusive_with(h, a, k) || !waits(now, a)) return true;
  if (!is_worker(now, w) || !could_run(shape_of(w), r) || !is_before_on(now, b, a, k, w)) return true;
  return is_before_on(h, b, a, k, w);
}

-- What an action holds is never on a worker that is closed to it, so it has no reason to wait but that some of it is busy. `w` is the
-- worker of what it holds.
bool prop_nothing_is_held_on_a_worker_that_is_closed(queue_history h, action_number a, devices_held k, queue_worker w) {
  if (!holds(h, a, k) || !is_worker(h, w) || number_of(w) != worker_held(k)) return true;
  return !is_closed_to(h, a, w);
}

-- An action that is done is before nobody, on any worker.
bool prop_what_is_done_is_before_nobody(queue_history h, action_number b, action_number a, shared_key k, queue_worker w) {
  return !is_before_on(and_then(h, leaving(b)), b, a, k, w);
}

/-! ## Examples -/

-- Where there is nothing, no action is let in, whatever it asks for: here, for nothing at all.
bool witness_nothing_is_let_in_without_workers(void) {
  device_request nothing = {0};
  return !is_let_in(no_events, nothing);
}
