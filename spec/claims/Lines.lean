module

public import CStyle
public import spec.claims.Actions

/-! What is proved of the workers of a platform and of their lines. A worker joins with a name that it gives itself, unlike any other, and
has a line for each action that it can run at a time. A line looks for an action, runs it, and says what came of it. If it finds none it is
idle, until the server wakes it. `spec.claims.Queued` says what the steps are that this is about, and what is not proved of how the server
takes them.

What a worker has is not here: `spec.claims.Platform` says what its words mean, and `spec.claims.Queued` that its actions have devices of
it, and none twice. What an action is told whose worker went is in `spec.claims.Actions`.

A worker that comes back after it was lost is another worker here, with another number and another name.

Not proved:

- That a line that is woken looks again, that it says that it is done, and that a worker has as many lines as it can have actions. An inbox
  is for the next line that looks, and there has to be one.
- That workers give themselves names that no other has. `impl.Workers` gives each 16 random bytes. Two with one name would be one worker to
  the server: the lines of the second would be told the names of devices of the first, which it may not have, and once a line of either
  fails, both are lost, and the name is refused from then on.

Not covered: in which words a worker is refused, or is told that it is gone. Here is only that there are some.

There is no example here that is run, as the build cannot run one: `spec.claims.Queued` says why, and which tests have such states. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

-- What workers, lines and actions have can be told apart, so that a property can ask whether a step changes any of it.
deriving instance DecidableEq for Pool.Steps.Job, Pool.Steps.Member, Pool.Steps.Line, Pool.Steps.Effect

/-- What a worker calls itself, and the same of one that may not be there. What a line gives with which it is woken. -/
abbrev own_name := ByteArray
abbrev own_name_or_none := Option ByteArray
abbrev waker := Nat

/-- What a worker is told that joins: the number of its line, or why it is refused. And what a line is told that looks for an action: one,
with who asked for it and the names of its devices; that there is none; or why it is gone. -/
abbrev join_answer := Except String Nat
abbrev look_answer := Except String (Option (Nat × String))

/-- A line that may not be there. -/
abbrev line_or_none := Option Nat

namespace Lines

/-! ## What the properties ask of the Lean code -/

/-- The step in which a worker of that name joins, which has these items, or has another line. What it is told. -/
def joining (name : own_name) (items : items_said) : pool_step := .join name items
def told_as_it_joins (s : pool_steps) (name : own_name) (items : items_said) : join_answer := ((Queued.state_after s).join name items).1
def is_refused (told : join_answer) : Bool := !told.isOk
def is_given_line (told : join_answer) (line : line_number) : Bool := match told with
  | .ok got => got == line
  | .error _ => false
def says_why_it_is_refused (told : join_answer) : Bool := match told with
  | .ok _ => false
  | .error why => !why.isEmpty

/-- The step in which a line looks for an action, which is woken with `w` if there is none. `gone` is whether the other end of its
connection is. What the line is told. -/
def looking (line : line_number) (w : waker) (gone : Bool) (now : clock_time) : pool_step := .look line w gone now
def told_as_it_looks (s : pool_steps) (line : line_number) (w : waker) (gone : Bool) (now : clock_time) : look_answer :=
  ((Queued.state_after s).look line w gone now).1
def is_told_of_nothing (told : look_answer) : Bool := match told with
  | .ok none => true
  | _ => false
def is_told_that_it_is_gone (told : look_answer) : Bool := !told.isOk
def says_why_it_is_gone (told : look_answer) : Bool := match told with
  | .ok _ => false
  | .error why => !why.isEmpty

/-- Whether a line is told to run an action of that caller, and whether it is told these names of devices with it. -/
def is_told_to_run_for (told : look_answer) (c : caller) : Bool := match told with
  | .ok (some (to, _)) => to == c
  | _ => false
def is_told_to_run (told : look_answer) : Bool := match told with
  | .ok (some _) => true
  | _ => false
def devices_told (told : look_answer) : text := match told with
  | .ok (some (_, devices)) => devices
  | _ => ""

/-- Whether a line is there, and the number of its worker. Whether it has an action, and whether that is one of this caller. -/
def has_line (s : pool_steps) (line : line_number) : Bool := (Queued.state_after s).lines.contains line
def worker_of (s : pool_steps) (line : line_number) : worker_or_none := (Queued.state_after s).lines[line]?.map (·.worker)
def runs_something (s : pool_steps) (line : line_number) : Bool := (Queued.state_after s).lines[line]?.any (·.work.isSome)
def runs_for (s : pool_steps) (line : line_number) (c : caller) : Bool :=
  ((Queued.state_after s).lines[line]?.bind (·.work)).any fun w => (Queued.what_is_of s w.job).any (·.to == c)

/-- What a worker calls itself that is there. What the worker of a line calls itself, if it is there. Whether the worker of a line is
there. Whether two names are the same, of two that are there. -/
def name_of (s : pool_steps) (w : worker_number) : own_name_or_none := (Queued.state_after s).members[w]?.map (·.token)
def is_called (s : pool_steps) (w : worker_number) (name : own_name) : Bool := name_of s w == some name
def worker_of_line_is_called (s : pool_steps) (line : line_number) (name : own_name) : Bool :=
  (worker_of s line).any (is_called s · name)
def worker_of_line_is_there (s : pool_steps) (line : line_number) : Bool := (worker_of s line).any (Queued.is_there s)
def is_same_worker (w v : worker_number) : Bool := w == v

/-- Whether a name is one of those that the last workers had that were lost, of as many as the server remembers. -/
def is_of_the_last_lost (s : pool_steps) (name : own_name) : Bool := ((Pool.Steps.after s).lost.take Pool.Steps.maxGone).contains name

/-- Whether a step leaves all that the server has as it is, and nobody is woken or answered after it. Only the numbers that the next action,
worker, line and name get may be others. -/
def changes_nothing (s : pool_steps) (next : pool_step) : Bool :=
  let (old, new) := (Queued.state_after s, next.run (Queued.state_after s))
  let queue := { new.queue with nextAction := old.queue.nextAction, nextWorker := old.queue.nextWorker }
  Queued.is_same_queue queue old.queue && new.names.numbers.toList == old.names.numbers.toList && new.gone == old.gone &&
    new.went == old.went && new.jobs.toList == old.jobs.toList && new.waiting.toList == old.waiting.toList &&
    new.members.toList == old.members.toList && new.lines.toList == old.lines.toList && new.flush.1.isEmpty

/-- The shape of a worker with these items, with numbers for the names of its kinds and types: nothing if these are too many. -/
def shape_that_joins (s : pool_steps) (items : items_said) : shape_made := (Queued.state_after s).named (Platform.shapeOf items)

/-- The names of kinds and types that a worker with these items has, and those that an action asks for. Whether an action is refused for
them: it has no request then. -/
def names_of_worker (items : items_said) : text_list := (Platform.laid items).names
def names_of_action (asked : all_asked) : text_list := asked.names
def request_that_is_asked (s : pool_steps) (asked : all_asked) : request_made :=
  (Queued.state_after s).named asked.request Pool.Steps.maxAskedNames

/-- The names in use: a worker that is there has such a kind or type, or one that went and is remembered, or an action without an answer
asks for it. -/
def names_in_use (s : pool_steps) : text_list :=
  let state := Queued.state_after s
  let used := state.queue.workers.flatMap (Platform.numbersOfShape ·.shape) ++
    state.jobs.toList.flatMap (Platform.numbersOfRequest ·.2.request) ++ state.went.flatMap (Platform.numbersOfShape ·.1)
  (state.names.numbers.toList.filter fun (_, number) => used.contains number).map (·.1)

/-- Whether some name is not in use. How many names are in use with these, each counted once. -/
def has_a_new_name (s : pool_steps) (names : text_list) : Bool := names.any fun name => !(names_in_use s).contains name
def how_many_with (s : pool_steps) (names : text_list) : how_many := (names_in_use s ++ names).eraseDups.length

/-- The most names, and the most with which an action may add one. Whether so many more names would have no number: each new name gets the
next, up to 2 ^ 32, and none is given twice. -/
def most_names : how_many := Platform.maxNames
def most_names_for_actions : how_many := Platform.maxNames / 2
def has_no_numbers_for (s : pool_steps) (n : how_many) : Bool := 2 ^ 32 ≤ (Queued.state_after s).names.next + n

/-- Whether a step is that some line fails, that this one does, or that this one says what came of its action. -/
def is_failure (next : pool_step) : Bool := next matches .fail _ _ _
def is_failure_of (next : pool_step) (line : line_number) : Bool := match next with
  | .fail n _ _ => n == line
  | _ => false
def is_finish_of (next : pool_step) (line : line_number) : Bool := match next with
  | .finish n _ => n == line
  | _ => false

/-- The line that fails in a step, or that looks in it while its other end is gone: none in any other step. Whether a line, if it is one,
is of that worker, and whether it has an action. -/
def line_of_the_step (next : pool_step) : line_or_none := Actions.line_that_goes next
def is_line_of (s : pool_steps) (line : line_or_none) (w : worker_number) : Bool := (line.bind (worker_of s ·)) == some w
def is_line_of_worker (s : pool_steps) (line : line_number) (w : worker_number) : Bool := worker_of s line == some w
def is_line_that_runs_something (s : pool_steps) (line : line_or_none) : Bool := line.any (runs_something s)

/-- Whether a step is that a line looks and is told that it is gone. Whether it is that a line looks, which then has this action. -/
def is_look_of_a_line_that_is_gone (s : pool_steps) (next : pool_step) (line : line_number) : Bool := match next with
  | .look n w gone now => n == line && is_told_that_it_is_gone (told_as_it_looks s n w gone now)
  | _ => false
def is_look_of_a_line_that_takes (s : pool_steps) (next : pool_step) (w : worker_number) (a : action_at_worker) : Bool := match next with
  | .look n _ _ _ => Queued.has (Queued.and_then_step s next) w (Actions.on_line n) a
  | _ => false
def in_the_inbox : place_at_worker := .inbox

/-- Whether a line is idle and is woken with that, and whether it is an idle one of that worker. Whether it was idle before a step and is
after it, with one waker. Whether a step is that a line looks and gives that waker. Whether a waker is called after a step. -/
def is_idle_with (s : pool_steps) (line : line_number) (w : waker) : Bool :=
  (Queued.state_after s).members.toList.any fun (_, m) => m.idle.contains (line, w)
def is_idle_line_of (s : pool_steps) (w : worker_number) (line : line_number) : Bool :=
  (Queued.state_after s).members[w]?.any (·.idle.any (·.1 == line))
def is_idle_as_before (s : pool_steps) (next : pool_step) (line : line_number) : Bool :=
  (Queued.state_after s).members.toList.any fun (_, m) =>
    m.idle.any fun (n, w) => n == line && is_idle_with (Queued.and_then_step s next) line w
def is_look_with (next : pool_step) (line : line_number) (w : waker) : Bool := match next with
  | .look n v _ _ => n == line && v == w
  | _ => false
def wakes (s : pool_steps) (next : pool_step) (w : waker) : Bool := (next.run (Queued.state_after s)).flush.1.contains (.wake w)
def has_empty_inbox (s : pool_steps) (w : worker_number) : Bool := (Queued.state_after s).members[w]?.any (·.inbox.isEmpty)

/-- What the worker of a line said that it has when it joined, with its first line. How the action of a line started, and whether that one
is to be told which devices it has. -/
def items_of_line (s : pool_steps) (line : line_number) : items_said :=
  ((worker_of s line).bind fun w => (Pool.Steps.after s).joined.lookup w).getD []
def start_on_line (s : pool_steps) (line : line_number) : Option Schedule.Start :=
  ((Queued.state_after s).lines[line]?.bind (·.work)).map (·.start)
def wants_to_know_its_devices (s : pool_steps) (line : line_number) : Bool :=
  ((Queued.state_after s).lines[line]?.bind (·.work)).any fun w => (Queued.what_is_of s w.job).any (·.wanted.says)

/-- The devices of a worker with these items that a start gives to a part, in order. Their names: with a space between those of one part,
and a semicolon between parts. -/
def devices_of_part (items : items_said) (start : queue_start) (part : Nat) : List Nat :=
  (List.range (Platform.names_given items)).filter fun d => start.gets[d]!.toNat == part + 1
def names_of_devices (items : items_said) (start : Option Schedule.Start) : text := match start with
  | none => ""
  | some start => ";".intercalate <| (List.range start.request.n_parts.toNat).map fun part =>
      " ".intercalate <| (devices_of_part items start part).map ((Platform.deviceNames items)[·]!)

end Lines

open Queued Actions Lines

/-! ## A worker joins -/

-- A worker that joins, or has one more line, gets a line that was not there before, and has nothing to run.
--
-- Why: an action that is on a line is run by whoever has that line. Two that have one would both run it.
bool prop_a_line_that_joins_is_new(pool_steps steps, own_name name, items_said items, line_number line) {
  if (!is_given_line(told_as_it_joins(steps, name, items), line)) return true;
  pool_steps then = and_then_step(steps, joining(name, items));
  return !has_line(steps, line) && !runs_something(then, line);
}

-- The line that a worker gets is there then, and is one of the worker of that name.
--
-- Not covered: what a worker says that it has when it joins with the name of one that is there. That is not looked at, as it is to be one
-- more line of that worker.
bool prop_a_line_that_joins_is_of_the_worker_of_that_name(pool_steps steps, own_name name, items_said items, line_number line) {
  return !is_given_line(told_as_it_joins(steps, name, items), line)
      || worker_of_line_is_called(and_then_step(steps, joining(name, items)), line, name);
}

-- A worker that joins is refused only for one of these:
--
-- 1. It is one of the last that were lost.
-- 2. It has too many names of kinds and types, as `prop_a_worker_is_refused_for_its_names_only_if_they_are_too_many` says.
-- 3. It has no devices, or its groups make no sense.
bool prop_a_worker_is_refused_for_a_reason(pool_steps steps, own_name name, items_said items) {
  if (!is_refused(told_as_it_joins(steps, name, items)) || is_of_the_last_lost(steps, name)) return true;
  shape_made made = shape_that_joins(steps, items);
  if (Platform.is_no_shape(made)) return true;
  return !shape_valid(Platform.shape_in(made)) || Platform.shape_in(made).n_devices == 0;
}

-- A worker that is refused is told something.
--
-- Why: whoever started it is to see why it does not run anything.
bool prop_a_worker_that_is_refused_is_told_why(pool_steps steps, own_name name, items_said items) {
  return !is_refused(told_as_it_joins(steps, name, items)) || says_why_it_is_refused(told_as_it_joins(steps, name, items));
}

-- A worker that is refused changes nothing.
bool prop_a_worker_that_is_refused_changes_nothing(pool_steps steps, own_name name, items_said items) {
  return !is_refused(told_as_it_joins(steps, name, items)) || changes_nothing(steps, joining(name, items));
}

-- None of the last workers that were lost comes back under its name. How many of them are remembered is our choice: `Pool.Steps.maxGone`.
--
-- Why: another line of it may still run something, on devices that would be given out again.
bool prop_a_lost_worker_stays_away(pool_steps steps, own_name name, items_said items) {
  return !is_of_the_last_lost(steps, name) || is_refused(told_as_it_joins(steps, name, items));
}

/-! ## The names of kinds and types -/

-- Whether names are too many: one of them is not in use, and with those in use they are more than `most`. Or there are no numbers left for
-- them, which is so once the server has given some 2 ^ 32.
bool are_too_many_names(pool_steps steps, text_list names, how_many most) {
  if (!has_a_new_name(steps, names)) return false;
  return how_many_with(steps, names) > most || has_no_numbers_for(steps, how_many_with(steps, names));
}

-- A worker is refused for its names only if they are too many.
--
-- Why: so it is not refused for names that were used once, nor for names that others have.
bool prop_a_worker_is_refused_for_its_names_only_if_they_are_too_many(pool_steps steps, items_said items) {
  return !Platform.is_no_shape(shape_that_joins(steps, items)) || are_too_many_names(steps, names_of_worker(items), most_names);
}

-- An action is refused for its names only if they are too many, for which half as many do.
--
-- Why: the other half is for workers, however much is asked for before they come.
bool prop_an_action_is_refused_for_its_names_only_if_they_are_too_many(pool_steps steps, all_asked asked) {
  return !Platform.is_no_request(request_that_is_asked(steps, asked))
      || are_too_many_names(steps, names_of_action(asked), most_names_for_actions);
}

/-! ## Who is who -/

-- No two workers have one name. So lines that joined with one name have one worker.
bool prop_no_two_workers_have_one_name(pool_steps steps, worker_number w, worker_number v, own_name name) {
  return !is_called(steps, w, name) || !is_called(steps, v, name) || is_same_worker(w, v);
}

-- A worker keeps its name.
bool prop_a_worker_keeps_its_name(pool_steps steps, pool_step next, worker_number w, own_name name) {
  pool_steps then = and_then_step(steps, next);
  return !is_called(steps, w, name) || !is_there(then, w) || is_called(then, w, name);
}

-- A line keeps its worker.
bool prop_a_line_keeps_its_worker(pool_steps steps, pool_step next, line_number line) {
  pool_steps then = and_then_step(steps, next);
  return !has_line(steps, line) || !has_line(then, line) || worker_of(then, line) == worker_of(steps, line);
}

/-! ## Who goes -/

-- A line stays, whatever other lines, workers and actions do. It goes only if it fails itself, or looks and is told that it is gone.
bool prop_a_line_stays_until_it_goes(pool_steps steps, pool_step next, line_number line) {
  if (!has_line(steps, line) || has_line(and_then_step(steps, next), line)) return true;
  return is_failure_of(next, line) || is_look_of_a_line_that_is_gone(steps, next, line);
}

-- A line is told that it is gone only if it was already, or has nothing to run, and its worker was lost or its other end is gone.
--
-- Why: so what a line runs is not in vain. It says what came of it also if its worker was lost by then.
bool prop_a_line_is_told_that_it_is_gone_for_a_reason(pool_steps steps, line_number line, waker w, bool gone, clock_time now) {
  if (!is_told_that_it_is_gone(told_as_it_looks(steps, line, w, gone, now)) || !has_line(steps, line)) return true;
  return !runs_something(steps, line) && (gone || !worker_of_line_is_there(steps, line));
}

-- A line that is told that it is gone is so from then on.
--
-- Why: nobody looks for it any more. Else the lines of lost workers would pile up.
bool prop_a_line_that_is_told_that_it_is_gone_is_so(pool_steps steps, line_number line, waker w, bool gone, clock_time now) {
  return !is_told_that_it_is_gone(told_as_it_looks(steps, line, w, gone, now))
      || !has_line(and_then_step(steps, looking(line, w, gone, now)), line);
}

-- A line that is gone is told something.
--
-- Why: whoever started the worker is to see why it ended.
bool prop_a_line_that_is_gone_is_told_why(pool_steps steps, line_number line, waker w, bool gone, clock_time now) {
  look_answer told = told_as_it_looks(steps, line, w, gone, now);
  return !is_told_that_it_is_gone(told) || says_why_it_is_gone(told);
}

-- A worker is lost in a step if one of its lines fails, or is found gone when it looks and has nothing to run, and for no other reason.
--
-- Why: the lines of a worker end together. So if one has ended, the worker is taken for gone, also while another line of it still runs
-- something. That line may still say what came of it.
bool prop_a_worker_is_lost_with_one_of_its_lines(pool_steps steps, pool_step next, worker_number w) {
  if (!is_there(steps, w)) return true;
  bool goes = is_line_of(steps, line_of_the_step(next), w)
      && (is_failure(next) || !is_line_that_runs_something(steps, line_of_the_step(next)));
  return is_there(and_then_step(steps, next), w) == !goes;
}

/-! ## An action stays with its worker -/

-- A line keeps its action until it says what came of it, or fails itself: also if its worker is lost, or nobody wants the action any more.
bool prop_a_line_keeps_its_action_until_it_is_done(pool_steps steps, pool_step next, worker_number w, line_number line,
    action_at_worker a) {
  if (!has(steps, w, on_line(line), a) || has(and_then_step(steps, next), w, on_line(line), a)) return true;
  return is_finish_of(next, line) || is_failure_of(next, line);
}

-- What is in the inbox of a worker stays there until a line of it looks and takes it, or the worker is lost.
--
-- Why: no line was idle when it started, and the next one that looks is to find it. Its devices are taken meanwhile, and back in the queue
-- it would be the youngest.
bool prop_an_action_stays_in_the_inbox_until_a_line_takes_it(pool_steps steps, pool_step next, worker_number w, action_at_worker a) {
  pool_steps then = and_then_step(steps, next);
  if (!has(steps, w, in_the_inbox, a) || has(then, w, in_the_inbox, a)) return true;
  return is_look_of_a_line_that_takes(steps, next, w, a) || !is_there(then, w);
}

/-! ## A line looks for an action -/

-- What a line is told to run is an action that it has from then on, for whoever asked for that one.
bool prop_a_line_has_what_it_is_told_to_run(pool_steps steps, line_number line, waker w, bool gone, clock_time now, caller c) {
  return !is_told_to_run_for(told_as_it_looks(steps, line, w, gone, now), c)
      || runs_for(and_then_step(steps, looking(line, w, gone, now)), line, c);
}

-- A line that has an action is told of that one, however often it looks, also if its other end is gone. That it keeps it then, and its
-- worker stays, is said above.
bool prop_a_line_that_has_an_action_is_told_of_it(pool_steps steps, line_number line, waker w, bool gone, clock_time now, caller c) {
  return !runs_for(steps, line, c) || is_told_to_run_for(told_as_it_looks(steps, line, w, gone, now), c);
}

-- With an action that wants to know its devices, a line is told the names of those that the queue gave it, of the devices that the worker
-- said that it has when it joined, with its first line: with a space between those of one part, in order, and a semicolon between parts.
-- With any other it is told none.
--
-- Why: an action that gets two GPUs of eight is to use these, and the other six are for others.
bool prop_a_line_is_told_the_names_of_its_devices(pool_steps steps, line_number line, waker w, bool gone, clock_time now) {
  look_answer told = told_as_it_looks(steps, line, w, gone, now);
  pool_steps then = and_then_step(steps, looking(line, w, gone, now));
  if (!is_told_to_run(told)) return true;
  if (!wants_to_know_its_devices(then, line)) return Platform.has_no_character(devices_told(told));
  return Affinity.is_same_text(devices_told(told), names_of_devices(items_of_line(then, line), start_on_line(then, line)));
}

/-! ## Idle lines -/

-- A line that is told that there is nothing is idle, and is woken as it said, or as it said when it looked before.
bool prop_a_line_that_is_told_of_nothing_is_idle(pool_steps steps, line_number line, waker w, bool gone, clock_time now) {
  pool_step look = looking(line, w, gone, now);
  if (!is_told_of_nothing(told_as_it_looks(steps, line, w, gone, now))) return true;
  return is_idle_with(and_then_step(steps, look), line, w) || is_idle_as_before(steps, look, line);
}

-- A line is idle only since it looked itself, and is woken as it said then.
--
-- Why: a line that does not know that it is idle does not wait for its waker, and what it is given is not run.
bool prop_a_line_is_idle_only_since_it_looked(pool_steps steps, pool_step next, line_number line, waker w) {
  return !is_idle_with(and_then_step(steps, next), line, w) || is_idle_with(steps, line, w) || is_look_with(next, line, w);
}

-- A line is idle only while there is nothing for it: it is there, a line of that worker, and has no action, and the inbox of the worker is
-- empty.
--
-- Why: else an action would wait for a line to look, and the line for something to come.
bool prop_an_idle_line_has_nothing_to_do(pool_steps steps, worker_number w, line_number line) {
  if (!is_idle_line_of(steps, w, line)) return true;
  return is_line_of_worker(steps, line, w) && !runs_something(steps, line) && has_empty_inbox(steps, w);
}

-- Once a line is not idle any more, because it has an action or its worker is lost, it is woken.
bool prop_a_line_that_is_idle_no_more_is_woken(pool_steps steps, pool_step next, line_number line, waker w) {
  return !is_idle_with(steps, line, w) || is_idle_with(and_then_step(steps, next), line, w) || wakes(steps, next, w);
}
