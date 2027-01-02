module

public import CStyle
public import spec.claims.Metadata.Rules

/-! What is proved of what a result says of the run that made it, REAPI's `ExecutedActionMetadata`, by the rules of
`spec.claims.Metadata.Rules`: what a clock's answer counts as, the times and the worker's name that `Metadata.stamped` makes of
what the server's clock said and of what the worker tells, what a worker calls itself, of which commands it tells and what
their actions end with, and what the server makes of a worker's result with that (`Metadata.made`). Each property holds for
every argument: the first lines say when it is about them.

REAPI says what each field is, and requires nothing of them: ExecutedActionMetadata, "The name of the worker which ran the
execution.", "When was the action added to the queue.", "When the worker received the action.", and so on for each time. What
Bazel makes of them is in `spec.external.bazel.Execution`. The order of the times, and what a name may be, are our rules. Not
filled in: `virtual_execution_duration`, which would be the time of a clock that the timeout goes by, and `auxiliary_metadata`.

Which machine is named for an action that ran on several is in `spec.claims.Combine`.

The properties are about values: a name, nine times, and whether a result says something of a run by itself. None of them is
about bytes, so none rests on how a message is encoded or decoded.

Not proved, each for what is between the rules and the result. `spec/tested/Metadata.md` says what the tests check of it:

- That the readings are the clock's at these moments: `impl.Execution` asks the clock of the machine that it is on, between
  reading blobs, writing files and waiting for a process. The clock is the system's for the time of day, which can be set, and
  Lean's standard library asks it. `impl.ExecutionTest` has an action that sleeps, whose times are that far apart and lie
  between two readings of the test's own.
- That the name is the one of the worker that ran the action: `impl.Main` has a worker's names from the arguments of its process
  and from the system, which may not say one, and the worker says what it is called with each result, over a socket if it is
  another process. `impl.WorkersTest` has two workers with names, and an action that each of them is seen to take.
- That `impl.Execution` and `impl.Workers` hand on what was read and said, ask `Metadata.made` for each result with what is so
  of it, answer and store what that says and nothing of a worker that it refuses, and take such a worker for one that went
  away, as for all else that does not decode: threads, sockets and the storage are between. `impl.ExecutionTest` and
  `impl.WorkersTest` have that, also for workers that say times out of order or before the server's, names that may not be in a
  result, and results that say something of a run by themselves.
- That a cached result has what was stored with it. The model has all of a result but its digests as bytes, `rest`, and
  `prop_Execute_answers_with_what_was_cached` in `spec.external.reapi.Execution` says that they are the ones stored. That the
  server's action cache does as the model is in `spec.claims.ActionCache`. The tests with Bazel see the time of the first run in what
  Bazel gets from the cache.

Left unproved though it could be proved, for less work and not because it has to be so, as for every message of `Execute`, which
`spec/COVERAGE.md` lists as unproved:

- That the message which `impl.ExecutionMessages` encodes has the name and the times in REAPI's fields, and that decoding gives
  them back. `impl.ExecutionTest` encodes and decodes examples, and the tests with Bazel have Bazel read them.
- That `impl.ExecutionMessages` finds an `execution_metadata` in a worker's result whenever a client that decodes the result
  would, and that a result to which one is added then has just that one. It looks for a field of that number, of any kind, and
  takes a result that it cannot read for one that has it. `impl.ExecutionTest` and `impl.WorkersTest` have examples, and count
  the fields of results. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

/-- What a worker tells of a run, what a worker is called, and the name of a machine, if it has one. -/
abbrev run_told := Metadata.Ran
abbrev worker_name := String
abbrev node_name := Option String

/-- What a clock answered: nanoseconds since 1970, which may be below 0, or nothing. How a command finished. What a worker hands
in for an action. -/
abbrev clock_answer := Option Int
abbrev how_it_finished := Metadata.Finished
abbrev handed_in := Metadata.Handed

namespace Metadata

/-! ## What the properties ask of the Lean code -/

/-- What an answer of a clock counts as. Whether the clock said nothing, a time before 1970, or so many nanoseconds after it. -/
def reading_of (said : clock_answer) : UInt64 := Metadata.reading said
def said_nothing (said : clock_answer) : Bool := said.isNone
def said_before_1970 (said : clock_answer) : Bool := said.any (· < 0)
def said_nanoseconds (said : clock_answer) (nanoseconds : UInt64) : Bool := said = some (Int.ofNat nanoseconds.toNat)

/-- The nine moments of an action, in the order in which it goes through them: it is given to the workers, a worker takes it,
begins to get the inputs, has them, starts the command, sees it end, begins to store what it left, has stored it, and is done. In
REAPI's words: `queued`, `worker_start`, `input_fetch_start`, `input_fetch_completed`, `execution_start`, `execution_completed`,
`output_upload_start`, `output_upload_completed`, `worker_completed`. -/
def moments (r : Metadata.Readings) : List UInt64 :=
  [r.queued, r.workerStart, r.fetchStart, r.fetchEnd, r.executionStart, r.executionEnd, r.uploadStart, r.uploadEnd, r.workerCompleted]

/-- What the clocks said at moment `i`, from 0 on: the server's said `queued` at the first, and the others are as the worker tells
them. 0 if there is no such moment. -/
def reading_at (queued : UInt64) (told : run_told) (i : UInt32) : UInt64 :=
  (moments { told.readings with queued }).getD i.toNat 0

/-- The time that the result has for moment `i`. -/
def time_at (queued : UInt64) (told : run_told) (i : UInt32) : UInt64 :=
  (moments (Metadata.stamped queued told).readings).getD i.toNat 0

/-- The seconds of a time since 1970, and the nanoseconds beyond them, as the result's `Timestamp` has them. -/
def seconds_of (time : UInt64) : UInt64 := Metadata.seconds time
def nanos_of (time : UInt64) : UInt64 := Metadata.nanos time

/-- What the worker says it is called, and what the result calls it. -/
def name_told (told : run_told) : worker_name := told.worker
def name_in_result (queued : UInt64) (told : run_told) : worker_name := (Metadata.stamped queued told).worker

/-- What a worker calls itself whose machine has this name, or none, on a host of this name. -/
def name_of_worker (machine : node_name) (host : worker_name) : worker_name := Metadata.called machine host

def has_name (machine : node_name) : Bool := machine.isSome
def is_name (machine : node_name) (name : worker_name) : Bool := machine = some name

/-- Whether a name has at least one byte, and at most so many. -/
def has_bytes_up_to (name : worker_name) (most : UInt64) : Bool := 1 ≤ name.utf8ByteSize && name.utf8ByteSize ≤ most.toNat

/-- Whether none of its characters is one that is to do something: the 32 below the space, of which the escape is one, the one
that deletes, which is number 127, and the 32 after that. -/
def has_no_control_character (name : worker_name) : Bool :=
  name.toList.all fun c => 32 ≤ c.toNat && (c.toNat < 127 || 160 ≤ c.toNat)

def is_same_name (a b : worker_name) : Bool := a = b

/-- How a command can finish, and whether its worker tells of its run then. -/
def EXITED : how_it_finished := .exited
def TIMED_OUT : how_it_finished := .timedOut
def STOPPED : how_it_finished := .stopped
def finished_as (how other : how_it_finished) : Bool := how = other
def tells_of_its_run (how : how_it_finished) : Bool := how.tells
def status_it_ends_with (how : how_it_finished) : rpc_code := how.status

/-- Of what a worker hands in: whether its result says something of a run by itself, and whether the worker tells of a run, and
of this one. -/
def says_something_itself (h : handed_in) : Bool := h.own
def tells_of_run (h : handed_in) : Bool := h.ran.isSome
def tells_of (h : handed_in) (told : run_told) : Bool := h.ran = some told

/-- What the server makes of it, for an action that it gave out at `queued`: whether the worker is not believed, whether the
result says something of its run, and whether it says what `Metadata.stamped` makes of a run that is told, which the properties
below are about. Once: `Metadata.Made` has one or none. -/
def is_not_believed (queued : UInt64) (h : handed_in) : Bool := Metadata.made queued h = .refused
def stamps_result (queued : UInt64) (h : handed_in) : Bool := match Metadata.made queued h with
  | .stamped _ => true
  | _ => false
def stamps_result_with (queued : UInt64) (h : handed_in) (told : run_told) : Bool :=
  Metadata.made queued h = .stamped (Metadata.stamped queued told)

/-- Examples: a worker whose clock was set back by an hour while the command ran, and one whose clock is behind the server's. -/
def example_name : worker_name := "worker-1"
def set_back : run_told := { worker := example_name, readings := {
  workerStart := 5001, fetchStart := 5002, fetchEnd := 5003, executionStart := 5004, executionEnd := 1404
  uploadStart := 1405, uploadEnd := 1406, workerCompleted := 1407 } }
def behind : run_told := { worker := example_name, readings := {
  workerStart := 101, fetchStart := 102, fetchEnd := 103, executionStart := 104, executionEnd := 2104
  uploadStart := 2105, uploadEnd := 2106, workerCompleted := 2107 } }

/-- What a worker hands in that tells of a run beside a result which says nothing of one. -/
def plainly_told (told : run_told) : handed_in := { own := false, ran := some told }

/-- A name with an escape in it, as a terminal takes for the start of an order. -/
def name_with_escape : run_told := { worker := "a\x1b[2Jb", readings := {} }

end Metadata

open Metadata

/-! ## The clock -/

-- What a clock says is the reading. If it cannot be read, or says a time before 1970, the reading is 0, as if nobody had read it.
--
-- Not covered: a time too late for 64 bits, some 580 years after 1970.
bool prop_a_clock_reads_what_it_says_or_nothing(clock_answer said, uint64_t nanoseconds) {
  if (said_nothing(said) || said_before_1970(said)) return reading_of(said) == 0;
  if (!said_nanoseconds(said, nanoseconds)) return true;
  return reading_of(said) == nanoseconds;
}

/-! ## The times -/

-- How many moments an action has.
const uint32_t MOMENTS = 9;

-- The times of a result are in order, whatever the clocks said: none is before the one of the moment before it. `i` is any moment but the
-- last.
--
-- Why: our choice. Bazel takes the time between two of them for how long something took.
bool prop_the_times_of_a_result_are_in_order(uint64_t queued, run_told told, uint32_t i) {
  if (i >= MOMENTS - 1) return true;
  return time_at(queued, told, i) <= time_at(queued, told, i + 1);
}

-- The time at which the worker took the action is as its clock said. Each later time is what its clock said then, unless the time before it
-- is later: then it is that one. For example, readings of 5, 9, 7 and 12 give the times 5, 9, 9 and 12.
--
-- Why: our choice. With a clock that does not go back, each time is its reading.
bool prop_a_workers_time_is_its_reading_or_the_time_before(uint64_t queued, run_told told, uint32_t i) {
  if (i == 0 || i >= MOMENTS) return true;
  if (i == 1) return time_at(queued, told, 1) == reading_at(queued, told, 1);
  if (time_at(queued, told, i) < reading_at(queued, told, i)) return false;
  return time_at(queued, told, i) == reading_at(queued, told, i) || time_at(queued, told, i) == time_at(queued, told, i - 1);
}

-- The action was given out when the server's clock said so, or when the worker took it if that is earlier.
--
-- Why: our choice. The two clocks disagree if it is earlier, and nothing is known of how long the action waited.
bool prop_queued_is_the_earlier_of_the_servers_reading_and_the_workers_first(uint64_t queued, run_told told) {
  uint64_t taken = reading_at(queued, told, 1);
  return time_at(queued, told, 0) == (queued <= taken ? queued : taken);
}

-- So the worker's times do not depend on the server's clock: they are the same whatever that said, `queued` or `other`. How long the worker
-- took for each part is as its own clock measured it, also if the two clocks disagree.
bool prop_the_workers_times_are_its_own(uint64_t queued, uint64_t other, run_told told, uint32_t i) {
  if (i == 0 || i >= MOMENTS) return true;
  return time_at(queued, told, i) == time_at(other, told, i);
}

-- A clock that was set back while the command ran: the command is said to have ended when it started, and not before. What
-- was read after that is earlier still, so the later times are the same.
bool witness_a_clock_that_was_set_back(void) {
  if (time_at(5000, set_back, 4) != 5004 || reading_at(5000, set_back, 5) != 1404) return false;
  return time_at(5000, set_back, 0) == 5000 && time_at(5000, set_back, 5) == 5004 && time_at(5000, set_back, 8) == 5004;
}

-- A worker whose clock is behind the server's: the command still took the 2000 that the worker measured, and the action is
-- said to have been given out when the worker took it.
bool witness_a_worker_whose_clock_is_behind(void) {
  return time_at(9000, behind, 0) == 101 && time_at(9000, behind, 4) == 104 && time_at(9000, behind, 5) == 2104;
}

-- Every time is within what protobuf allows for a `Timestamp`, and nothing of it is lost.
--
-- Why: protobuf's library throws in Bazel for one that is not within it (`spec.external.bazel.Execution`).
-- google/protobuf/timestamp.proto, Timestamp, `seconds`: "0001-01-01T00:00:00Z to 9999-12-31T23:59:59Z", whose last second is
-- 253402300799 after 1970, and `nanos`: "Must be between 0 and 999,999,999 inclusive."
bool prop_a_time_is_a_timestamp(uint64_t time) {
  if (seconds_of(time) > 253402300799 || nanos_of(time) > 999999999) return false;
  return seconds_of(time) * 1000000000 + nanos_of(time) == time;
}

/-! ## The worker's name -/

-- The most bytes of a worker's name in a result. That is our choice: a host's name has fewer.
const uint64_t MAX_WORKER_NAME_BYTES = 255;

-- If the machine of a worker has a name, for actions on several machines, the worker calls itself by that. If not, by the name of its host.
bool prop_a_worker_has_the_name_of_its_machine_or_else_of_its_host(node_name machine, worker_name host, worker_name name) {
  if (has_name(machine)) return !is_name(machine, name) || is_same_name(name_of_worker(machine, host), name);
  return is_same_name(name_of_worker(machine, host), host);
}

-- A name in a result has at least one byte, no more than it may, and no control character, whatever a worker says that it is called.
--
-- Why: our choice. Whatever shows the name to somebody, such as a terminal, is not told to do anything by it.
bool prop_a_name_in_a_result_is_short_and_plain(uint64_t queued, run_told told) {
  worker_name name = name_in_result(queued, told);
  return has_bytes_up_to(name, MAX_WORKER_NAME_BYTES) && has_no_control_character(name);
}

-- If a worker calls itself by a name that is so, the result has that name.
bool prop_a_short_and_plain_name_of_a_worker_is_kept(uint64_t queued, run_told told) {
  if (!has_bytes_up_to(name_told(told), MAX_WORKER_NAME_BYTES) || !has_no_control_character(name_told(told))) return true;
  return is_same_name(name_in_result(queued, told), name_told(told));
}

bool witness_a_name_is_kept(void) {
  return has_bytes_up_to(example_name, MAX_WORKER_NAME_BYTES) && has_no_control_character(example_name)
      && is_same_name(name_in_result(5000, set_back), example_name);
}

-- One with an escape in it is not.
bool witness_a_name_with_an_escape_is_not_kept(void) {
  return !has_no_control_character(name_told(name_with_escape))
      && !is_same_name(name_in_result(5000, name_with_escape), name_told(name_with_escape));
}

/-! ## Which results say it -/

-- If a command exited, or was stopped because its time was over or for the action's sake, the worker tells of its run. If it was given up
-- for what it wrote, it does not: then there is no result.
bool prop_a_worker_tells_of_commands_that_exited_or_were_stopped(how_it_finished how) {
  bool ended = finished_as(how, EXITED) || finished_as(how, TIMED_OUT) || finished_as(how, STOPPED);
  return tells_of_its_run(how) == ended;
}

-- What an action ends with, by how its command finished:
-- - It exited: `OK`, whatever the exit code.
-- - It was stopped for its time: `DEADLINE_EXCEEDED`, which Bazel shows as a timeout.
-- - It was stopped for the action's sake: `ABORTED`.
-- - It was given up for what it wrote: `INVALID_ARGUMENT`. That is so if it wrote more than is kept, and if it left something running that
--   would not stop writing. It would do so the next time, and `spec.claims.Statuses` says that Bazel does not ask again then.
bool prop_each_way_in_which_a_command_finishes_has_its_status(how_it_finished how) {
  if (finished_as(how, EXITED)) return status_it_ends_with(how) == RPC_OK;
  if (finished_as(how, TIMED_OUT)) return status_it_ends_with(how) == RPC_DEADLINE_EXCEEDED;
  if (finished_as(how, STOPPED)) return status_it_ends_with(how) == RPC_ABORTED;
  return status_it_ends_with(how) == RPC_INVALID_ARGUMENT;
}

-- If a worker's result says something of a run by itself, the worker is not believed: nothing of the result goes to a client, whatever else
-- the worker tells. If it does not, the worker is believed.
--
-- Why: our choice. So what a result says of its run is never the worker's own words.
bool prop_a_result_that_tells_of_a_run_by_itself_is_refused(uint64_t queued, handed_in h) {
  return is_not_believed(queued, h) == says_something_itself(h);
}

-- If the worker is believed and tells of a run, the result says something of its run. If one of these is not so, it says nothing.
--
-- That does not depend on what the action ended with, nor on whether the worker's result has anything else. So a command that was stopped
-- for its time and had written nothing has a result, from which Bazel reads how long it ran.
bool prop_a_result_tells_of_its_run_if_a_run_is_told(uint64_t queued, handed_in h) {
  bool tells = !says_something_itself(h) && tells_of_run(h);
  return stamps_result(queued, h) == tells;
}

-- What the result says of its run is made of the run that the worker tells of, with the times and the name as above. `told` is any run: the
-- first line says that it is the one told.
bool prop_a_result_tells_what_is_made_of_the_run_told(uint64_t queued, handed_in h, run_told told) {
  if (!tells_of(h, told) || !stamps_result(queued, h)) return true;
  return stamps_result_with(queued, h, told);
}

-- A worker that tells of a run: the result says what is made of that.
bool witness_a_run_that_is_told_is_in_the_result(void) {
  handed_in h = plainly_told(behind);
  return tells_of(h, behind) && stamps_result(9000, h) && stamps_result_with(9000, h, behind);
}
