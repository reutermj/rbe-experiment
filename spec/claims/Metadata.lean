module

public import CStyle
public import spec.claims.Metadata.Rules

/-! What is proved of what a result says of the run that made it, REAPI's `ExecutedActionMetadata`: the times, and the worker's
name, which `Metadata.stamped` in `spec.claims.Metadata.Rules` makes of what the server's clock said and of what the worker tells,
and what a worker calls itself. Each property holds for every argument: the first lines say when it is about them.

REAPI says what each field is, and requires nothing of them: ExecutedActionMetadata, "The name of the worker which ran the
execution.", "When was the action added to the queue.", "When the worker received the action.", and so on for each time. What
Bazel makes of them is in `spec.external.bazel.Execution`. The order of the times, and the limit of the name, are our rules.

Which machine is named for an action that ran on several is in `spec.claims.Combine`.

Not proved, each for what is between the rules and the result. `spec/tested/Metadata.md` says what the tests check of it:

- That the readings are the clock's at these moments: `impl.Execution` reads the clock of the machine that it is on, between
  reading blobs, writing files and waiting for a process. The clock is the system's for the time of day, which can be set, and
  Lean's standard library reads it. A clock that cannot be read, or says a time before 1970, counts as not read. `impl.ExecutionTest`
  has an action that sleeps, whose times are that far apart and lie between two readings of the test's own.
- That the name is the one of the worker that ran the action: `impl.Main` has a worker's names from the arguments of its process
  and from the system, which may not say one, and the worker says what it is called with each result, over a socket if it is
  another process. `impl.WorkersTest` has two workers with names, and an action that each of them is seen to take.
- That `impl.Execution` and `impl.Workers` hand on what was read and said, ask these rules once for each result, and store the
  result with what they say: threads, sockets and the storage are between. `impl.ExecutionTest` and `impl.WorkersTest` have
  that, also for a worker that says times out of order or before the server's, or too long a name.
- Which results say anything of their run: those of an action whose command exited, or was stopped when its time was over or
  because the action could not go on. `impl.Execution` has that where it runs the process. An action that was refused, or whose
  outputs could not be stored, has no result.
- That a worker which says of its run what does not decode is taken for one that went away, as for all else that it may say
  wrongly: `impl.Workers` reads that from a socket, and `impl.WorkersTest` has such a worker.
- That a cached result has what was stored with it. The model has all of a result but its digests as bytes, `rest`, and
  `prop_Execute_answers_with_what_was_cached` in `spec.external.reapi.Execution` says that they are the ones stored. That the
  server's action cache does as the model is in `spec.claims.Claims`. The tests with Bazel see the time of the first run in what
  Bazel gets from the cache.

Left unproved though it could be proved, for less work and not because it has to be so:

- That the message which `impl.ExecutionMessages` encodes has the name and the times in REAPI's fields, and that decoding gives
  them back. No message of `Execute` has that proved: `spec/COVERAGE.md` lists the file as unproved. `impl.ExecutionTest` encodes
  and decodes examples, and the tests with Bazel have Bazel read them. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

/-- What a worker tells of a run, what a worker is called, and the name of a machine, if it has one. -/
abbrev run_told := Metadata.Ran
abbrev worker_name := String
abbrev node_name := Option String

/-! ## What the properties ask of the Lean code -/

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

/-- Whether no clock said less at a moment than at the one before. -/
def readings_are_in_order (queued : UInt64) (told : run_told) : Bool :=
  let all := moments { told.readings with queued }
  (all.zip (all.drop 1)).all fun pair => pair.1 ≤ pair.2

/-- The seconds of a time since 1970, and the nanoseconds beyond them, as the result's `Timestamp` has them. -/
def seconds_of (time : UInt64) : UInt64 := Metadata.seconds time
def nanos_of (time : UInt64) : UInt64 := Metadata.nanos time

/-- What the worker says it is called, and what the result calls it. -/
def name_told (told : run_told) : worker_name := told.worker
def name_in_result (queued : UInt64) (told : run_told) : worker_name := (Metadata.stamped queued told).worker

/-- What a worker calls itself whose machine has this name, or none, on a host of this name. -/
def name_of_worker (machine : node_name) (host : worker_name) : worker_name := Metadata.called machine host

def has_a_name (machine : node_name) : Bool := machine.isSome
def is_the_name (machine : node_name) (name : worker_name) : Bool := machine = some name

/-- Whether a name has at least one byte, and at most so many. -/
def has_bytes_up_to (name : worker_name) (most : UInt64) : Bool := 1 ≤ name.utf8ByteSize && name.utf8ByteSize ≤ most.toNat

def same_name (a b : worker_name) : Bool := a = b

/-- Examples: a worker whose clock was set back by an hour while the command ran, and one whose clock is behind the server's. -/
def example_name : worker_name := "worker-1"
def set_back : run_told := { worker := example_name, readings := {
  workerStart := 5001, fetchStart := 5002, fetchEnd := 5003, executionStart := 5004, executionEnd := 1404
  uploadStart := 1405, uploadEnd := 1406, workerCompleted := 1407 } }
def behind : run_told := { worker := example_name, readings := {
  workerStart := 101, fetchStart := 102, fetchEnd := 103, executionStart := 104, executionEnd := 2104
  uploadStart := 2105, uploadEnd := 2106, workerCompleted := 2107 } }

/-! ## The times -/

-- How many moments an action has.
const uint32_t MOMENTS = 9;

-- The times of a result are in order, whatever the clocks said: none is before the one of the moment before it. Bazel takes
-- the time between two of them for how long something took.
bool prop_the_times_are_in_order(uint64_t queued, run_told told, uint32_t i) {
  if (i >= MOMENTS - 1) return true;
  return time_at(queued, told, i) <= time_at(queued, told, i + 1);
}

-- If the clocks said nothing out of order, every time is what was read for it.
bool prop_readings_in_order_are_the_times(uint64_t queued, run_told told, uint32_t i) {
  if (i >= MOMENTS || !readings_are_in_order(queued, told)) return true;
  return time_at(queued, told, i) == reading_at(queued, told, i);
}

-- The worker's times do not depend on the server's clock: they are the same whatever that said, `queued` or `other`. So how
-- long the worker took for each part is as its own clock measured it, also if the two clocks disagree.
bool prop_the_workers_times_are_its_own(uint64_t queued, uint64_t other, run_told told, uint32_t i) {
  if (i == 0 || i >= MOMENTS) return true;
  return time_at(queued, told, i) == time_at(other, told, i);
}

-- The action was given out when the server's clock said so, or else when the worker took it: never at a time that nobody read.
bool prop_queued_is_the_servers_reading_or_the_workers_first(uint64_t queued, run_told told) {
  return time_at(queued, told, 0) == queued || time_at(queued, told, 0) == time_at(queued, told, 1);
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
  if (readings_are_in_order(9000, behind) || !readings_are_in_order(100, behind)) return false;
  return time_at(9000, behind, 0) == 101 && time_at(9000, behind, 4) == 104 && time_at(9000, behind, 5) == 2104;
}

-- google/protobuf/timestamp.proto, Timestamp, `seconds`: "0001-01-01T00:00:00Z to 9999-12-31T23:59:59Z", whose last second is
-- 253402300799 after 1970, and `nanos`: "Must be between 0 and 999,999,999 inclusive." Every time is within that, with
-- nothing lost of it. Protobuf's library throws in Bazel for a `Timestamp` that is not (`spec.external.bazel.Execution`).
bool prop_a_time_is_a_timestamp(uint64_t time) {
  if (seconds_of(time) > 253402300799 || nanos_of(time) > 999999999) return false;
  return seconds_of(time) * 1000000000 + nanos_of(time) == time;
}

/-! ## The worker's name -/

-- A worker calls itself by the name of its machine, if that has one, and else by the name of its host.
bool prop_a_worker_has_the_name_of_its_machine_or_else_of_its_host(node_name machine, worker_name host, worker_name name) {
  if (has_a_name(machine)) return !is_the_name(machine, name) || same_name(name_of_worker(machine, host), name);
  return same_name(name_of_worker(machine, host), host);
}

-- A name in a result has at least one byte, and at most 255, whatever a worker says that it is called. That is our choice: a
-- host's name has fewer.
bool prop_a_name_has_1_to_255_bytes(uint64_t queued, run_told told) {
  return has_bytes_up_to(name_in_result(queued, told), 255);
}

-- A name that is within that is the one in the result, as the worker said it.
bool prop_a_name_within_the_limit_is_kept(uint64_t queued, run_told told) {
  if (!has_bytes_up_to(name_told(told), 255)) return true;
  return same_name(name_in_result(queued, told), name_told(told));
}

bool witness_a_name_is_kept(void) {
  return has_bytes_up_to(example_name, 255) && same_name(name_in_result(5000, set_back), example_name);
}
