module

public import CStyle
public import impl.Pool.Steps
public import spec.claims.Lost
public import spec.claims.Metadata.Rules
public import spec.claims.Statuses.Rules
public import spec.claims.WhyNoWorker
public import spec.external.bazel.Execution

/-! What is proved of the status that an action ends with where REAPI names none: its platform has no worker, its worker could not
make its inputs or start its program, or it left more than the server stores. The statuses are those that Buildbarn answers with,
which `spec.requirements.Execution` has with where they were read. `spec.claims.Statuses.Rules` has the rules, and
`Pool.Steps.noWorkers` and `Pool.Steps.workersWent` the two answers about a platform, of which `Pool.Steps.noWorkersAt` gives one
to an action that comes, by how long the server has been up. Each property about an answer's status says the status,
whether Bazel asks again after it, by `spec.external.bazel.Execution`, and that the answer is no result and nothing to cache.

When each answer is given is not said here. For the two about a platform it is in `prop_every_answer_has_a_reason` of `spec.claims.Actions`,
and in `prop_an_action_is_told_if_no_worker_is_there` and `prop_who_gives_up_is_told_that_no_worker_is_left` of `spec.claims.Admitted`,
which are about steps without a clock. In which words a client reads it is in `spec.claims.WhyNoWorker`. That an action which was stopped
for its time is `DEADLINE_EXCEEDED`, and what the other ways to finish end with, is in `spec.claims.Metadata`, and what an action is told
whose workers went away while they ran it in `spec.claims.Lost`.

Not proved:

- What Bazel does after an answer, which is another program's doing. `//tests/e2e:bazel_9_statuses_test` and its like for 10 show
  it for a command that writes too much, which runs once, and for a platform without workers while the server starts, which
  Bazel asks for six times and then ends the build for.
- That the times which `Pool.Steps.atTime` is asked with are the clock's now and when the server started: `impl.Pool` reads the
  clock when it is made, which `impl.Main` does when the server starts, and again before it answers, and hands both on with the
  time that it remembers a worker for. `impl.PoolTest` has a pool with a short time, before and after it.
- That the number which these rules are asked with is what the operating system said when it refused. Lean's runtime puts the
  number into the error that it raises, from libuv for a process and from `errno` for a file, and `Execution.errno` reads it there.
  `impl.ExecutionTest` has a program that is not there, one that may not be run, a directory, a text that is no program, which
  the shell runs, arguments that are too long for any program, and two inputs of one name.
- That `impl.Execution` asks these rules where it cannot start a program or make an input, and answers with what they say:
  files and processes are between. `spec/tested/Pool.md` says what the tests check of it. Which status an output has that is not stored is
  proved: `prop_outputs_are_refused_only_for_a_reason` and `prop_what_a_command_wrote_is_stored_or_refused_for_a_reason` in
  `spec.claims.Outputs`. `impl.Combine` asks `Statuses.notStored` whether what all machines wrote together is too large, and compares the
  size itself, as it has no claims yet (`spec/COVERAGE.md`).
- That what `Pool.Steps.forPlatform` is asked with is what is known of the action's platform: `impl.Pool` has a table of the
  platforms that ever had a worker, with a lock, and looks the action's up there. And that `Pool.Steps.notLetIn` is
  asked with the machines as they are when the action is refused, which are behind another lock. `impl.PoolTest` has both,
  but for too many that wait, which `impl.NodesTest` has without the answer.

No test has a command whose output never ends: the server waits a minute for the end. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

/-- Whose doing it is that a run came to nothing. -/
abbrev whose_doing := Statuses.Whose

/-- The action's doing, or the worker's. -/
def THE_ACTIONS : whose_doing := .action
def THE_WORKERS : whose_doing := .worker

/-- What the operating system said when it refused: the number of an error, or none. -/
abbrev error_said := Option UInt32

/-- The words of an answer that say why. -/
abbrev words := String

/-- What a clock says, and how long something takes, in milliseconds. -/
abbrev clock_time := Nat
abbrev milliseconds := Nat

/-- What was found for the platform of an action, if anything: here, a number. -/
abbrev platform_found := Option UInt32

namespace Statuses

/-! ## What the properties ask of the Lean code -/

/-- Whether two are the same, and with what the action is answered then. -/
def is_same_doing (a b : whose_doing) : Bool := a = b
def status_for (whose : whose_doing) : rpc_code := whose.status

/-- Whether the operating system gave this number. -/
def gave_number (said : error_said) (number : UInt32) : Bool := said == some number

/-- Whose doing it is that a program did not start, and that an input was not made, by what the operating system said. -/
def why_not_started (said : error_said) : whose_doing := Statuses.notStarted said
def why_not_made (said : error_said) : whose_doing := Statuses.notMade said

/-- With what an action ends that left an output larger than the server stores, that wrote more than is kept of what a command
writes, that left something running which would not stop writing to its output, and for whose outputs there is no room now. -/
def status_of_what_is_not_stored (too_large : Bool) : rpc_code := Statuses.notStored too_large
def status_after_too_much_written : rpc_code := Metadata.Finished.wroteTooMuch.status
def status_after_output_without_end : rpc_code := Metadata.Finished.neverQuiet.status

/-- What comes of an action whose run is given up with a status, and the words that say why. Whether an answer has no result:
none of its own, none that is said to be from the cache, and no run told of which the server would make one. -/
def answer_when_given_up (status : rpc_code) (why : words) : action_answer := Execution.Performed.gaveUp status why
def has_no_result (p : action_answer) : Bool := p.executed.result.isEmpty && !p.executed.cached && p.ran.isNone

/-- Whether nothing was found for the platform of an action. What the action goes on with, if it does. Whether it is answered as one
that comes for a platform without workers is: with that status, in those words, with no result, no blob named
and nothing to cache. -/
def found_nothing (found : platform_found) : Bool := found.isNone
def goes_on_with (found : platform_found) : platform_found := (Pool.Steps.forPlatform found).toOption
def is_same_platform (a b : platform_found) : Bool := a == b
def is_answered_as_without_workers (found : platform_found) : Bool :=
  match Pool.Steps.forPlatform found with
  | .ok _ => false
  | .error p => Pool.Steps.isRefusal Pool.Steps.noWorkers p && p.executed.result.isEmpty && !p.executed.cached && p.ran.isNone
      && p.executed.missing.isEmpty && !p.succeeded

/-- What is told of an answer when the clock says `now`, by a server that started at `started` and remembers a worker that went for
`grace`. What an action is told so that comes for a platform without workers, and whether an answer is that refusal, by its status
and its words. Whether the server started less than that time before. What an action is told that waited until no worker was left
for it. -/
def told_at (now started : Nat) (grace : Nat) (answer : action_answer) : action_answer := Pool.Steps.atTime now started grace answer
def answer_without_workers (now started : Nat) (grace : Nat) : action_answer := told_at now started grace Pool.Steps.noWorkers
def is_refused_without_workers (p : action_answer) : Bool :=
  p.executed.status == Pool.Steps.noWorkers.executed.status && p.executed.message == Pool.Steps.noWorkers.executed.message
def started_of_late (now started : Nat) (grace : Nat) : Bool := now < started + grace
def answer_once_no_worker_is_left : action_answer := Pool.Steps.workersWent

end Statuses

open Statuses

/-! ## A platform without workers -/

-- An action comes for a platform that has no worker, nor had one of late, and the server has been up for less than the time that it
-- remembers a worker for. Then the action is told so with `UNAVAILABLE`, after which Bazel asks again. It is no result, and nothing to
-- cache.
--
-- Why: our choice, and Buildbarn's. The workers may not have come yet. Buildbarn answers so for a platform that it has no queue for "if
-- bq.now.Before(bq.platformQueueAbsenceHardFailureTime)", which is that time after it started.
bool prop_an_action_for_a_platform_without_workers_may_ask_again_while_the_server_starts(clock_time now, clock_time started,
    milliseconds grace) {
  if (!started_of_late(now, started, grace)) return true;
  action_answer answer = answer_without_workers(now, started, grace);
  if (Lost.status_of(answer) != RPC_UNAVAILABLE || !bazel_asks_again_after(Lost.status_of(answer))) return false;
  return has_no_result(answer) && !Lost.is_to_be_cached(answer);
}

-- From then on such an action is refused with `FAILED_PRECONDITION`, and no blob is named as missing. After that Bazel does not ask again,
-- and the action fails alone: the others of a build with `--keep_going` go on. It is no result, and nothing to cache.
--
-- Why: our choice, and Buildbarn's.
bool prop_an_action_for_a_platform_without_workers_is_refused_for_good_after_the_start(clock_time now, clock_time started,
    milliseconds grace) {
  if (started_of_late(now, started, grace)) return true;
  action_answer answer = answer_without_workers(now, started, grace);
  if (Lost.status_of(answer) != RPC_FAILED_PRECONDITION || !Lost.names_no_missing_blob(answer)) return false;
  if (!has_no_result(answer) || Lost.is_to_be_cached(answer)) return false;
  return !bazel_asks_again_after(Lost.status_of(answer)) && !bazel_ends_build_after(Lost.status_of(answer));
}

-- While the server starts and after, the answer to such an action is one of those that say that no worker runs it, by its status and its
-- words. So the client reads for which platform one is missing, by `spec.claims.WhyNoWorker`.
--
-- Why: the status alone does not say what to do.
bool prop_the_refusal_without_workers_is_about_workers_at_any_time(clock_time now, clock_time started, milliseconds grace) {
  return WhyNoWorker.is_about_workers(answer_without_workers(now, started, grace));
}

-- Every other answer is told as it is, whenever the server started.
--
-- Why: our choice. The time after the start is for a platform without workers alone: also an action that asks for more devices than the
-- workers there have is refused at once, though a larger worker may still come.
bool prop_only_the_refusal_without_workers_depends_on_the_time(clock_time now, clock_time started, milliseconds grace,
    action_answer answer) {
  return is_refused_without_workers(answer) || WhyNoWorker.is_same_answer(told_at(now, started, grace, answer), answer);
}

-- An action for a platform that nobody ever had is answered as one that comes for a platform without workers. So the first three
-- properties above say what it is told. One for a platform that is known goes on with what was found for it.
bool prop_a_platform_that_nobody_ever_had_is_one_without_workers(platform_found found) {
  if (found_nothing(found)) return is_answered_as_without_workers(found);
  return is_same_platform(goes_on_with(found), found);
}

-- An action that was let in, and waited or ran until no worker was left that could run it, is told so with `UNAVAILABLE`, after which
-- Bazel asks again. It is no result, and nothing to cache.
--
-- Why: our choice, and Buildbarn's, for what waits when the queue of a platform goes. When Bazel asks again, the action is one that comes,
-- and the properties above say what it is told.
bool prop_an_action_that_waited_until_no_worker_was_left_may_ask_again(void) {
  action_answer answer = answer_once_no_worker_is_left;
  if (Lost.status_of(answer) != RPC_UNAVAILABLE || !bazel_asks_again_after(Lost.status_of(answer))) return false;
  return has_no_result(answer) && !Lost.is_to_be_cached(answer);
}

/-! ## A worker that cannot do what an action needs -/

-- If a program does not start, that is the action's doing for five errors of the operating system: there is no such file, access is denied,
-- the operation is not permitted, it is a directory, or it is no program. For every other error, and if it gave none, it is the worker's
-- doing: so also for arguments that are too long for any program.
--
-- Why: our choice, and Buildbarn's: "var invalidArgumentErrs = []error{exec.ErrNotFound, os.ErrPermission, syscall.EISDIR, syscall.ENOENT,
-- syscall.ENOEXEC}" in pkg/runner/local_runner_unix.go. The first is for a search that the server leaves to the operating system, and the
-- second is both `EACCES` and `EPERM`.
--
-- Two of the five do not arrive here, which `spec.claims.Statuses.Rules` says: a directory is `EACCES`, and a file that is no program is
-- run by `/bin/sh`.
bool prop_a_program_does_not_start_by_the_actions_doing_for_five_errors(error_said said) {
  bool one_of_five = gave_number(said, ENOENT) || gave_number(said, EACCES) || gave_number(said, EPERM)
      || gave_number(said, EISDIR) || gave_number(said, ENOEXEC);
  if (one_of_five) return is_same_doing(why_not_started(said), THE_ACTIONS);
  return is_same_doing(why_not_started(said), THE_WORKERS);
}

-- If an input is not made because there is a file already, that is the action's doing: the input root has two entries of one name in a
-- directory. For every other error, and if the operating system gave none, it is the worker's doing.
--
-- Why: our choice. Buildbarn does not tell these apart: there every error of the operating system at this point is `UNKNOWN`, after which
-- Bazel asks again.
bool prop_an_input_is_not_made_by_the_actions_doing_if_something_is_there(error_said said) {
  if (gave_number(said, EEXIST)) return is_same_doing(why_not_made(said), THE_ACTIONS);
  return is_same_doing(why_not_made(said), THE_WORKERS);
}

-- What is the action's doing is `INVALID_ARGUMENT`, after which Bazel does not ask again.
--
-- Why: it would come to the same the next time.
bool prop_a_failure_by_the_actions_doing_is_told_for_good(void) {
  return status_for(THE_ACTIONS) == RPC_INVALID_ARGUMENT && !bazel_asks_again_after(status_for(THE_ACTIONS));
}

-- What is the worker's doing is `INTERNAL`, after which Bazel asks again, and does not end the build.
--
-- Why: the worker may do better the next time, or another worker may.
bool prop_a_failure_by_the_workers_doing_makes_bazel_ask_again(void) {
  rpc_code status = status_for(THE_WORKERS);
  return status == RPC_INTERNAL && bazel_asks_again_after(status) && !bazel_ends_build_after(status);
}

/-! ## More than the server stores -/

-- An action of which something is larger than the server stores, an output or what its command wrote, is `INVALID_ARGUMENT`, after which
-- Bazel does not ask again. It is the same for an action on several machines if what they left is too large together.
--
-- Why: our choice, and Buildbarn's for a blob that its storage cannot hold. So the action runs once, and not for each time that Bazel asks.
bool prop_an_action_that_leaves_too_large_an_output_is_told_so_for_good(void) {
  rpc_code status = status_of_what_is_not_stored(true);
  return status == RPC_INVALID_ARGUMENT && !bazel_asks_again_after(status);
}

-- If what is not stored is not too large, the action is `RESOURCE_EXHAUSTED`, after which Bazel asks again.
--
-- Why: our choice. There was no room for it now, and there may be by then. Neither Buildbarn nor Buildfarm has such an answer.
bool prop_an_action_without_room_for_its_output_makes_bazel_ask_again(void) {
  rpc_code status = status_of_what_is_not_stored(false);
  return status == RPC_RESOURCE_EXHAUSTED && bazel_asks_again_after(status);
}

-- An action whose command wrote more to its output than is kept is `INVALID_ARGUMENT`, after which Bazel does not ask again.
--
-- Why: our choice. Buildbarn answers so for an action that writes more than its worker allows all its files together.
bool prop_an_action_whose_command_writes_too_much_is_told_so_for_good(void) {
  return status_after_too_much_written == RPC_INVALID_ARGUMENT && !bazel_asks_again_after(status_after_too_much_written);
}

-- An action whose command ended and left something running that would not stop writing to its output is `INVALID_ARGUMENT` too.
--
-- Why: our choice. The next time would be the same, and each time the server waits a minute for the end. Neither Buildbarn nor Buildfarm
-- has such an answer.
bool prop_an_action_whose_output_does_not_end_is_told_so_for_good(void) {
  return status_after_output_without_end == RPC_INVALID_ARGUMENT && !bazel_asks_again_after(status_after_output_without_end);
}

/-! ## What comes of a run that is given up -/

-- An action whose run is given up, for any of these reasons or another, is answered with the status that it is given up with. It has no
-- result, names no blob as missing, and is nothing to cache. `why` is any words.
bool prop_a_run_that_is_given_up_has_no_result_and_is_not_cached(rpc_code status, words why) {
  action_answer answer = answer_when_given_up(status, why);
  if (Lost.status_of(answer) != status || !has_no_result(answer)) return false;
  return Lost.names_no_missing_blob(answer) && !Lost.is_to_be_cached(answer);
}
