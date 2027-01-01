module

public import CStyle
public import spec.model.service.Execution
public import spec.model.cluster.Execution
public import spec.external.reapi.ActionCache

/-! What we require of `Execute` beyond REAPI.

Not modelled yet:

- That an action without a timeout is stopped too, after `MAX_TIMEOUT_SECONDS`: "The server SHOULD impose a timeout if the client does not
  specify one".
- That a command which was stopped is answered with `DEADLINE_EXCEEDED`, which Bazel shows as a timeout.
- How a missing blob is named, in a `Violation`: its `type` and `subject`.
- That a call is refused with `RESOURCE_EXHAUSTED` if there are too many calls already, or too many that ask for different devices.
- Platform properties. `devices` and `within` are what an action needs, by `spec.requirements.Placement`: it is refused with
  `INVALID_ARGUMENT` if no worker has that, even with nothing else to do, of those that are there and those that went less than a quarter
  of an hour ago. If no worker is there at all, nor was until then, it is refused with `FAILED_PRECONDITION`, which names no blob: Bazel
  does not ask again, and that action alone fails. While the server has been up for less than that quarter of an hour, it is `UNAVAILABLE`
  instead, as the workers may not have come yet. One that waits for a worker that went is `UNAVAILABLE`, after which Bazel asks again, if
  that is not back a quarter of an hour after it went, and no other worker could run it. `spec.claims.Statuses` says what is proved of the
  two. `nodes` and `nodes-within` say on how many machines an action runs at once, and where those are: `spec.claims.Claims` says what is
  proved of which machines it has, and `spec.claims.Waiting` of whether it may wait for them. `affinity` and `persistentWorkerKey` say
  which actions share a setup, and no worker has to have them: `spec.claims.Affinity` says what is read of them and of the variable
  `RBE_AFFINITY`, and who is refused with `INVALID_ARGUMENT` for saying it wrongly, which is once nothing is cached for the action.
  Nothing is placed by them yet. No worker has any of these six. All others have to be the properties of the worker that runs it, and the
  call ends with `FAILED_PRECONDITION` until there was one, or with `UNAVAILABLE` while the server is new, as above. Which action goes
  first, and who waits for a worker that went, is in `spec.claims.Claims`.
- Clients that give up on a call, or go away. An action that nobody waits for any more does not run if it has not begun. If it has, it goes
  on, and its result is cached, unless it fails or its worker is lost.
- That a run ends with `INVALID_ARGUMENT` if its command writes more than is kept of its output, or leaves an output that is larger than
  a blob may be, or something running whose output never ends, and with `RESOURCE_EXHAUSTED` if there is no memory for its outputs. That
  it ends with `INVALID_ARGUMENT` if its program is not there or may not be run, or if two of its inputs have one name, and with
  `INTERNAL` for whatever else keeps a worker from making its inputs or starting its program. A file that may be run and is no program
  is not refused: the server starts programs with `execvp`, through Lean's runtime and libuv, and glibc's hands such a file to
  `/bin/sh`. So `ENOEXEC` does not arrive here, and neither does `EISDIR`, as a directory is `EACCES` to `execve`. Buildbarn starts
  programs with Go's, which calls `execve` itself, so there a file that is no program is `INVALID_ARGUMENT`. Four errors are the
  action's to mend and `INTERNAL` all the same, here as in Buildbarn: arguments that are too long (`E2BIG`), a name that is too long
  (`ENAMETOOLONG`), a program below something that is no directory (`ENOTDIR`), and links in a circle (`ELOOP`). `spec.claims.Statuses`
  says what is proved of these.
- What a result says of its run, REAPI's `ExecutedActionMetadata`, which the model has only as bytes. The result of an action
  whose command exited, or was stopped, names the worker that ran it, in at least one byte and at most 255, and has nine times that
  are in order: `queued`, `worker_start`, `input_fetch_start`, `input_fetch_completed`, `execution_start`, `execution_completed`,
  `output_upload_start`, `output_upload_completed`, `worker_completed`. The first is by the server's clock and the others by the
  worker's, which the server's does not change. The name has no control character. A result says this once, and never in a
  worker's own words: a worker whose result has an `execution_metadata` is not believed. A command that was stopped and had
  written nothing has a result too, with this alone, as Bazel reads how long a timeout took only from a result. An action whose
  command did not exit and was not stopped has none. `virtual_execution_duration` and `auxiliary_metadata` are not filled in.
  What is answered from the cache says what was stored, so it is about the run that made the result. Buildbarn stores a result
  after it put the times there
  (`NewCachingBuildExecutor` around `NewTimestampedBuildExecutor` in cmd/bb_worker/main.go, at 06f59ce), and so does Buildfarm
  (worker/ResultReporter.java, at 445bfb7): how either answers from its cache was not read. An action on several machines names
  one of them. `spec.claims.Metadata` and `spec.claims.Combine` say what is proved of this.

## What Buildbarn and Buildfarm answer

Where a run fails for a reason that REAPI gives no status for, the status is the one that Buildbarn and Buildfarm answer with, and
Buildbarn's where the two differ. Four things were decided where that does not settle it:

- A platform without workers is `UNAVAILABLE` while the server has been up for less than the time that it remembers a worker for,
  a quarter of an hour, and `FAILED_PRECONDITION` from then on. That is Buildbarn's: its scheduler notes when it is made,
  "platformQueueAbsenceHardFailureTime: clock.Now().Add(configuration.PlatformQueueWithNoWorkersTimeout)", and answers `UNAVAILABLE`
  "if bq.now.Before(bq.platformQueueAbsenceHardFailureTime)", so while now is less than its start and that time together, and not
  when the two are equal. `Pool.Steps.noWorkersAt` compares so.
- A command that left something running whose output never ends is `INVALID_ARGUMENT`, like one that wrote too much: it would be
  the same each time, and the server waits a minute for the end. Neither Buildbarn nor Buildfarm has such an answer: Buildbarn's
  commands write to files, which nobody waits for. A storage without room stays `RESOURCE_EXHAUSTED`, which neither has either.
- What is the worker's doing is `INTERNAL`. Buildbarn says so where it gives a code, and an error of the operating system that it
  gives none is `UNKNOWN` there. Buildfarm says `INTERNAL`. Bazel asks again after both. Two inputs of one name are
  `INVALID_ARGUMENT` here, as for any other input root that is malformed: in Buildbarn they are such an error, so `UNKNOWN`.
- An action whose worker went away runs again on another, and is `FAILED_PRECONDITION` once as many went as `spec.claims.Lost`
  says. Buildbarn does not run it again: it is `UNAVAILABLE` there at once, and Bazel asks again.

This is what the two do, read in bb-remote-execution at 06f59ce, bb-storage at 8b8786c and Buildfarm at 445bfb7. Buildbarn's files
are below `pkg/` of bb-remote-execution unless bb-storage is named, and Buildfarm's below `src/main/java/build/buildfarm/`. What
Bazel makes of each status is in `spec.external.bazel.Execution`.

Buildbarn's worker puts every failure of a run into the `status` of an `ExecuteResponse` that has a result, which may be empty
(`NewDefaultExecuteResponse` and `attachErrorToExecuteResponse` in builder/build_executor.go). An error of the operating system that
nothing gives a code comes out as `UNKNOWN` (`StatusWrap` in bb-storage's pkg/util/status.go). Its scheduler fails the `Execute` call
itself where it says so below.

- A command that writes much. Buildbarn has no limit for what a command writes to its output: the runner writes it to two files
  (runner/local_runner.go, `Run`), which are stored like outputs (builder/local_build_executor.go, "Failed to store stdout"). A worker
  may have a limit for all files of an action, the output among them where its files are the worker's own: more is
  `INVALID_ARGUMENT`, "File size quota reached" (filesystem/pool/quota_enforcing_file_pool.go, which cmd/bb_worker/main.go puts
  around each action's files). Buildfarm keeps 100 MiB of each, cuts the rest off with "Output truncated after exceeding limit.", and
  the action is `OK` (worker/ByteStringWriteReader.java, `getStandardOutputLimit` in worker/shard/ShardWorkerContext.java).
- An output that is too large to store. Buildbarn answers with what its storage said (builder/output_hierarchy.go, "Failed to store
  output file"), which is `INVALID_ARGUMENT` for a blob that no block holds: "Blob is %d bytes in size, while this backend is only
  capable of storing blobs of up to %d bytes in size" (bb-storage, pkg/blobstore/local/old_current_new_location_blob_map.go). Buildfarm
  answers `FAILED_PRECONDITION` with a violation that is `MISSING`, after which Bazel uploads and asks again, or `INVALID` if it is
  set up so (`uploadOutputFile` in worker/shard/ShardWorkerContext.java, `errorOperationOutputSizeExceeded` in
  common/config/Worker.java, `checkPreconditionFailure` in common/Actions.java).
- A storage that is full: neither has that. Buildbarn's makes room by dropping its oldest block. Nor has either an answer for a
  command that left something running which holds its output open.
- A program that cannot be started. Buildbarn tells the action's fault from the worker's by what the operating system said: "code :=
  codes.Internal", and `InvalidArgument` if the error is one of "exec.ErrNotFound, os.ErrPermission, syscall.EISDIR, syscall.ENOENT,
  syscall.ENOEXEC" (runner/local_runner.go, "Failed to start process", and runner/local_runner_unix.go). So a program that is not
  there, or may not be run, or is no program, is `INVALID_ARGUMENT`, and all else, such as that no process can be made, `INTERNAL`.
  Buildfarm answers `INVALID_ARGUMENT` whatever the error was (`executeNativeProcess` in worker/Executor.java).
- Inputs that cannot be made. Buildbarn: `INTERNAL` where it makes the directory of the action ("Failed to create build directory" in
  builder/shared_build_directory_creator.go); below that the error's own code, so `UNKNOWN` for one of the operating system ("Failed to
  create input root directory" in builder/local_build_executor.go, "Failed to create input directory" in
  builder/naive_build_directory.go), and `INVALID_ARGUMENT` for a name that is none. Buildfarm: `INTERNAL`, "Error creating exec dir"
  (worker/InputFetcher.java), in a response without a result.
- A platform that no worker has. Buildbarn has a queue for a platform from when its first worker comes until a time after its last one
  went, `PlatformQueueWithNoWorkersTimeout`. An action that comes for a platform without a queue has its call fail with
  `FAILED_PRECONDITION`, "No workers exist for instance name prefix %#v platform %s", and with `UNAVAILABLE` instead if the scheduler
  started less than that time ago, as the workers may not have come yet (scheduler/in_memory_build_queue.go, `Execute` and
  `platformQueueAbsenceHardFailureTime`). One that comes while there is a queue waits, workers or not. When the queue goes, those that
  wait are `UNAVAILABLE` in a response without a result, "Workers for this instance name, platform and size class disappeared while
  task was queued" (`sizeClassQueue.remove` there). Buildfarm's queues are set up and not made by workers: an action that none of
  them takes is `FAILED_PRECONDITION` with a violation that is `INVALID` (`validatePlatform` in shard/instance/ServerInstance.java),
  and one for a queue without workers waits. Nothing was found there that ends the wait.

Read beside these, and not what ours does in each case:

- A worker that goes while it runs an action. Buildbarn: `UNAVAILABLE` in a response without a result, "Worker %s disappeared while
  task was executing", and the scheduler does not run it again (`removeStaleWorker` in scheduler/in_memory_build_queue.go). A worker
  that asks for the action that it has once more is given it again, `WorkerTaskRetryCount` times, and then the action is `INTERNAL`,
  "Attempted to execute task %d times, but it never completed. This task may cause worker %s to crash." (`getCurrentOrNextTask`
  there). Buildfarm queues it again, and after too many times answers `FAILED_PRECONDITION` with a violation that is `MISSING`
  (`putFailedOperation` and `denyActionResponse` in shard/instance/ServerInstance.java).
- A command that takes longer than its timeout: `DEADLINE_EXCEEDED` in a response with a result, in both ("Failed to run command:
  context deadline exceeded" in builder/local_build_executor_test.go; `pollingExecution` in worker/Executor.java).
- An action that asks for more than any worker has. Buildbarn has no devices. Buildfarm: `FAILED_PRECONDITION` with a violation that
  is `INVALID` for `min-cores` above what it is set up for (`validatePlatform`, as above). -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

-- An action is answered with what is cached for it, if that may be used. If not, it runs, if all it needs is there and its timeout is one
-- we allow. REAPI lets a server refuse any call, but Bazel fails a build then.
bool prop_Execute_runs_what_is_complete(action_map ac, blob_map cas, ExecuteRequest request,
    const execution_outcome outcome) {
  blob b = {};
  if (read_whole<&cas>(request.action_digest, &b) != RPC_OK) return true;
  action_message action = action_of(b);
  if (!action.valid) return true;
  if (action.has_timeout
      && (action.timeout_seconds < 0 || action.timeout_seconds > MAX_TIMEOUT_SECONDS)) return true;

  GetActionResultRequest lookup = { .action_digest = request.action_digest };
  ActionResult cached = {};
  bool usable = GetActionResult<&ac, &cas>(lookup, &cached) == RPC_OK
      && !request.skip_cache_lookup && !action.do_not_cache;
  bool ran = false;
  ExecuteResponse response = Execute<&ac, &cas>(request, outcome, &ran);
  if (usable) return !ran && response.status == RPC_OK;

  blob c = {};
  if (read_whole<&cas>(action.command_digest, &c) != RPC_OK) return true;
  command_message command = command_of(c);
  if (!command.valid) return true;
  Digest missing = {};
  uint32_t count = 0;
  return ran || inputs_check<&cas>(action.input_root_digest, &missing, &count) != INPUTS_COMPLETE;
}

-- Nothing runs without its action and its command. REAPI says that they MUST be in the CAS, which is up to the client. This is about one
-- server and its CAS: in a cluster a worker's own copy of the command, or of an input, counts as there, as
-- `spec.model.cluster.Execution.Properties` says.
bool prop_Execute_runs_only_what_is_there(action_map ac, blob_map cas, ExecuteRequest request,
    const execution_outcome outcome) {
  bool ran = false;
  Execute<&ac, &cas>(request, outcome, &ran);
  if (!ran) return true;
  blob b = {};
  if (read_whole<&cas>(request.action_digest, &b) != RPC_OK) return false;
  action_message action = action_of(b);
  if (!action.valid) return false;
  blob c = {};
  if (read_whole<&cas>(action.command_digest, &c) != RPC_OK) return false;
  command_message command = command_of(c);
  return command.valid;
}

-- Nothing runs before all of its inputs are there, and what ran names nothing that is missing.
-- REAPI allows a server to begin sooner. With ours, a command that fails has not failed for that.
-- About one server and its CAS, as above.
bool prop_Execute_runs_only_with_all_inputs(action_map ac, blob_map cas, ExecuteRequest request,
    const execution_outcome outcome) {
  bool ran = false;
  ExecuteResponse response = Execute<&ac, &cas>(request, outcome, &ran);
  if (!ran) return true;
  blob b = {};
  read_whole<&cas>(request.action_digest, &b);
  action_message action = action_of(b);
  Digest missing = {};
  uint32_t count = 0;
  return !response.has_missing
      && inputs_check<&cas>(action.input_root_digest, &missing, &count) == INPUTS_COMPLETE;
}

-- What did not run was refused as `INVALID_ARGUMENT` or `FAILED_PRECONDITION`: `prop_Execute_names_a_missing_blob` says that it is the
-- second just if a blob is missing. After neither does Bazel ask again as it is (`bazel_asks_again_after` in
-- `spec.external.bazel.Execution`): it uploads and tries again only if an error names a missing blob, or has a `RetryInfo`. Such an error
-- comes without a result, and does not claim to be from the cache.
bool prop_Execute_refuses_what_is_invalid(action_map ac, blob_map cas, ExecuteRequest request,
    const execution_outcome outcome, uint32_t i) {
  bool ran = false;
  ExecuteResponse response = Execute<&ac, &cas>(request, outcome, &ran);
  if (ran || response.status == RPC_OK) return true;
  ActionResult nothing = {};
  return !response.cached_result && results_agree_at(response.result, nothing, i)
      && (response.status == RPC_INVALID_ARGUMENT || response.status == RPC_FAILED_PRECONDITION);
}

-- A timeout below 0 is refused. REAPI does not say what it would mean.
bool prop_Execute_rejects_a_negative_timeout(action_map ac, blob_map cas, ExecuteRequest request,
    const execution_outcome outcome) {
  blob b = {};
  read_whole<&cas>(request.action_digest, &b);
  action_message action = action_of(b);
  if (!action.has_timeout || action.timeout_seconds >= 0) return true;
  bool ran = false;
  return Execute<&ac, &cas>(request, outcome, &ran).status != RPC_OK && !ran;
}

-- An action is answered from the cache only if `GetActionResult` would have found its result, so not if an output of it is missing. REAPI
-- lets a server be less strict here.
bool prop_Execute_uses_only_what_the_cache_gives(action_map ac, blob_map cas, ExecuteRequest request,
    const execution_outcome outcome) {
  GetActionResultRequest lookup = { .action_digest = request.action_digest };
  ActionResult cached = {};
  rpc_code status = GetActionResult<&ac, &cas>(lookup, &cached);
  bool ran = false;
  return !Execute<&ac, &cas>(request, outcome, &ran).cached_result || status == RPC_OK;
}

-- Execute: "`FAILED_PRECONDITION`: One or more errors occurred in setting up the action requested, such as a missing input or command". And
-- "for each requested blob not present in the CAS, there is a `Violation` with a `type` of `MISSING`", which the server SHOULD send.
-- We take a weaker form: we name one blob that is missing, just if one keeps the action from running: the action, its command, or one of
-- its inputs. Bazel uploads all inputs again then: `exec` in remote/RemoteSpawnRunner.java. It does so only if one is named, and does not
-- read which: `resultClassifier` in remote/ExecuteRetrier.java looks at the types of the violations alone. A missing action or command
-- is named itself. If an input is missing, which blob is named is left open: a server may look through the inputs in any order, or at
-- once. Nor is it said here that the blob named then is an input of the action, only that it is missing: `missing_inputs_are_named` in
-- `spec.claims.Claims` says of the server that each input it names is one that the action needs.
bool prop_Execute_names_a_missing_blob(action_map ac, blob_map cas, ExecuteRequest request,
    const execution_outcome outcome) {
  bool ran = false;
  ExecuteResponse response = Execute<&ac, &cas>(request, outcome, &ran);
  if (ran) return true;
  if (response.has_missing != (response.status == RPC_FAILED_PRECONDITION)) return false;
  if (response.has_missing && cas_has<&cas>(response.missing)) return false;

  blob b = {};
  if (read_whole<&cas>(request.action_digest, &b) != RPC_OK) {
    return response.has_missing && digest_equal(response.missing, request.action_digest);
  }
  action_message action = action_of(b);
  if (response.status == RPC_OK || !action.valid) return !response.has_missing;
  if (action.has_timeout
      && (action.timeout_seconds < 0 || action.timeout_seconds > MAX_TIMEOUT_SECONDS)) {
    return !response.has_missing;
  }
  if (!cas_has<&cas>(action.command_digest)) {
    return response.has_missing && digest_equal(response.missing, action.command_digest);
  }
  blob c = {};
  read_whole<&cas>(action.command_digest, &c);
  command_message command = command_of(c);
  if (!command.valid) return !response.has_missing;
  Digest missing = {};
  uint32_t count = 0;
  return response.has_missing == (inputs_check<&cas>(action.input_root_digest, &missing, &count) == INPUTS_MISSING);
}

-- A result is cached if the command succeeded, exit code 0, and only then. REAPI lets a server cache failures too. Bazel runs an action
-- again rather than take a failure from the cache: `exec` in remote/RemoteSpawnRunner.java. `later` and `i` as in
-- `spec.external.reapi.Execution`.
-- If there is no memory to keep a result, the client has it, but it is not found later. The model always has room: see
-- `spec.requirements.Eviction`.
bool prop_Execute_caches_what_succeeded(action_map ac, blob_map cas, ExecuteRequest request,
    const execution_outcome outcome, blob_map later, uint32_t i) {
  blob b = {};
  read_whole<&cas>(request.action_digest, &b);
  action_message action = action_of(b);
  GetActionResultRequest lookup = { .action_digest = request.action_digest };
  ActionResult before = {};
  rpc_code status = GetActionResult<&ac, &later>(lookup, &before);

  bool ran = false;
  Execute<&ac, &cas>(request, outcome, &ran);
  ActionResult after = {};
  rpc_code found = GetActionResult<&ac, &later>(lookup, &after);
  if (!ran || outcome.status != RPC_OK || outcome.exit_code != 0 || action.do_not_cache) {
    return found == status && results_agree_at(before, after, i);
  }
  if (!cas_has_result<&later>(outcome.result)) return found == RPC_NOT_FOUND;
  return found == RPC_OK && results_agree_at(after, outcome.result, i);
}

-- A run has no effect at all on what is found for any other action, as in `prop_UpdateActionResult_changes_no_other_action`.
bool prop_Execute_changes_no_other_action(action_map ac, blob_map cas, ExecuteRequest request,
    const execution_outcome outcome, blob_map later, GetActionResultRequest other, uint32_t i) {
  if (digest_equal(request.action_digest, other.action_digest)) return true;
  ActionResult before = {};
  rpc_code status = GetActionResult<&ac, &later>(other, &before);

  bool ran = false;
  Execute<&ac, &cas>(request, outcome, &ran);
  ActionResult after = {};
  return GetActionResult<&ac, &later>(other, &after) == status
      && results_agree_at(before, after, i);
}

-- What ran is answered with its outcome, a failed command's too: Bazel shows its output.
bool prop_Execute_returns_the_outcome(action_map ac, blob_map cas, ExecuteRequest request,
    const execution_outcome outcome, uint32_t i) {
  bool ran = false;
  ExecuteResponse response = Execute<&ac, &cas>(request, outcome, &ran);
  if (!ran) return true;
  return response.status == outcome.status && results_agree_at(response.result, outcome.result, i);
}

-- How many workers an action may lose before it is given up, `MAX_LOST_WORKERS`, is 3. One or two lost workers are not the end of an
-- action, though it may be why they went: another gets it. But not one after the other for ever. It is exact, as the README tells users
-- that an action takes three workers down and no more. This is about the number alone: `spec.claims.Lost` says what is proved of an
-- action that lost so many.
bool prop_the_most_lost_workers_are_3(void) {
  return MAX_LOST_WORKERS == 3;
}

/-! ## What we do not support

- Platform properties of a command alone, as clients sent them before API 2.2: it does not decode, as ignoring what a client asks for would
  be worse. Bazel sends them in the action, too. Nor does an action whose `devices` or `within` make no sense, or one of more than 16 KiB,
  or with more than 100 properties or 10,000 bytes of them: without its command, an action has little else in it.
- Commands without arguments, or with a working directory or outputs outside of the input root. They do not decode either.
- `output_files` and `output_directories`, from before API 2.1: a command that has only these does not decode. Bazel sends `output_paths` to
  a server of version 2.1 or later, as ours is.
- More inputs than fit: `MAX_INPUT_DIRECTORIES`, beyond which `inputs_check` refuses, and in the implementation also a number of files, of
  bytes, and of bytes in names, which are not modelled. -/

-- The most directories that inputs may have, `MAX_INPUT_DIRECTORIES`, are 100,000 to 10 million, each counted as often as it is referred
-- to. Not any number: a small tree can refer to the same directory again and again. It is a range, as no document promises the number.
-- This is about the number alone: the section above says who is refused by it.
bool prop_the_most_input_directories_are_100000_to_10_million(void) {
  return MAX_INPUT_DIRECTORIES >= 100000 && MAX_INPUT_DIRECTORIES <= 10000000;
}

-- The longest timeout that an action may have, `MAX_TIMEOUT_SECONDS`, is an hour: it keeps others from running. It is exact, as the
-- README tells users that an action with a longer one is refused. This is about the number alone: `prop_Execute_runs_what_is_complete`
-- says that an action within it runs.
bool prop_the_longest_timeout_is_an_hour(void) {
  return MAX_TIMEOUT_SECONDS == 3600;
}

-- WaitExecution: "`NOT_FOUND`: The operation no longer exists due to any of a transient condition, an unknown operation name", and more.
-- "The client should call `Execute` to retry."
-- We always answer that: no operation is known by its name, and nothing is kept of a call that has ended. Bazel waits only for
-- an operation that it was told of and that was not done when its call ended, which is when the connection broke before the
-- answer: then it is told this, and calls `Execute` again (remote/GrpcRemoteExecutor.java: `handleOperationStream` at 9.0.0 and
-- 9.4.0, `executeRemotely` in master at 084219498a).
bool prop_WaitExecution_knows_no_operation(void) {
  return WaitExecution() == RPC_NOT_FOUND;
}
