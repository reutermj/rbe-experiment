module

public import CStyle
public import spec.external.reapi.Execution
public import spec.requirements.Inputs

/-! # Our rules for Execute

What we require of a server that runs actions beyond REAPI: when it runs one, what it refuses and how, and what it caches. How often an
action may lose its worker is in `spec.requirements.Workers`, and what `WaitExecution` answers in `spec.requirements.Operations`.

Not modelled yet:

- That an action without a timeout is stopped too, after `MAX_TIMEOUT_SECONDS`: "The server SHOULD impose a timeout if the client does not
  specify one".
- That a command which was stopped is answered with `DEADLINE_EXCEEDED`, which Bazel shows as a timeout.
- How a missing blob is named, in a `Violation`: its `type` and `subject`.
- That a call is refused with `RESOURCE_EXHAUSTED` if there are too many calls already, or too many that ask for different devices.
- That an action runs although its result is cached, if the call gets no room for that result: the model has no limit on memory.
  `spec.claims.Fetched` says what is proved of that.
- Platform properties. `devices` and `within` are what an action needs, by `spec.requirements.Placement`: it is refused with
  `INVALID_ARGUMENT` if no worker has that, even with nothing else to do, of those that are there and those that went less than a quarter of
  an hour ago, or as long as `--grace` says. If no worker is there at all, nor was until then, it is refused with `FAILED_PRECONDITION`,
  which names no blob: Bazel does not ask again, and that action alone fails. While the server has been up for less than that time, it is
  `UNAVAILABLE` instead, as the workers may not have come yet. One that waits for a worker that went is `UNAVAILABLE`, after which Bazel
  asks again, if that is not back when that time is over, and no other worker could run it. `spec.claims.Statuses` says what is proved of
  the two. `nodes` and `nodes-within` say on how many machines an action runs at once, and where those are: `spec.claims.Machines` says what
  is proved of which machines it has, and `spec.claims.Waiting` of whether it may wait for them. `affinity` and `persistentWorkerKey` say
  which actions share a setup, and no worker has to have them: `spec.claims.Affinity` says what is read of them and of the variable
  `RBE_AFFINITY`, and who is refused with `INVALID_ARGUMENT` for saying it wrongly, which is once nothing is cached for the action. An
  action goes where one of its key last started, if it can start there now: `spec.claims.Schedule` says what is proved of that. No worker
  has any of these six. All others have to be the properties of the worker that runs it, and the call ends with `FAILED_PRECONDITION` until
  there was one, or with `UNAVAILABLE` while the server is new, as above. Which action goes first is
  in `spec.claims.Schedule`, and who waits for a worker that went in `spec.claims.Admitted`.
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

- A platform without workers is `UNAVAILABLE` while the server has been up for less than the time that it remembers a worker for, a quarter
  of an hour unless `--grace` says otherwise, and `FAILED_PRECONDITION` from then on. That is Buildbarn's: its scheduler notes when it is
  made, "platformQueueAbsenceHardFailureTime: clock.Now().Add(configuration.PlatformQueueWithNoWorkersTimeout)", and answers `UNAVAILABLE`
  "if bq.now.Before(bq.platformQueueAbsenceHardFailureTime)", so while now is less than its start and that time together, and not when the
  two are equal. `Pool.Steps.noWorkersAt` compares so.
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
- An action, a command or an input directory that is too large to be read. Buildbarn's scheduler and worker have a limit for each message,
  `maximum_message_size_bytes`, which whoever runs them sets: 2 MiB in bb-deployments at b5a54ba, and 16 MiB in the README of bb-storage. A
  message whose digest says that it is larger is `INVALID_ARGUMENT`, "Buffer is %d bytes in size, while a maximum of %d bytes is permitted"
  (bb-storage, pkg/blobstore/buffer/cas_reader_buffer.go, `ToByteSlice`, asked by `Execute` in scheduler/in_memory_build_queue.go, by
  builder/local_build_executor.go, and for directories by cas/blob_access_directory_fetcher.go, where builder/naive_build_directory.go keeps
  the status). One that is missing as well has one answer or the other there, by where its storage is. Buildfarm reads it whole, whatever
  its size (`expect` in instance/server/NodeInstance.java).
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

-- In all that follows, `server` is any server that runs actions, at any moment, `outcome` is what comes of the command if it runs, and
-- `ran` whether it did.

/-! ## What runs

These rules go through every case, in the order in which our server looks at a request. So nothing runs without its action, its command and
all of its inputs.

REAPI lets a server begin sooner, and lets it refuse any call. With ours, a command that fails has not failed for lack of an input. And
Bazel fails a build if an action is refused that could have run.

They are about one server and its CAS. In a cluster, a worker's own copy of the command or of an input counts as there, as
`spec.model.cluster.Execution.Properties` says.

Of a refusal, the status matters to Bazel: after neither `INVALID_ARGUMENT` nor `FAILED_PRECONDITION` does it ask again as it is
(`bazel_asks_again_after` in `spec.external.bazel.Execution`). It uploads the inputs and tries again if the error names a missing blob.
REAPI, Execute: "`FAILED_PRECONDITION`: One or more errors occurred in setting up the action requested, such as a missing input or
command". And "for each requested blob not present in the CAS, there is a `Violation` with a `type` of `MISSING`", which a server SHOULD
send. We take a weaker form as a MUST: it names one blob. Bazel uploads all inputs again then: `exec` in remote/RemoteSpawnRunner.java. It
does not read which blob it is: `resultClassifier` in remote/ExecuteRetrier.java looks at the types of the violations alone. -/

namespace Execution

-- Whether a response refuses an action as invalid: no blob that the client could upload would help.
bool is_refused_as_invalid(ExecuteResponse response, bool ran) {
  return !ran && response.status == RPC_INVALID_ARGUMENT && !response.has_missing;
}

-- Whether a response refuses an action for lack of a blob, and says which one that is.
bool is_refused_for_blob(ExecuteResponse response, bool ran) {
  return !ran && response.status == RPC_FAILED_PRECONDITION && response.has_missing;
}

-- Whether the server allows the timeout of an action. It allows none at all, or one from 0 to its longest. REAPI does not say what a
-- timeout below 0 would mean.
bool has_allowed_timeout(const execution_server *server, action_message action) {
  return !action.has_timeout || (action.timeout_seconds >= 0 && action.timeout_seconds <= max_timeout_seconds(server));
}

-- Whether the action cache has an answer to a request: it may be used, and `GetActionResult` finds a result.
bool is_cached(const execution_server *server, ExecuteRequest request) {
  ActionResult result = {};
  return may_use_cache(server, request) && ActionCache.look_up(server, request.action_digest, &result) == RPC_OK;
}

-- Whether a request asks for a run: its action is valid, with a timeout that is allowed, and the cache has no answer.
bool asks_for_run(const execution_server *server, ExecuteRequest request) {
  action_message action = requested_action(server, request);
  return action.valid && has_allowed_timeout(server, action) && !is_cached(server, request);
}

-- The command of the action that a request asks for. Not `valid` if it cannot be read.
command_message requested_command(const execution_server *server, ExecuteRequest request) {
  action_message action = requested_action(server, request);
  Blob b = {};
  command_message none = {};
  if (Cas.read_whole(server, action.command_digest, &b) != RPC_OK) return none;
  return command_of(b);
}

end Execution

-- If the action itself cannot be read, it is refused, and named as the missing blob.
bool prop_Execute_names_a_missing_action(execution_server server, ExecuteRequest request, const execution_outcome outcome) {
  if (Cas.can_be_read(&server, request.action_digest)) return true;
  bool ran = false;
  ExecuteResponse response = Execute(&server, request, outcome, &ran);
  return Execution.is_refused_for_blob(response, ran) && Digest.is_same(response.missing, request.action_digest);
}

-- An action that can be read is refused as invalid if it is no valid action, or has a timeout that the server does not allow.
bool prop_Execute_refuses_an_invalid_action(execution_server server, ExecuteRequest request, const execution_outcome outcome) {
  if (!Cas.can_be_read(&server, request.action_digest)) return true;
  action_message action = Execution.requested_action(&server, request);
  if (action.valid && Execution.has_allowed_timeout(&server, action)) return true;
  bool ran = false;
  ExecuteResponse response = Execute(&server, request, outcome, &ran);
  return Execution.is_refused_as_invalid(response, ran);
}

-- A valid action with an allowed timeout is not run if the cache has an answer. It is answered with `OK`, also if its command or an input
-- is missing. That the answer is the cached result is in `spec.external.reapi.Execution`.
bool prop_Execute_uses_the_cache(execution_server server, ExecuteRequest request, const execution_outcome outcome) {
  action_message action = Execution.requested_action(&server, request);
  if (!action.valid || !Execution.has_allowed_timeout(&server, action)) return true;
  if (!Execution.is_cached(&server, request)) return true;
  bool ran = false;
  ExecuteResponse response = Execute(&server, request, outcome, &ran);
  return response.status == RPC_OK && !ran && !response.has_missing;
}

-- If a run is asked for and the command cannot be read, the action is refused, and the command is named as the missing blob.
bool prop_Execute_names_a_missing_command(execution_server server, ExecuteRequest request, const execution_outcome outcome) {
  if (!Execution.asks_for_run(&server, request)) return true;
  Digest command = Execution.requested_action(&server, request).command_digest;
  if (Cas.can_be_read(&server, command)) return true;
  bool ran = false;
  ExecuteResponse response = Execute(&server, request, outcome, &ran);
  return Execution.is_refused_for_blob(response, ran) && Digest.is_same(response.missing, command);
}

-- If it can be read and is no valid command, the action is refused as invalid.
bool prop_Execute_refuses_an_invalid_command(execution_server server, ExecuteRequest request, const execution_outcome outcome) {
  if (!Execution.asks_for_run(&server, request)) return true;
  Digest command = Execution.requested_action(&server, request).command_digest;
  if (!Cas.can_be_read(&server, command) || Execution.requested_command(&server, request).valid) return true;
  bool ran = false;
  ExecuteResponse response = Execute(&server, request, outcome, &ran);
  return Execution.is_refused_as_invalid(response, ran);
}

-- If the command is valid, all depends on the inputs:
--
-- 1. If they are complete, the action runs.
-- 2. If one is missing, the action is refused for lack of a blob.
-- 3. If they are invalid, it is refused as invalid.
--
-- Not covered: which blob 2 names, if several are missing. A server may look through the inputs in any order, or at once. Nor that it is
-- an input of the action, only that it is missing (`prop_Execute_names_only_missing_blobs`). `spec.claims.Inputs` says
-- of our server that each input it names is one that the action needs (`prop_an_input_named_as_missing_is_needed`).
bool prop_Execute_runs_with_complete_inputs_and_only_then(execution_server server, ExecuteRequest request,
    const execution_outcome outcome) {
  if (!Execution.asks_for_run(&server, request) || !Execution.requested_command(&server, request).valid) return true;
  action_message action = Execution.requested_action(&server, request);
  enum inputs_status inputs = Inputs.status(&server, action.input_root_digest);
  bool ran = false;
  ExecuteResponse response = Execute(&server, request, outcome, &ran);
  if (inputs == INPUTS_COMPLETE) return ran;
  if (inputs == INPUTS_MISSING) return Execution.is_refused_for_blob(response, ran);
  return Execution.is_refused_as_invalid(response, ran);
}

-- A blob that is named as missing cannot be read, and the action did not run.
bool prop_Execute_names_only_missing_blobs(execution_server server, ExecuteRequest request, const execution_outcome outcome) {
  bool ran = false;
  ExecuteResponse response = Execute(&server, request, outcome, &ran);
  if (!response.has_missing) return true;
  return !ran && !Cas.can_be_read(&server, response.missing);
}

-- A refused action has no result, and the response does not say that one is from the cache.
bool prop_Execute_gives_no_result_with_a_refusal(execution_server server, ExecuteRequest request, const execution_outcome outcome) {
  bool ran = false;
  ExecuteResponse response = Execute(&server, request, outcome, &ran);
  if (ran || response.status == RPC_OK) return true;
  ActionResult nothing = {};
  return !response.cached_result && ActionResult.is_same(response.result, nothing);
}

/-! ## What is answered and cached after a run -/

-- What ran is answered with its outcome, also if it failed: with its status and its result.
--
-- Why: Bazel shows what a failed command wrote.
bool prop_Execute_returns_the_outcome(execution_server server, ExecuteRequest request, const execution_outcome outcome) {
  bool ran = false;
  ExecuteResponse response = Execute(&server, request, outcome, &ran);
  return !ran || (response.status == outcome.status && ActionResult.is_same(response.result, outcome.result));
}

namespace Execution

-- Whether what came of a run belongs into the cache: the command ended by itself with exit code 0, and the action allows it.
--
-- REAPI lets a server cache failures, too. Bazel runs an action again rather than take a failure from the cache: `exec` in
-- remote/RemoteSpawnRunner.java.
bool succeeded(const execution_server *server, ExecuteRequest request, const execution_outcome outcome, bool ran) {
  return ran && outcome.status == RPC_OK && outcome.exit_code == 0 && !requested_action(server, request).do_not_cache;
}

end Execution

-- After an action succeeded, its result is found whenever it is complete. `later` is any uploads and evictions of blobs since.
--
-- Why: our choice, as for `prop_uploaded_results_are_found`.
--
-- Not covered: a limit on memory. If there is none left for a result, the client has it, but it is not found later. See
-- `spec.requirements.Eviction`.
bool prop_Execute_caches_what_succeeded(execution_server server, ExecuteRequest request, const execution_outcome outcome,
    const cas_event later[], uint32_t n) {
  execution_server after = server;
  bool ran = false;
  Execute(&after, request, outcome, &ran);
  if (!Execution.succeeded(&server, request, outcome, ran)) return true;
  Cas.run(&after, later, n);
  if (!ActionResult.is_complete(&after, outcome.result)) return true;
  ActionResult found = {};
  return ActionCache.look_up(&after, request.action_digest, &found) == RPC_OK && ActionResult.is_same(found, outcome.result);
}

-- Apart from that, a call of `Execute` has no effect at all on what is found in the action cache. For each action, `any`, the answer after
-- it is the same as without it, unless `any` is the action that succeeded. `later` is any uploads and evictions of blobs since.
--
-- Why: our choice. REAPI lets a server cache more, or evict something for it.
bool prop_Execute_changes_no_other_result(execution_server server, ExecuteRequest request, const execution_outcome outcome,
    const cas_event later[], uint32_t n, Digest any) {
  execution_server with = server;
  bool ran = false;
  Execute(&with, request, outcome, &ran);
  if (Execution.succeeded(&server, request, outcome, ran) && Digest.is_same(request.action_digest, any)) return true;

  Cas.run(&with, later, n);
  ActionResult found_with = {};
  rpc_code status = ActionCache.look_up(&with, any, &found_with);
  execution_server without = server;
  Cas.run(&without, later, n);
  ActionResult found_without = {};
  return ActionCache.look_up(&without, any, &found_without) == status && ActionResult.is_same(found_with, found_without);
}

-- A blob that could be read before can still be read after, and is the same.
--
-- Why: our choice. REAPI lets a server evict blobs to make room for what the command left.
--
-- Not covered: whether blobs are added. A server puts what the command left into the CAS, which our model does not show.
bool prop_Execute_keeps_blobs(execution_server server, ExecuteRequest request, const execution_outcome outcome, Digest d) {
  Blob before = {};
  if (Cas.read_whole(&server, d, &before) != RPC_OK) return true;
  bool ran = false;
  Execute(&server, request, outcome, &ran);
  Blob after = {};
  return Cas.read_whole(&server, d, &after) == RPC_OK && Blob.is_same(before, after);
}

/-! ## What we do not support

- Platform properties of a command alone, as clients sent them before API 2.2: it does not decode, as ignoring what a client asks for would
  be worse. Bazel sends them in the action, too. Nor does an action whose `devices` or `within` make no sense, or one with more than
  100 properties or 10,000 bytes of them.
- An action of more than 16 KiB, or a command of more than 16 MiB, by the size in its digest. It is refused as invalid before it is looked
  for, so also if it is missing, and an action also if its result is cached. The model has no such limit: of the
  real server, the rules above are about actions and commands within these limits. `spec.claims.Requested` says what is proved of it.
- Commands without arguments, or with a working directory or outputs outside of the input root. They do not decode either.
- `output_files` and `output_directories`, from before API 2.1: a command that has only these does not decode. Bazel sends `output_paths` to
  a server of version 2.1 or later, as ours is.
- More inputs than fit: `MAX_INPUT_DIRECTORIES`, beyond which `Inputs.check` refuses, and in the implementation also a number of files, of
  bytes, and of bytes in names, which are not modelled.
- An input directory of more than 128 MiB, by the size in its digest: the action is refused as invalid, and the directory is neither looked
  for nor named as missing. If other blobs were found missing before, the answer is `FAILED_PRECONDITION` with those, and the action is
  refused as invalid once they are there. The model has no such limit either: of the real server, what the rules above say of inputs is
  about directories within it. `spec.claims.Inputs` says what is proved of it. -/

-- The longest timeout that an action may have is an hour.
--
-- Why: our choice, as an action keeps others from running. It is exact, as the README tells users that an action with a longer one is
-- refused. That it is, is `prop_Execute_rejects_too_long_a_timeout`, and that one within it may run is
-- `prop_Execute_runs_with_complete_inputs_and_only_then`.
bool prop_the_longest_timeout_is_an_hour(execution_server server) {
  return max_timeout_seconds(&server) == 3600;
}
