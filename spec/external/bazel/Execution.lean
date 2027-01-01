module

public import CStyle
public import spec.model.service.Execution

/-! What Bazel needs of remote execution, beyond what REAPI requires. The versions are those of `spec.external.bazel.Capabilities`, and the
properties are the same for all. Files are below `src/main/java/com/google/devtools/build/lib/`.

What it needs that REAPI allows a server to do otherwise, and that our own rules say, is in `spec.requirements.Execution`: that a missing
blob is named, and that actions with all they need run.

Not modelled yet:

- Bazel crashes if a finished operation has no `response`, or one without a `result` though its status is `OK`
  (`getOperationResponse` in remote/GrpcRemoteExecutor.java). The model has no operations, and a result in every response.
- What Bazel does with an operation that is not done, all in remote/GrpcRemoteExecutor.java and remote/RemoteSpawnRunner.java
  (`ExecutingStatusReporter`). The loop over the operations of a call is `handleOperationStream` at 9.0.0 and 9.4.0, and in
  `executeRemotely` in master at 084219498a, and does the same in all three. The model answers a call once, and has no such
  operations: `spec.claims.Progress` says which ones the server sends.
  - Of its metadata Bazel reads the `stage`, and does something for `EXECUTING` alone: it shows the action as running from then
    on, once for a call. An operation without metadata counts as that too. It does nothing for `QUEUED`: it showed the action as
    waiting when it made the call. If it is never told, it shows the action as running when the answer is there.
  - An operation may come any number of times, in any order: each is looked at by itself, and the first that is done ends the
    call.
  - The `name` is read for one thing: when the call ends, or fails with a code after which Bazel asks again, and the last
    operation was not done, Bazel calls `WaitExecution` with that name, and after `NOT_FOUND` it calls `Execute` again, which
    counts among its tries. So a server that sends such operations and knows none by name, as ours, costs a client whose
    connection broke one call more than a server that sends none.
  - A call that ends with `OK` after an operation that was not done is followed by `WaitExecution` with that name, and so is one
    of those that ends so, without an end and without counting them as tries. One that ends with `OK` and told of no operation
    at all fails the action.
- With `--experimental_remote_mark_tool_inputs`, and only then, Bazel adds the platform property `persistentWorkerKey` to an action
  whose execution requirements have `supports-workers` as `1` and that has tools (`getToolSignature` and `buildRemoteAction` in
  remote/RemoteExecutionService.java). Its value is 64 hexadecimal digits: a hash of the tools' contents, of the arguments but for
  those that name a file of arguments, and of the variables (`computePersistentWorkerSignature` there). Such an action needs an
  argument that is `@` and a file, or `--flagfile=` and one, or Bazel fails it itself (`splitSpawnArgsIntoWorkerArgsAndFlagFiles` in
  worker/WorkerParser.java). A server that takes every platform property for something a worker must have runs none of these
  actions. `spec.claims.Affinity` says what ours makes of the property.
- A test that writes no `test.xml` has a second action, which makes one from its log (`createXmlGeneratingSpawn` in
  exec/StandaloneTestStrategy.java). It has the variables of the test's action, and as inputs only the log and a script, so none of
  the test's files. If it fails, the test fails. So what a server reads from a test's variables about its files, as ours does from
  `RBE_AFFINITY`, must not be an error where the files are missing.

- What Bazel reads of a result's `execution_metadata`, all in remote/RemoteSpawnRunner.java unless another file is named. None of
  it is needed: a result without has no times in Bazel's profile and log, and that is all.
  - `spawnMetricsAccounting` takes four durations from the times: in the queue, from `queued` to `worker_start`; setting up, from
    there to `execution_start`; running, to `execution_completed`; and storing outputs, from `output_upload_start` to
    `output_upload_completed`. It does so only "if (!executionMetadata.getWorker().isEmpty())": "Expect that a non-empty worker
    indicates that all fields are populated." The name itself is read nowhere else. A time that is before the one that it is
    measured from gives a duration below 0, which is kept as it is.
  - `profileAccounting` makes a span in the profile of each two times that follow one another, from `queued` to
    `output_upload_completed`, unless it ended before Bazel's own call began (`logProfileTask`).
  - `createSpawnResult` in remote/util/Utils.java has the command begin at `execution_start` and take until
    `execution_completed`, also for a result from the cache (remote/RemoteSpawnCache.java). `--execution_log_json_file` shows
    both. For a result that `Execute` answers from the cache, the four durations are taken too: they are those of the run that
    made it, and not of this build.
  - `handleError` has a timeout take from `execution_start` to `execution_completed`, and begin at the first, only "if
    (resp.hasResult())": for a response without a result, Bazel knows neither. So a server has to send a result for a command
    that it stopped for its time, also if that left nothing.
  - The first two go through `Timestamps.between` and `Timestamps.toMillis` of protobuf's Java library, which throw an
    `IllegalArgumentException` for a `Timestamp` outside what its definition allows (`checkValid`). `exec`, which calls them,
    catches only an `IOException` and a `CredentialHelperException` itself: what becomes of any other was not read, and no
    test of ours sends such a time. Times that are not set are 1970, which is allowed.
  `spec.claims.Metadata` says what our results have there: a name that is never empty, times in order, and only `Timestamp`s that
  are allowed. Bazel's files were read in master at 084219498a, and protobuf's at 33.4, which Bazel's MODULE.bazel names there.
  `//tests/e2e:bazel_9_execution_test`, `bazel_9_workers_test` and `bazel_9_nodes_test`, and their like for 10, read the log.

The two about keys and tests were read in master at 084219498a, and are seen with 9.4.0 and 10.0.0rc5 in
`//tests/e2e:bazel_9_affinity_test` and `bazel_10_affinity_test`. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

-- packages/TestTimeout.java: a test may take `ETERNAL`, 3600 seconds. Bazel sends a test's timeout with its action, and a server that
-- allows less refuses the test.
bool prop_bazel_may_run_eternal_tests(void) {
  return MAX_TIMEOUT_SECONDS >= 3600;
}

-- remote/RemoteRetrier.java, `GRPC_RESULT_CLASSIFIER`, which is the one for running actions, and `EXPERIMENTAL_GRPC_RESULT_CLASSIFIER`,
-- which it falls back to: after these codes Bazel asks again, as often as `--remote_retries` says, 5 times unless it is told
-- otherwise (remote/options/RemoteOptions.java). `NOT_FOUND` is among them, as the server may have lost the operation, and
-- `CANCELLED`, unless Bazel's own thread was interrupted, which no server sees. It is the same for a call that fails and for an
-- operation that is done with an error: `handleStatus(op.getError(), …)` in remote/GrpcRemoteExecutor.java. After `INVALID_ARGUMENT`
-- and `FAILED_PRECONDITION` it does not, but for a blob that is missing, which `spec.requirements.Execution` is about. Read at
-- the tag 9.0.0 and in master at 084219498a, which say the same. No test of ours shows it for each code: that would take a server
-- that fails on purpose. `//tests/e2e:bazel_9_lost_workers_test` and its like for 10 show it for `FAILED_PRECONDITION`.
bool bazel_asks_again_after(rpc_code code) {
  return code == RPC_CANCELLED || code == RPC_UNKNOWN || code == RPC_DEADLINE_EXCEEDED || code == RPC_NOT_FOUND
      || code == RPC_RESOURCE_EXHAUSTED || code == RPC_ABORTED || code == RPC_INTERNAL || code == RPC_UNAVAILABLE;
}

-- That is so of each code: after these eight, and after no other.
bool prop_bazel_asks_again_after_eight_codes(rpc_code code) {
  bool one_of_eight = code == RPC_CANCELLED || code == RPC_UNKNOWN || code == RPC_DEADLINE_EXCEEDED || code == RPC_NOT_FOUND
      || code == RPC_RESOURCE_EXHAUSTED || code == RPC_ABORTED || code == RPC_INTERNAL || code == RPC_UNAVAILABLE;
  return bazel_asks_again_after(code) == one_of_eight;
}

-- `FAILED_PRECONDITION` is not among the codes after which Bazel asks again. That is all the property says. What else it takes is in
-- Bazel's source: the status must name no missing blob, and then the action fails at once, with the server's message.
-- remote/ExecuteRetrier.java, `resultClassifier`, is what has an action uploaded and run again, and it does so only for a
-- status with details: "if (status == null || status.getDetailsCount() == 0) { return Result.SUCCESS; }", after which
-- remote/Retrier.java throws what it got. With details it asks again for a `RetryInfo`, or if all violations of a
-- `PreconditionFailure` are of the type `MISSING`. Bazel counts on this itself: remote/ExecutionStatusException.java turns a
-- timeout into this code, "Hack: convert to non-retriable exception on timeouts". Read in master at 084219498a. The server
-- relies on it for an action whose workers went away (`spec.claims.Lost`).
bool prop_FAILED_PRECONDITION_is_not_a_code_after_which_bazel_asks_again(void) {
  return !bazel_asks_again_after(RPC_FAILED_PRECONDITION);
}

-- remote/GrpcRemoteExecutor.java, `getOperationResponse`: a status that is not `OK` in the `ExecuteResponse` of a finished
-- operation is treated like an error of the operation, "if (resp.hasStatus()) { handleStatus(resp.getStatus(), resp); }", whether
-- the response has a result or not. So `bazel_asks_again_after` is about both. One code differs:
-- remote/ExecutionStatusException.java turns `DEADLINE_EXCEEDED` in a response into `FAILED_PRECONDITION` for the retrier, and
-- `handleError` in remote/RemoteSpawnRunner.java reports a timeout then. Read in master at 084219498a.

-- remote/RemoteSpawnRunner.java, `handleError`, which is what becomes of an action that Bazel no longer asks for again: "if
-- (RemoteRetrierUtils.causedByStatus(exception, Code.UNAVAILABLE)) { status = Status.EXECUTION_FAILED_CATASTROPHICALLY; …
-- catastrophe = true; }", and for every other code the action alone fails, "status = Status.EXECUTION_FAILED; … catastrophe =
-- false;". A catastrophe ends the build at once, also with `--keep_going` ("!evaluatorContext.keepGoing(skyKey) ||
-- builderException.isCatastrophic()" in AbstractParallelEvaluator.java, which is below src/main/java/com/google/devtools/build/skyframe/
-- and not below lib/): after any other code the other actions of such a build go on. The message that the user reads begins with
-- "Remote Execution Failure:" and has the code and the server's words (`grpcAwareErrorMessage` in remote/util/Utils.java). This is
-- so without `--remote_local_fallback`: with it, `execLocallyAndUploadOrFail` in remote/RemoteSpawnRunner.java runs the action
-- on the client's machine before `handleError` is asked. Read in master at 084219498a alone, and not at the tag 9.0.0. Seen in
-- runs of 9.4.0 and 10.0.0rc5: `//tests/e2e:bazel_9_statuses_test` and its like for 10 show the catastrophe, for a platform
-- without workers while the server is new, where another action of that build does not finish. That the others go on after
-- `FAILED_PRECONDITION` was seen with both when the server answered so there, and no test of ours has it now.
bool bazel_ends_the_build_after(rpc_code code) {
  return code == RPC_UNAVAILABLE;
}

-- That is so of one code alone.
bool prop_bazel_ends_the_build_after_unavailable_alone(rpc_code code) {
  return bazel_ends_the_build_after(code) == (code == RPC_UNAVAILABLE);
}
