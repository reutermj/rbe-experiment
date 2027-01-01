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
  `INVALID_ARGUMENT` if no worker has that, even with nothing else to do, of those that are there and those that went less than a quarter of
  an hour ago. If no worker is there at all, nor was until then, it is refused with `UNAVAILABLE`, after which Bazel asks again. One that
  waits for a worker that went has the same answer if that is not back a quarter of an hour after it went, and no other worker could run it.
  `nodes` and `nodes-within` say on how many machines an action runs at once, and where those are: `spec.claims.Claims` says what is proved
  of which machines it has, and `spec.claims.Waiting` of whether it may wait for them. `affinity` and `persistentWorkerKey` say which
  actions share a setup, and no worker has to have them: `spec.claims.Affinity` says what is read of them and of the variable
  `RBE_AFFINITY`, and who is refused with `INVALID_ARGUMENT` for saying it wrongly, which is once nothing is cached for the action. Nothing
  is placed by them yet. No worker has any of these six. All others have to be the properties of the worker that runs it, and the call ends
  with `UNAVAILABLE` until there was one. Which action goes first, and who waits for a worker that went, is in `spec.claims.Claims`.
- Clients that give up on a call, or go away. An action that nobody waits for any more does not run if it has not begun. If it has, it goes
  on, and its result is cached, unless it fails or its worker is lost.
- That a run ends with `RESOURCE_EXHAUSTED` if its output is too large, or never ends, or if there is no memory for its outputs.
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
  one of them. `spec.claims.Metadata` and `spec.claims.Combine` say what is proved of this. -/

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
