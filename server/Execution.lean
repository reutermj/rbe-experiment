module

public import CStyle
public import model.service.Execution
public import model.cluster.Execution
public import reapi.ActionCache

/-! What we require of `Execute` beyond REAPI.

Not modelled yet:

- That an action without a timeout is stopped too, after `MAX_TIMEOUT_SECONDS`: "The server SHOULD
  impose a timeout if the client does not specify one".
- That a command which was stopped is answered with `DEADLINE_EXCEEDED`, which Bazel shows as a
  timeout.
- How a missing blob is named, in a `Violation`: its `type` and `subject`. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

-- An action is answered with what is cached for it, if that may be used. If not, it runs, if all it
-- needs is there and its timeout is one we allow. REAPI lets a server refuse any call, but Bazel
-- fails a build then.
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

-- Nothing runs before all of its inputs are there, and what ran names nothing that is missing.
-- REAPI allows a server to begin sooner. With ours, a command that fails has not failed for that.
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

-- Execute: "`FAILED_PRECONDITION`: One or more errors occurred in setting up the action requested,
-- such as a missing input or command". And "for each requested blob not present in the CAS, there
-- is a `Violation` with a `type` of `MISSING`", which the server SHOULD send.
-- We take a weaker form: we name one blob that is missing, if one keeps the action from running:
-- the action, its command, or one of its inputs, as `server.Execution.Helpers` says of
-- `inputs_check`. Bazel uploads all inputs again then: `exec` in remote/RemoteSpawnRunner.java. It
-- does so only if one is named: `resultClassifier` in remote/ExecuteRetrier.java.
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
  if (inputs_check<&cas>(action.input_root_digest, &missing, &count) != INPUTS_MISSING) {
    return !response.has_missing;
  }
  return response.has_missing && digest_equal(response.missing, missing);
}

-- A result is cached if the command succeeded, exit code 0, and only then. REAPI lets a server
-- cache failures too. Bazel runs an action again rather than take a failure from the cache: `exec`
-- in remote/RemoteSpawnRunner.java. `later` and `i` as in `reapi.Execution`.
-- If there is no memory to keep a result, the client has it, but it is not found later. The model
-- always has room: see `server.Eviction`.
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

-- A run has no effect at all on what is found for any other action, as in
-- `prop_UpdateActionResult_changes_no_other_action`.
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

-- One or two lost workers are not the end of an action, though it may be why they went: another
-- gets it. But not one after the other for ever.
bool prop_Execute_survives_two_workers(void) {
  return MAX_LOST_WORKERS > 2 && MAX_LOST_WORKERS <= 10;
}

/-! ## What we do not support

- Platform properties: an action or a command with any does not decode. We have one kind of machine,
  and ignoring what a client asks for would be worse. Bazel sends none unless told to.
- Commands without arguments, or with a working directory or outputs outside of the input root. They
  do not decode either.
- More inputs than fit: `MAX_INPUT_DIRECTORIES`, beyond which `inputs_check` refuses, and in the
  implementation also a number of files and of bytes, which are not modelled. -/

-- Inputs may have 100,000 directories, each counted as often as it is referred to.
bool prop_inputs_may_have_many_directories(void) {
  return MAX_INPUT_DIRECTORIES >= 100000;
}

-- WaitExecution: "`NOT_FOUND`: The operation no longer exists due to any of a transient condition,
-- an unknown operation name", and more. "The client should call `Execute` to retry."
-- We always answer that. Bazel waits only for an operation that it was told of and that was not
-- done, which we never send: `handleOperationStream` in remote/GrpcRemoteExecutor.java.
bool prop_WaitExecution_knows_no_operation(void) {
  return WaitExecution() == RPC_NOT_FOUND;
}
