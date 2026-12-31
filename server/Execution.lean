module

public import CStyle
public import model.service.Execution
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

-- An action runs if all it needs is there and its timeout is one we allow, or is answered with what
-- is cached for it, where that may be used. REAPI lets a server refuse any call, but Bazel fails a
-- build then.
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
  Digest missing = {};
  uint32_t count = 0;
  bool complete = cas_has<&cas>(action.command_digest)
      && inputs_check<&cas>(action.input_root_digest, &missing, &count) == INPUTS_COMPLETE;
  bool ran = false;
  ExecuteResponse response = Execute<&ac, &cas>(request, outcome, &ran);
  if (usable) return ran || response.status == RPC_OK;
  return ran || !complete;
}

-- An input directory is complete if it can be read, its files are there, and each directory in it
-- is complete, as long as there are not too many in all. So is a tree of any depth, then, from the
-- bottom up. A directory counts as often as it is referred to.
bool prop_inputs_check_accepts_what_is_complete(blob_map cas, Digest root) {
  blob b = {};
  if (read_whole<&cas>(root, &b) != RPC_OK) return true;
  directory_message directory = directory_of(b);
  if (!directory.valid || !cas_has_all<&cas>(directory.files, directory.n_files)) return true;
  uint64_t total = 1;
  for (uint32_t i = 0; i < directory.n_directories; i += 1) {
    Digest missing = {};
    uint32_t count = 0;
    if (inputs_check<&cas>(directory.directories[i], &missing, &count) != INPUTS_COMPLETE) {
      return true;
    }
    total += count;
  }
  Digest missing = {};
  uint32_t count = 0;
  bool complete = inputs_check<&cas>(root, &missing, &count) == INPUTS_COMPLETE;
  if (total > MAX_INPUT_DIRECTORIES) return !complete;
  return complete && count == total;
}

-- Execute: "`FAILED_PRECONDITION`: One or more errors occurred in setting up the action requested,
-- such as a missing input or command". And "for each requested blob not present in the CAS, there
-- is a `Violation` with a `type` of `MISSING`", which the server SHOULD send.
-- We take a weaker form: we name one blob that is missing, if one keeps the action from running.
-- Bazel uploads all inputs again then: `exec` in remote/RemoteSpawnRunner.java. It does so only if
-- one is named: `resultClassifier` in remote/ExecuteRetrier.java.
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
  Digest missing = {};
  uint32_t count = 0;
  if (inputs_check<&cas>(action.input_root_digest, &missing, &count) != INPUTS_MISSING) {
    return !response.has_missing;
  }
  return response.has_missing && digest_equal(response.missing, missing);
}

-- What `inputs_check` names is missing. In a directory that can be read, and with none below it, it
-- is one of the files. That it belongs to the inputs in a deeper tree too is not said here: see
-- `inputs_check`.
bool prop_inputs_check_names_a_missing_blob(blob_map cas, Digest root) {
  Digest missing = {};
  uint32_t count = 0;
  if (inputs_check<&cas>(root, &missing, &count) != INPUTS_MISSING) return true;
  if (cas_has<&cas>(missing)) return false;
  blob b = {};
  if (read_whole<&cas>(root, &b) != RPC_OK) return digest_equal(missing, root);
  directory_message directory = directory_of(b);
  if (directory.n_directories != 0) return true;
  for (uint32_t i = 0; i < directory.n_files; i += 1) {
    if (digest_equal(missing, directory.files[i])) return true;
  }
  return false;
}

-- A result is cached if the command succeeded, exit code 0, and only then. REAPI lets a server
-- cache failures too. Bazel runs an action again rather than take a failure from the cache: `exec`
-- in remote/RemoteSpawnRunner.java. `i` as in `results_agree_at`.
bool prop_Execute_caches_what_succeeded(action_map ac, blob_map cas, ExecuteRequest request,
    const execution_outcome outcome, uint32_t i) {
  blob b = {};
  read_whole<&cas>(request.action_digest, &b);
  action_message action = action_of(b);
  GetActionResultRequest lookup = { .action_digest = request.action_digest };
  ActionResult before = {};
  rpc_code status = GetActionResult<&ac, &cas>(lookup, &before);

  bool ran = false;
  Execute<&ac, &cas>(request, outcome, &ran);
  ActionResult after = {};
  rpc_code found = GetActionResult<&ac, &cas>(lookup, &after);
  if (!ran || outcome.status != RPC_OK || outcome.exit_code != 0 || action.do_not_cache) {
    return found == status && results_agree_at(before, after, i);
  }
  if (!cas_has_result<&cas>(outcome.result)) return found == RPC_NOT_FOUND;
  return found == RPC_OK && results_agree_at(after, outcome.result, i);
}

-- A run has no effect at all on what is found for any other action, as in
-- `prop_UpdateActionResult_changes_no_other_action`.
bool prop_Execute_changes_no_other_action(action_map ac, blob_map cas, ExecuteRequest request,
    const execution_outcome outcome, GetActionResultRequest other, uint32_t i) {
  if (digest_equal(request.action_digest, other.action_digest)) return true;
  ActionResult before = {};
  rpc_code status = GetActionResult<&ac, &cas>(other, &before);

  bool ran = false;
  Execute<&ac, &cas>(request, outcome, &ran);
  ActionResult after = {};
  return GetActionResult<&ac, &cas>(other, &after) == status && results_agree_at(before, after, i);
}

-- What ran is answered with its outcome, a failed command's too: Bazel shows its output.
bool prop_Execute_returns_the_outcome(action_map ac, blob_map cas, ExecuteRequest request,
    const execution_outcome outcome, uint32_t i) {
  bool ran = false;
  ExecuteResponse response = Execute<&ac, &cas>(request, outcome, &ran);
  if (!ran) return true;
  return response.status == outcome.status && results_agree_at(response.result, outcome.result, i);
}

/-! ## What we do not support

- Platform properties, in an action or its command: with any, an action does not decode. We have one
  kind of machine, and ignoring what a client asks for would be worse. Bazel sends none unless told
  to.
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
