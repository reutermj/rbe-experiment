module

public import CStyle
public import spec.external.reapi.Execution.Messages
public import spec.requirements.Inputs
public import spec.model.service.ActionCache

/-! REAPI's `Execute`, as its clients see it: the action is looked up in the action cache, or else run, and its result is cached. What
running a command does is not modelled, as nothing is known of it: its outcome is an argument.

A call is answered once, when it is done. REAPI lets a server send updates before that, and Bazel needs none: `executeRemotely` in
remote/GrpcRemoteExecutor.java. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

-- The longest an action may run, in seconds.
const int64_t MAX_TIMEOUT_SECONDS = 3600;

/-- A copy of a result, its arrays included: a value in Lean, where C would copy each. -/
@[expose] def ActionResult.copy (r : ActionResult) : ActionResult := r

-- The answer to a request that is refused with a status.
ExecuteResponse Execution.refused(rpc_code status) {
  ExecuteResponse response = { .status = status };
  return response;
}

-- The answer to a request that needs a blob which is not there. It names the blob.
ExecuteResponse Execution.refused_for_blob(Digest missing) {
  ExecuteResponse response = { .status = RPC_FAILED_PRECONDITION };
  response.has_missing = true;
  response.missing = missing;
  return response;
}

-- What comes before running an action. If it is to `run`, there is no answer yet. It checks, in this order:
-- 1. The action is there, and valid, with a timeout that is allowed.
-- 2. Its result is cached, if the request may be answered from the cache: that is the answer.
-- 3. The command is there, and valid.
-- 4. The inputs are all there.
ExecuteResponse Execution.start<const action_map *ac, const blob_map *cas>(ExecuteRequest request,
    bool *run) {
  *run = false;
  Blob b = {};
  if (Cas.read_whole(cas, request.action_digest, &b) != RPC_OK) {
    return Execution.refused_for_blob(request.action_digest);
  }
  action_message action = action_of(b);
  if (!action.valid) return Execution.refused(RPC_INVALID_ARGUMENT);
  if (action.has_timeout
      && (action.timeout_seconds < 0 || action.timeout_seconds > MAX_TIMEOUT_SECONDS)) {
    return Execution.refused(RPC_INVALID_ARGUMENT);
  }
  if (!request.skip_cache_lookup && !action.do_not_cache) {
    GetActionResultRequest lookup = { .action_digest = request.action_digest };
    ExecuteResponse cached = { .cached_result = true };
    if (ActionCache.GetActionResult<ac, cas>(lookup, &cached.result) == RPC_OK) return cached;
  }
  Blob c = {};
  if (Cas.read_whole(cas, action.command_digest, &c) != RPC_OK) {
    return Execution.refused_for_blob(action.command_digest);
  }
  command_message command = command_of(c);
  if (!command.valid) return Execution.refused(RPC_INVALID_ARGUMENT);
  Digest missing = {};
  uint32_t count = 0;
  enum inputs_status inputs = Inputs.check(cas, action.input_root_digest, &missing, &count);
  if (inputs == INPUTS_MISSING) return Execution.refused_for_blob(missing);
  if (inputs != INPUTS_COMPLETE) return Execution.refused(RPC_INVALID_ARGUMENT);
  *run = true;
  return Execution.refused(RPC_OK);
}

-- What comes after. Only what succeeded is cached, and only if it may be.
ExecuteResponse Execution.finish<action_map *ac>(ExecuteRequest request, bool do_not_cache,
    const execution_outcome outcome) {
  ExecuteResponse response = { .status = outcome.status };
  if (outcome.status == RPC_OK && outcome.exit_code == 0 && !do_not_cache) {
    UpdateActionResultRequest update = { .action_digest = request.action_digest };
    update.action_result = ActionResult.copy(outcome.result);
    ActionCache.UpdateActionResult<ac>(update, &response.result);
    return response;
  }
  response.result = ActionResult.copy(outcome.result);
  return response;
}

-- `outcome` is what running the action gives, if it is run. `ran` says whether it was.
export ExecuteResponse Execution.Execute<action_map *ac, const blob_map *cas>(ExecuteRequest request,
    const execution_outcome outcome, bool *ran) {
  bool run = false;
  ExecuteResponse response = Execution.start<ac, cas>(request, &run);
  *ran = run;
  if (!run) return response;
  Blob b = {};
  Cas.read_whole(cas, request.action_digest, &b);
  action_message action = action_of(b);
  return Execution.finish<ac>(request, action.do_not_cache, outcome);
}

-- No operation is known by its name, so there is none to wait for.
export rpc_code WaitExecution(void) {
  return RPC_NOT_FOUND;
}
