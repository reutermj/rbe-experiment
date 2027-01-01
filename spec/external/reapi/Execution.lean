module

public import CStyle
public import spec.model.service.Execution
public import spec.external.reapi.ActionCache

/-! What REAPI requires of `Execute`. What it says the server SHOULD do, and what we do not support, is in `spec.requirements.Execution`.

Not modelled yet:

- What a command does: that inputs are where it expects them, that only the outputs it names are returned, that those are in the CAS by
  then, and that it is stopped after its timeout. The model has only how a command ended.
- Inputs that are evicted between the check and the run.
- The `Operation` that a response comes in: that it has no `error`, as errors go into the response's `status`, is `done`, and says
  `COMPLETED`.
- That calls for an action with `do_not_cache` are not merged into one run: calls do not overlap in the model.
- What a result says of its run. ActionResult, `execution_metadata`: "The details of the execution that originally produced this
  result." And ExecutedActionMetadata, which "contains details about a completed execution": `worker`, "The name of the worker which
  ran the execution.", and nine times, such as `queued_timestamp`, "When was the action added to the queue.", and
  `worker_start_timestamp`, "When the worker received the action." The text requires nothing of them, and no server has to send
  them. The model has them among the bytes of a result, `rest`, so a result from the cache has the ones that were stored with it
  (`prop_Execute_answers_with_what_was_cached`). What ours says in them is in `spec.claims.Metadata`. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

-- Action, `command_digest`: "which MUST be present in the [ContentAddressableStorage]." And `input_root_digest`: "The root directory, as
-- well as every subdirectory and content blob referred to, MUST be in the [ContentAddressableStorage]."
-- That is up to the client. A server may have its own copy of what the CAS has evicted, or begin without all of the inputs ("lazily loading
-- data from the Content Addressable Storage"), and never notice what the command does not open. So there is no rule here: ours are
-- `prop_Execute_runs_only_what_is_there` and `prop_Execute_runs_only_with_all_inputs` in `spec.requirements.Execution`.

-- ExecuteRequest, `skip_cache_lookup`: "If true, the action will be executed even if its result is already present in the [ActionCache]."
-- And Action, `do_not_cache`: "If true, then the `Action`'s result cannot be cached".
-- So neither is answered from the cache.
bool prop_Execute_skips_the_cache_if_told_to(action_map ac, blob_map cas, ExecuteRequest request,
    const execution_outcome outcome) {
  blob b = {};
  read_whole<&cas>(request.action_digest, &b);
  action_message action = action_of(b);
  bool ran = false;
  ExecuteResponse response = Execute<&ac, &cas>(request, outcome, &ran);
  if (!request.skip_cache_lookup && !action.do_not_cache) return true;
  return !response.cached_result;
}

-- ExecuteResponse, `cached_result`: "True if the result was served from cache, false if it was executed."
bool prop_Execute_says_whether_it_ran(action_map ac, blob_map cas, ExecuteRequest request,
    const execution_outcome outcome) {
  bool ran = false;
  ExecuteResponse response = Execute<&ac, &cas>(request, outcome, &ran);
  if (ran) return !response.cached_result;
  return response.status != RPC_OK || response.cached_result;
}

-- Then the result is the one that `GetActionResult` gives for the action, if it gives any: it may refuse a result that `Execute` can still
-- use. `i` as in `results_agree_at`.
bool prop_Execute_answers_with_what_was_cached(action_map ac, blob_map cas, ExecuteRequest request,
    const execution_outcome outcome, uint32_t i) {
  GetActionResultRequest lookup = { .action_digest = request.action_digest };
  ActionResult cached = {};
  rpc_code status = GetActionResult<&ac, &cas>(lookup, &cached);
  bool ran = false;
  ExecuteResponse response = Execute<&ac, &cas>(request, outcome, &ran);
  if (status != RPC_OK || response.status != RPC_OK || !response.cached_result) return true;
  return results_agree_at(response.result, cached, i);
}

-- ExecuteResponse, `status`: "If the status code is other than `OK`, then the result MUST NOT be cached." And Action, `do_not_cache`, as
-- above.
-- So what is found afterwards, for `any` action, was found before. The server may evict it. `later` is the store when it is asked for:
-- outputs that were missing may be there by then.
bool prop_Execute_does_not_cache_failures(action_map ac, blob_map cas, ExecuteRequest request,
    const execution_outcome outcome, blob_map later, GetActionResultRequest any, uint32_t i) {
  blob b = {};
  read_whole<&cas>(request.action_digest, &b);
  action_message action = action_of(b);
  ActionResult before = {};
  rpc_code status = GetActionResult<&ac, &later>(any, &before);

  bool ran = false;
  ExecuteResponse response = Execute<&ac, &cas>(request, outcome, &ran);
  if (response.status == RPC_OK && !action.do_not_cache) return true;
  ActionResult after = {};
  if (GetActionResult<&ac, &later>(any, &after) != RPC_OK) return true;
  return status == RPC_OK && results_agree_at(before, after, i);
}

-- ActionCache: "the action cache addresses the [ActionResult] by a digest of the encoded [Action] which produced them."
-- So a run does not change what is found for any other action, but that the server may evict it.
-- `later` as above.
bool prop_Execute_leaves_other_actions(action_map ac, blob_map cas, ExecuteRequest request,
    const execution_outcome outcome, blob_map later, GetActionResultRequest other, uint32_t i) {
  if (digest_equal(request.action_digest, other.action_digest)) return true;
  ActionResult before = {};
  rpc_code status = GetActionResult<&ac, &later>(other, &before);

  bool ran = false;
  Execute<&ac, &cas>(request, outcome, &ran);
  ActionResult after = {};
  if (GetActionResult<&ac, &later>(other, &after) != RPC_OK) return true;
  return status == RPC_OK && results_agree_at(before, after, i);
}

-- Action, `timeout`: "if the client does specify a timeout that is longer than the server's maximum timeout, the server MUST reject the
-- request."
bool prop_Execute_rejects_too_long_a_timeout(action_map ac, blob_map cas, ExecuteRequest request,
    const execution_outcome outcome) {
  blob b = {};
  read_whole<&cas>(request.action_digest, &b);
  action_message action = action_of(b);
  if (!action.has_timeout || action.timeout_seconds <= MAX_TIMEOUT_SECONDS) return true;
  bool ran = false;
  return Execute<&ac, &cas>(request, outcome, &ran).status != RPC_OK && !ran;
}
