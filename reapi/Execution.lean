module

public import CStyle
public import model.service.Execution
public import reapi.ActionCache

/-! What REAPI requires of `Execute`. What it says the server SHOULD do, and what we do not support,
is in `server.Execution`.

Not modelled yet:

- What a command does: that inputs are where it expects them, that only the outputs it names are
  returned, that those are in the CAS by then, and that it is stopped after its timeout. The model
  has only how a command ended.
- Inputs that are evicted between the check and the run.
- The `Operation` that a response comes in: that it has no `error`, as errors go into the response's
  `status`, is `done`, and says `COMPLETED`.
- That calls for an action with `do_not_cache` are not merged into one run: calls do not overlap in
  the model. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

-- Action, `command_digest`: "which MUST be present in the [ContentAddressableStorage]."
-- So nothing runs without its action and its command.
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

-- Action, `input_root_digest`: "The root directory, as well as every subdirectory and content blob
-- referred to, MUST be in the [ContentAddressableStorage]."
-- That is up to the client. A server may begin without all of them ("lazily loading data from the
-- Content Addressable Storage"), and never notice what the command does not open. So there is no
-- rule here: ours is `prop_Execute_runs_only_with_all_inputs` in `server.Execution`.

-- ExecuteRequest, `skip_cache_lookup`: "If true, the action will be executed even if its result is
-- already present in the [ActionCache]." And Action, `do_not_cache`: "If true, then the `Action`'s
-- result cannot be cached".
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

-- ExecuteResponse, `cached_result`: "True if the result was served from cache, false if it was
-- executed."
bool prop_Execute_says_whether_it_ran(action_map ac, blob_map cas, ExecuteRequest request,
    const execution_outcome outcome) {
  bool ran = false;
  ExecuteResponse response = Execute<&ac, &cas>(request, outcome, &ran);
  return response.status != RPC_OK || response.cached_result == !ran;
}

-- Then the result is the one that the cache had for the action. `i` as in `results_agree_at`.
bool prop_Execute_answers_with_what_was_cached(action_map ac, blob_map cas, ExecuteRequest request,
    const execution_outcome outcome, uint32_t i) {
  GetActionResultRequest lookup = { .action_digest = request.action_digest };
  ActionResult cached = {};
  rpc_code status = GetActionResult<&ac, &cas>(lookup, &cached);
  bool ran = false;
  ExecuteResponse response = Execute<&ac, &cas>(request, outcome, &ran);
  if (response.status != RPC_OK || !response.cached_result) return true;
  return status == RPC_OK && results_agree_at(response.result, cached, i);
}

-- ExecuteResponse, `status`: "If the status code is other than `OK`, then the result MUST NOT be
-- cached." And Action, `do_not_cache`, as above.
-- So what is found afterwards, for `any` action, was found before. The server may evict it. `later`
-- is the store when it is asked for: outputs that were missing may be there by then.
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

-- ActionCache: "the action cache addresses the [ActionResult] by a digest of the encoded [Action]
-- which produced them."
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

-- Action, `timeout`: "if the client does specify a timeout that is longer than the server's maximum
-- timeout, the server MUST reject the request."
bool prop_Execute_rejects_too_long_a_timeout(action_map ac, blob_map cas, ExecuteRequest request,
    const execution_outcome outcome) {
  blob b = {};
  read_whole<&cas>(request.action_digest, &b);
  action_message action = action_of(b);
  if (!action.has_timeout || action.timeout_seconds <= MAX_TIMEOUT_SECONDS) return true;
  bool ran = false;
  return Execute<&ac, &cas>(request, outcome, &ran).status != RPC_OK && !ran;
}
