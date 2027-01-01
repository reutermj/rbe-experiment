module

public import CStyle
public import spec.external.reapi.ActionCache
public import spec.external.reapi.Execution.History

open CStyle.Ext.Api CStyle.Ext.Lean

public section

/-! # REAPI's rules for Execute

What REAPI requires of every server that runs actions. What a server is, is in `Execution/Server.lean`. What REAPI says that a server SHOULD
do is in `spec.requirements.Execution`.

Left out: that the action, its command and its inputs are in the CAS. REAPI, Action, `command_digest`: "which MUST be present in the
[ContentAddressableStorage]." And `input_root_digest`: "The root directory, as well as every subdirectory and content blob referred to, MUST
be in the [ContentAddressableStorage]." That is up to the client. A server may have its own copy of what the CAS has evicted, or begin
without all of the inputs ("lazily loading data from the Content Addressable Storage"), and never notice what the command does not open. Our
server looks for all of them first: see `spec.requirements.Execution`.

Not modelled yet:

- What a command does: that inputs are where it expects them, that only the outputs it names are returned, that those are in the CAS by
  then, and that it is stopped after its timeout. There is only how a command ended.
- Inputs that are evicted between the check and the run.
- The `Operation` that a response comes in: that it has no `error`, as errors go into the response's `status`, is `done`, and says
  `COMPLETED`.
- That calls for an action with `do_not_cache` are not merged into one run: calls do not overlap here.
- What a result says of its run. ActionResult, `execution_metadata`: "The details of the execution that originally produced this
  result." And ExecutedActionMetadata, which "contains details about a completed execution": `worker`, "The name of the worker which
  ran the execution.", and nine times, such as `queued_timestamp`, "When was the action added to the queue.", and
  `worker_start_timestamp`, "When the worker received the action." The text requires nothing of them, and no server has to send
  them. They are among the bytes of a result, `rest`, so a result from the cache has the ones that were stored with it
  (`prop_Execute_answers_with_what_was_cached`). What ours says in them is in `spec.claims.Metadata`. -/

open cas_server action_cache_server execution_server

-- In all that follows, `server` is any server that runs actions, at any moment, `outcome` is what comes of the command if it runs, and
-- `ran` whether it did.
variable {Server : Type} [execution_server Server]

namespace Execution

-- The action that a request asks for. Not `valid` if it cannot be read.
action_message requested_action<const Server *server>(ExecuteRequest request) {
  Blob b = {};
  action_message none = {};
  if (Cas.read_whole<server>(request.action_digest, &b) != RPC_OK) return none;
  return action_of(b);
}

-- Whether a request may be answered from the action cache. It may not if the client says so, in the request or in the action.
--
-- REAPI, ExecuteRequest, `skip_cache_lookup`: "If true, the action will be executed even if its result is already present in the
-- [ActionCache]." And Action, `do_not_cache`: "If true, then the `Action`'s result cannot be cached".
bool may_use_cache<const Server *server>(ExecuteRequest request) {
  return !request.skip_cache_lookup && !requested_action<server>(request).do_not_cache;
}

-- Whether the result in a response may go into the action cache. It may not if the action did not finish, or says so.
--
-- REAPI, ExecuteResponse, `status`: "If the status code is other than `OK`, then the result MUST NOT be cached." And Action,
-- `do_not_cache`, as above.
bool may_be_cached<const Server *server>(ExecuteRequest request, ExecuteResponse response) {
  return response.status == RPC_OK && !requested_action<server>(request).do_not_cache;
}

end Execution

/-! ## Where an answer is from -/

-- A request that may not be answered from the cache is not.
bool prop_Execute_skips_the_cache_if_told_to(Server server, ExecuteRequest request, const execution_outcome outcome) {
  if (Execution.may_use_cache<&server>(request)) return true;
  bool ran = false;
  return !Execute<&server>(request, outcome, &ran).cached_result;
}

-- The next two are what a response says of where it is from.
--
-- REAPI, ExecuteResponse, `cached_result`: "True if the result was served from cache, false if it was executed."
--
-- 1. If the command ran, the response does not say that the result is from the cache.
bool prop_Execute_says_that_it_ran(Server server, ExecuteRequest request, const execution_outcome outcome) {
  bool ran = false;
  ExecuteResponse response = Execute<&server>(request, outcome, &ran);
  return !ran || !response.cached_result;
}

-- 2. If it did not run and the response has a result all the same, it says that the result is from the cache.
bool prop_Execute_says_that_it_used_the_cache(Server server, ExecuteRequest request, const execution_outcome outcome) {
  bool ran = false;
  ExecuteResponse response = Execute<&server>(request, outcome, &ran);
  return ran || response.status != RPC_OK || response.cached_result;
}

-- An answer from the cache is the result that `GetActionResult` finds for the action, if it finds one.
--
-- Not covered: what it is if `GetActionResult` finds none. That may refuse a result that `Execute` can still use, such as one without its
-- files.
bool prop_Execute_answers_with_what_was_cached(Server server, ExecuteRequest request, const execution_outcome outcome) {
  ActionResult cached = {};
  if (ActionCache.look_up<&server>(request.action_digest, &cached) != RPC_OK) return true;
  bool ran = false;
  ExecuteResponse response = Execute<&server>(request, outcome, &ran);
  if (response.status != RPC_OK || !response.cached_result) return true;
  return ActionResult.is_same(response.result, cached);
}

/-! ## What is cached

What is found in the action cache was put there, by an upload or by an execution whose result may be cached. The first rule is about what is
new in the cache, and the two after it about what was there before. -/

namespace Execution

-- Whether an event gives the cache this result for an action:
--
-- 1. A client uploads a result for the action. It is the result that the upload answers with. If that is an error, it may be any result:
--    the server may have stored one all the same.
-- 2. The action is executed, and the result in the response may be cached.
bool caches<const Server *server>(const execution_event event, Digest action_digest, ActionResult result) {
  Server after = *server;
  if (event.kind == EXECUTION_UPDATE_RESULT) {
    ActionResult uploaded = {};
    rpc_code status = UpdateActionResult<&after>(event.update, &uploaded);
    return Digest.is_same(event.update.action_digest, action_digest) && (status != RPC_OK || ActionResult.is_same(result, uploaded));
  }
  if (event.kind == EXECUTION_EXECUTE) {
    bool ran = false;
    ExecuteResponse response = Execute<&after>(event.execute, event.outcome, &ran);
    return may_be_cached<server>(event.execute, response)
        && Digest.is_same(event.execute.action_digest, action_digest) && ActionResult.is_same(result, response.result);
  }
  return false;
}

-- Whether one of `n` events gives the cache this result for an action. `server` is the server before all of them.
bool one_caches<const Server *server>(const execution_event events[], uint32_t n, Digest action_digest, ActionResult result) {
  Server now = *server;
  for (uint32_t i = 0; i < n; i += 1) {
    if (caches<&now>(events[i], action_digest, result)) return true;
    happen<&now>(events[i]);
  }
  return false;
}

end Execution

-- A result that is found for an action was cached for that action. `events` is anything that happened since the server was started.
--
-- So no execution that failed leaves a result, nor one whose action says `do_not_cache`, and no call leaves one for another action.
--
-- REAPI, ExecuteResponse and Action, as above `Execution.may_be_cached`. And ActionCache: "the action cache addresses the [ActionResult] by
-- a digest of the encoded [Action] which produced them."
--
-- Not covered: whether it is the last one that was cached. After an upload it is: see `prop_GetActionResult_returns_the_uploaded_result`.
bool prop_results_are_what_was_cached(const execution_event events[], uint32_t n, Digest action_digest) {
  Server started = cas_server.new();
  Server server = started;
  Execution.run<&server>(events, n);
  ActionResult found = {};
  if (ActionCache.look_up<&server>(action_digest, &found) != RPC_OK) return true;
  return Execution.one_caches<&started>(events, n, action_digest, found);
}

-- An execution whose result may not be cached does not replace any result, such as that of the action `any`: if one is found before and
-- after, it is the same.
bool prop_Execute_does_not_cache_failures(Server server, ExecuteRequest request, const execution_outcome outcome, Digest any) {
  ActionResult before = {};
  if (ActionCache.look_up<&server>(any, &before) != RPC_OK) return true;
  Server after = server;
  bool ran = false;
  ExecuteResponse response = Execute<&after>(request, outcome, &ran);
  if (Execution.may_be_cached<&server>(request, response)) return true;
  ActionResult found = {};
  return ActionCache.look_up<&after>(any, &found) != RPC_OK || ActionResult.is_same(before, found);
}

-- No execution replaces the result of another action, `other`: if one is found before and after, it is the same.
bool prop_Execute_leaves_other_actions(Server server, ExecuteRequest request, const execution_outcome outcome, Digest other) {
  if (Digest.is_same(request.action_digest, other)) return true;
  ActionResult before = {};
  if (ActionCache.look_up<&server>(other, &before) != RPC_OK) return true;
  bool ran = false;
  Execute<&server>(request, outcome, &ran);
  ActionResult after = {};
  return ActionCache.look_up<&server>(other, &after) != RPC_OK || ActionResult.is_same(before, after);
}

/-! ## The rest -/

-- Blobs match their digests on a server that runs actions, too: whatever it stores of what commands leave. `events` is anything that
-- happened since the server was started.
--
-- This is `prop_Read_data_matches_the_digest`, where clients may call `Execute` and upload results as well.
bool prop_Read_data_matches_the_digest_whatever_ran(const execution_event events[], uint32_t n, Digest d) {
  Server server = cas_server.new();
  Execution.run<&server>(events, n);
  Blob b = {};
  return Cas.read_whole<&server>(d, &b) != RPC_OK || Digest.is_of(d, b);
}

-- An action with a timeout that is longer than the server allows is refused, and does not run.
--
-- REAPI, Action, `timeout`: "if the client does specify a timeout that is longer than the server's maximum timeout, the server MUST reject
-- the request."
bool prop_Execute_rejects_too_long_a_timeout(Server server, ExecuteRequest request, const execution_outcome outcome) {
  action_message action = Execution.requested_action<&server>(request);
  if (!action.has_timeout || action.timeout_seconds <= max_timeout_seconds<&server>()) return true;
  bool ran = false;
  return Execute<&server>(request, outcome, &ran).status != RPC_OK && !ran;
}
