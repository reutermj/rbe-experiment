module

public import CStyle
public import spec.external.reapi.ActionCache.History
public import spec.external.reapi.Cas.History

open CStyle.Ext.Api CStyle.Ext.Lean

public section

/-! # REAPI's rules for the action cache

What REAPI requires of every server with an action cache. What a server is, is in `ActionCache/Server.lean`. What REAPI says that a server
SHOULD do is in `spec.requirements.ActionCache`.

In all that follows, `server` is any server with a CAS and an action cache, at any moment. -/

namespace ActionCache

-- `GetActionResult` for an action.
rpc_code look_up(const action_cache_server *server, Digest action_digest, ActionResult *result) {
  GetActionResultRequest request = { .action_digest = action_digest };
  return GetActionResult(server, request, result);
}

end ActionCache

-- While nobody uploaded a result, there is none, for any action. `events` is any uploads and evictions of blobs since the server was
-- started.
--
-- REAPI, GetActionResult: "`NOT_FOUND`: The requested `ActionResult` is not in the cache."
--
-- Not covered: a server that runs actions, and so makes results itself. See `prop_results_are_what_was_cached`.
bool prop_GetActionResult_in_an_empty_cache_is_NOT_FOUND(const cas_event events[], uint32_t n, Digest action_digest) {
  action_cache_server server = new_server();
  Cas.run(&server, events, n);
  ActionResult result = {};
  return ActionCache.look_up(&server, action_digest, &result) == RPC_NOT_FOUND;
}

namespace ActionCache

-- Whether an event uploads this result for an action. It is the result that the upload answers with. If that is an error, it may be any
-- result: the server may have stored one all the same.
bool uploads(const action_cache_server *server, const action_cache_event event, Digest action_digest, ActionResult result) {
  if (event.kind != ACTION_CACHE_UPDATE_RESULT) return false;
  action_cache_server after = *server;
  ActionResult uploaded = {};
  rpc_code status = UpdateActionResult(&after, event.update, &uploaded);
  return Digest.is_same(event.update.action_digest, action_digest) && (status != RPC_OK || ActionResult.is_same(result, uploaded));
}

-- Whether one of `n` events uploads this result for an action. `server` is the server before all of them.
bool one_uploads(const action_cache_server *server, const action_cache_event events[], uint32_t n, Digest action_digest,
    ActionResult result) {
  action_cache_server now = *server;
  for (uint32_t i = 0; i < n; i += 1) {
    if (uploads(&now, events[i], action_digest, result)) return true;
    happen(&now, events[i]);
  }
  return false;
}

end ActionCache

-- A result that is found for an action was uploaded for that action. So the server makes up none, and finds none of another action.
-- `events` is anything that happened since the server was started.
--
-- REAPI, ActionCache: "the action cache addresses the [ActionResult] by a digest of the encoded [Action] which produced them."
--
-- Not covered:
-- - Whether it is the last one that was uploaded. After an upload it is: see `prop_GetActionResult_returns_the_uploaded_result`.
-- - A server that runs actions. See `prop_results_are_what_was_cached`.
bool prop_results_are_what_was_uploaded(const action_cache_event events[], uint32_t n, Digest action_digest) {
  action_cache_server started = new_server();
  action_cache_server server = started;
  ActionCache.run(&server, events, n);
  ActionResult found = {};
  if (ActionCache.look_up(&server, action_digest, &found) != RPC_OK) return true;
  return ActionCache.one_uploads(&started, events, n, action_digest, found);
}

-- After a result was uploaded for an action, no other is found for it. `later` is any uploads and evictions of blobs in between.
--
-- It is the result that the upload answered with, and may differ from the one that the client sent.
--
-- REAPI, UpdateActionResult: "Upload a new execution result." And "Server implementations MAY modify the
-- `UpdateActionResultRequest.action_result` and return an equivalent value."
--
-- Not covered: whether one is found. A server may evict it. For our server it is: see `prop_uploaded_results_are_found`.
bool prop_GetActionResult_returns_the_uploaded_result(action_cache_server server, UpdateActionResultRequest update, const cas_event later[],
    uint32_t n) {
  ActionResult uploaded = {};
  if (UpdateActionResult(&server, update, &uploaded) != RPC_OK) return true;
  Cas.run(&server, later, n);
  ActionResult found = {};
  return ActionCache.look_up(&server, update.action_digest, &found) != RPC_OK || ActionResult.is_same(found, uploaded);
}

-- An upload does not replace the result of any other action, `other`. If a result is found for that, whenever it is, it is the one that is
-- found without the upload. `later` is any uploads and evictions of blobs in between.
--
-- REAPI, ActionCache, as above.
--
-- Not covered: whether it is still found. The server may evict it to make room. And a result that is found only with the upload: an
-- eviction may have spared it. For our server there is no such difference: see `prop_UpdateActionResult_changes_no_other_action`.
bool prop_UpdateActionResult_leaves_other_actions(action_cache_server server, UpdateActionResultRequest update, const cas_event later[],
    uint32_t n, Digest other) {
  if (Digest.is_same(update.action_digest, other)) return true;
  action_cache_server without = server;
  Cas.run(&without, later, n);
  ActionResult found_without = {};
  if (ActionCache.look_up(&without, other, &found_without) != RPC_OK) return true;

  action_cache_server with = server;
  ActionResult uploaded = {};
  UpdateActionResult(&with, update, &uploaded);
  Cas.run(&with, later, n);
  ActionResult found_with = {};
  return ActionCache.look_up(&with, other, &found_with) != RPC_OK || ActionResult.is_same(found_with, found_without);
}
