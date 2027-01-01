module

public import CStyle
public import spec.external.reapi.ActionCache

/-! # Our rules for the action cache

What we require of an action cache beyond REAPI: what it says that a server SHOULD do, that calls succeed where REAPI lets them fail, and
what is evicted.

In all that follows, `server` is any server with a CAS and an action cache, at any moment. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

namespace ActionCache

-- Whether two servers answer the same for an action, after the same uploads and evictions of blobs, `later`.
bool answer_the_same_later(action_cache_server a, action_cache_server b, const cas_event later[], uint32_t n, Digest action_digest) {
  Cas.run(&a, later, n);
  Cas.run(&b, later, n);
  ActionResult found_a = {};
  ActionResult found_b = {};
  return ActionCache.look_up(&a, action_digest, &found_a) == ActionCache.look_up(&b, action_digest, &found_b)
      && ActionResult.is_same(found_a, found_b);
}

end ActionCache

/-! ## GetActionResult -/

-- A result that is found is complete: a client can read every blob that it refers to. `ActionResult.is_complete` says which those are.
--
-- Why: Bazel plans a build on what a result refers to. REAPI, GetActionResult: "Implementations SHOULD ensure that any blobs referenced
-- from the [ContentAddressableStorage] are available at the time of returning the [ActionResult] and will be for some period of time
-- afterwards." We take the first part as a MUST.
--
-- Not covered: how long they stay, as REAPI names no time. And how a tree is decoded: see `tree_of`.
bool prop_GetActionResult_finds_only_complete_results(action_cache_server server, Digest action_digest) {
  ActionResult result = {};
  if (ActionCache.look_up(&server, action_digest, &result) != RPC_OK) return true;
  return ActionResult.is_complete(&server, result);
}

/-! ## UpdateActionResult -/

-- Every upload of a result succeeds, complete or not.
--
-- Why: our choice. REAPI lets a server refuse one. UpdateActionResult: "`RESOURCE_EXHAUSTED`: There is insufficient storage space to add
-- the entry to the cache." And `FAILED_PRECONDITION` if the action or its command is not there, which our server does not look at. What
-- does not decode is refused before this.
--
-- Not covered: a limit on memory. See `spec.requirements.Uses`.
bool prop_UpdateActionResult_succeeds(action_cache_server server, UpdateActionResultRequest update) {
  ActionResult uploaded = {};
  return UpdateActionResult(&server, update, &uploaded) == RPC_OK;
}

-- The upload answers with the result as the client sent it.
--
-- Why: our choice. REAPI lets a server change it: "Server implementations MAY modify the `UpdateActionResultRequest.action_result` and
-- return an equivalent value."
bool prop_UpdateActionResult_returns_the_result(action_cache_server server, UpdateActionResultRequest update) {
  ActionResult uploaded = {};
  UpdateActionResult(&server, update, &uploaded);
  return ActionResult.is_same(uploaded, update.action_result);
}

-- An uploaded result is found, as it was sent, whenever it is complete. `later` is any uploads and evictions of blobs since.
--
-- So a result that was uploaded before its files, or of which a file was evicted, is found once the files are there.
--
-- Why: our choice, as a cache that loses results is of little use. When the server evicts results is in `spec.requirements.Eviction`.
bool prop_uploaded_results_are_found(action_cache_server server, UpdateActionResultRequest update, const cas_event later[], uint32_t n) {
  ActionResult uploaded = {};
  UpdateActionResult(&server, update, &uploaded);
  Cas.run(&server, later, n);
  if (!ActionResult.is_complete(&server, update.action_result)) return true;
  ActionResult found = {};
  return ActionCache.look_up(&server, update.action_digest, &found) == RPC_OK && ActionResult.is_same(found, update.action_result);
}

-- An upload has no effect at all on what is answered for any other action, `other`: the answer is the one without the upload. `later` is
-- any uploads and evictions of blobs in between, after which a result may be found that was not complete before.
--
-- Why: our choice. REAPI lets a server evict other results for it. Ours may do so only as an event of its own, `evict_result`: see
-- `spec.requirements.Eviction`.
bool prop_UpdateActionResult_changes_no_other_action(action_cache_server server, UpdateActionResultRequest update,
    const cas_event later[], uint32_t n, Digest other) {
  if (Digest.is_same(update.action_digest, other)) return true;
  action_cache_server with = server;
  ActionResult uploaded = {};
  UpdateActionResult(&with, update, &uploaded);
  return ActionCache.answer_the_same_later(with, server, later, n, other);
}

-- Nor has it an effect on the CAS: what reading any blob, `d`, answers is the same before and after.
--
-- Why: our choice, as for other actions.
bool prop_UpdateActionResult_changes_no_blob(action_cache_server server, UpdateActionResultRequest update, Digest d) {
  Blob before = {};
  rpc_code read_before = Cas.read_whole(&server, d, &before);

  ActionResult uploaded = {};
  UpdateActionResult(&server, update, &uploaded);
  Blob after = {};
  return Cas.read_whole(&server, d, &after) == read_before && Blob.is_same(before, after);
}

/-! ## Eviction -/

-- After the server evicts a result, it is not found, whatever happens to blobs after that. `later` is any uploads and evictions of them.
--
-- Why: this is what we mean by evicting. REAPI, ActionCache: "The lifetime of entries in the action cache is implementation-specific".
bool prop_evicted_results_are_gone(action_cache_server server, Digest action_digest, const cas_event later[], uint32_t n) {
  evict_result(&server, action_digest);
  Cas.run(&server, later, n);
  ActionResult result = {};
  return ActionCache.look_up(&server, action_digest, &result) == RPC_NOT_FOUND;
}

-- To evict a result has no effect at all on what is answered for any other action, `other`. `later` is as above.
--
-- Why: our choice. Every result that is lost is an event of its own, so that `spec.requirements.Eviction` can say when there may be one.
bool prop_evicting_a_result_leaves_other_actions(action_cache_server server, Digest action_digest, const cas_event later[], uint32_t n,
    Digest other) {
  if (Digest.is_same(action_digest, other)) return true;
  action_cache_server with = server;
  evict_result(&with, action_digest);
  return ActionCache.answer_the_same_later(with, server, later, n, other);
}

-- Nor has it an effect on the CAS: what reading any blob, `d`, answers is the same before and after.
--
-- Why: our choice, as for other actions.
bool prop_evicting_a_result_changes_no_blob(action_cache_server server, Digest action_digest, Digest d) {
  Blob before = {};
  rpc_code read_before = Cas.read_whole(&server, d, &before);
  evict_result(&server, action_digest);
  Blob after = {};
  return Cas.read_whole(&server, d, &after) == read_before && Blob.is_same(before, after);
}
