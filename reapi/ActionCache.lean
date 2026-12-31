module

public import CStyle
public import model.service.ActionCache
public import model.service.Cas.History

open CStyle.Ext.Api CStyle.Ext.Lean

public section

/-! ## GetActionResult

"Implementations SHOULD ensure that any blobs referenced from the [CAS] are available at the time of
returning the [ActionResult] and will be for some period of time afterwards." We take the first part
as a MUST: Bazel plans a build on what a result refers to. The second names no time, so we leave it
out.

"The lifetimes of the referenced blobs SHOULD be increased if necessary and applicable." is left
out: no model has both the results and what is evicted first. The server does it, untested by any
property: returning a result counts as a use of it and of each blob it refers to.

A blob is available when `Read` finds it. -/

-- So the output files, stdout and stderr of a result can be read. `i` is any of the files.
bool prop_GetActionResult_blobs_are_available(action_map ac, blob_map cas,
    GetActionResultRequest request, uint32_t i) {
  ActionResult result = {};
  if (GetActionResult<&ac, &cas>(request, &result) != RPC_OK) return true;

  blob b = {};
  if (result.has_stdout_digest
      && read_whole<&cas>(result.stdout_digest, &b) != RPC_OK) return false;
  if (result.has_stderr_digest
      && read_whole<&cas>(result.stderr_digest, &b) != RPC_OK) return false;
  return i >= result.n_output_files || read_whole<&cas>(result.output_files[i], &b) == RPC_OK;
}

-- OutputDirectory, `tree_digest`: "The digest of the encoded [Tree] proto containing the
-- directory's contents."
-- So can the tree of an output directory, and every file in it. `i` is any of the directories, and
-- `j` any file in it. How a tree is decoded is open: see `tree_of`.
bool prop_GetActionResult_directories_are_available(action_map ac, blob_map cas,
    GetActionResultRequest request, uint32_t i, uint32_t j) {
  ActionResult result = {};
  if (GetActionResult<&ac, &cas>(request, &result) != RPC_OK) return true;
  if (i >= result.n_output_directories) return true;

  blob b = {};
  if (read_whole<&cas>(result.output_directories[i], &b) != RPC_OK) return false;
  tree_files tree = tree_of(b);
  if (!tree.valid) return false;
  return j >= tree.n_files || read_whole<&cas>(tree.files[j], &b) == RPC_OK;
}

-- "`NOT_FOUND`: The requested `ActionResult` is not in the cache."
-- There is none in an empty cache.
bool prop_GetActionResult_in_an_empty_cache_is_NOT_FOUND(blob_map cas,
    GetActionResultRequest request) {
  action_map ac = ac_new();
  ActionResult result = {};
  return GetActionResult<&ac, &cas>(request, &result) == RPC_NOT_FOUND;
}

/-! ## UpdateActionResult -/

-- Whether two results are the same, looking at output file and directory `i` alone of each list. A
-- digest that is not set does not matter.
bool results_agree_at(ActionResult a, ActionResult b, uint32_t i) {
  if (a.n_output_files != b.n_output_files) return false;
  if (i < a.n_output_files && !digest_equal(a.output_files[i], b.output_files[i])) return false;
  if (a.n_output_directories != b.n_output_directories) return false;
  if (i < a.n_output_directories
      && !digest_equal(a.output_directories[i], b.output_directories[i])) return false;
  if (a.has_stdout_digest != b.has_stdout_digest) return false;
  if (a.has_stdout_digest && !digest_equal(a.stdout_digest, b.stdout_digest)) return false;
  if (a.has_stderr_digest != b.has_stderr_digest) return false;
  if (a.has_stderr_digest && !digest_equal(a.stderr_digest, b.stderr_digest)) return false;
  return blob_equal(a.rest, b.rest);
}

-- "Upload a new execution result." and "Retrieve a cached execution result."
-- The upload succeeds, and the result comes back for its action, in place of any before, whenever
-- the blobs it refers to are there: `cas` is the store when it is asked for. Without them, there is
-- none.
-- REAPI also lets a server refuse an upload that is invalid, lacks its action, or finds no space.
-- This model never does: the first is a matter of decoding, which it leaves out.
bool prop_UpdateActionResult_can_be_read(action_map ac, blob_map cas,
    UpdateActionResultRequest update, uint32_t i) {
  ActionResult result = {};
  if (UpdateActionResult<&ac>(update, &result) != RPC_OK) return false;

  GetActionResultRequest request = { .action_digest = update.action_digest };
  ActionResult found = {};
  rpc_code status = GetActionResult<&ac, &cas>(request, &found);
  if (!cas_has_result<&cas>(update.action_result)) return status == RPC_NOT_FOUND;
  return status == RPC_OK && results_agree_at(found, update.action_result, i);
}

-- "Server implementations MAY modify the `UpdateActionResultRequest.action_result` and return an
-- equivalent value."
-- This one returns it as it is.
bool prop_UpdateActionResult_returns_the_result(action_map ac, UpdateActionResultRequest update,
    uint32_t i) {
  ActionResult result = {};
  UpdateActionResult<&ac>(update, &result);
  return results_agree_at(result, update.action_result, i);
}

-- ActionCache: "the action cache addresses the [ActionResult] by a digest of the encoded [Action]
-- which produced them."
-- So an upload has no effect on what is returned for any other action.
bool prop_UpdateActionResult_leaves_other_actions(action_map ac, blob_map cas,
    UpdateActionResultRequest update, GetActionResultRequest other, uint32_t i) {
  if (digest_equal(update.action_digest, other.action_digest)) return true;
  ActionResult before = {};
  rpc_code status = GetActionResult<&ac, &cas>(other, &before);

  ActionResult result = {};
  UpdateActionResult<&ac>(update, &result);
  ActionResult after = {};
  return GetActionResult<&ac, &cas>(other, &after) == status && results_agree_at(before, after, i);
}

/-! ## Evicting results

"The lifetime of entries in the action cache is implementation-specific, but the server SHOULD
assume that more recently used entries are more likely to be used again."
So a result may go at any time (`ac_evict`). Which go first is in `server.Eviction`, for blobs and
results alike; no property here says that the two are of the same server. -/

-- An evicted result is gone, as if it had never been uploaded.
bool prop_evicted_results_are_gone(action_map ac, blob_map cas, GetActionResultRequest request) {
  ac_evict<&ac>(request.action_digest);
  ActionResult result = {};
  return GetActionResult<&ac, &cas>(request, &result) == RPC_NOT_FOUND;
}

-- What is returned for any other action stays the same.
bool prop_evicting_a_result_leaves_other_actions(action_map ac, blob_map cas, Digest evicted,
    GetActionResultRequest other, uint32_t i) {
  if (digest_equal(evicted, other.action_digest)) return true;
  ActionResult before = {};
  rpc_code status = GetActionResult<&ac, &cas>(other, &before);

  ac_evict<&ac>(evicted);
  ActionResult after = {};
  return GetActionResult<&ac, &cas>(other, &after) == status && results_agree_at(before, after, i);
}

/-! ## What the helpers mean

`prop_UpdateActionResult_can_be_read` relies on `cas_has_result`, which these take apart. -/

-- No blobs are all there, and `n + 1` are if the first `n` are and `Read` finds the last.
bool prop_cas_has_all_checks_each(blob_map cas, const Digest digests[], uint32_t n) {
  if (!cas_has_all<&cas>(digests, 0)) return false;
  if (n == 0xffffffff) return true; -- no room for one more
  blob b = {};
  bool last = read_whole<&cas>(digests[n], &b) == RPC_OK;
  return cas_has_all<&cas>(digests, n + 1) == (cas_has_all<&cas>(digests, n) && last);
}

-- A tree is there if `Read` finds it, it is one, and all its files are there.
bool prop_cas_has_tree_checks_its_files(blob_map cas, Digest d) {
  blob b = {};
  bool readable = read_whole<&cas>(d, &b) == RPC_OK;
  tree_files tree = tree_of(b);
  bool files = tree.valid && cas_has_all<&cas>(tree.files, tree.n_files);
  return cas_has_tree<&cas>(d) == (readable && files);
}

-- No trees are all there, and `n + 1` are if the first `n` and the last are.
bool prop_cas_has_all_trees_checks_each(blob_map cas, const Digest digests[], uint32_t n) {
  if (!cas_has_all_trees<&cas>(digests, 0)) return false;
  if (n == 0xffffffff) return true; -- no room for one more
  bool last = cas_has_tree<&cas>(digests[n]);
  return cas_has_all_trees<&cas>(digests, n + 1) == (cas_has_all_trees<&cas>(digests, n) && last);
}

-- `results_agree_at` compares every part of two results: the lists' sizes and their elements `i`,
-- stdout and stderr if they are set, and the rest.
bool prop_results_agree_at_compares_every_part(ActionResult a, ActionResult b, uint32_t i) {
  bool files = a.n_output_files == b.n_output_files
      && (i >= a.n_output_files || digest_equal(a.output_files[i], b.output_files[i]));
  bool trees = a.n_output_directories == b.n_output_directories
      && (i >= a.n_output_directories
        || digest_equal(a.output_directories[i], b.output_directories[i]));
  bool out = a.has_stdout_digest == b.has_stdout_digest
      && (!a.has_stdout_digest || digest_equal(a.stdout_digest, b.stdout_digest));
  bool err = a.has_stderr_digest == b.has_stderr_digest
      && (!a.has_stderr_digest || digest_equal(a.stderr_digest, b.stderr_digest));
  return results_agree_at(a, b, i) == (files && trees && out && err && blob_equal(a.rest, b.rest));
}

-- A result's blobs are there if its files and trees are, and stdout and stderr if it has them.
bool prop_cas_has_result_checks_every_part(blob_map cas, ActionResult result) {
  blob b = {};
  bool out = !result.has_stdout_digest || read_whole<&cas>(result.stdout_digest, &b) == RPC_OK;
  bool err = !result.has_stderr_digest || read_whole<&cas>(result.stderr_digest, &b) == RPC_OK;
  bool files = cas_has_all<&cas>(result.output_files, result.n_output_files);
  bool trees = cas_has_all_trees<&cas>(result.output_directories, result.n_output_directories);
  return cas_has_result<&cas>(result) == (out && err && files && trees);
}
