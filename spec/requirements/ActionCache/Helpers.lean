module

public import CStyle
public import spec.model.service.ActionCache
public import spec.model.service.Cas.History
public import spec.external.reapi.ActionCache

/-! What `cas_has_result` means, which `spec.requirements.ActionCache` relies on, and what evicting a result
does. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

/-! ## The blobs of a result -/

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

-- A result's blobs are there if its files and trees are, and stdout and stderr if it has them.
bool prop_cas_has_result_checks_every_part(blob_map cas, ActionResult result) {
  blob b = {};
  bool out = !result.has_stdout_digest || read_whole<&cas>(result.stdout_digest, &b) == RPC_OK;
  bool err = !result.has_stderr_digest || read_whole<&cas>(result.stderr_digest, &b) == RPC_OK;
  bool files = cas_has_all<&cas>(result.output_files, result.n_output_files);
  bool trees = cas_has_all_trees<&cas>(result.output_directories, result.n_output_directories);
  return cas_has_result<&cas>(result) == (out && err && files && trees);
}

/-! ## Evicting results -/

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
