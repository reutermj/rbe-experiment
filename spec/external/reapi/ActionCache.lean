module

public import CStyle
public import spec.model.service.ActionCache
public import spec.model.service.Cas.History

open CStyle.Ext.Api CStyle.Ext.Lean

public section

/-! What REAPI requires of the action cache. What it says the server SHOULD do is in
`spec.requirements.ActionCache`. -/

/-! ## GetActionResult -/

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

-- "Upload a new execution result." and "Retrieve a cached execution result."
-- If the upload succeeds, and then a result is found for its action, it is the one that the upload
-- returned, in place of any before. That may differ from what was sent: "Server implementations MAY
-- modify the `UpdateActionResultRequest.action_result` and return an equivalent value."
-- `cas` is the store when the result is asked for, and `i` as in `results_agree_at`.
bool prop_GetActionResult_returns_the_uploaded_result(action_map ac, blob_map cas,
    UpdateActionResultRequest update, uint32_t i) {
  ActionResult uploaded = {};
  if (UpdateActionResult<&ac>(update, &uploaded) != RPC_OK) return true;

  GetActionResultRequest request = { .action_digest = update.action_digest };
  ActionResult found = {};
  if (GetActionResult<&ac, &cas>(request, &found) != RPC_OK) return true;
  return results_agree_at(found, uploaded, i);
}

-- ActionCache: "the action cache addresses the [ActionResult] by a digest of the encoded [Action]
-- which produced them."
-- So an upload does not change what is returned for any other action. The server may evict that
-- to make room, but it returns nothing that it did not have.
bool prop_UpdateActionResult_leaves_other_actions(action_map ac, blob_map cas,
    UpdateActionResultRequest update, GetActionResultRequest other, uint32_t i) {
  if (digest_equal(update.action_digest, other.action_digest)) return true;
  ActionResult before = {};
  rpc_code status = GetActionResult<&ac, &cas>(other, &before);

  ActionResult result = {};
  UpdateActionResult<&ac>(update, &result);
  ActionResult after = {};
  if (GetActionResult<&ac, &cas>(other, &after) != RPC_OK) return true;
  return status == RPC_OK && results_agree_at(before, after, i);
}
