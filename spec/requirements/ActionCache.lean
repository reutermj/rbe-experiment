module

public import CStyle
public import spec.model.service.ActionCache
public import spec.model.service.Cas.History
public import spec.external.reapi.ActionCache

/-! What we require of the action cache beyond REAPI: what it says a server SHOULD or MAY do. The
helper `cas_has_result` is taken apart in `spec.requirements.ActionCache.Helpers`. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

/-! ## GetActionResult

"Implementations SHOULD ensure that any blobs referenced from the [CAS] are available at the time of
returning the [ActionResult] and will be for some period of time afterwards." We take the first part
as a MUST: Bazel plans a build on what a result refers to. The second names no time, so we leave it
out.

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

/-! ## UpdateActionResult -/

-- UpdateActionResult: "`RESOURCE_EXHAUSTED`: There is insufficient storage space to add the entry
-- to the cache." So REAPI lets a server refuse an upload, and we do not. The result comes back as
-- it was sent whenever the blobs it refers to are there: `cas` is the store when it is asked for.
-- Without them, there is none.
-- Our server does not look for the action and its command either, for which REAPI has
-- `FAILED_PRECONDITION`. What does not decode is refused before this.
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

-- An upload has no effect at all on what is returned for any other action: it evicts nothing by
-- itself here. When the server does is in `spec.requirements.Eviction`.
bool prop_UpdateActionResult_changes_no_other_action(action_map ac, blob_map cas,
    UpdateActionResultRequest update, GetActionResultRequest other, uint32_t i) {
  if (digest_equal(update.action_digest, other.action_digest)) return true;
  ActionResult before = {};
  rpc_code status = GetActionResult<&ac, &cas>(other, &before);

  ActionResult result = {};
  UpdateActionResult<&ac>(update, &result);
  ActionResult after = {};
  return GetActionResult<&ac, &cas>(other, &after) == status && results_agree_at(before, after, i);
}
