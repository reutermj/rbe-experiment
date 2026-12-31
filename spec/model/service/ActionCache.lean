module

public import CStyle
public import spec.model.service.ActionResult
public import spec.model.service.ByteStream

/-! The action cache as its clients see it: results by the digest of the action they are of. It
refers to blobs of the CAS, and gives no result that refers to a missing one. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

-- An action cache no result was uploaded to.
action_map ac_new(void) {
  return action_map_empty();
}

-- Not a call a client can make. As with `cas_evict`, the server may do this to any result at any
-- time.
export void ac_evict<action_map *ac>(Digest action_digest) {
  *ac = action_map_remove(*ac, action_digest);
}

-- Whether all `n` blobs can be read.
bool cas_has_all<const blob_map *cas>(const Digest digests[], uint32_t n) {
  for (uint32_t i = 0; i < n; i += 1) {
    if (!cas_has<cas>(digests[i])) return false;
  }
  return true;
}

-- Whether the blob is a `Tree` that can be read, with every file in it.
bool cas_has_tree<const blob_map *cas>(Digest d) {
  ReadRequest request = { .resource = d };
  ReadResponse response = {};
  if (Read<cas>(request, &response) != RPC_OK) return false;
  tree_files tree = tree_of(response.data);
  return tree.valid && cas_has_all<cas>(tree.files, tree.n_files);
}

-- Whether all `n` of them are.
bool cas_has_all_trees<const blob_map *cas>(const Digest digests[], uint32_t n) {
  for (uint32_t i = 0; i < n; i += 1) {
    if (!cas_has_tree<cas>(digests[i])) return false;
  }
  return true;
}

-- Whether every blob the result refers to can be read.
bool cas_has_result<const blob_map *cas>(ActionResult result) {
  if (result.has_stdout_digest && !cas_has<cas>(result.stdout_digest)) return false;
  if (result.has_stderr_digest && !cas_has<cas>(result.stderr_digest)) return false;
  return cas_has_all<cas>(result.output_files, result.n_output_files)
      && cas_has_all_trees<cas>(result.output_directories, result.n_output_directories);
}

-- Left out of both requests: the instance name and the digest function, where decoding refuses all
-- but ours. And requests to put outputs into the message: a server may ignore them, and this one
-- does.
typedef struct {
  Digest action_digest;
} GetActionResultRequest;

typedef lean struct {
  Digest action_digest;
  ActionResult action_result;
} UpdateActionResultRequest;

export rpc_code GetActionResult<const action_map *ac,
    const blob_map *cas>(GetActionResultRequest request, ActionResult *result) {
  if (!action_map_has(*ac, request.action_digest)) return RPC_NOT_FOUND;
  ActionResult found = action_map_get(*ac, request.action_digest);
  if (!cas_has_result<cas>(found)) return RPC_NOT_FOUND;
  *result = found;
  return RPC_OK;
}

-- Takes any result, complete or not: `GetActionResult` checks.
export rpc_code UpdateActionResult<action_map *ac>(UpdateActionResultRequest request,
    ActionResult *result) {
  *ac = action_map_put(*ac, request.action_digest, request.action_result);
  *result = action_map_get(*ac, request.action_digest);
  return RPC_OK;
}
