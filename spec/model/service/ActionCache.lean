module

public import CStyle
public import spec.external.reapi.ActionCache.Messages
public import spec.model.service.ActionMap
public import spec.model.service.Cas.Server

/-! The action cache as its clients see it: results by the digest of the action they are of. It refers to blobs of the CAS, and gives no
result that refers to a missing one. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

namespace ActionCache

-- An action cache no result was uploaded to.
action_map new(void) {
  return action_map_empty();
}

-- Not a call a client can make. As with `Cas.evict`, the server may do this to any result at any time.
export void evict<action_map *ac>(Digest action_digest) {
  *ac = action_map_remove(*ac, action_digest);
}

export rpc_code GetActionResult<const action_map *ac,
    const blob_map *cas>(GetActionResultRequest request, ActionResult *result) {
  if (!action_map_has(*ac, request.action_digest)) return RPC_NOT_FOUND;
  ActionResult found = action_map_get(*ac, request.action_digest);
  if (!ActionResult.is_complete(cas, found)) return RPC_NOT_FOUND;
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

end ActionCache
