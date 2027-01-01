module

public import CStyle
public import spec.external.reapi.ActionCache.Messages

/-! # What an action cache is

It maps actions to their results, and the results refer to blobs of the CAS. So a server with an action cache has a CAS, too. The rules for
it are in `spec.external.reapi.ActionCache`. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

#header action_cache_server {
  -- It is a CAS server with more calls: `server` is one struct, and the calls of `cas_server` work on it, too.
  typedef cas_server action_cache_server;

  -- Gives a client the result of an action, if the server has one. It changes nothing that a client can see.
  rpc_code GetActionResult(const action_cache_server *server, GetActionResultRequest request, ActionResult *result);

  -- Takes the result of an action from a client, and answers with the result that it took.
  rpc_code UpdateActionResult(action_cache_server *server, UpdateActionResultRequest request, ActionResult *result);

  -- This is not a call of REAPI: how the server is after it dropped the result of an action. A server may do so to any result at any time.
  void evict_result(action_cache_server *server, Digest action_digest);
}
