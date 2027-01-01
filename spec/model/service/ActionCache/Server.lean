module

public import CStyle
public import spec.external.reapi.ActionCache.Server
public import spec.model.service.ActionCache

/-! Our model of one server: a CAS and an action cache. It follows every rule about the two in `spec/external/` and `spec/requirements/`:
`#check_api` in `tests/checks/Checks.lean` fails the build if one of them is not proved of it. -/

open CStyle.Ext.Api CStyle.Ext.Lean

@[expose] public section

/-- All that our model of one server knows: its blobs and its results. It is Lean because neither map is C. -/
structure one_server where
  cas : blob_map
  ac : action_map
deriving Inhabited

namespace one_server

/-- So that C can write `server->cas`, and `server->ac`. -/
def modify_cas (server : one_server) (f : blob_map → blob_map) : one_server := { server with cas := f server.cas }
@[inherit_doc modify_cas]
def modify_ac (server : one_server) (f : action_map → action_map) : one_server := { server with ac := f server.ac }

-- Its CAS is that of `spec.model.service.Cas`. No call of the CAS changes the results.

one_server new_server(void) {
  one_server server = { .cas = Cas.new(), .ac = ActionCache.new() };
  return server;
}

void evict_blob(one_server *server, Digest d) {
  Cas.evict<&server->cas>(d);
}

rpc_code Read(const one_server *server, ReadRequest request, ReadResponse *response) {
  return Cas.Read<&server->cas>(request, response);
}

rpc_code Write(one_server *server, const WriteRequest requests[], uint32_t n, WriteResponse *response) {
  return Cas.Write<&server->cas>(requests, n, response);
}

FindMissingBlobsResponse FindMissingBlobs(const one_server *server, FindMissingBlobsRequest request) {
  return Cas.FindMissingBlobs<&server->cas>(request);
}

-- Looking up a result reads the blobs, and no call of the action cache changes them.

void evict_result(one_server *server, Digest action_digest) {
  ActionCache.evict<&server->ac>(action_digest);
}

rpc_code GetActionResult(const one_server *server, GetActionResultRequest request, ActionResult *result) {
  return ActionCache.GetActionResult<&server->ac, &server->cas>(request, result);
}

rpc_code UpdateActionResult(one_server *server, UpdateActionResultRequest request, ActionResult *result) {
  return ActionCache.UpdateActionResult<&server->ac>(request, result);
}

end one_server

#provide cas_server with one_server
#provide action_cache_server with one_server
