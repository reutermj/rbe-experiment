module

public import CStyle
public import spec.external.reapi.Execution.Server
public import spec.model.service.ActionCache.Server
public import spec.model.service.Execution

/-! Our model of one server runs actions, too. It follows every rule about that in `spec/external/` and `spec/requirements/`: see
`#check_api` in `tests/checks/Checks.lean`. -/

open CStyle.Ext.Api CStyle.Ext.Lean

@[expose] public section

namespace one_server

int64_t max_timeout_seconds(const one_server *server) {
  return MAX_TIMEOUT_SECONDS;
}

-- Running an action reads the blobs, and changes only the results: what the command left is not put into the CAS here.
ExecuteResponse Execute(one_server *server, ExecuteRequest request, const execution_outcome outcome, bool *ran) {
  return Execution.Execute<&server->ac, &server->cas>(request, outcome, ran);
}

end one_server

#provide execution_server with one_server
