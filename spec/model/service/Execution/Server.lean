module

public import CStyle
public import spec.external.reapi.Execution.Server
public import spec.model.service.ActionCache.Server
public import spec.model.service.Execution

/-! Our model of one server runs actions, too. It follows every rule about that in `spec/external/` and `spec/requirements/`: see
`#check_rules` in `tests/checks/Checks.lean`. -/

@[expose] public section

/-- Running an action reads the blobs, and changes only the results: what the command left is not put into the CAS here. -/
instance : execution_server one_server where
  max_timeout_seconds _ := MAX_TIMEOUT_SECONDS
  Execute server request outcome ran :=
    let r := Execute server.ac server.cas request outcome ran; (r.1, { server with ac := r.2.1 }, r.2.2)
