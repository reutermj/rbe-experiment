module

public import CStyle
public import spec.external.reapi.Execution.Server

/-! # Histories of a server that runs actions

As in `spec.external.reapi.Cas.History`, with the calls that the CAS does not have. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

enum execution_event_kind {
  EXECUTION_WRITE, EXECUTION_EVICT_BLOB, EXECUTION_UPDATE_RESULT, EXECUTION_EVICT_RESULT, EXECUTION_EXECUTE
};

-- Something that may change a server: one of its calls, with the request that its kind has, or the server evicts a blob or a result.
typedef lean struct {
  enum execution_event_kind kind;
  WriteRequest writes[];
  uint32_t n_writes;
  Digest evicted;              -- the digest of the blob, or of the action whose result it is
  UpdateActionResultRequest update;
  ExecuteRequest execute;
  execution_outcome outcome;   -- what comes of the command, if that runs
} execution_event;

namespace Execution

open cas_server action_cache_server execution_server

variable {Server : Type} [execution_server Server]

-- Lets one event happen to a server.
void happen<Server *server>(const execution_event event) {
  if (event.kind == EXECUTION_WRITE) {
    WriteResponse response = {};
    Write<server>(event.writes, event.n_writes, &response);
  } else if (event.kind == EXECUTION_EVICT_BLOB) {
    evict<server>(event.evicted);
  } else if (event.kind == EXECUTION_UPDATE_RESULT) {
    ActionResult uploaded = {};
    UpdateActionResult<server>(event.update, &uploaded);
  } else if (event.kind == EXECUTION_EVICT_RESULT) {
    evict_result<server>(event.evicted);
  } else if (event.kind == EXECUTION_EXECUTE) {
    bool ran = false;
    Execute<server>(event.execute, event.outcome, &ran);
  }
}

-- Lets `n` events happen to a server, in order.
void run<Server *server>(const execution_event events[], uint32_t n) {
  for (uint32_t i = 0; i < n; i += 1) {
    happen<server>(events[i]);
  }
}

end Execution
