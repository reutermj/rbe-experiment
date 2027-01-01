module

public import CStyle
public import spec.external.reapi.Execution.Server
public import spec.external.reapi.ActionCache.History

/-! # Histories of a server that runs actions

As in `spec.external.reapi.ActionCache.History`, with executions. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

-- Something that may change a server: an execution, or anything that may change a server with an action cache.
typedef lean struct {
  bool is_execution;
  ExecuteRequest request;    -- if it is an execution
  execution_outcome outcome; -- what comes of the command then, if that runs
  action_cache_event other;  -- if it is none
} execution_event;

namespace Execution

-- Lets one event happen to a server.
void happen(execution_server *server, const execution_event event) {
  if (event.is_execution) {
    bool ran = false;
    Execute(server, event.request, event.outcome, &ran);
  } else {
    ActionCache.happen(server, event.other);
  }
}

-- Lets `n` events happen to a server, in order.
void run(execution_server *server, const execution_event events[], uint32_t n) {
  for (uint32_t i = 0; i < n; i += 1) {
    happen(server, events[i]);
  }
}

end Execution
