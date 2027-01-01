module

public import CStyle
public import spec.model.service.Execution

/-! `Execute` where workers run the actions. One server has the CAS and the action cache, and hands each action to a worker. If that goes
away before it is done, the action goes to another.

The model always has a next worker. The server waits for one only for a while, and then answers `UNAVAILABLE`: see
`spec.model.cluster.Execution.Properties`. That an action may be run twice, by a worker that is only cut off, does not show: a server hears
no more from it. Messages between server and workers are not modelled, nor which worker takes what. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

-- After how many workers that went away an action is given up.
--
-- Why: our choice. The action may be why they go, and would take the next ones with it.
const uint32_t MAX_LOST_WORKERS = 3;

-- What became of an action at one worker: the worker went away, or finished it.
typedef lean struct {
  bool lost;
  execution_outcome outcome;
} worker_attempt;

-- What the server takes for the outcome: that of the first worker that finished. If none of `MAX_LOST_WORKERS` did, the action is given up,
-- with `FAILED_PRECONDITION`. `attempts` has what each worker makes of the action, in the order in which they get it.
execution_outcome cluster_outcome(const worker_attempt attempts[]) {
  for (uint32_t i = 0; i < MAX_LOST_WORKERS; i += 1) {
    if (!attempts[i].lost) return attempts[i].outcome;
  }
  execution_outcome none = { .status = RPC_FAILED_PRECONDITION };
  return none;
}

-- Answers as one server does for that outcome.
ExecuteResponse cluster_Execute<action_map *ac, const blob_map *cas>(ExecuteRequest request,
    const worker_attempt attempts[], bool *ran) {
  return Execution.Execute<ac, cas>(request, cluster_outcome(attempts), ran);
}
