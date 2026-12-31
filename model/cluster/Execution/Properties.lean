module

public import CStyle
public import model.cluster.Execution
public import reapi.ActionCache

/-! What clients see of a server whose workers come and go. All that `reapi.Execution` and
`server.Execution` say of `Execute` holds for any outcome, so for that of a cluster too. Here is what
the outcome is. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

-- Losing workers does not show: the answer is the one that a single server gives with the outcome of
-- the first worker to finish, the one after `lost` others. `i` as in `results_agree_at`.
bool prop_cluster_Execute_hides_lost_workers(action_map ac, blob_map cas, ExecuteRequest request,
    const worker_attempt attempts[], uint32_t lost, uint32_t i) {
  if (lost >= MAX_LOST_WORKERS || attempts[lost].lost) return true;
  for (uint32_t k = 0; k < lost; k += 1) {
    if (!attempts[k].lost) return true;
  }
  action_map ac_one = ac;
  bool ran_one = false;
  ExecuteResponse one = Execute<&ac_one, &cas>(request, attempts[lost].outcome, &ran_one);
  bool ran = false;
  ExecuteResponse response = cluster_Execute<&ac, &cas>(request, attempts, &ran);
  if (ran != ran_one || response.status != one.status) return false;
  if (response.cached_result != one.cached_result) return false;
  return results_agree_at(response.result, one.result, i);
}

-- An action that takes `MAX_LOST_WORKERS` workers with it is answered with an error, and nothing is
-- cached for it.
bool prop_cluster_Execute_gives_up(action_map ac, blob_map cas, ExecuteRequest request,
    const worker_attempt attempts[]) {
  for (uint32_t k = 0; k < MAX_LOST_WORKERS; k += 1) {
    if (!attempts[k].lost) return true;
  }
  GetActionResultRequest lookup = { .action_digest = request.action_digest };
  ActionResult before = {};
  rpc_code status = GetActionResult<&ac, &cas>(lookup, &before);
  bool ran = false;
  ExecuteResponse response = cluster_Execute<&ac, &cas>(request, attempts, &ran);
  if (!ran) return true;
  ActionResult after = {};
  return response.status == RPC_INTERNAL && GetActionResult<&ac, &cas>(lookup, &after) == status;
}

-- One lost worker is not the end of an action.
bool prop_cluster_Execute_survives_a_worker(void) {
  return MAX_LOST_WORKERS >= 2;
}
