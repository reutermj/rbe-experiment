module

public import CStyle
public import spec.model.cluster.Execution
public import spec.external.reapi.ActionCache

/-! Workers that come and go do not show: clients see what a single server with one outcome answers. So all that
`spec.external.reapi.Execution` and `spec.requirements.Execution` say of `Execute`, for any outcome, holds of this model of a cluster.

Not modelled, and different in the implementation:

- With no worker the answer is `UNAVAILABLE`, at once or after the time that a worker which went is waited for, and not that a blob is
  missing: a worker looks for the command and the inputs.
- A worker keeps blobs it has seen. So an action may run although the server has evicted its command or inputs, and then they do not count
  as used. What `spec.requirements.Execution` says of a run without them holds only if the worker's own copies count as there.
- Only workers that had said they are there count as lost.
- Which worker an action may run on, by its platform properties: see `spec.requirements.Execution`. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

-- A cluster answers as `Execute` of one server does with the outcome of the first worker to finish, and leaves the same results in the
-- cache. If none of the first `MAX_LOST_WORKERS` finished, it answers `FAILED_PRECONDITION`, names no blob as missing, and caches nothing.
--
-- Why: `FAILED_PRECONDITION` is our choice. code.proto has "Use `FAILED_PRECONDITION` if the client should not retry until the system state
-- has been explicitly fixed", and Bazel does not ask again then, as no blob is named
-- (`prop_FAILED_PRECONDITION_is_not_a_code_after_which_bazel_asks_again` in `spec.external.bazel.Execution`). After `INTERNAL`, of which
-- Execute says "An internal error occurred in the execution engine or the worker.", it asks several times, and the action could take as
-- many workers with it each time.
--
-- `any` and `later` are as in `spec.external.reapi.Execution`.
bool prop_cluster_Execute_is_that_of_the_first_to_finish(action_map ac, blob_map cas,
    ExecuteRequest request, const worker_attempt attempts[], blob_map later,
    GetActionResultRequest any) {
  execution_outcome first = { .status = RPC_FAILED_PRECONDITION };
  for (uint32_t k = MAX_LOST_WORKERS; k > 0; k -= 1) {
    if (!attempts[k - 1].lost) first = attempts[k - 1].outcome;
  }

  action_map ac_one = ac;
  bool ran_one = false;
  ExecuteResponse one = Execution.Execute<&ac_one, &cas>(request, first, &ran_one);
  bool ran = !ran_one;
  ExecuteResponse response = cluster_Execute<&ac, &cas>(request, attempts, &ran);
  if (ran != ran_one || response.status != one.status) return false;
  if (response.cached_result != one.cached_result) return false;
  if (response.has_missing != one.has_missing) return false;
  if (!Digest.is_same(response.missing, one.missing)) return false;
  if (!ActionResult.is_same(response.result, one.result)) return false;

  ActionResult result = {};
  rpc_code status = ActionCache.GetActionResult<&ac, &later>(any, &result);
  ActionResult result_one = {};
  return ActionCache.GetActionResult<&ac_one, &later>(any, &result_one) == status
      && ActionResult.is_same(result, result_one);
}
