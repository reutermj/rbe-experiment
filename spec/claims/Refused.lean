module

public import CStyle
public import spec.claims.Lost

/-! What is proved of the answers with which the queue of a platform refuses an action: one that asks for devices which no worker
has, and one that comes when too many different requests wait, or too many keys that are `exclusive`. `answers_have_a_reason` in
`spec.claims.Claims` says when each is the answer. Here: which status each has, whether Bazel asks again after it, and that it is
no result. `spec.claims.Statuses` has the same for an action whose platform has no worker, `spec.claims.Waiting` for one whose
machines are not there, and `spec.claims.Lost` for one whose workers went away.

The words of the first name the platform properties of the action, which `impl.Pool` hands to `Pool.Steps.worded`:
`answers_about_workers_have_the_words_for_the_platform` in `spec.claims.Claims` says that it has this status then, and is no
result either.

Not proved: what Bazel does after an answer, which is another program's doing. `spec.external.bazel.Execution` has it from
Bazel's source. And that only an answer which is a result is stored: `impl.Execution` writes to the storage, and asks the answer
whether it is one. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

namespace Refused

/-! ## What the properties ask of the Lean code -/

/-- The answer to an action that asks for devices which no worker has, even with nothing else to do. -/
def answer_to_what_fits_nowhere : action_answer := Pool.Steps.fitsNowhere

/-- The answer to an action that comes when as many lines wait as may, and none of them is for what it asks with what it says of
`exclusive`. -/
def answer_when_too_many_wait : action_answer := Pool.Steps.tooManyDifferent

/-- The answer to an action that nobody waits for any more. -/
def answer_to_nobody : action_answer := Pool.Steps.abandoned

end Refused

open Refused

/-! ## The answers -/

-- An action that asks for devices which no worker has is told so with `INVALID_ARGUMENT`, after which Bazel does not ask again. It is no
-- result to cache.
--
-- Why: our choice. The same workers would refuse it each time. REAPI, Execute: "`INVALID_ARGUMENT`: One or more arguments are invalid."
bool prop_an_action_that_fits_nowhere_is_refused_for_good(void) {
  action_answer answer = answer_to_what_fits_nowhere;
  return Lost.status_of(answer) == RPC_INVALID_ARGUMENT && !bazel_asks_again_after(Lost.status_of(answer)) && !Lost.is_to_be_cached(answer);
}

-- An action that comes when too many different requests wait, or too many keys that are `exclusive` with one request, is told so with
-- `RESOURCE_EXHAUSTED`, after which Bazel asks again. It is no result to cache.
--
-- Why: our choice. Some of those that wait may have been answered by then. REAPI, Execute: "`RESOURCE_EXHAUSTED`: There is insufficient
-- quota of some resource to run the action."
bool prop_an_action_that_comes_when_too_many_wait_may_ask_again(void) {
  action_answer answer = answer_when_too_many_wait;
  return Lost.status_of(answer) == RPC_RESOURCE_EXHAUSTED && bazel_asks_again_after(Lost.status_of(answer))
      && !Lost.is_to_be_cached(answer);
}

-- What is said of an action that nobody waits for any more is no success, and no result to cache.
--
-- Not covered: with which status. It reaches nobody.
bool prop_an_action_that_nobody_waits_for_has_no_result(void) {
  return Lost.status_of(answer_to_nobody) != RPC_OK && !Lost.is_to_be_cached(answer_to_nobody);
}
