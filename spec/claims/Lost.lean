module

public import CStyle
public import impl.Pool.Steps
public import spec.external.bazel.Execution

/-! What is proved of the answer to an action whose worker went away as often as an action is tried. `spec.claims.Actions` says when
that is the answer (`prop_every_answer_has_a_reason`), and that one request takes no more workers with it than that
(`prop_no_action_takes_many_workers_with_it`). Here: that Bazel does not make another request of it, which would take as many again.

Not proved: what Bazel does after an answer, which is another program's doing. `spec.external.bazel.Execution` has it from Bazel's
source, and `//tests/e2e:bazel_9_lost_workers_test` and its like for 10 show it with Bazel.

Left unproved though it could be proved: that an answer which names no missing blob goes out without details in its status, which
is what Bazel looks at. `impl.ExecutionMessages` encodes it, and has tests alone: the test with Bazel shows it for this answer.

Nothing is remembered of an action from one request to the next. So whoever asks for it once more, in another build or in the same
build run again, has it run, and it may take as many workers again. And an action for several machines that loses one is
`UNAVAILABLE`, after which Bazel asks again as often as it does: nothing counts the machines that went. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

/-- What comes of an action: what it is answered with. -/
abbrev action_answer := Execution.Performed

/-- What the machines of an action said of it, if anything. -/
abbrev said_of_it := Option String

namespace Lost

/-! ## What the properties ask of the Lean code -/

/-- The answer to an action of which so many workers went away, its status, and whether it names no blob as missing. -/
def answer_after_lost_workers (lost : UInt32) : action_answer := Pool.Steps.tooManyLost lost.toNat
def status_of (p : action_answer) : rpc_code := p.executed.status
def names_no_missing_blob (p : action_answer) : Bool := p.executed.missing.isEmpty

/-- Whether an answer is a result to keep in the cache. -/
def is_to_be_cached (p : action_answer) : Bool := p.succeeded

/-- The answer to an action for several machines of which one went away, with what the machines said of it, if anything. -/
def answer_after_lost_machine (why : said_of_it) : action_answer := Pool.Steps.machineLost why

end Lost

open Lost

/-! ## The answer -/

-- An action whose workers went away as often as it is tried is told so with `FAILED_PRECONDITION`, after which Bazel does not ask again.
-- No blob is named as missing, however many workers went, and it is no result to cache.
--
-- Why: our choice, and Buildfarm's, for an action that it has queued again too often (`putFailedOperation` in
-- shard/instance/ServerInstance.java). If a blob were named, Bazel would upload it and ask again, and after `INTERNAL` it would ask
-- several times: each time, the action could take as many workers with it. REAPI, Execute: "`FAILED_PRECONDITION`: One or more errors
-- occurred in setting up the action requested, such as a missing input or command or no worker being available. The client may be able to
-- fix the errors and retry."
bool prop_an_action_that_lost_its_workers_is_told_so_for_good(uint32_t lost) {
  action_answer answer = answer_after_lost_workers(lost);
  if (status_of(answer) != RPC_FAILED_PRECONDITION || !names_no_missing_blob(answer) || is_to_be_cached(answer)) return false;
  return !bazel_asks_again_after(status_of(answer));
}

-- An action for several machines of which one went away is told so with `UNAVAILABLE`, after which Bazel asks again. That is so whatever
-- the machines said of it, and it is no result to cache.
--
-- Why: our choice. The machines may be others the next time.
bool prop_an_action_that_lost_a_machine_may_ask_again(said_of_it why) {
  action_answer answer = answer_after_lost_machine(why);
  return status_of(answer) == RPC_UNAVAILABLE && bazel_asks_again_after(status_of(answer)) && !is_to_be_cached(answer);
}
