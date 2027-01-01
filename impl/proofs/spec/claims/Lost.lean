module

public import spec.claims.Lost
import all spec.claims.Lost
import all impl.Pool.Steps

/-! Proves the property of `spec.claims.Lost`. The build checks these proofs: review the properties. -/

open CStyle.Ext.Api Lost

public section

#property prop_an_action_that_lost_its_workers_is_told_so_for_good by
  intro lost
  simp [prop_an_action_that_lost_its_workers_is_told_so_for_good, answer_after_lost_workers, status_of, names_no_missing_blob,
    is_to_be_cached, Pool.Steps.tooManyLost, Pool.Steps.refused, bazel_asks_again_after, CStyle.CCond.isTrue]
  decide

#property prop_an_action_that_lost_a_machine_may_ask_again by
  intro why
  cases why <;>
    simp [prop_an_action_that_lost_a_machine_may_ask_again, answer_after_lost_machine, status_of, is_to_be_cached,
      Pool.Steps.machineLost, Pool.Steps.refused, bazel_asks_again_after, CStyle.CCond.isTrue] <;> decide
