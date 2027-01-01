module

public import spec.claims.Refused
import all spec.claims.Refused
import all spec.claims.Lost
import all impl.Pool.Steps

/-! Proves the properties of `spec.claims.Refused`. The build checks these proofs: review the properties. -/

open CStyle.Ext.Api Refused

public section

#property prop_an_action_that_fits_nowhere_is_refused_for_good by
  simp [prop_an_action_that_fits_nowhere_is_refused_for_good, answer_to_what_fits_nowhere, Lost.status_of, Lost.is_to_be_cached,
    Pool.Steps.fitsNowhere, Pool.Steps.refused, bazel_asks_again_after, CStyle.CCond.isTrue]
  decide

#property prop_an_action_that_comes_when_too_many_wait_may_ask_again by
  simp [prop_an_action_that_comes_when_too_many_wait_may_ask_again, answer_when_too_many_wait, Lost.status_of, Lost.is_to_be_cached,
    Pool.Steps.tooManyDifferent, Pool.Steps.refused, bazel_asks_again_after, CStyle.CCond.isTrue]

#property prop_an_action_that_nobody_waits_for_has_no_result by
  simp [prop_an_action_that_nobody_waits_for_has_no_result, answer_to_nobody, Lost.status_of, Lost.is_to_be_cached,
    Pool.Steps.abandoned, Pool.Steps.refused, CStyle.CCond.isTrue]
  decide
