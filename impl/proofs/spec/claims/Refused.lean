module

public import spec.claims.Refused
import all spec.claims.Refused
import all spec.claims.Lost
import all impl.Pool.Steps

/-! Proves the properties of `spec.claims.Refused`. The build checks these proofs: review the properties. -/

open CStyle.Ext.Api

public section

#property prop_what_fits_nowhere_is_refused_for_good by
  simp [prop_what_fits_nowhere_is_refused_for_good, answer_to_what_fits_nowhere, status_of, is_to_be_cached,
    Pool.Steps.fitsNowhere, Pool.Steps.refused, bazel_asks_again_after, CStyle.CCond.isTrue]
  decide

#property prop_who_comes_when_too_many_wait_may_ask_again by
  simp [prop_who_comes_when_too_many_wait_may_ask_again, answer_when_too_many_wait, status_of, is_to_be_cached,
    Pool.Steps.tooManyDifferent, Pool.Steps.refused, bazel_asks_again_after, CStyle.CCond.isTrue]

#property prop_what_nobody_waits_for_is_no_result by
  simp [prop_what_nobody_waits_for_is_no_result, answer_to_nobody, status_of, is_to_be_cached,
    Pool.Steps.abandoned, Pool.Steps.refused, CStyle.CCond.isTrue]
  decide
