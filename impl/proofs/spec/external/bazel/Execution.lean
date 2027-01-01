module

public import CStyle
public import spec.external.bazel.Execution

/-! Proves the properties of `spec.external.bazel.Execution`. The build checks these proofs: review the properties. -/

open CStyle.Ext.Api

public section

#property prop_bazel_may_run_eternal_tests by decide

#property prop_bazel_asks_again_after_eight_codes by
  intro code
  simp [prop_bazel_asks_again_after_eight_codes, bazel_asks_again_after, CStyle.CCond.isTrue]

#pins bazel_asks_again_after from prop_bazel_asks_again_after_eight_codes by
  intro g h code
  have h1 := h code
  have h2 := prop_bazel_asks_again_after_eight_codes.holds code
  simp only [prop_bazel_asks_again_after_eight_codes] at h1 h2
  generalize g code = p, bazel_asks_again_after code = q at h1 h2 ⊢
  simp at h1 h2
  rw [Bool.eq_iff_iff, h1, h2]

#property prop_bazel_does_not_ask_again_after_a_failed_precondition_without_details by decide
