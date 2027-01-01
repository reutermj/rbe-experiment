module

public import CStyle
public import spec.requirements.Capabilities
public import impl.proofs.Rules
public meta import impl.proofs.Rules

/-! Proves the properties of `spec.requirements.Capabilities`. The build checks these proofs: review the properties. -/

open CStyle.Ext.Api

public section

#property prop_GetCapabilities_promises_no_other_version of GetCapabilities by intro e; cases e <;> decide

theorem below_one (i : uint32_t) : i = 0 ∨ 1 ≤ i := by
  by_cases h : i < 1
  · have := UInt32.lt_iff_toNat_lt.mp h
    exact .inl (UInt32.toNat_inj.mp (by simp at this ⊢; omega))
  · exact .inr (UInt32.not_lt.mp h)

#property prop_GetCapabilities_lists_only_SHA256 of GetCapabilities by
  intro e i
  rcases below_one i with rfl | h
  · cases e <;> decide
  · have hn : (GetCapabilities e).cache_capabilities.n_digest_functions = 1 := by cases e <;> decide
    simp [prop_GetCapabilities_lists_only_SHA256, hn, h]

#property prop_GetCapabilities_allows_large_blobs of GetCapabilities by intro e; cases e <;> decide

#property prop_GetCapabilities_says_if_it_runs_actions by intro e; cases e <;> decide

#property prop_GetCapabilities_runs_only_with_SHA256 of GetCapabilities by
  intro e i
  cases e
  · rfl
  rcases below_one i with rfl | h
  · decide
  · have h1 : (GetCapabilities true).has_execution_capabilities = true := by decide
    have h2 : (GetCapabilities true).execution_capabilities.digest_function = DIGEST_FUNCTION_SHA256 := by decide
    have h3 : (GetCapabilities true).execution_capabilities.n_digest_functions = 1 := by decide
    simp [prop_GetCapabilities_runs_only_with_SHA256, h1, h2, h3, h]
