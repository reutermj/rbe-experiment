module

public import CStyle
public import reapi.Capabilities

/-! Proves the properties of `reapi.Capabilities`. The build checks these proofs: review the
properties. -/

open CStyle.Ext.Api

public section

#property prop_GetCapabilities_versions_are_in_order by decide

#property prop_GetCapabilities_promises_no_other_version by decide

#property prop_GetCapabilities_lists_only_SHA256 by
  intro i
  by_cases h : i < 1
  · have : i = 0 := by
      have := UInt32.lt_iff_toNat_lt.mp h
      exact UInt32.toNat_inj.mp (by simp at this ⊢; omega)
    subst this
    decide
  · have hn : GetCapabilities.cache_capabilities.n_digest_functions = 1 := by decide
    simp [prop_GetCapabilities_lists_only_SHA256, hn, UInt32.not_lt.mp h]

#property prop_GetCapabilities_knows_its_symlink_strategy by decide

#property prop_semver_at_least_compares_in_order by
  intro a b
  simp only [prop_semver_at_least_compares_in_order, semver_at_least]
  by_cases h1 : a.major = b.major <;> by_cases h2 : a.minor = b.minor <;> simp [h1, h2]

#pins semver_at_least from prop_semver_at_least_compares_in_order by
  intro g h a b
  have h1 := h a b
  have h2 := prop_semver_at_least_compares_in_order.holds a b
  simp only [prop_semver_at_least_compares_in_order] at h1 h2
  simp_all
