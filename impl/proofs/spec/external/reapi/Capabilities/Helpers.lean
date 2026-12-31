module

public import CStyle
public import spec.external.reapi.Capabilities.Helpers

/-! Proves the properties of `spec.external.reapi.Capabilities.Helpers`. The build checks these proofs: review the properties. -/

open CStyle.Ext.Api

public section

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
