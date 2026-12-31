module

public import CStyle
public import server.Capabilities

/-! Proves the properties of `server.Capabilities`. The build checks these proofs: review the properties. -/

open CStyle.Ext.Api

public section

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

#property prop_GetCapabilities_allows_large_blobs by decide
