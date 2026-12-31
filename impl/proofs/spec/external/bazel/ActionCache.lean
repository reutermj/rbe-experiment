module

public import CStyle
public import spec.external.bazel.ActionCache

/-! Proves the properties of `spec.external.bazel.ActionCache`. The build checks these proofs: review the properties. -/

open CStyle.Ext.Api

public section

#property prop_bazel_gets_only_OK_or_NOT_FOUND by
  intro ac cas request
  by_cases h1 : action_map_has ac request.action_digest = true <;>
    by_cases h2 : cas_has_result cas (action_map_get ac request.action_digest) = true <;>
    simp [prop_bazel_gets_only_OK_or_NOT_FOUND, GetActionResult, h1, h2, RPC_OK, RPC_NOT_FOUND]
