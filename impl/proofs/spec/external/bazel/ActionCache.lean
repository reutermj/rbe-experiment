module

public import CStyle
public import spec.external.bazel.ActionCache
public import spec.model.service.ActionCache.Server
public import impl.proofs.Rules
public meta import impl.proofs.Rules
import impl.proofs.spec.model.service.ActionCache.Server

/-! Proves that our model of one server follows `spec.external.bazel.ActionCache`. The build checks these proofs: review the rules. -/

open CStyle.Ext.Api

public section

#property prop_bazel_gets_only_OK_or_NOT_FOUND of one_server by
  intro s request
  simp only [prop_bazel_gets_only_OK_or_NOT_FOUND, one_server_GetActionResult, GetActionResult_eq]
  cases s.ac.find request.action_digest with
  | none => simp
  | some r => by_cases h : ActionResult.is_complete s.cas r = true <;> simp [h]
