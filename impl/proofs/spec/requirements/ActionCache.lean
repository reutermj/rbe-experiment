module

public import CStyle
public import spec.requirements.ActionCache
public import spec.model.service.ActionCache.Server
public import impl.proofs.Rules
public meta import impl.proofs.Rules
import impl.proofs.spec.model.service.ActionCache.Server

/-! Proves that our model of one server follows `spec.requirements.ActionCache`. The build checks these proofs: review the rules. -/

open CStyle.Ext.Api

public section

#property prop_GetActionResult_finds_only_complete_results of one_server by
  intro s d
  simp only [prop_GetActionResult_finds_only_complete_results, one_server_look_up]
  cases s.ac.find d with
  | none => simp [RPC_OK, RPC_NOT_FOUND]
  | some r => by_cases h : ActionResult.is_complete s.cas r = true <;> simp [h, RPC_OK, RPC_NOT_FOUND]

#property prop_UpdateActionResult_succeeds of one_server by
  intro s update
  simp [prop_UpdateActionResult_succeeds]

#property prop_UpdateActionResult_returns_the_result of one_server by
  intro s update
  simp [prop_UpdateActionResult_returns_the_result, same_result_self]

#property prop_uploaded_results_are_found of one_server by
  intro s update S _ later n
  by_cases h : ActionResult.is_complete (Cas.run s.cas later n).2 update.action_result = true <;>
    simp [prop_uploaded_results_are_found, one_server_look_up, action_map_put, h, same_result_self]

/-- Servers whose blobs are the same, and the result of an action, answer the same for it. -/
theorem answer_the_same {S : Type} [CArray S cas_event] (a b : one_server) (later : S) (n : uint32_t) (d : Digest)
    (hc : a.cas = b.cas) (ha : a.ac.find d = b.ac.find d) : ActionCache.answer_the_same_later a b later n d = true := by
  simp [ActionCache.answer_the_same_later, one_server_look_up, hc, ha, same_result_self]

#property prop_UpdateActionResult_changes_no_other_action of one_server by
  intro s update S _ later n other
  by_cases h : update.action_digest = other
  · simp [prop_UpdateActionResult_changes_no_other_action, is_same_digest_eq, h]
  · simp [prop_UpdateActionResult_changes_no_other_action, is_same_digest_eq, h, answer_the_same, action_map_put, Ne.symm h]

#property prop_UpdateActionResult_changes_no_blob of one_server by
  intro s update d
  simp [prop_UpdateActionResult_changes_no_blob, is_same_blob_self]

#property prop_evicted_results_are_gone of one_server by
  intro s d S _ later n
  simp [prop_evicted_results_are_gone, one_server_look_up, ActionCache.evict, action_map_remove]

#property prop_evicting_a_result_leaves_other_actions of one_server by
  intro s d S _ later n other
  by_cases h : d = other
  · simp [prop_evicting_a_result_leaves_other_actions, is_same_digest_eq, h]
  · simp [prop_evicting_a_result_leaves_other_actions, is_same_digest_eq, h, answer_the_same, ActionCache.evict, action_map_remove,
      Ne.symm h]

#property prop_evicting_a_result_changes_no_blob of one_server by
  intro s a d
  simp [prop_evicting_a_result_changes_no_blob, is_same_blob_self]
