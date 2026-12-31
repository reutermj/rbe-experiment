module

public import CStyle
public import server.ActionCache
public import reapi.ActionCache.Proofs
import model.service.ActionCache.Proofs
import model.service.Cas.Proofs

/-! Proves the properties of `server.ActionCache`. The build checks these proofs: review the properties. -/

open CStyle.Ext.Api

public section

/-- What a result that `GetActionResult` gives has gone through. -/
theorem got {ac : action_map} {cas : blob_map} {q : GetActionResultRequest} {x : ActionResult}
    (h : (GetActionResult ac cas q x).1 = RPC_OK) :
    cas_has_result cas (GetActionResult ac cas q x).2 = true := by
  rw [GetActionResult_eq] at h ⊢
  split at h
  · simp [RPC_OK, RPC_NOT_FOUND] at h
  · split at h
    · rename_i r _ hr
      simp [hr]
    · simp [RPC_OK, RPC_NOT_FOUND] at h

theorem read_whole_ok_iff (cas : blob_map) (d : Digest) (x : blob) :
    (read_whole cas d x).1 = RPC_OK ↔ cas_has cas d = true := by
  rw [← read_whole_ok cas d x, beq_iff_eq]

#property prop_GetActionResult_blobs_are_available by
  intro ac cas q i
  simp only [prop_GetActionResult_blobs_are_available]
  by_cases h : (GetActionResult ac cas q default).1 = RPC_OK
  · have hr := got h
    revert hr
    generalize (GetActionResult ac cas q default).2 = r
    intro hr
    rw [cas_has_result_eq] at hr
    simp only [Bool.and_eq_true, cas_has_all_iff] at hr
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, -⟩ := hr
    by_cases hi : i < r.n_output_files
    · have h3 := h3 i hi
      simp only [CArray.getU] at h3
      cases ho : r.has_stdout_digest <;> cases he : r.has_stderr_digest <;>
        simp_all [read_whole_ok_iff]
    · cases ho : r.has_stdout_digest <;> cases he : r.has_stderr_digest <;>
        simp_all [read_whole_ok_iff]
  · simp [h]

#property prop_GetActionResult_directories_are_available by
  intro ac cas q i j
  simp only [prop_GetActionResult_directories_are_available]
  by_cases h : (GetActionResult ac cas q default).1 = RPC_OK
  · have hr := got h
    revert hr
    generalize (GetActionResult ac cas q default).2 = r
    intro hr
    rw [cas_has_result_eq] at hr
    simp only [Bool.and_eq_true, cas_has_all_trees_iff] at hr
    by_cases hi : i < r.n_output_directories
    · have h3 := hr.2 i hi
      rw [cas_has_tree_eq cas _ default] at h3
      simp only [Bool.and_eq_true, cas_has_all_iff] at h3
      obtain ⟨h4, h5, h6⟩ := h3
      simp only [CArray.getU] at h4 h5 h6
      by_cases hj : j < (tree_of (read_whole cas (CArray.get r.output_directories i.toNat) default).2).n_files
      · have h7 := h6 j hj
        have hi' := UInt32.not_le.mpr hi
        simp_all [read_whole_ok_iff, read_whole_ok]
      · simp_all [read_whole_ok_iff]
    · simp [h, UInt32.not_lt.mp hi]
  · simp [h]

#property prop_UpdateActionResult_can_be_read by
  intro ac cas update i
  by_cases h : cas_has_result cas update.action_result = true <;>
    simp [prop_UpdateActionResult_can_be_read, UpdateActionResult_eq, GetActionResult_eq,
      action_map_put, h, results_agree_self]

#property prop_UpdateActionResult_returns_the_result by
  intro ac update i
  simp [prop_UpdateActionResult_returns_the_result, UpdateActionResult_eq, results_agree_self]

#property prop_UpdateActionResult_changes_no_other_action by
  intro ac cas update other i
  by_cases h : update.action_digest = other.action_digest
  · simp [prop_UpdateActionResult_changes_no_other_action, digest_equal_eq, h]
  · simp [prop_UpdateActionResult_changes_no_other_action, digest_equal_eq, h,
      UpdateActionResult_eq, GetActionResult_eq, action_map_put, Ne.symm h, results_agree_self]
