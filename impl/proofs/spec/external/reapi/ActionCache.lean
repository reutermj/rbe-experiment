module

public import CStyle
public import spec.external.reapi.ActionCache
import impl.proofs.spec.model.service.ActionCache
import impl.proofs.spec.model.service.Cas

/-! Proves the properties of `spec.external.reapi.ActionCache`. The build checks these proofs: review the
properties. -/

open CStyle.Ext.Api

public section

theorem results_agree_self (r : ActionResult) (i : uint32_t) : results_agree_at r r i = true := by
  cases h1 : r.has_stdout_digest <;> cases h2 : r.has_stderr_digest <;>
    simp [results_agree_at, digest_equal_eq, blob_equal_self, h1, h2]

#property prop_GetActionResult_in_an_empty_cache_is_NOT_FOUND by
  intro cas q
  simp [prop_GetActionResult_in_an_empty_cache_is_NOT_FOUND, GetActionResult_eq, ac_new,
    action_map_empty, default]

#property prop_GetActionResult_returns_the_uploaded_result by
  intro ac cas update i
  by_cases h : cas_has_result cas update.action_result = true <;>
    simp [prop_GetActionResult_returns_the_uploaded_result, UpdateActionResult_eq,
      GetActionResult_eq, action_map_put, h, results_agree_self, RPC_OK, RPC_NOT_FOUND]

#property prop_UpdateActionResult_leaves_other_actions by
  intro ac cas update other i
  by_cases h : update.action_digest = other.action_digest
  · simp [prop_UpdateActionResult_leaves_other_actions, digest_equal_eq, h]
  · simp only [prop_UpdateActionResult_leaves_other_actions, digest_equal_eq, UpdateActionResult_eq,
      GetActionResult_eq, action_map_put, Ne.symm h]
    cases ac.find other.action_digest with
    | none => simp [h, RPC_OK, RPC_NOT_FOUND]
    | some r =>
      by_cases hr : cas_has_result cas r = true <;>
        simp [h, hr, results_agree_self, RPC_OK, RPC_NOT_FOUND]

-- Comparing 32 bytes, one after another, goes deeper than Lean allows by itself.

#property prop_results_agree_at_compares_every_part by
  intro a b i
  simp only [prop_results_agree_at_compares_every_part, results_agree_at]
  -- Each part that differs settles both sides, which leaves the parts after it.
  by_cases h1 : a.n_output_files = b.n_output_files
  case neg =>
    cases a.has_stdout_digest <;> cases b.has_stdout_digest <;> cases a.has_stderr_digest <;>
      cases b.has_stderr_digest <;> simp [h1, beq_eq_false_iff_ne.mpr h1]
  by_cases h2 : i < b.n_output_files ∧
      digest_equal a.output_files[i.toNat]! b.output_files[i.toNat]! = false
  case pos =>
    cases a.has_stdout_digest <;> cases b.has_stdout_digest <;> cases a.has_stderr_digest <;>
      cases b.has_stderr_digest <;> simp [h1, h2.1, h2.2, UInt32.not_le.mpr h2.1]
  by_cases h3 : a.n_output_directories = b.n_output_directories
  case neg =>
    cases a.has_stdout_digest <;> cases b.has_stdout_digest <;> cases a.has_stderr_digest <;>
      cases b.has_stderr_digest <;> simp [h1, h2, h3, beq_eq_false_iff_ne.mpr h3]
  by_cases h4 : i < b.n_output_directories ∧
      digest_equal a.output_directories[i.toNat]! b.output_directories[i.toNat]! = false
  case pos =>
    cases a.has_stdout_digest <;> cases b.has_stdout_digest <;> cases a.has_stderr_digest <;>
      cases b.has_stderr_digest <;> simp [h1, h2, h3, h4.1, h4.2, UInt32.not_le.mpr h4.1]
  have h2' : b.n_output_files ≤ i ∨
      digest_equal a.output_files[i.toNat]! b.output_files[i.toNat]! = true := by
    by_cases h : i < b.n_output_files
    · exact .inr (by simpa [h] using h2)
    · exact .inl (UInt32.not_lt.mp h)
  have h4' : b.n_output_directories ≤ i ∨
      digest_equal a.output_directories[i.toNat]! b.output_directories[i.toNat]! = true := by
    by_cases h : i < b.n_output_directories
    · exact .inr (by simpa [h] using h4)
    · exact .inl (UInt32.not_lt.mp h)
  cases a.has_stdout_digest <;> cases b.has_stdout_digest <;> cases a.has_stderr_digest <;>
    cases b.has_stderr_digest <;> cases digest_equal a.stdout_digest b.stdout_digest <;>
    cases digest_equal a.stderr_digest b.stderr_digest <;> simp [h1, h2, h3, h4, h2', h4']

#pins results_agree_at from prop_results_agree_at_compares_every_part by
  intro g h a b i
  have h1 := h a b i
  have h2 := prop_results_agree_at_compares_every_part.holds a b i
  simp only [prop_results_agree_at_compares_every_part] at h1 h2
  clear h
  generalize g a b i = p, results_agree_at a b i = q at h1 h2 ⊢
  cases ho : a.has_stdout_digest <;> cases he : a.has_stderr_digest <;>
    cases hp : b.has_stdout_digest <;> cases hq : b.has_stderr_digest <;>
    simp only [ho, he, hp, hq] at h1 h2 <;> simp at h1 h2 <;>
    first
    | exact h1.trans h2.symm
    | split at h1 <;> rename_i hc <;>
        first
        | rw [ite_eq_left hc] at h2
          exact (beq_iff_eq.mp h1).trans (beq_iff_eq.mp h2).symm
        | rw [ite_eq_right hc] at h2
          exact (beq_iff_eq.mp h1).trans (beq_iff_eq.mp h2).symm
