module

public import CStyle
public import reapi.ActionCache
import model.service.ActionCache.Proofs
import model.service.Cas.Proofs

/-! Proves the properties of `reapi.ActionCache`. The build checks these proofs: review the
properties. -/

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

theorem results_agree_self (r : ActionResult) (i : uint32_t) : results_agree_at r r i = true := by
  cases h1 : r.has_stdout_digest <;> cases h2 : r.has_stderr_digest <;>
    simp [results_agree_at, digest_equal_eq, blob_equal_self, h1, h2]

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

#property prop_GetActionResult_in_an_empty_cache_is_NOT_FOUND by
  intro cas q
  simp [prop_GetActionResult_in_an_empty_cache_is_NOT_FOUND, GetActionResult_eq, ac_new,
    action_map_empty, default]

#property prop_UpdateActionResult_can_be_read by
  intro ac cas update i
  by_cases h : cas_has_result cas update.action_result = true <;>
    simp [prop_UpdateActionResult_can_be_read, UpdateActionResult_eq, GetActionResult_eq,
      action_map_put, h, results_agree_self]

#property prop_UpdateActionResult_returns_the_result by
  intro ac update i
  simp [prop_UpdateActionResult_returns_the_result, UpdateActionResult_eq, results_agree_self]

#property prop_UpdateActionResult_leaves_other_actions by
  intro ac cas update other i
  by_cases h : update.action_digest = other.action_digest
  · simp [prop_UpdateActionResult_leaves_other_actions, digest_equal_eq, h]
  · simp [prop_UpdateActionResult_leaves_other_actions, digest_equal_eq, h, UpdateActionResult_eq,
      GetActionResult_eq, action_map_put, Ne.symm h, results_agree_self]

#property prop_evicted_results_are_gone by
  intro ac cas request
  simp [prop_evicted_results_are_gone, GetActionResult_eq, ac_evict, action_map_remove]

#property prop_evicting_a_result_leaves_other_actions by
  intro ac cas evicted other i
  by_cases h : evicted = other.action_digest
  · simp [prop_evicting_a_result_leaves_other_actions, digest_equal_eq, h]
  · simp [prop_evicting_a_result_leaves_other_actions, digest_equal_eq, h, ac_evict,
      GetActionResult_eq, action_map_remove, Ne.symm h, results_agree_self]

#property prop_cas_has_all_checks_each by
  intro cas S _ digests n
  by_cases hn : n = 4294967295
  · simp [prop_cas_has_all_checks_each, cas_has_all_zero, hn]
  · simp only [prop_cas_has_all_checks_each, cas_has_all_zero, cas_has_all_succ _ _ _ hn,
      read_whole_ok]
    simp

#property prop_cas_has_tree_checks_its_files by
  intro cas d
  simp only [prop_cas_has_tree_checks_its_files, cas_has_tree_eq cas d default, read_whole_ok]
  by_cases h : (tree_of (read_whole cas d default).2).valid = true <;> simp [h]

#property prop_cas_has_all_trees_checks_each by
  intro cas S _ digests n
  by_cases hn : n = 4294967295
  · simp [prop_cas_has_all_trees_checks_each, cas_has_all_trees_zero, hn]
  · simp only [prop_cas_has_all_trees_checks_each, cas_has_all_trees_zero,
      cas_has_all_trees_succ _ _ _ hn]
    simp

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

#property prop_cas_has_result_checks_every_part by
  intro cas result
  simp only [prop_cas_has_result_checks_every_part, cas_has_result_eq]
  cases h1 : result.has_stdout_digest <;> cases h2 : result.has_stderr_digest <;>
    simp [read_whole_ok]

/-! What the helpers check is all that the properties leave them. -/

/-- A function that says of no elements and of one more what `f` does, says what `f` does. -/
theorem same_checks {f g : uint32_t → Bool} {p : uint32_t → Bool} (f0 : f 0 = true) (g0 : g 0 = true)
    (fs : ∀ n, n ≠ 4294967295 → f (n + 1) = (f n && p n))
    (gs : ∀ n, n ≠ 4294967295 → g (n + 1) = (g n && p n)) (n : uint32_t) : g n = f n := by
  suffices h : ∀ k : Nat, k < 2 ^ 32 → g (UInt32.ofNat k) = f (UInt32.ofNat k) by
    simpa using h n.toNat (UInt32.toNat_lt n)
  intro k
  induction k with
  | zero => intro _; exact g0.trans f0.symm
  | succ k ih =>
    intro hk
    have hn : UInt32.ofNat k ≠ 4294967295 := fun h => by
      have := congrArg UInt32.toNat h
      rw [UInt32.toNat_ofNat_of_lt' (by have : UInt32.size = 4294967296 := rfl; omega)] at this
      simp at this
      omega
    have h1 : UInt32.ofNat (k + 1) = UInt32.ofNat k + 1 := by simp [UInt32.ofNat_add]
    rw [h1, fs _ hn, gs _ hn, ih (by omega)]

#pins cas_has_all from prop_cas_has_all_checks_each by
  intro g h cas ds n
  have h0 : g cas ds 0 = true := by
    have h := h cas ds 4294967295
    cases h0 : g cas ds 0 <;> simp [prop_cas_has_all_checks_each, h0] at h ⊢
  refine same_checks (cas_has_all_zero cas ds) h0 (cas_has_all_succ cas ds) (fun n hn => ?_) n
  have h := h cas ds n
  simpa [prop_cas_has_all_checks_each, h0, hn, read_whole_ok] using h

#pins cas_has_tree from prop_cas_has_tree_checks_its_files by
  intro g h cas d
  have h := h cas d
  rw [cas_has_tree_eq cas d default]
  by_cases hv : (tree_of (read_whole cas d default).2).valid = true <;>
    simpa [prop_cas_has_tree_checks_its_files, read_whole_ok, hv] using h

#pins cas_has_all_trees from prop_cas_has_all_trees_checks_each by
  intro g h cas ds n
  have h0 : g cas ds 0 = true := by
    have h := h cas ds 4294967295
    cases h0 : g cas ds 0 <;> simp [prop_cas_has_all_trees_checks_each, h0] at h ⊢
  refine same_checks (cas_has_all_trees_zero cas ds) h0 (cas_has_all_trees_succ cas ds)
    (fun n hn => ?_) n
  have h := h cas ds n
  simpa [prop_cas_has_all_trees_checks_each, h0, hn] using h

#pins cas_has_result from prop_cas_has_result_checks_every_part by
  intro g h cas r
  have h := h cas r
  rw [cas_has_result_eq]
  cases h1 : r.has_stdout_digest <;> cases h2 : r.has_stderr_digest <;>
    simpa [prop_cas_has_result_checks_every_part, read_whole_ok, h1, h2] using h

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
