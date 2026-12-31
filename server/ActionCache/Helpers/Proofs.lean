module

public import CStyle
public import server.ActionCache.Helpers
public import reapi.ActionCache.Proofs
import model.service.ActionCache.Proofs
import model.service.Cas.Proofs

/-! Proves the properties of `server.ActionCache.Helpers`. The build checks these proofs: review the properties. -/

open CStyle.Ext.Api

public section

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

#property prop_cas_has_result_checks_every_part by
  intro cas result
  simp only [prop_cas_has_result_checks_every_part, cas_has_result_eq]
  cases h1 : result.has_stdout_digest <;> cases h2 : result.has_stderr_digest <;>
    simp [read_whole_ok]

#property prop_evicted_results_are_gone by
  intro ac cas request
  simp [prop_evicted_results_are_gone, GetActionResult_eq, ac_evict, action_map_remove]

#property prop_evicting_a_result_leaves_other_actions by
  intro ac cas evicted other i
  by_cases h : evicted = other.action_digest
  · simp [prop_evicting_a_result_leaves_other_actions, digest_equal_eq, h]
  · simp [prop_evicting_a_result_leaves_other_actions, digest_equal_eq, h, ac_evict,
      GetActionResult_eq, action_map_remove, Ne.symm h, results_agree_self]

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
