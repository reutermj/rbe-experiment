module

public import CStyle
public import reapi.Execution
import reapi.ActionCache.Proofs
public import model.service.Execution.Proofs
import model.service.ActionCache.Proofs
import model.service.Cas.Proofs

/-! Proves the properties of `reapi.Execution`. The build checks these proofs: review the properties. -/

open CStyle.Ext.Api

public section

#property prop_Execute_runs_only_what_is_there by
  intro ac cas q o
  have h := (started ac cas q).runs
  simp only [prop_Execute_runs_only_what_is_there, Execute_eq]
  cases hs : (execute_start ac cas q false).2 with
  | false => simp
  | true =>
    obtain ⟨h1, h2, h3, h4, -⟩ := h hs
    simp only [commanded, requested] at h2 h3 h4
    have h1 := (read_whole_ok_iff cas q.action_digest default).mpr h1
    have h3 := (read_whole_ok_iff cas _ default).mpr h3
    simp [h1, h2, h3, h4]

#property prop_Execute_skips_the_cache_if_told_to by
  intro ac cas q o
  have h := (started ac cas q).cached
  simp only [prop_Execute_skips_the_cache_if_told_to, Execute_eq, finish_eq]
  simp only [requested] at h ⊢
  have hd : (default : ExecuteResponse).cached_result = false := rfl
  cases hs : (execute_start ac cas q false).2 <;>
    cases hc : (execute_start ac cas q false).1.cached_result <;> simp_all

#property prop_Execute_says_whether_it_ran by
  intro ac cas q o
  have h := (started ac cas q).ok
  simp only [prop_Execute_says_whether_it_ran, Execute_eq, finish_eq]
  cases hs : (execute_start ac cas q false).2 with
  | false =>
    by_cases h1 : (execute_start ac cas q false).1.status = RPC_OK <;> simp_all
  | true => simp; exact .inr rfl

#property prop_Execute_answers_with_what_was_cached by
  intro ac cas q o i
  have h := (started ac cas q).result
  simp only [prop_Execute_answers_with_what_was_cached, Execute_eq, finish_eq]
  have hd : (default : ExecuteResponse).cached_result = false := rfl
  cases hs : (execute_start ac cas q false).2 with
  | true => simp [hd]
  | false =>
    cases hc : (execute_start ac cas q false).1.cached_result with
    | false => simp [hc]
    | true => simp [h hc, results_agree_self]

#property prop_Execute_leaves_other_actions by
  intro ac cas q o later other i
  simp only [prop_Execute_leaves_other_actions, Execute_eq, finish_eq]
  by_cases hd : q.action_digest = other.action_digest
  · simp [digest_equal_eq, hd]
  cases hs : (execute_start ac cas q false).2 with
  | false => by_cases h : (GetActionResult ac later other default).1 = RPC_OK <;> simp [h, results_agree_self]
  | true =>
    by_cases h : (GetActionResult ac later other default).1 = RPC_OK <;> simp only [ite_true] <;>
      by_cases hu : o.status = RPC_OK ∧ o.exit_code = 0 ∧ (requested cas q).do_not_cache = false <;>
      simp [hu, digest_equal_eq, hd, GetActionResult_other _ _ _ _ _ _ hd, h, results_agree_self]

#property prop_Execute_does_not_cache_failures by
  intro ac cas q o later any i
  simp only [prop_Execute_does_not_cache_failures, Execute_eq, finish_eq]
  simp only [requested]
  by_cases h : (GetActionResult ac later any default).1 = RPC_OK <;>
    cases hs : (execute_start ac cas q false).2
  case neg.false | pos.false => simp [h, results_agree_self]
  all_goals
    by_cases h1 : o.status = RPC_OK <;>
      by_cases h2 : (action_of (read_whole cas q.action_digest default).2).do_not_cache = true <;>
      simp [h1, h2, h, results_agree_self]

#property prop_Execute_rejects_too_long_a_timeout by
  intro ac cas q o
  have h := (started ac cas q).timeout
  simp only [prop_Execute_rejects_too_long_a_timeout, Execute_eq]
  simp only [requested] at h ⊢
  cases hs : (execute_start ac cas q false).2 <;>
    by_cases h1 : (execute_start ac cas q false).1.status = RPC_OK <;>
    cases ht : (action_of (read_whole cas q.action_digest default).2).has_timeout <;>
    by_cases hl : (action_of (read_whole cas q.action_digest default).2).timeout_seconds
      ≤ MAX_TIMEOUT_SECONDS <;> simp_all
  simp [Int64.not_le.mpr hl, h1]
