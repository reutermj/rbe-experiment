module

public import CStyle
public import spec.requirements.Execution
import impl.proofs.spec.external.reapi.ActionCache
public import impl.proofs.spec.model.service.Execution
import impl.proofs.spec.model.service.ActionCache
import impl.proofs.spec.model.service.Cas

/-! Proves the properties of `spec.requirements.Execution`. The build checks these proofs: review the properties. -/

open CStyle.Ext.Api

public section

#property prop_Execute_runs_what_is_complete by
  intro ac cas q o
  have hz : (⟨0⟩ : Int64) = 0 := rfl
  have hr : (default : ExecuteResponse).status = RPC_OK := rfl
  have hm : (default : ExecuteResponse).has_missing = false := rfl
  have n1 : RPC_OK ≠ RPC_FAILED_PRECONDITION := by decide
  have n2 : RPC_INVALID_ARGUMENT ≠ RPC_FAILED_PRECONDITION := by decide
  have n3 : RPC_INVALID_ARGUMENT ≠ RPC_OK := by decide
  have n4 : INPUTS_COMPLETE ≠ INPUTS_MISSING := by decide
  have e := execute_start_eq ac cas q
  simp only [execute_missing_eq, execute_refused_eq, commanded, requested, cachedFor] at e
  simp only [prop_Execute_runs_what_is_complete, Execute_eq]
  generalize execute_start ac cas q false = s at e
  by_cases h1 : cas_has cas q.action_digest = true
  case neg => simp_all [read_whole_ok_iff, digest_equal_eq]
  obtain ⟨a, ha⟩ : ∃ a, action_of (read_whole cas q.action_digest default).2 = a := ⟨_, rfl⟩
  simp only [ha] at e ⊢
  by_cases h2 : a.valid = true
  case neg => simp_all [read_whole_ok_iff]
  by_cases h3 : Timely a
  case neg => simp_all [read_whole_ok_iff, untimely_iff, digest_equal_eq]
  by_cases h4 : cas_has cas a.command_digest = true <;>
    cases h0 : (command_of (read_whole cas a.command_digest default).2).valid <;>
    by_cases h5 : (inputs_check cas a.input_root_digest default 0).1 = INPUTS_COMPLETE <;>
    by_cases h6 : (inputs_check cas a.input_root_digest default 0).1 = INPUTS_MISSING <;>
    cases h7 : q.skip_cache_lookup <;> cases h8 : a.do_not_cache <;>
    by_cases h9 : (GetActionResult ac cas ((default : GetActionResultRequest).modify_action_digest
      fun _ => q.action_digest) default).1 = RPC_OK <;>
    simp_all [read_whole_ok_iff, untimely_iff, digest_equal_eq]

#property prop_Execute_runs_only_what_is_there by
  intro ac cas q o
  have h := (execute_started ac cas q).runs
  simp only [prop_Execute_runs_only_what_is_there, Execute_eq]
  cases hs : (execute_start ac cas q false).2 with
  | false => simp
  | true =>
    obtain ⟨h1, h2, h3, h4, -⟩ := h hs
    simp only [commanded, requested] at h2 h3 h4
    have h1 := (read_whole_ok_iff cas q.action_digest default).mpr h1
    have h3 := (read_whole_ok_iff cas _ default).mpr h3
    simp [h1, h2, h3, h4]

#property prop_Execute_runs_only_with_all_inputs by
  intro ac cas q o
  have h := (execute_started ac cas q).runs
  simp only [prop_Execute_runs_only_with_all_inputs, Execute_eq, finish_eq]
  simp only [requested] at h ⊢
  have hm : (default : ExecuteResponse).has_missing = false := rfl
  cases hs : (execute_start ac cas q false).2 <;> simp_all

#property prop_Execute_names_a_missing_blob by
  intro ac cas q o
  have hz : (⟨0⟩ : Int64) = 0 := rfl
  have hr : (default : ExecuteResponse).status = RPC_OK := rfl
  have hm : (default : ExecuteResponse).has_missing = false := rfl
  have n1 : RPC_OK ≠ RPC_FAILED_PRECONDITION := by decide
  have n2 : RPC_INVALID_ARGUMENT ≠ RPC_FAILED_PRECONDITION := by decide
  have n3 : RPC_INVALID_ARGUMENT ≠ RPC_OK := by decide
  have n4 : INPUTS_COMPLETE ≠ INPUTS_MISSING := by decide
  have n5 : RPC_FAILED_PRECONDITION ≠ RPC_OK := by decide
  have hi := inputs_check_missing cas (requested cas q).input_root_digest default 0
  have e := execute_start_eq ac cas q
  simp only [execute_missing_eq, execute_refused_eq, commanded, requested, cachedFor] at e hi
  simp only [prop_Execute_names_a_missing_blob, Execute_eq]
  generalize execute_start ac cas q false = s at e
  by_cases h1 : cas_has cas q.action_digest = true
  case neg => simp_all [read_whole_ok_iff, digest_equal_eq]
  obtain ⟨a, ha⟩ : ∃ a, action_of (read_whole cas q.action_digest default).2 = a := ⟨_, rfl⟩
  simp only [ha] at e hi ⊢
  by_cases h2 : a.valid = true
  case neg => simp_all [read_whole_ok_iff]
  by_cases h3 : Timely a
  case neg => simp_all [read_whole_ok_iff, untimely_iff, digest_equal_eq]
  by_cases h4 : cas_has cas a.command_digest = true <;>
    cases h0 : (command_of (read_whole cas a.command_digest default).2).valid <;>
    by_cases h5 : (inputs_check cas a.input_root_digest default 0).1 = INPUTS_COMPLETE <;>
    by_cases h6 : (inputs_check cas a.input_root_digest default 0).1 = INPUTS_MISSING <;>
    cases h7 : q.skip_cache_lookup <;> cases h8 : a.do_not_cache <;>
    by_cases h9 : (GetActionResult ac cas ((default : GetActionResultRequest).modify_action_digest
      fun _ => q.action_digest) default).1 = RPC_OK <;>
    simp_all [read_whole_ok_iff, untimely_iff, digest_equal_eq]

#property prop_Execute_refuses_what_is_invalid by
  intro ac cas q o i
  have hr : (default : ExecuteResponse).result = default := rfl
  have hc : (default : ExecuteResponse).cached_result = false := rfl
  have hs : (default : ExecuteResponse).status = RPC_OK := rfl
  have e := execute_start_eq ac cas q
  simp only [execute_missing_eq, execute_refused_eq] at e
  have h : (execute_start ac cas q false).2 = false → (execute_start ac cas q false).1.status ≠ RPC_OK →
      (execute_start ac cas q false).1.cached_result = false ∧ (execute_start ac cas q false).1.result = default ∧
      ((execute_start ac cas q false).1.status = RPC_INVALID_ARGUMENT ∨
        (execute_start ac cas q false).1.status = RPC_FAILED_PRECONDITION) := by
    rw [e]
    repeat' split
    all_goals simp [hr, hc, hs]
  clear e
  simp only [prop_Execute_refuses_what_is_invalid, Execute_eq]
  cases hs : (execute_start ac cas q false).2 with
  | true => simp
  | false =>
    by_cases h1 : (execute_start ac cas q false).1.status = RPC_OK
    · simp [h1]
    · obtain ⟨h2, h3, h4 | h4⟩ := h hs h1 <;> simp [h2, h3, h4, results_agree_self]

#property prop_Execute_rejects_a_negative_timeout by
  intro ac cas q o
  have h := (execute_started ac cas q).timeout
  simp only [prop_Execute_rejects_a_negative_timeout, Execute_eq]
  simp only [requested] at h ⊢
  have hz : (⟨0⟩ : Int64) = 0 := rfl
  cases hs : (execute_start ac cas q false).2 <;>
    by_cases h1 : (execute_start ac cas q false).1.status = RPC_OK <;>
    cases ht : (action_of (read_whole cas q.action_digest default).2).has_timeout <;>
    by_cases hl : 0 ≤ (action_of (read_whole cas q.action_digest default).2).timeout_seconds <;>
    simp_all
  simp [Int64.not_le.mpr hl, h1]

#property prop_Execute_uses_only_what_the_cache_gives by
  intro ac cas q o
  have h := (execute_started ac cas q).result
  simp only [prop_Execute_uses_only_what_the_cache_gives, Execute_eq, finish_eq]
  have hd : (default : ExecuteResponse).cached_result = false := rfl
  cases hs : (execute_start ac cas q false).2 with
  | true => simp [hd]
  | false => cases hc : (execute_start ac cas q false).1.cached_result <;> simp_all

#property prop_Execute_caches_what_succeeded by
  intro ac cas q o later i
  simp only [prop_Execute_caches_what_succeeded, Execute_eq, finish_eq]
  simp only [requested]
  have hz : (⟨0⟩ : Int32) = 0 := rfl
  cases hs : (execute_start ac cas q false).2 with
  | false => simp [results_agree_self]
  | true =>
    by_cases h1 : o.status = RPC_OK <;> by_cases h2 : o.exit_code = 0 <;>
      by_cases h3 : (action_of (read_whole cas q.action_digest default).2).do_not_cache = true <;>
      by_cases h4 : cas_has_result later o.result = true <;>
      simp_all [results_agree_self, GetActionResult_eq, action_map_put, RPC_OK, RPC_NOT_FOUND]

#property prop_Execute_returns_the_outcome by
  intro ac cas q o i
  simp only [prop_Execute_returns_the_outcome, Execute_eq, finish_eq]
  cases hs : (execute_start ac cas q false).2 <;> simp [results_agree_self]

#property prop_Execute_changes_no_other_action by
  intro ac cas q o later other i
  simp only [prop_Execute_changes_no_other_action, Execute_eq, finish_eq]
  by_cases hd : q.action_digest = other.action_digest
  · simp [digest_equal_eq, hd]
  cases hs : (execute_start ac cas q false).2 with
  | false => simp [results_agree_self]
  | true =>
    by_cases hu : o.status = RPC_OK ∧ o.exit_code = 0 ∧ (requested cas q).do_not_cache = false <;>
      simp [hu, digest_equal_eq, hd, GetActionResult_other _ _ _ _ _ _ hd, results_agree_self]

#property prop_the_most_input_directories_are_100000_to_10_million by decide

#property prop_the_longest_timeout_is_an_hour_to_a_day by decide

#property prop_WaitExecution_knows_no_operation by decide

#property prop_the_most_lost_workers_are_3_to_10 by decide
