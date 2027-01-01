module

public import CStyle
public import spec.requirements.Execution
public import spec.model.service.Execution.Server
import impl.proofs.spec.model.service.Execution.Server

/-! Proves that our model of one server follows `spec.requirements.Execution`. The build checks these proofs: review the rules. -/

open CStyle.Ext.Api

public section

/-- What comes before a run, once it is known what the request asks for: proves the rules that go through the cases. -/
local macro "by_case " rule:ident : tactic => `(tactic| (
  intro s q o
  have hr : (default : ExecuteResponse).status = RPC_OK := rfl
  have hm : (default : ExecuteResponse).has_missing = false := rfl
  have hc : (default : command_message).valid = false := rfl
  have ha : (default : action_message).valid = false := rfl
  have n1 : RPC_OK ≠ RPC_FAILED_PRECONDITION := by decide
  have n2 : RPC_INVALID_ARGUMENT ≠ RPC_FAILED_PRECONDITION := by decide
  have n3 : RPC_INVALID_ARGUMENT ≠ RPC_OK := by decide
  have n4 : INPUTS_COMPLETE ≠ INPUTS_MISSING := by decide
  have n5 : INPUTS_COMPLETE ≠ INPUTS_INVALID := by decide
  have e := execute_start_eq s.ac s.cas q
  simp only [execute_missing_eq, execute_refused_eq, cachedFor, commanded] at e
  simp only [$rule:ident, one_server.provides.execution_server.Execute, one_server_Execute, Execution.asks_for_run, Execution.is_cached,
    Execution.may_use_cache, Execution.is_refused_as_invalid, Execution.is_refused_for_blob, one_server_requested_command,
    one_server_requested_action, one_server_allowed, one_server_inputs, one_server_can_be_read, ActionCache.look_up,
    one_server.provides.action_cache_server.GetActionResult, one_server_GetActionResult]
  generalize Execution.start s.ac s.cas q false = start at e
  by_cases h1 : Cas.has s.cas q.action_digest = true
  case neg => simp_all [is_same_digest_eq]
  obtain ⟨a, hq⟩ : ∃ a, requested s.cas q = a := ⟨_, rfl⟩
  simp only [hq, h1, ite_true] at e ⊢
  by_cases h2 : a.valid = true
  case neg => simp_all [is_same_digest_eq]
  by_cases h3 : Timely a
  case neg => simp_all [is_same_digest_eq]
  by_cases h4 : Cas.has s.cas a.command_digest = true <;>
    cases h0 : (command_of (Cas.read_whole s.cas a.command_digest default).2).valid <;>
    by_cases h5 : (Inputs.check s.cas a.input_root_digest default 0).1 = INPUTS_COMPLETE <;>
    by_cases h6 : (Inputs.check s.cas a.input_root_digest default 0).1 = INPUTS_MISSING <;>
    cases h7 : q.skip_cache_lookup <;> cases h8 : a.do_not_cache <;>
    by_cases h9 : (ActionCache.GetActionResult s.ac s.cas ((default : GetActionResultRequest).modify_action_digest
      fun _ => q.action_digest) default).1 = RPC_OK <;>
    simp_all [is_same_digest_eq]))

#property prop_Execute_names_a_missing_action of one_server by by_case prop_Execute_names_a_missing_action

#property prop_Execute_refuses_an_invalid_action of one_server by by_case prop_Execute_refuses_an_invalid_action

#property prop_Execute_uses_the_cache of one_server by by_case prop_Execute_uses_the_cache

#property prop_Execute_names_a_missing_command of one_server by by_case prop_Execute_names_a_missing_command

#property prop_Execute_refuses_an_invalid_command of one_server by by_case prop_Execute_refuses_an_invalid_command

#property prop_Execute_runs_with_complete_inputs_and_only_then of one_server by by_case prop_Execute_runs_with_complete_inputs_and_only_then

#property prop_Execute_names_only_missing_blobs of one_server by
  intro s q o
  have h := execute_started s.ac s.cas q
  have hm : (default : ExecuteResponse).has_missing = false := rfl
  simp only [prop_Execute_names_only_missing_blobs, one_server.provides.execution_server.Execute, one_server_Execute,
    one_server_can_be_read]
  cases hs : (Execution.start s.ac s.cas q false).2 with
  | true => simp [hm]
  | false =>
    cases hn : (Execution.start s.ac s.cas q false).1.has_missing with
    | false => simp [hn]
    | true => simp [h.named hn]

#property prop_Execute_gives_no_result_with_a_refusal of one_server by
  intro s q o
  have hr : (default : ExecuteResponse).result = default := rfl
  have hc : (default : ExecuteResponse).cached_result = false := rfl
  have hs : (default : ExecuteResponse).status = RPC_OK := rfl
  have e := execute_start_eq s.ac s.cas q
  simp only [execute_missing_eq, execute_refused_eq] at e
  have h : (Execution.start s.ac s.cas q false).2 = false → (Execution.start s.ac s.cas q false).1.status ≠ RPC_OK →
      (Execution.start s.ac s.cas q false).1.cached_result = false ∧ (Execution.start s.ac s.cas q false).1.result = default := by
    rw [e]
    repeat' split
    all_goals simp [hr, hc, hs]
  clear e
  simp only [prop_Execute_gives_no_result_with_a_refusal, one_server.provides.execution_server.Execute, one_server_Execute]
  cases hs : (Execution.start s.ac s.cas q false).2 with
  | true => simp
  | false =>
    by_cases h1 : (Execution.start s.ac s.cas q false).1.status = RPC_OK
    · simp [h1]
    · obtain ⟨h2, h3⟩ := h hs h1
      simp [h2, h3, same_result_self]

#property prop_Execute_returns_the_outcome of one_server by
  intro s q o
  simp only [prop_Execute_returns_the_outcome, one_server.provides.execution_server.Execute, one_server_Execute]
  cases hs : (Execution.start s.ac s.cas q false).2 <;> simp [same_result_self]

/-- `Execution.succeeded`, without what a C function needs. -/
theorem succeeded_iff (s : one_server) (q : ExecuteRequest) (o : execution_outcome) (ran : Bool) :
    Execution.succeeded s q o ran = true ↔
      ran = true ∧ o.status = RPC_OK ∧ o.exit_code = 0 ∧ (Execution.requested_action s q).do_not_cache = false := by
  have hz : (⟨0⟩ : Int32) = 0 := rfl
  cases ran <;> by_cases h1 : o.status = RPC_OK <;> by_cases h2 : o.exit_code = 0 <;>
    simp [Execution.succeeded, h1, h2, hz]

#property prop_Execute_caches_what_succeeded of one_server by
  intro s q o S _ later n
  simp only [prop_Execute_caches_what_succeeded, one_server.provides.execution_server.Execute, one_server_Execute]
  cases hs : (Execution.start s.ac s.cas q false).2 with
  | false =>
    have h : Execution.succeeded s q o false = false :=
      Bool.eq_false_iff.mpr fun h => by simpa using (succeeded_iff s q o false).mp h
    simp [h]
  | true =>
    by_cases hc : Execution.succeeded s q o true = true
    · obtain ⟨-, h1, h2, h3⟩ := (succeeded_iff s q o true).mp hc
      rw [one_server_requested_ran hs] at h3
      by_cases h4 : ActionResult.is_complete (Cas.run s.cas later n).2 o.result = true <;>
        simp [hc, resultsAfter, h1, h2, h3, h4, one_server_look_up, action_map_put, same_result_self]
    · simp [hc]

#property prop_Execute_changes_no_other_result of one_server by
  intro s q o S _ later n d
  simp only [prop_Execute_changes_no_other_result, one_server.provides.execution_server.Execute, one_server_Execute]
  cases hs : (Execution.start s.ac s.cas q false).2 with
  | false => simp [same_result_self]
  | true =>
    by_cases hc : Execution.succeeded s q o true = true
    · by_cases hd : q.action_digest = d
      · simp [hc, hd, is_same_digest_eq]
      · have h : (resultsAfter s q o).find d = s.ac.find d := by
          simp only [resultsAfter]; split <;> simp [action_map_put, Ne.symm hd]
        simp [hc, hd, is_same_digest_eq, one_server_look_up, h, same_result_self]
    · have h : resultsAfter s q o = s.ac := by
        simp only [resultsAfter]
        refine ite_eq_right fun h => hc ((succeeded_iff s q o true).mpr ⟨rfl, h.1, h.2.1, ?_⟩)
        rw [one_server_requested_ran hs]; exact h.2.2
      simp [hc, h, same_result_self]

#property prop_Execute_keeps_blobs of one_server by
  intro s q o d
  simp only [prop_Execute_keeps_blobs, one_server.provides.execution_server.Execute, one_server_Execute]
  by_cases h : (Cas.read_whole s.cas d default).1 = RPC_OK <;>
    cases hs : (Execution.start s.ac s.cas q false).2 <;> simp [h, is_same_blob_self]

#property prop_the_longest_timeout_is_an_hour of one_server by
  intro s
  simp only [prop_the_longest_timeout_is_an_hour, one_server.provides.execution_server.max_timeout_seconds, one_server_max_timeout_seconds]
  decide
