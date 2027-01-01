module

public import CStyle
public import spec.model.service.Execution.Server
public import spec.external.reapi.Execution
public import spec.requirements.Execution
public import impl.proofs.spec.model.service.ActionCache.Server
public import impl.proofs.spec.model.service.Execution
import Std.Tactic.Do

/-! Proof helpers: what our model of one server does when it runs actions, in terms of its blobs and its results. -/

open Std.Do
-- `mvcgen` is being renamed `vcgen`, which is still experimental.
set_option linter.deprecated.syntax false

@[expose] public section

@[simp] theorem one_server_max_timeout_seconds (s : one_server) : one_server.max_timeout_seconds s = MAX_TIMEOUT_SECONDS := rfl

/-- The results after a run. -/
def resultsAfter (s : one_server) (q : ExecuteRequest) (o : execution_outcome) : action_map :=
  if o.status = RPC_OK ∧ o.exit_code = 0 ∧ (requested s.cas q).do_not_cache = false then
    action_map_put s.ac q.action_digest o.result else s.ac

/-- What `Execute` answers, whether the action ran, and what is stored then. -/
theorem one_server_Execute (s : one_server) (q : ExecuteRequest) (o : execution_outcome) (r : Bool) :
    one_server.Execute s q o r =
      if (Execution.start s.ac s.cas q false).2 = true then
        ({ (default : ExecuteResponse) with status := o.status, result := o.result }, { s with ac := resultsAfter s q o }, true)
      else ((Execution.start s.ac s.cas q false).1, s, false) := by
  show ((Execution.Execute s.ac s.cas q o r).1, { s with ac := (Execution.Execute s.ac s.cas q o r).2.1 },
      (Execution.Execute s.ac s.cas q o r).2.2) = _
  simp only [Execute_eq, finish_eq, resultsAfter]
  split <;> rfl

theorem one_server_requested_action (s : one_server) (q : ExecuteRequest) :
    Execution.requested_action s q = if Cas.has s.cas q.action_digest = true then requested s.cas q else default := by
  simp only [Execution.requested_action, one_server_read_whole, requested]
  by_cases h : Cas.has s.cas q.action_digest = true <;> simp [h, read_whole_ok_iff]

/-- What ran was there, so it is what the request asks for. -/
theorem one_server_requested_ran {s : one_server} {q : ExecuteRequest} (h : (Execution.start s.ac s.cas q false).2 = true) :
    Execution.requested_action s q = requested s.cas q := by
  rw [one_server_requested_action, ite_eq_left ((execute_started s.ac s.cas q).runs h).1]

theorem one_server_requested_command (s : one_server) (q : ExecuteRequest) :
    Execution.requested_command s q =
      let d := (Execution.requested_action s q).command_digest
      if Cas.has s.cas d = true then command_of (Cas.read_whole s.cas d default).2 else default := by
  simp only [Execution.requested_command, one_server_read_whole]
  by_cases h : Cas.has s.cas (Execution.requested_action s q).command_digest = true <;> simp [h, read_whole_ok_iff]

theorem one_server_allowed (s : one_server) (a : action_message) : Execution.has_allowed_timeout s a = decide (Timely a) := by
  have hz : (⟨0⟩ : Int64) = 0 := rfl
  rw [Bool.eq_iff_iff, decide_eq_true_iff]
  simp only [Execution.has_allowed_timeout, one_server.provides.execution_server.max_timeout_seconds, one_server_max_timeout_seconds,
    Timely]
  cases a.has_timeout <;> by_cases h : 0 ≤ a.timeout_seconds <;> simp [hz, h]

theorem one_server_can_be_read (s : one_server) (d : Digest) : Cas.can_be_read s d = Cas.has s.cas d := by
  rw [← can_be_read_has]; rfl

theorem one_server_inputs (s : one_server) (root : Digest) : Inputs.status s root = (Inputs.check s.cas root default 0).1 := by
  simp only [Inputs.status]
  exact inputs_check_congr (cas := s) (other := s.cas) (fun d => one_server_read_whole s d default) root default 0
