module

public import CStyle
public import spec.external.reapi.Execution
public import spec.model.service.Execution.Server
public import impl.proofs.Rules
public meta import impl.proofs.Rules
public import impl.proofs.spec.model.service.Execution.Server
import Std.Tactic.Do

/-! Proves that our model of one server follows `spec.external.reapi.Execution`. The build checks these proofs: review the rules. -/

open CStyle.Ext.Api Std.Do
-- `mvcgen` is being renamed `vcgen`, which is still experimental.
set_option linter.deprecated.syntax false

public section

#property prop_Execute_skips_the_cache_if_told_to of one_server by
  intro s q o
  have h := (execute_started s.ac s.cas q).cached
  have hd : (default : ExecuteResponse).cached_result = false := rfl
  have hn : (default : action_message).do_not_cache = false := rfl
  simp only [prop_Execute_skips_the_cache_if_told_to, Execution.may_use_cache, one_server_Execute, one_server_requested_action]
  cases hs : (Execution.start s.ac s.cas q false).2 with
  | true => simp [hd]
  | false =>
    cases hc : (Execution.start s.ac s.cas q false).1.cached_result with
    | false => simp [hc]
    | true =>
      obtain ⟨-, h1, h2⟩ := h hc
      by_cases ha : Cas.has s.cas q.action_digest = true <;> simp [h1, h2, ha, hn]

#property prop_Execute_says_that_it_ran of one_server by
  intro s q o
  have hd : (default : ExecuteResponse).cached_result = false := rfl
  simp only [prop_Execute_says_that_it_ran, one_server_Execute]
  cases hs : (Execution.start s.ac s.cas q false).2 <;> simp [hd]

#property prop_Execute_says_that_it_used_the_cache of one_server by
  intro s q o
  have h := (execute_started s.ac s.cas q).ok
  simp only [prop_Execute_says_that_it_used_the_cache, one_server_Execute]
  cases hs : (Execution.start s.ac s.cas q false).2 with
  | true => simp
  | false => by_cases h1 : (Execution.start s.ac s.cas q false).1.status = RPC_OK <;> simp_all

#property prop_Execute_answers_with_what_was_cached of one_server by
  intro s q o
  have h := (execute_started s.ac s.cas q).result
  have hd : (default : ExecuteResponse).cached_result = false := rfl
  simp only [prop_Execute_answers_with_what_was_cached, one_server_Execute, ActionCache.look_up, one_server_GetActionResult]
  cases hs : (Execution.start s.ac s.cas q false).2 with
  | true => simp [hd]
  | false =>
    cases hc : (Execution.start s.ac s.cas q false).1.cached_result with
    | false => simp [hc]
    | true => simp [h hc, same_result_self]

/-- A run leaves every result as it was but that of its own action, which changes only if it may be cached. -/
theorem results_after (s : one_server) (q : ExecuteRequest) (o : execution_outcome) (d : Digest) :
    (resultsAfter s q o).find d = s.ac.find d ∨
      q.action_digest = d ∧ (resultsAfter s q o).find d = some o.result ∧ o.status = RPC_OK ∧ (requested s.cas q).do_not_cache = false := by
  simp only [resultsAfter]
  split
  · rename_i h
    by_cases hd : q.action_digest = d
    · exact .inr ⟨hd, by simp [action_map_put, hd], h.1, h.2.2⟩
    · exact .inl (by simp [action_map_put, Ne.symm hd])
  · exact .inl rfl

#property prop_Execute_leaves_other_actions of one_server by
  intro s q o d
  simp only [prop_Execute_leaves_other_actions, one_server_Execute]
  by_cases hd : q.action_digest = d
  · simp [is_same_digest_eq, hd]
  cases hs : (Execution.start s.ac s.cas q false).2 with
  | false => by_cases h : (ActionCache.look_up s d default).1 = RPC_OK <;> simp [h, same_result_self]
  | true =>
    have h := (results_after s q o d).resolve_right fun h => hd h.1
    by_cases h1 : (ActionCache.look_up s d default).1 = RPC_OK <;>
      simp_all [one_server_look_up, is_same_digest_eq, same_result_self]

#property prop_Execute_does_not_cache_failures of one_server by
  intro s q o d
  simp only [prop_Execute_does_not_cache_failures, one_server_Execute, Execution.may_be_cached]
  cases hs : (Execution.start s.ac s.cas q false).2 with
  | false => by_cases h : (ActionCache.look_up s d default).1 = RPC_OK <;> simp [h, same_result_self]
  | true =>
    rw [one_server_requested_ran hs]
    by_cases h1 : (ActionCache.look_up s d default).1 = RPC_OK
    · rcases results_after s q o d with h | ⟨-, -, h2, h3⟩
      · by_cases h2 : o.status = RPC_OK <;> cases h3 : (requested s.cas q).do_not_cache <;>
          simp_all [one_server_look_up, same_result_self]
      · simp [h1, h2, h3]
    · simp [h1]

#property prop_Execute_rejects_too_long_a_timeout of one_server by
  intro s q o
  have h := (execute_started s.ac s.cas q).timeout
  have hr := (execute_started s.ac s.cas q).runs
  have hn : (default : action_message).has_timeout = false := rfl
  simp only [prop_Execute_rejects_too_long_a_timeout, one_server_Execute, one_server_requested_action, one_server_max_timeout_seconds]
  by_cases ha : Cas.has s.cas q.action_digest = true
  case neg => simp [ha, hn]
  simp only [ha, ite_true]
  cases ht : (requested s.cas q).has_timeout with
  | false => simp
  | true =>
    by_cases hl : (requested s.cas q).timeout_seconds ≤ MAX_TIMEOUT_SECONDS
    · simp [hl]
    · cases hs : (Execution.start s.ac s.cas q false).2 with
      | true => exact absurd (h (.inl hs) ht).2 hl
      | false =>
        by_cases h1 : (Execution.start s.ac s.cas q false).1.status = RPC_OK
        · exact absurd (h (.inr h1) ht).2 hl
        · simp [hl, h1]

/-! ## Histories -/

/-- The server after the first `k` events. -/
def execution_after {S : Type} [CArray S execution_event] (s : one_server) (events : S) : Nat → one_server
  | 0 => s
  | k + 1 => (Execution.happen (execution_after s events k) (CArray.getU events (UInt32.toUSize (UInt32.ofNat k)))).2

theorem execution_run_eq {S : Type} [CArray S execution_event] (s : one_server) (events : S) (n : uint32_t) :
    (Execution.run s events n).2 = execution_after s events n.toNat := by
  generalize h : Execution.run s events n = r
  apply Id.of_wp_run_eq h
  mvcgen
  invariants
  | inv1 => fun s => ULift.up (n.toNat - s.2.toNat)
  | inv2 => ⇓ r => match r with
    | .inl x => ⌜x.1 = execution_after s events x.2.toNat ∧ x.2 ≤ n⌝
    | .inr x => ⌜x.1 = execution_after s events n.toNat⌝
  all_goals (try simp only [WhileVariant.eval] at *)
  case vc1 =>
    rename_i b _ _ i hi' hi _ hinv
    simp +zetaDelta only [decide_eq_true_eq] at hi
    obtain ⟨hsum, hle⟩ := succ_u32 hi
    have hi' := UInt32.lt_iff_toNat_lt.mp hi
    refine ⟨_, rfl, ?_, ?_, hle⟩
    · have := hinv.1
      simp +zetaDelta [hsum] at this ⊢
      omega
    · simp +zetaDelta [hsum, execution_after, hinv.2.1]
  case vc4 =>
    rename_i hge hinv
    simp +zetaDelta only [decide_eq_true_eq, UInt32.not_lt] at hge
    have := UInt32.le_antisymm hinv.2.2 hge
    simp +zetaDelta [hinv.2.1, this]
  all_goals simp [execution_after, UInt32.le_iff_toNat_le]

/-- An event that caches the result is found. -/
theorem one_caches_of {S : Type} [CArray S execution_event] (s : one_server) (events : S) (n : uint32_t) (d : Digest)
    (r : ActionResult) (hc : ∃ k : uint32_t, k < n ∧
      Execution.caches (execution_after s events k.toNat) (CArray.getU events (UInt32.toUSize k)) d r = true) :
    Execution.one_caches s events n d r = true := by
  generalize h : Execution.one_caches s events n d r = x
  apply Id.of_wp_run_eq h
  mvcgen
  invariants
  | inv1 => fun s => ULift.up (n.toNat - s.2.2.toNat)
  | inv2 => ⇓ x => match x with
    | .inl x => ⌜x.1 = none ∧ x.2.1 = execution_after s events x.2.2.toNat ∧ x.2.2 ≤ n ∧ ∀ k : uint32_t, k < x.2.2 →
        ¬Execution.caches (execution_after s events k.toNat) (CArray.getU events (UInt32.toUSize k)) d r = true⌝
    | .inr x => ⌜x.1 = some true⌝
  all_goals (try simp only [WhileVariant.eval] at *)
  case vc2 =>
    rename_i b _ _ now i hi' hi _ _ hno hinv
    simp +zetaDelta only [decide_eq_true_eq, CStyle.CCond.isTrue, id_eq] at hi hno
    obtain ⟨hsum, hle⟩ := succ_u32 hi
    have hi' := UInt32.lt_iff_toNat_lt.mp hi
    refine ⟨_, rfl, ?_, trivial, ?_, hle, fun k hk => ?_⟩
    · have := hinv.1
      simp +zetaDelta [hsum] at this ⊢
      omega
    · simp +zetaDelta [hsum, execution_after, hinv.2.2.1]
    · rcases lt_succ_u32 hi hk with h | h
      · exact hinv.2.2.2.2 k h
      · subst h
        rw [hinv.2.2.1] at hno
        exact hno
  case vc5 =>
    rename_i hge hinv
    simp +zetaDelta only [decide_eq_true_eq, UInt32.not_lt] at hge
    obtain ⟨k, hk, hc⟩ := hc
    exact absurd hc (hinv.2.2.2.2 k (UInt32.lt_of_lt_of_le hk hge))
  case vc6 => exact ⟨trivial, rfl, by simp [UInt32.le_iff_toNat_le], fun k hk => absurd hk (by simp)⟩
  all_goals simp_all

/-- What holds of a server, and is kept by each event, holds after any history. `after` is how many events there were. -/
theorem execution_induct {S : Type} [CArray S execution_event] (P : uint32_t → one_server → Prop) (s : one_server) (events : S)
    (n : uint32_t) (h0 : P 0 s) (hstep : ∀ i : uint32_t, i < n → P i (execution_after s events i.toNat) →
      P (i + 1) (Execution.happen (execution_after s events i.toNat) (CArray.getU events (UInt32.toUSize i))).2) :
    P n (Execution.run s events n).2 := by
  rw [execution_run_eq]
  have hn := UInt32.toNat_lt n
  suffices h : ∀ k, k ≤ n.toNat → P (UInt32.ofNat k) (execution_after s events k) by
    have := h _ (Nat.le_refl _)
    rwa [UInt32.ofNat_toNat] at this
  intro k hk
  induction k with
  | zero => exact h0
  | succ k ih =>
    have hk' : (UInt32.ofNat k).toNat = k :=
      UInt32.toNat_ofNat_of_lt' (by have : UInt32.size = 4294967296 := rfl; omega)
    have := hstep (UInt32.ofNat k) (UInt32.lt_iff_toNat_lt.mpr (by omega)) (by rw [hk']; exact ih (by omega))
    rw [hk'] at this
    rw [UInt32.ofNat_add]
    exact this

/-- A result that is there after an event was there before, or the event cached it. -/
theorem happen_results (s : one_server) (e : execution_event) (d : Digest) (r : ActionResult)
    (h : (Execution.happen s e).2.ac.find d = some r) : s.ac.find d = some r ∨ Execution.caches s e d r = true := by
  simp only [Execution.happen, one_server_Write, one_server_evict, one_server_UpdateActionResult, one_server_evict_result] at h
  by_cases h1 : e.kind = EXECUTION_WRITE
  · exact .inl (by simpa [h1] using h)
  by_cases h2 : e.kind = EXECUTION_EVICT_BLOB
  · exact .inl (by simpa [h1, h2] using h)
  by_cases h3 : e.kind = EXECUTION_UPDATE_RESULT
  · simp only [Execution.caches, h3, one_server_UpdateActionResult, is_same_digest_eq]
    by_cases hd : e.update.action_digest = d
    · simp [h1, h2, h3, action_map_put, hd] at h
      exact .inr (by simp [hd, h, same_result_self])
    · simp [h1, h2, h3, action_map_put, Ne.symm hd] at h
      exact .inl h
  by_cases h4 : e.kind = EXECUTION_EVICT_RESULT
  · simp [h1, h2, h3, h4, ActionCache.evict, action_map_remove] at h
    exact .inl h.2
  by_cases h5 : e.kind = EXECUTION_EXECUTE
  · simp only [Execution.caches, Execution.may_be_cached, h5, is_same_digest_eq]
    simp only [h1, h2, h3, h4, h5, one_server_Execute] at h ⊢
    cases hs : (Execution.start s.ac s.cas e.execute false).2 with
    | false => exact .inl (by simpa [hs] using h)
    | true =>
      simp [hs] at h
      rcases results_after s e.execute e.outcome d with h' | ⟨hd, h', h6, h7⟩
      · exact .inl (by rw [← h', h])
      · rw [h'] at h
        exact .inr (by simp [one_server_requested_ran hs, hd, h6, h7, ← Option.some.inj h, same_result_self])
  · exact .inl (by simpa [h1, h2, h3, h4, h5] using h)

#property prop_results_are_what_was_cached of one_server by
  intro S _ events n d
  simp only [prop_results_are_what_was_cached, one_server_look_up]
  have h := execution_induct (P := fun k s => ∀ r, s.ac.find d = some r → ∃ j : uint32_t, j < k ∧
      Execution.caches (execution_after cas_server.new events j.toNat) (CArray.getU events (UInt32.toUSize j)) d r = true)
    cas_server.new events n (fun r h => by simp [ActionCache.new, action_map_empty, default] at h) fun i hi ih r h => by
      have hlt : i < i + 1 := UInt32.lt_iff_toNat_lt.mpr (by rw [(succ_u32 hi).1]; omega)
      rcases happen_results _ _ d r h with h | h
      · obtain ⟨j, hj, hc⟩ := ih r h
        exact ⟨j, UInt32.lt_trans hj hlt, hc⟩
      · exact ⟨i, hlt, h⟩
  cases hf : (Execution.run (cas_server.new : one_server) events n).2.ac.find d with
  | none => simp [-one_server_new, hf, RPC_OK, RPC_NOT_FOUND]
  | some r =>
    by_cases hc : ActionResult.is_complete (Execution.run (cas_server.new : one_server) events n).2.cas r = true <;>
      simp [-one_server_new, RPC_OK, RPC_NOT_FOUND, hf, hc, one_caches_of _ events n d r (h r hf)]

/-- An event leaves only blobs that match their digests. -/
theorem happen_matches (s : one_server) (e : execution_event) (h : cas_matches s.cas) : cas_matches (Execution.happen s e).2.cas := by
  simp only [Execution.happen, one_server_Write, one_server_evict, one_server_UpdateActionResult, one_server_evict_result,
    one_server_Execute]
  by_cases h1 : e.kind = EXECUTION_WRITE
  · simpa [h1, cas_step] using
      cas_step_matches s.cas { (default : cas_event) with kind := CAS_WRITE, requests := e.writes, n_requests := e.n_writes } h
  by_cases h2 : e.kind = EXECUTION_EVICT_BLOB
  · simpa [h1, h2, cas_step] using cas_step_matches s.cas { (default : cas_event) with kind := CAS_EVICT, evicted := e.evicted } h
  repeat' split
  all_goals simp_all

#property prop_Read_data_matches_the_digest_whatever_ran of one_server by
  intro S _ events n d
  have h := execution_induct (P := fun _ s => cas_matches s.cas) cas_server.new events n
    (fun d b h => by simp [Cas.new, blob_map_empty, default] at h) fun i _ h => happen_matches _ _ h
  exact read_whole_matches _ h d
