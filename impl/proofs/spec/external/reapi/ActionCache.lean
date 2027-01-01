module

public import CStyle
public import spec.external.reapi.ActionCache
public import spec.model.service.ActionCache.Server
public import impl.proofs.spec.model.service.ActionCache.Server
import Std.Tactic.Do

/-! Proves that our model of one server follows `spec.external.reapi.ActionCache`. The build checks these proofs: review the rules. -/

open CStyle.Ext.Api Std.Do
-- `mvcgen` is being renamed `vcgen`, which is still experimental.
set_option linter.deprecated.syntax false

public section

#property prop_GetActionResult_in_an_empty_cache_is_NOT_FOUND of one_server by
  intro S _ events n d
  simp [prop_GetActionResult_in_an_empty_cache_is_NOT_FOUND, one_server_look_up, ActionCache.new, action_map_empty, default]

#property prop_GetActionResult_returns_the_uploaded_result of one_server by
  intro s update S _ later n
  by_cases h : ActionResult.is_complete (Cas.run s.cas later n).2 update.action_result = true <;>
    simp [prop_GetActionResult_returns_the_uploaded_result, one_server_look_up, action_map_put, h, same_result_self,
      RPC_OK, RPC_NOT_FOUND]

#property prop_UpdateActionResult_leaves_other_actions of one_server by
  intro s update S _ later n other
  by_cases h : update.action_digest = other
  · simp [prop_UpdateActionResult_leaves_other_actions, is_same_digest_eq, h]
  · simp only [prop_UpdateActionResult_leaves_other_actions, is_same_digest_eq, one_server_look_up, one_server_run]
    have h' : (action_map_put s.ac update.action_digest update.action_result).find other = s.ac.find other := by
      simp [action_map_put, Ne.symm h]
    simp only [one_server.provides.action_cache_server.UpdateActionResult, one_server_UpdateActionResult, h']
    cases s.ac.find other with
    | none => simp [h, RPC_OK, RPC_NOT_FOUND]
    | some r =>
      by_cases hr : ActionResult.is_complete (Cas.run s.cas later n).2 r = true <;> simp [h, hr, same_result_self, RPC_OK, RPC_NOT_FOUND]

/-! ## Histories -/

/-- The server after the first `k` events. -/
def action_cache_after {S : Type} [CArray S action_cache_event] (s : one_server) (events : S) : Nat → one_server
  | 0 => s
  | k + 1 => (ActionCache.happen (action_cache_after s events k) (CArray.getU events (UInt32.toUSize (UInt32.ofNat k)))).2

theorem action_cache_run_eq {S : Type} [CArray S action_cache_event] (s : one_server) (events : S) (n : uint32_t) :
    (ActionCache.run s events n).2 = action_cache_after s events n.toNat := by
  generalize h : ActionCache.run s events n = r
  apply Id.of_wp_run_eq h
  mvcgen
  invariants
  | inv1 => fun s => ULift.up (n.toNat - s.2.toNat)
  | inv2 => ⇓ r => match r with
    | .inl x => ⌜x.1 = action_cache_after s events x.2.toNat ∧ x.2 ≤ n⌝
    | .inr x => ⌜x.1 = action_cache_after s events n.toNat⌝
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
    · simp +zetaDelta [hsum, action_cache_after, hinv.2.1]
  case vc4 =>
    rename_i hge hinv
    simp +zetaDelta only [decide_eq_true_eq, UInt32.not_lt] at hge
    have := UInt32.le_antisymm hinv.2.2 hge
    simp +zetaDelta [hinv.2.1, this]
  all_goals simp [action_cache_after, UInt32.le_iff_toNat_le]

/-- An event that uploads the result is found. -/
theorem one_uploads_of {S : Type} [CArray S action_cache_event] (s : one_server) (events : S) (n : uint32_t) (d : Digest)
    (r : ActionResult) (hc : ∃ k : uint32_t, k < n ∧
      ActionCache.uploads (action_cache_after s events k.toNat) (CArray.getU events (UInt32.toUSize k)) d r = true) :
    ActionCache.one_uploads s events n d r = true := by
  generalize h : ActionCache.one_uploads s events n d r = x
  apply Id.of_wp_run_eq h
  mvcgen
  invariants
  | inv1 => fun s => ULift.up (n.toNat - s.2.2.toNat)
  | inv2 => ⇓ x => match x with
    | .inl x => ⌜x.1 = none ∧ x.2.1 = action_cache_after s events x.2.2.toNat ∧ x.2.2 ≤ n ∧ ∀ k : uint32_t, k < x.2.2 →
        ¬ActionCache.uploads (action_cache_after s events k.toNat) (CArray.getU events (UInt32.toUSize k)) d r = true⌝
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
    · simp +zetaDelta [hsum, action_cache_after, hinv.2.2.1]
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
theorem action_cache_induct {S : Type} [CArray S action_cache_event] (P : uint32_t → one_server → Prop) (s : one_server) (events : S)
    (n : uint32_t) (h0 : P 0 s) (hstep : ∀ i : uint32_t, i < n → P i (action_cache_after s events i.toNat) →
      P (i + 1) (ActionCache.happen (action_cache_after s events i.toNat) (CArray.getU events (UInt32.toUSize i))).2) :
    P n (ActionCache.run s events n).2 := by
  rw [action_cache_run_eq]
  have hn := UInt32.toNat_lt n
  suffices h : ∀ k, k ≤ n.toNat → P (UInt32.ofNat k) (action_cache_after s events k) by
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

/-- A result that is there after an event was there before, or the event uploaded it. -/
theorem uploaded_results (s : one_server) (e : action_cache_event) (d : Digest) (r : ActionResult)
    (h : (ActionCache.happen s e).2.ac.find d = some r) : s.ac.find d = some r ∨ ActionCache.uploads s e d r = true := by
  simp only [ActionCache.happen, one_server.provides.cas_server.Write, one_server.provides.cas_server.evict_blob,
    one_server.provides.action_cache_server.UpdateActionResult, one_server.provides.action_cache_server.evict_result, one_server_Write,
    one_server_evict_blob, one_server_UpdateActionResult, one_server_evict_result] at h
  by_cases h1 : e.kind = ACTION_CACHE_WRITE
  · exact .inl (by simpa [h1] using h)
  by_cases h2 : e.kind = ACTION_CACHE_EVICT_BLOB
  · exact .inl (by simpa [h1, h2] using h)
  by_cases h3 : e.kind = ACTION_CACHE_UPDATE_RESULT
  · simp only [ActionCache.uploads, h3, one_server.provides.action_cache_server.UpdateActionResult, one_server_UpdateActionResult,
        is_same_digest_eq]
    by_cases hd : e.update.action_digest = d
    · simp [h1, h2, h3, action_map_put, hd] at h
      exact .inr (by simp [hd, h, same_result_self])
    · simp [h1, h2, h3, action_map_put, Ne.symm hd] at h
      exact .inl h
  by_cases h4 : e.kind = ACTION_CACHE_EVICT_RESULT
  · simp [h1, h2, h3, h4, ActionCache.evict, action_map_remove] at h
    exact .inl h.2
  · exact .inl (by simpa [h1, h2, h3, h4] using h)

/-- An event leaves only blobs that match their digests. -/
theorem uploaded_matches (s : one_server) (e : action_cache_event) (h : cas_matches s.cas) :
    cas_matches (ActionCache.happen s e).2.cas := by
  simp only [ActionCache.happen, one_server.provides.cas_server.Write, one_server.provides.cas_server.evict_blob,
    one_server.provides.action_cache_server.UpdateActionResult, one_server.provides.action_cache_server.evict_result, one_server_Write,
    one_server_evict_blob, one_server_UpdateActionResult, one_server_evict_result]
  by_cases h1 : e.kind = ACTION_CACHE_WRITE
  · simpa [h1, cas_step] using
      cas_step_matches s.cas { (default : cas_event) with kind := CAS_WRITE, requests := e.writes, n_requests := e.n_writes } h
  by_cases h2 : e.kind = ACTION_CACHE_EVICT_BLOB
  · simpa [h1, h2, cas_step] using cas_step_matches s.cas { (default : cas_event) with kind := CAS_EVICT, evicted := e.evicted } h
  repeat' split
  all_goals simp_all

#property prop_results_are_what_was_uploaded of one_server by
  intro S _ events n d
  simp only [prop_results_are_what_was_uploaded, one_server_look_up]
  have h := action_cache_induct (P := fun k s => ∀ r, s.ac.find d = some r → ∃ j : uint32_t, j < k ∧
      ActionCache.uploads (action_cache_after new_server events j.toNat) (CArray.getU events (UInt32.toUSize j)) d r = true)
    new_server events n (fun r h => by simp [ActionCache.new, action_map_empty, default] at h) fun i hi ih r h => by
      have hlt : i < i + 1 := UInt32.lt_iff_toNat_lt.mpr (by rw [(succ_u32 hi).1]; omega)
      rcases uploaded_results _ _ d r h with h | h
      · obtain ⟨j, hj, hc⟩ := ih r h
        exact ⟨j, UInt32.lt_trans hj hlt, hc⟩
      · exact ⟨i, hlt, h⟩
  cases hf : (ActionCache.run (new_server : one_server) events n).2.ac.find d with
  | none => simp [-one_server.provides.cas_server.new_server, hf, RPC_OK, RPC_NOT_FOUND]
  | some r =>
    by_cases hc : ActionResult.is_complete (ActionCache.run (new_server : one_server) events n).2.cas r = true <;>
      simp [-one_server.provides.cas_server.new_server, RPC_OK, RPC_NOT_FOUND, hf, hc, one_uploads_of _ events n d r (h r hf)]
