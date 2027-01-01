module

public import CStyle
public import spec.model.cluster.Execution.Properties
import impl.proofs.spec.model.service.Execution
import impl.proofs.spec.model.service.ActionCache
import Std.Tactic.Do

/-! Proves the properties of `spec.model.cluster.Execution.Properties`. The build checks these proofs: review the properties. -/

open CStyle.Ext.Api Std.Do
-- `mvcgen` is being renamed `vcgen`, which is still experimental.
set_option linter.deprecated.syntax false

public section

/-- What the `k`th worker makes of an action. -/
@[expose] def attempt {S : Type} [CArray S worker_attempt] (a : S) (k : Nat) : worker_attempt :=
  CArray.getU a (UInt32.ofNat k).toUSize

theorem attempt_toNat {S : Type} [CArray S worker_attempt] (a : S) (i : uint32_t) :
    CArray.getU a i.toUSize = attempt a i.toNat := by simp [attempt]

theorem cluster_outcome_spec {S : Type} [CArray S worker_attempt] (a : S) :
    (∃ k, k < 3 ∧ (∀ j, j < k → (attempt a j).lost = true) ∧ (attempt a k).lost = false ∧
      cluster_outcome a = (attempt a k).outcome) ∨
    ((∀ j, j < 3 → (attempt a j).lost = true) ∧
      cluster_outcome a = { (default : execution_outcome) with status := RPC_FAILED_PRECONDITION }) := by
  generalize h : cluster_outcome a = r
  apply Id.of_wp_run_eq h
  mvcgen -trivial
  case inv1 => exact fun s => ULift.up (3 - s.2.toNat)
  case inv2 => exact ⇓ r => match r with
    | .inl s => ⌜s.1 = none ∧ s.2.toNat ≤ 3 ∧ ∀ j, j < s.2.toNat → (attempt a j).lost = true⌝
    | .inr s => ⌜(∀ x, s.1 = some x → ∃ k, k < 3 ∧ (∀ j, j < k → (attempt a j).lost = true) ∧
        (attempt a k).lost = false ∧ x = (attempt a k).outcome) ∧
        (s.1 = none → ∀ j, j < 3 → (attempt a j).lost = true)⌝
  all_goals simp +zetaDelta [WhileVariant.eval, MAX_LOST_WORKERS, UInt32.lt_iff_toNat_lt, UInt32.le_iff_toNat_le,
    attempt_toNat] at *
  all_goals try grind
  case vc8 =>
    rename_i hx h
    exact .inr ⟨h.2 hx, rfl⟩

/-- The outcome of the first worker from the `k`th on to finish. -/
def FirstFrom {S : Type} [CArray S worker_attempt] (a : S) (k : Nat) (o : execution_outcome) : Prop :=
  (∃ l, k ≤ l ∧ l < 3 ∧ (∀ j, k ≤ j → j < l → (attempt a j).lost = true) ∧ (attempt a l).lost = false ∧
    o = (attempt a l).outcome) ∨
  ((∀ j, k ≤ j → j < 3 → (attempt a j).lost = true) ∧ o = { (default : execution_outcome) with status := RPC_FAILED_PRECONDITION })

theorem cluster_outcome_first {S : Type} [CArray S worker_attempt] {a : S} {o : execution_outcome}
    (h : FirstFrom a 0 o) : cluster_outcome a = o := by
  rcases cluster_outcome_spec a with ⟨k, hk, h1, h2, e⟩ | ⟨h1, e⟩ <;>
    rcases h with ⟨l, -, hl, h3, h4, rfl⟩ | ⟨h3, rfl⟩
  · obtain rfl : k = l := by grind
    exact e
  · simp [h3 k (Nat.zero_le _) hk] at h2
  · simp [h1 l hl] at h4
  · exact e

theorem FirstFrom.lost {S : Type} [CArray S worker_attempt] {a : S} {k : Nat} {o : execution_outcome}
    (h : FirstFrom a (k + 1) o) (hl : (attempt a k).lost = true) : FirstFrom a k o := by
  rcases h with ⟨l, h1, h2, h3, h⟩ | ⟨h1, h⟩
  · exact .inl ⟨l, by omega, h2, fun j hj hk => if e : j = k then e ▸ hl else h3 j (by omega) hk, h⟩
  · exact .inr ⟨fun j hj hk => if e : j = k then e ▸ hl else h1 j (by omega) hk, h⟩

theorem FirstFrom.finished {S : Type} [CArray S worker_attempt] {a : S} {k : Nat} (hk : k < 3)
    (hl : (attempt a k).lost = false) : FirstFrom a k (attempt a k).outcome :=
  .inl ⟨k, Nat.le_refl k, hk, fun j _ _ => by omega, hl, rfl⟩

/-- `ran` is only written. -/
theorem Execute_ran (ac : action_map) (cas : blob_map) (q : ExecuteRequest) (o : execution_outcome) (r : Bool) :
    Execution.Execute ac cas q o r = Execution.Execute ac cas q o false := by simp only [Execute_eq]

theorem before_last {k : UInt32} (h : 0 < k.toNat) : (k - 1).toNat = k.toNat - 1 :=
  UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr h)

#property prop_cluster_Execute_is_that_of_the_first_to_finish by
  intro ac cas q S _ a later any
  generalize h : prop_cluster_Execute_is_that_of_the_first_to_finish ac cas q a later any = r
  apply Id.of_wp_run_eq h
  mvcgen -trivial
  case inv1 => exact fun s => ULift.up s.2.toNat
  case inv2 => exact ⇓ r => match r with
    | .inl s => ⌜s.2.toNat ≤ 3 ∧ FirstFrom a s.2.toNat s.1⌝
    | .inr s => ⌜FirstFrom a 0 s.1⌝
  all_goals simp +zetaDelta only [attempt_toNat] at *
  all_goals simp [WhileVariant.eval, UInt32.lt_iff_toNat_lt, UInt32.le_iff_toNat_le, -UInt32.toNat_sub] at *
  case vc1 | vc2 =>
    rename_i hk _ hs hl
    obtain ⟨rfl, h3, hs⟩ := hs
    rw [before_last hk] at hl ⊢
    first
    | exact ⟨by omega, by omega, .finished (by omega) hl⟩
    | exact ⟨by omega, by omega, FirstFrom.lost (by rwa [Nat.sub_add_cancel hk]) hl⟩
  case vc3 => simp_all
  case vc4 => rename_i h1 h2; rw [h1] at h2; exact h2.2.2
  case vc5 => exact ⟨by decide, .inr ⟨fun j h1 h2 => absurd h1 (Nat.not_le.mpr h2), rfl⟩⟩
  all_goals
    have ho := cluster_outcome_first ‹FirstFrom a 0 _›
    simp_all [cluster_Execute, Execute_ran, is_same_digest_eq, same_result_self]
