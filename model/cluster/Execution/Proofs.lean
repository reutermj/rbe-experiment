module

public import CStyle
public import model.cluster.Execution.Properties
import model.service.Execution.Proofs
import reapi.ActionCache.Proofs
import Std.Tactic.Do

/-! Proves the properties of `model.cluster.Execution.Properties`. The build checks these proofs:
review the properties. -/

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
    ((∀ j, j < 3 → (attempt a j).lost = true) ∧ (cluster_outcome a).status = RPC_INTERNAL) := by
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

theorem cluster_Execute_eq {S : Type} [CArray S worker_attempt] (ac : action_map) (cas : blob_map)
    (q : ExecuteRequest) (a : S) (l : Nat) (hl : l < 3) (h : ∀ j, j < l → (attempt a j).lost = true)
    (hf : (attempt a l).lost = false) :
    cluster_Execute ac cas q a false = Execute ac cas q (attempt a l).outcome false := by
  have ho : cluster_outcome a = (attempt a l).outcome := by
    rcases cluster_outcome_spec a with ⟨k, hk, h1, h2, e⟩ | ⟨h1, -⟩
    · obtain rfl : k = l := by grind
      exact e
    · simp [h1 l hl] at hf
  simp [cluster_Execute, ho]

theorem cluster_Execute_lost {S : Type} [CArray S worker_attempt] (ac : action_map) (cas : blob_map)
    (q : ExecuteRequest) (a : S) (h : ∀ j, j < 3 → (attempt a j).lost = true)
    (hr : (cluster_Execute ac cas q a false).2.2 = true) :
    (cluster_Execute ac cas q a false).1.status = RPC_INTERNAL ∧ (cluster_Execute ac cas q a false).2.1 = ac := by
  have ho : (cluster_outcome a).status = RPC_INTERNAL := by
    rcases cluster_outcome_spec a with ⟨k, hk, -, h2, -⟩ | ⟨-, e⟩
    · simp [h k hk] at h2
    · exact e
  have hn : RPC_INTERNAL ≠ RPC_OK := by decide
  simp only [cluster_Execute, Execute_eq, finish_eq] at hr ⊢
  cases hs : (execute_start ac cas q false).2 <;> simp_all

#property prop_cluster_Execute_hides_lost_workers by
  intro ac cas q S _ a lost i
  generalize h : prop_cluster_Execute_hides_lost_workers ac cas q a lost i = r
  apply Id.of_wp_run_eq h
  mvcgen -trivial
  case inv1 => exact fun s => ULift.up (3 - s.2.toNat)
  case inv2 => exact ⇓ r => match r with
    | .inl s => ⌜s.1 = none ∧ ∀ j, j < s.2.toNat → (attempt a j).lost = true⌝
    | .inr s => ⌜(∀ x, s.1 = some x → x = true) ∧ (s.1 = none → ∀ j, j < lost.toNat → (attempt a j).lost = true)⌝
  all_goals simp +zetaDelta [WhileVariant.eval, MAX_LOST_WORKERS, UInt32.lt_iff_toNat_lt, UInt32.le_iff_toNat_le,
    attempt_toNat] at *
  all_goals try grind
  all_goals
    have hl : lost.toNat < 3 ∧ (attempt a lost.toNat).lost = false := ‹_›
    have hs : ∀ j, j < lost.toNat → (attempt a j).lost = true := by grind
    simp_all [cluster_Execute_eq ac cas q a lost.toNat hl.1 hs hl.2, results_agree_self]

#property prop_cluster_Execute_gives_up by
  intro ac cas q S _ a
  generalize h : prop_cluster_Execute_gives_up ac cas q a = r
  apply Id.of_wp_run_eq h
  mvcgen -trivial
  case inv1 => exact fun s => ULift.up (3 - s.2.toNat)
  case inv2 => exact ⇓ r => match r with
    | .inl s => ⌜s.1 = none ∧ ∀ j, j < s.2.toNat → (attempt a j).lost = true⌝
    | .inr s => ⌜(∀ x, s.1 = some x → x = true) ∧ (s.1 = none → ∀ j, j < 3 → (attempt a j).lost = true)⌝
  all_goals simp +zetaDelta [WhileVariant.eval, MAX_LOST_WORKERS, UInt32.lt_iff_toNat_lt, UInt32.le_iff_toNat_le,
    attempt_toNat] at *
  all_goals try grind
  all_goals
    have hr : (cluster_Execute ac cas q a false).2.2 = true := ‹_›
    have hs : ∀ j, j < 3 → (attempt a j).lost = true := by grind
    simp_all [cluster_Execute_lost ac cas q a hs hr]

#property prop_cluster_Execute_survives_a_worker by decide
