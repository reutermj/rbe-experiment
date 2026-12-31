module

public import CStyle
public import server.Execution
import reapi.ActionCache.Proofs
public import model.service.Execution.Proofs
import model.service.ActionCache.Proofs
import model.service.Cas.Proofs
import Std.Tactic.Do

/-! Proves the properties of `server.Execution`. The build checks these proofs: review the properties. -/

open CStyle.Ext.Api Std.Do
-- `mvcgen` is being renamed `vcgen`, which is still experimental.
set_option linter.deprecated.syntax false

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
  simp only [execute_missing_eq, execute_refused_eq, requested, cachedFor] at e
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
    by_cases h5 : (inputs_check cas a.input_root_digest default 0).1 = INPUTS_COMPLETE <;>
    by_cases h6 : (inputs_check cas a.input_root_digest default 0).1 = INPUTS_MISSING <;>
    cases h7 : q.skip_cache_lookup <;> cases h8 : a.do_not_cache <;>
    by_cases h9 : (GetActionResult ac cas ((default : GetActionResultRequest).modify_action_digest
      fun _ => q.action_digest) default).1 = RPC_OK <;>
    simp_all [read_whole_ok_iff, untimely_iff, digest_equal_eq]

/-- What the walk says of a root that has a tree. -/
theorem inputs_check_tree {cas : blob_map} {root : Digest} {t : uint64_t} (h : Tree cas root t.toNat) :
    (100000 < t.toNat → (inputs_check cas root default 0).1 ≠ INPUTS_COMPLETE) ∧
    (t.toNat ≤ 100000 → (inputs_check cas root default 0).1 = INPUTS_COMPLETE ∧
      (inputs_check cas root default 0).2.2.toUInt64 = t) := by
  obtain ⟨-, hc, hf⟩ := inputs_check_found cas root default 0
  refine ⟨fun ht hx => ?_, fun ht => ?_⟩
  · have := h.unique (hc hx).1
    have := (hc hx).2
    omega
  · have hx := hf ⟨_, h, ht⟩
    exact ⟨hx, UInt64.toNat_inj.mp (by simpa using (h.unique (hc hx).1).symm)⟩

/-- `total` counts a directory, and all below the first `i` in it. -/
structure Counted (cas : blob_map) (root : Digest) (t : uint64_t) (i : Nat) : Prop where
  most : i ≤ (directoryAt cas root).n_directories.toNat
  bound : t.toNat ≤ 1 + i * 100000
  trees : ∀ j, j < i → Tree cas (directoryAt cas root).directories[j]! (treeSize cas (directoryAt cas root).directories[j]!)
  count : t.toNat = 1 + sumTo (fun j => treeSize cas (directoryAt cas root).directories[j]!) i

theorem Counted.next {cas : blob_map} {root : Digest} {t : uint64_t} {i : uint32_t} (h : Counted cas root t i.toNat)
    (hi : i.toNat < (directoryAt cas root).n_directories.toNat)
    (hc : (inputs_check cas (directoryAt cas root).directories[i.toNat]! default 0).1 = INPUTS_COMPLETE) :
    Counted cas root (t + (inputs_check cas (directoryAt cas root).directories[i.toNat]! default 0).2.2.toUInt64)
      (i.toNat + 1) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨ht, hb⟩ := (inputs_check_found cas _ default 0).2.1 hc
  have hs := ht.size
  have := UInt32.toNat_lt i
  have ha : (t + (inputs_check cas (directoryAt cas root).directories[i.toNat]! default 0).2.2.toUInt64).toNat =
      t.toNat + (inputs_check cas (directoryAt cas root).directories[i.toNat]! default 0).2.2.toNat := by
    rw [UInt64.toNat_add, UInt32.toNat_toUInt64, Nat.mod_eq_of_lt (by omega)]
  refine ⟨hi, by omega, fun j hj => ?_, by simp only [sumTo]; omega⟩
  by_cases hji : j = i.toNat
  · rw [hji, hs]; exact ht
  · exact h3 j (by omega)

theorem Counted.tree {cas : blob_map} {root : Digest} {t : uint64_t} {i : Nat} (h : Counted cas root t i)
    (hi : (directoryAt cas root).n_directories.toNat ≤ i) (hc : cas_has cas root = true)
    (hv : (directoryAt cas root).valid = true)
    (hf : cas_has_all cas (directoryAt cas root).files (directoryAt cas root).n_files = true) :
    Tree cas root t.toNat := by
  obtain rfl := Nat.le_antisymm h.most hi
  rw [h.count]
  refine .mk _ ⟨hc, hv, fun j hj => ?_, fun _ _ => trivial⟩ h.trees
  rw [cas_has_all_iff] at hf
  have hu := UInt32.toNat_lt (directoryAt cas root).n_files
  have := hf (UInt32.ofNat j) (UInt32.lt_iff_toNat_lt.mpr (by
    simpa [Nat.mod_eq_of_lt (show j < 4294967296 by omega)] using hj))
  simpa [CArray.getU, Nat.mod_eq_of_lt (show j < 4294967296 by omega)] using this

#property prop_inputs_check_accepts_what_is_complete by
  intro cas root
  generalize h : prop_inputs_check_accepts_what_is_complete cas root = r
  apply Id.of_wp_run_eq h
  mvcgen -trivial
  case inv1 | inv3 => exact fun s => ULift.up (2 ^ 32 - s.2.2.2.toNat)
  case inv2 | inv4 => exact ⇓ r => match r with
    | .inl s => ⌜s.1 = none ∧ s.2.1 = cas ∧ Counted cas root s.2.2.1 s.2.2.2.toNat⌝
    | .inr s => ⌜(∀ x, s.1 = some x → x = true) ∧
        (s.1 = none → s.2.1 = cas ∧ Counted cas root s.2.2.1 (directoryAt cas root).n_directories.toNat)⌝
  all_goals simp +zetaDelta [WhileVariant.eval, MAX_INPUT_DIRECTORIES, UInt32.lt_iff_toNat_lt, UInt64.lt_iff_toNat_lt,
    UInt32.le_iff_toNat_le, UInt64.le_iff_toNat_le, read_whole_ok_iff] at *
  all_goals try (exfalso; simp_all; done)
  case vc2 =>
    rename_i hi _ hc hs
    have := UInt32.toNat_lt (directory_of (read_whole cas root default).2).n_directories
    obtain ⟨hm, -, rfl, hs⟩ := hs
    rw [Nat.mod_eq_of_lt (by omega)]
    exact ⟨by omega, rfl, hs.next hi hc⟩
  case vc4 => omega
  case vc5 =>
    rename_i hi hs
    obtain ⟨-, -, rfl, hs⟩ := hs
    exact ⟨rfl, Nat.le_antisymm hs.most hi ▸ hs⟩
  case vc6 => exact ⟨Nat.zero_le _, by decide, fun _ h => by omega, rfl⟩
  case vc7 =>
    rename_i x _ _ _ _ hs
    cases x <;> simp_all
  case vc8 =>
    rename_i hc hv hf ht hs
    obtain ⟨rfl, hs⟩ := hs.2 ‹_›
    exact (inputs_check_tree (hs.tree (Nat.le_refl _) hc hv hf)).1 ht
  case vc9 =>
    rename_i hc hv hf ht hs
    obtain ⟨rfl, hs⟩ := hs.2 ‹_›
    exact (inputs_check_tree (hs.tree (Nat.le_refl _) hc hv hf)).2 ht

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
  simp only [execute_missing_eq, execute_refused_eq, requested, cachedFor] at e hi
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
    by_cases h5 : (inputs_check cas a.input_root_digest default 0).1 = INPUTS_COMPLETE <;>
    by_cases h6 : (inputs_check cas a.input_root_digest default 0).1 = INPUTS_MISSING <;>
    cases h7 : q.skip_cache_lookup <;> cases h8 : a.do_not_cache <;>
    by_cases h9 : (GetActionResult ac cas ((default : GetActionResultRequest).modify_action_digest
      fun _ => q.action_digest) default).1 = RPC_OK <;>
    simp_all [read_whole_ok_iff, untimely_iff, digest_equal_eq]

#property prop_inputs_check_names_a_missing_blob by
  intro cas root
  have h := (inputs_check_found cas root default 0).1
  generalize hr : prop_inputs_check_names_a_missing_blob cas root = r
  apply Id.of_wp_run_eq hr
  mvcgen -trivial
  case inv1 => exact fun s => ULift.up (2 ^ 32 - s.2.toNat)
  case inv2 => exact ⇓ r => match r with
    | .inl s => ⌜s.1 = none ∧
        ∀ j : Nat, j < s.2.toNat → (directoryAt cas root).files[j]! ≠ (inputs_check cas root default 0).2.1⌝
    | .inr s => ⌜(∀ x, s.1 = some x → x = true) ∧ (s.1 = none → ∀ j : Nat, j < (directoryAt cas root).n_files.toNat →
        (directoryAt cas root).files[j]! ≠ (inputs_check cas root default 0).2.1)⌝
  all_goals simp +zetaDelta [WhileVariant.eval, UInt32.lt_iff_toNat_lt, UInt32.le_iff_toNat_le, read_whole_ok_iff,
    digest_equal_eq] at *
  case vc1 => simp_all
  case vc2 =>
    rename_i hm _ hc
    rcases (h hm).2 with hb | ⟨d, hb, hd, -⟩
    · exact hb.flat fun h => by simp [hc] at h
    · rw [hb.flat fun h => by simp [hc] at h, hc] at hd; cases hd
  case vc4 | vc6 | vc7 =>
    have := UInt32.toNat_lt (directory_of (read_whole cas root default).2).n_files
    grind [directoryAt]
  case vc9 =>
    rename_i x _ _ _ _ _ hs
    cases x <;> simp_all
  case vc10 =>
    rename_i hm hn hc hz hs
    rcases (h hm).2 with hb | ⟨d, hb, -, j, hj, he⟩
    · rw [hb.flat fun _ => hz, hc] at hn; cases hn
    · obtain rfl := hb.flat fun _ => hz
      exact hs.2 ‹_› j hj he

#property prop_Execute_caches_what_succeeded by
  intro ac cas q o i
  simp only [prop_Execute_caches_what_succeeded, Execute_eq, finish_eq]
  simp only [requested]
  have hz : (⟨0⟩ : Int32) = 0 := rfl
  cases hs : (execute_start ac cas q false).2 with
  | false => simp [results_agree_self]
  | true =>
    by_cases h1 : o.status = RPC_OK <;> by_cases h2 : o.exit_code = 0 <;>
      by_cases h3 : (action_of (read_whole cas q.action_digest default).2).do_not_cache = true <;>
      by_cases h4 : cas_has_result cas o.result = true <;>
      simp_all [results_agree_self, GetActionResult_eq, action_map_put, RPC_OK, RPC_NOT_FOUND]

#property prop_Execute_returns_the_outcome by
  intro ac cas q o i
  simp only [prop_Execute_returns_the_outcome, Execute_eq, finish_eq]
  cases hs : (execute_start ac cas q false).2 <;> simp [results_agree_self]

#property prop_Execute_changes_no_other_action by
  intro ac cas q o other i
  simp only [prop_Execute_changes_no_other_action, Execute_eq, finish_eq]
  by_cases hd : q.action_digest = other.action_digest
  · simp [digest_equal_eq, hd]
  cases hs : (execute_start ac cas q false).2 with
  | false => simp [results_agree_self]
  | true =>
    by_cases hu : o.status = RPC_OK ∧ o.exit_code = 0 ∧ (requested cas q).do_not_cache = false <;>
      simp [hu, digest_equal_eq, hd, GetActionResult_other _ _ _ _ _ _ hd, results_agree_self]

#property prop_inputs_may_have_many_directories by decide

#property prop_WaitExecution_knows_no_operation by decide
