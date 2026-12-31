module

public import CStyle
public import reapi.Execution
import reapi.ActionCache.Proofs
public import model.service.Execution.Proofs
import model.service.ActionCache.Proofs
import model.service.Cas.Proofs
import Std.Tactic.Do

/-! Proves the properties of `reapi.Execution`. The build checks these proofs: review the properties. -/

open CStyle.Ext.Api Std.Do
-- `mvcgen` is being renamed `vcgen`, which is still experimental.
set_option linter.deprecated.syntax false

public section

#property prop_Execute_runs_only_what_is_there by
  intro ac cas q o
  have h := (started ac cas q).runs
  simp only [prop_Execute_runs_only_what_is_there, Execute_eq]
  cases hs : (execute_start ac cas q false).2 with
  | false => simp
  | true =>
    obtain ⟨h1, h2, h3, -⟩ := h hs
    have h1 := (read_whole_ok_iff cas q.action_digest default).mpr h1
    simp only [requested] at h2 h3
    simp [h1, h2, h3]

/-- What holds of the root, and of the directories in one it holds of, holds of each one below. -/
theorem directory_below_holds {S : Type} [CArray S uint32_t] (cas : blob_map) (Q : Digest → Prop)
    (root d : Digest) (path : S) (n : uint32_t) (hr : Q root) (hq : ∀ d, Q d → Usable cas Q d) :
    (directory_below cas root path n d).1 = true → Q (directory_below cas root path n d).2 := by
  generalize h : directory_below cas root path n d = r
  apply Id.of_wp_run_eq h
  mvcgen -trivial
  case inv1 => exact fun s => ULift.up (n.toNat - s.2.2.2.toNat)
  case inv2 => exact ⇓ r => match r with
    | .inl s => ⌜s.1 = none ∧ s.2.1 = cas ∧ Q s.2.2.1⌝
    | .inr s => ⌜(∀ x, s.1 = some x → x.1 = false) ∧ (s.1 = none → Q s.2.2.1)⌝
  all_goals simp +zetaDelta [WhileVariant.eval, UInt32.lt_iff_toNat_lt, UInt32.le_iff_toNat_le,
    read_whole_ok_iff] at *
  all_goals grind [Usable, directoryAt, UInt32.toNat_lt]

#property prop_Execute_runs_only_with_all_inputs by
  intro ac cas q o _ _ path n i
  have h := (started ac cas q).runs
  simp only [prop_Execute_runs_only_with_all_inputs, Execute_eq]
  cases hs : (execute_start ac cas q false).2 with
  | false => simp
  | true =>
    obtain ⟨-, -, -, h4⟩ := h hs
    have hr : ∃ n, Tree cas _ n := ⟨_, ((inputs_check_found cas _ default 0).2.1 h4).1⟩
    have hq (d : Digest) : (∃ n, Tree cas d n) → Usable cas (fun d => ∃ n, Tree cas d n) d := by
      rintro ⟨_, ⟨f, ⟨a, b, c, -⟩, e⟩⟩
      exact ⟨a, b, c, fun j hj => ⟨_, e j hj⟩⟩
    simp only [requested] at hr
    have hb := directory_below_holds cas _ _ default path n hr hq
    generalize directory_below cas (action_of (read_whole cas q.action_digest default).2).input_root_digest
      path n default = b at hb
    cases h1 : b.1 with
    | false => simp
    | true =>
      obtain ⟨u1, u2, u3, -⟩ := hq _ (hb h1)
      have u1 := (read_whole_ok_iff cas b.2 default).mpr u1
      simp only [directoryAt] at u2 u3
      by_cases hi : i < (directory_of (read_whole cas b.2 default).2).n_files
      · have := u3 i.toNat (UInt32.lt_iff_toNat_lt.mp hi)
        simp [u1, u2, this, hi]
      · simp [u1, u2, UInt32.not_lt.mp hi]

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
  intro ac cas q o other i
  simp only [prop_Execute_leaves_other_actions, Execute_eq, finish_eq]
  by_cases hd : q.action_digest = other.action_digest
  · simp [digest_equal_eq, hd]
  cases hs : (execute_start ac cas q false).2 with
  | false => by_cases h : (GetActionResult ac cas other default).1 = RPC_OK <;> simp [h, results_agree_self]
  | true =>
    by_cases h : (GetActionResult ac cas other default).1 = RPC_OK <;> simp only [if_true] <;>
      by_cases hu : o.status = RPC_OK ∧ o.exit_code = 0 ∧ (requested cas q).do_not_cache = false <;>
      simp [hu, digest_equal_eq, hd, GetActionResult_other _ _ _ _ _ _ hd, h, results_agree_self]

#property prop_Execute_does_not_cache_failures by
  intro ac cas q o any i
  simp only [prop_Execute_does_not_cache_failures, Execute_eq, finish_eq]
  simp only [requested]
  by_cases h : (GetActionResult ac cas any default).1 = RPC_OK <;>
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
