module

public import CStyle
public import reapi.Execution.Helpers
import model.service.ActionCache.Proofs
import model.service.Cas.Proofs
import Std.Tactic.Do

/-! Proves the properties of `reapi.Execution.Helpers`, and that they say enough. The build checks these
proofs: review the properties. -/

open CStyle.Ext.Api Std.Do
-- `mvcgen` is being renamed `vcgen`, which is still experimental.
set_option linter.deprecated.syntax false

public section

#property prop_cas_has_says_if_it_can_be_read by
  intro cas d
  simp [prop_cas_has_says_if_it_can_be_read, read_whole_ok]

/-- One step down from a directory, to its `p`th one. -/
@[expose] def stepDown (cas : blob_map) (p : uint32_t) (d : Digest) : Option Digest :=
  if cas_has cas d = true ∧ p < (directory_of (read_whole cas d default).2).n_directories then
    some (directory_of (read_whole cas d default).2).directories[p.toNat]!
  else none

/-- Where the first `k` steps of a path lead. -/
@[expose] def stepsDown {S : Type} [CArray S uint32_t] (cas : blob_map) (root : Digest) (path : S) : Nat → Option Digest
  | 0 => some root
  | k + 1 => (stepsDown cas root path k).bind (stepDown cas (CArray.getU path (UInt32.ofNat k).toUSize))

theorem stepsDown_none {S : Type} [CArray S uint32_t] {cas : blob_map} {root : Digest} {path : S} {k n : Nat}
    (h : stepsDown cas root path k = none) (hn : k ≤ n) : stepsDown cas root path n = none := by
  induction n with
  | zero => rw [Nat.le_zero.mp hn] at h; exact h
  | succ n ih =>
    rcases Nat.le_succ_iff.mp hn with h1 | rfl
    · simp [stepsDown, ih h1]
    · exact h

theorem stepsDown_next {S : Type} [CArray S uint32_t] {cas : blob_map} {root d : Digest} {path : S} {k : uint32_t}
    (h : stepsDown cas root path k.toNat = some d) :
    stepsDown cas root path (k.toNat + 1) = stepDown cas (CArray.getU path k.toUSize) d := by
  simp [stepsDown, h]

theorem directory_below_eq {S : Type} [CArray S uint32_t] (cas : blob_map) (root : Digest) (path : S)
    (n : uint32_t) (d : Digest) : directory_below cas root path n d =
      match stepsDown cas root path n.toNat with
      | none => (false, d)
      | some x => (true, x) := by
  generalize h : directory_below cas root path n d = r
  apply Id.of_wp_run_eq h
  mvcgen -trivial
  case inv1 => exact fun s => ULift.up (n.toNat - s.2.2.2.toNat)
  case inv2 => exact ⇓ r => match r with
    | .inl s => ⌜s.1 = none ∧ s.2.1 = cas ∧ s.2.2.2.toNat ≤ n.toNat ∧
        stepsDown cas root path s.2.2.2.toNat = some s.2.2.1⌝
    | .inr s => ⌜(∀ x, s.1 = some x → x = (false, d) ∧ stepsDown cas root path n.toNat = none) ∧
        (s.1 = none → stepsDown cas root path n.toNat = some s.2.2.1)⌝
  all_goals simp +zetaDelta [WhileVariant.eval, UInt32.lt_iff_toNat_lt, UInt32.le_iff_toNat_le,
    read_whole_ok_iff] at *
  case vc1 =>
    rename_i hk _ _ hc hs
    refine stepsDown_none (k := _ + 1) ((stepsDown_next hs.2.2.2.2).trans ?_) hk
    simp [stepDown, ← hs.2.2.1, hc]
  case vc2 =>
    rename_i hk _ _ hc hp hs
    refine stepsDown_none (k := _ + 1) ((stepsDown_next hs.2.2.2.2).trans ?_) hk
    simp [stepDown, ← hs.2.2.1, UInt32.not_lt.mpr (UInt32.le_iff_toNat_le.mpr hp)]
  case vc3 =>
    rename_i hk _ _ hc hp hs
    have := UInt32.toNat_lt n
    rw [Nat.mod_eq_of_lt (by omega)]
    refine ⟨by omega, hs.2.2.1, by omega, (stepsDown_next hs.2.2.2.2).trans ?_⟩
    simp [stepDown, ← hs.2.2.1, hc, UInt32.lt_iff_toNat_lt.mpr hp]
  case vc5 =>
    rename_i h1 h2 _
    exact absurd h1 (Nat.not_lt.mpr h2)
  case vc6 =>
    rename_i h1 hs
    rw [Nat.le_antisymm h1 hs.2.2.2.1]
    exact hs.2.2.2.2
  case vc7 => rfl
  case vc8 =>
    rename_i r _ x hx hs
    rcases x with ⟨_ | _, x⟩
    · obtain ⟨rfl, hn⟩ := hs.1.1 x hx
      rw [hn]
    · exact absurd hx (hs.1.2 x)
  case vc9 =>
    rename_i hx hs
    rw [hs.2 hx]

theorem directory_below_next {S : Type} [CArray S uint32_t] (cas : blob_map) (root : Digest) (path : S)
    (n : uint32_t) (hn : n ≠ 4294967295) (d : Digest) : directory_below cas root path (n + 1) d =
      match directory_below cas root path n d with
      | (false, _) => (false, d)
      | (true, x) => match stepDown cas (CArray.getU path n.toUSize) x with
        | none => (false, d)
        | some y => (true, y) := by
  have h : (n + 1).toNat = n.toNat + 1 := by
    have h1 := UInt32.toNat_lt n
    have h2 : n.toNat ≠ 4294967295 := fun h => hn (UInt32.toNat_inj.mp h)
    rw [UInt32.toNat_add]
    simp
    omega
  simp only [directory_below_eq, h]
  cases hs : stepsDown cas root path n.toNat with
  | none => rw [stepsDown_none hs (Nat.le_succ _)]
  | some x => rw [stepsDown_next hs]

#property prop_directory_below_takes_every_step by
  intro cas root S _ path n before
  have h0 : directory_below cas root path 0 before = (true, root) := by simp [directory_below_eq, stepsDown]
  by_cases hn : n = 4294967295
  · simp [prop_directory_below_takes_every_step, h0, digest_equal_eq, hn]
  simp only [prop_directory_below_takes_every_step, h0, directory_below_next _ _ _ _ hn]
  have hi : directory_below cas root path n root = ((directory_below cas root path n before).1,
      if (directory_below cas root path n before).1 then (directory_below cas root path n before).2 else root) := by
    simp only [directory_below_eq]
    cases stepsDown cas root path n.toNat <;> rfl
  rw [hi]
  rcases directory_below cas root path n before with ⟨ok, x⟩
  cases ok
  · simp [digest_equal_eq, hn]
  · by_cases hx : cas_has cas x = true <;>
      by_cases hp : CArray.getU path n.toUSize < (directory_of (read_whole cas x default).2).n_directories <;>
      simp [stepDown, digest_equal_eq, read_whole_ok_iff, hx, hp, hn, UInt32.not_le.mpr, UInt32.not_lt.mp]

#pins directory_below from prop_directory_below_takes_every_step by
  intro g h cas root path n d
  have g0 d : g cas root path 0 d = (true, root) := by
    have h := h cas root path 0 d
    rcases hg : g cas root path 0 d with ⟨ok, x⟩
    cases ok <;> by_cases hx : x = root <;>
      simp [hg, digest_equal_eq, hx] at h ⊢
  have f0 d : directory_below cas root path 0 d = (true, root) := by simp [directory_below_eq, stepsDown]
  generalize hk : n.toNat = k
  induction k generalizing n d with
  | zero => rw [show n = 0 from UInt32.toNat_inj.mp hk, g0, f0]
  | succ k ih =>
    have hn := UInt32.toNat_lt n
    obtain ⟨m, rfl, hm, hm'⟩ : ∃ m : UInt32, n = m + 1 ∧ m.toNat = k ∧ m ≠ 4294967295 := by
      have hk' : (UInt32.ofNat k).toNat = k := by simp; omega
      refine ⟨UInt32.ofNat k, UInt32.toNat_inj.mp ?_, hk', fun h => ?_⟩
      · rw [UInt32.toNat_add, hk', hk]; simp; omega
      · rw [h] at hk'; simp at hk'; omega
    have h1 := h cas root path m d
    have h2 := prop_directory_below_takes_every_step.holds cas root path m d
    simp only [prop_directory_below_takes_every_step, g0, f0, ih m root hm] at h1 h2
    clear h ih g0 f0
    simp [digest_equal_eq, read_whole_ok_iff, hm'] at h1 h2
    generalize directory_below cas root path m root = p at h1 h2
    generalize g cas root path (m + 1) d = a at h1 ⊢
    generalize directory_below cas root path (m + 1) d = b at h2 ⊢
    by_cases hp : p.1 = false
    · simp [hp] at h1 h2
      exact Prod.ext (h1.1.trans h2.1.symm) (h1.2.trans h2.2.symm)
    by_cases hx : cas_has cas p.2 = false
    · simp [hp, hx] at h1 h2
      exact Prod.ext (h1.1.trans h2.1.symm) (h1.2.trans h2.2.symm)
    by_cases hd : (directory_of (read_whole cas p.2 default).2).n_directories ≤ path[m.toNat]!
    · simp [hp, hx, hd] at h1 h2
      exact Prod.ext (h1.1.trans h2.1.symm) (h1.2.trans h2.2.symm)
    · simp [hp, hx, hd] at h1 h2
      exact Prod.ext (h1.1.trans h2.1.symm) (h1.2.trans h2.2.symm)
