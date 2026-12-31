module

public import CStyle
import Std.Tactic.Do

/-! Facts about C integers, byte arrays and loops that the proofs share. -/

@[expose] public section

theorem lt_succ_u32 {i j n : UInt32} (hi : i < n) (hj : j < i + 1) : j < i ∨ j = i := by
  have h1 := UInt32.lt_iff_toNat_lt.mp hi
  have h2 := UInt32.lt_iff_toNat_lt.mp hj
  have h3 := UInt32.toNat_lt n
  rw [UInt32.toNat_add] at h2
  simp at h2
  rcases (by omega : j.toNat < i.toNat ∨ j.toNat = i.toNat) with h | h
  · exact .inl (UInt32.lt_iff_toNat_lt.mpr h)
  · exact .inr (UInt32.toNat_inj.mp h)

theorem succ_u32 {i n : UInt32} (hi : i < n) : (i + 1).toNat = i.toNat + 1 ∧ i + 1 ≤ n := by
  have h1 := UInt32.lt_iff_toNat_lt.mp hi
  have h3 := UInt32.toNat_lt n
  have h : (i + 1).toNat = i.toNat + 1 := by rw [UInt32.toNat_add]; simp; omega
  exact ⟨h, UInt32.le_iff_toNat_le.mpr (by omega)⟩

theorem succ_u64 {i n : UInt64} (hi : i < n) : (i + 1).toNat = i.toNat + 1 ∧ i + 1 ≤ n := by
  have h1 := UInt64.lt_iff_toNat_lt.mp hi
  have h3 := UInt64.toNat_lt n
  have h : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
  exact ⟨h, UInt64.le_iff_toNat_le.mpr (by omega)⟩

/-- C compares bytes as `int`s, which says the same. -/
theorem byte_cast_inj {a b : UInt8} (h : (CStyle.CCast.cast a : Int32) = CStyle.CCast.cast b) :
    a = b := by
  have key : ∀ x : Fin 256, (CStyle.CCast.cast (UInt8.ofNat x.val) : Int32).toInt = x.val := by
    decide +kernel
  have ha := key ⟨a.toNat, UInt8.toNat_lt a⟩
  have hb := key ⟨b.toNat, UInt8.toNat_lt b⟩
  simp only [UInt8.ofNat_toNat] at ha hb
  rw [h, hb] at ha
  exact UInt8.toNat_inj.mp (by omega)

theorem bytes_get_modify (a : ByteArray) (i j : Nat) (f : UInt8 → UInt8) (hj : j < a.size) :
    CArray.get (CArray.modify a i f) j = if i = j then f (CArray.get a j) else CArray.get a j := by
  have hd (b : ByteArray) (k : Nat) : b.get! k = b.data[k]! := by cases b; rfl
  have hs : (a.set! i (f (a.get! i))).data = a.data.set! i (f (a.get! i)) := by cases a; rfl
  have hj' : j < a.data.size := hj
  show (a.set! i (f (a.get! i))).get! j = if i = j then f (a.get! j) else a.get! j
  rw [hd, hs, Array.set!_eq_setIfInBounds, getElem!_pos _ j (by simpa using hj'),
    Array.getElem_setIfInBounds hj']
  split
  · next h => subst h; rfl
  · rw [hd, getElem!_pos _ j hj']

theorem bytes_size_modify (a : ByteArray) (i : Nat) (f : UInt8 → UInt8) :
    (CArray.modify a i f : ByteArray).size = a.size := ByteArray.size_set! ..

theorem bytes_ext (a b : ByteArray) (hs : a.size = b.size)
    (h : ∀ i, i < a.size → CArray.get a i = CArray.get b i) : a = b := by
  have hd (b : ByteArray) (k : Nat) : CArray.get b k = b.data[k]! := by cases b; rfl
  refine ByteArray.ext (Array.ext hs fun i h1 h2 => ?_)
  have := h i h1
  rwa [hd, hd, getElem!_pos _ i h1, getElem!_pos _ i h2] at this

theorem bytes_size_zeros (n : Nat) : (CHeapArray.zeros n : ByteArray).size = n := by
  show (Array.replicate n (0 : UInt8)).size = n
  simp

theorem lt_succ_u64 {i j n : UInt64} (hi : i < n) (hj : j < i + 1) : j < i ∨ j = i := by
  have h1 := UInt64.lt_iff_toNat_lt.mp hj
  rw [(succ_u64 hi).1] at h1
  rcases (by omega : j.toNat < i.toNat ∨ j.toNat = i.toNat) with h | h
  · exact .inl (UInt64.lt_iff_toNat_lt.mpr h)
  · exact .inr (UInt64.toNat_inj.mp h)

/-! ## Loops that search -/

/-- One round of a loop in C that returns `stop` at the first `i < n` that passes. The state is what it returned, all
else that the loop refers to, and `i`. -/
def searching {α : Type} (n : uint32_t) (p : α → uint32_t → Bool) (stop : Bool)
    (_ : Unit) (s : Option Bool × α × uint32_t) : Id (ForInStep (Option Bool × α × uint32_t)) :=
  if s.2.2 < n then
    if p s.2.1 s.2.2 = true then pure (.done (some stop, s.2.1, s.2.2)) else pure (.yield (none, s.2.1, s.2.2 + 1))
  else pure (.done (none, s.2.1, s.2.2))

open Std.Do in
-- `mvcgen` is being renamed `vcgen`, which is still experimental.
set_option linter.deprecated.syntax false in
/-- What such a loop finds, if `!stop` is returned after it. -/
theorem search_loop {α : Type} (a : α) (n : uint32_t) (p : α → uint32_t → Bool) (stop : Bool)
    {step : Unit → Option Bool × α × uint32_t → Id (ForInStep (Option Bool × α × uint32_t))}
    {after : Option Bool × α × uint32_t → Id Bool} (hstep : ∀ s, step () s = searching n p stop () s)
    (hafter : ∀ s, after s = pure (s.1.getD !stop)) :
    (forIn Lean.Loop.mk (none, a, (0 : uint32_t)) step >>= after).run = (stop == decide (∃ i : uint32_t, i < n ∧ p a i = true)) := by
  obtain rfl : step = searching n p stop := funext fun _ => funext hstep
  obtain rfl : after = fun s => pure (s.1.getD !stop) := funext hafter
  clear hstep hafter
  generalize h : Id.run _ = r
  apply Id.of_wp_run_eq h
  mvcgen [searching]
  invariants
  | inv1 => fun s => ULift.up (n.toNat - s.2.2.toNat)
  | inv2 => ⇓ r => match r with
    | .inl s => ⌜s.1 = none ∧ s.2.1 = a ∧ ∀ i : uint32_t, i < s.2.2 → p a i = false⌝
    | .inr s => ⌜(s.1 = some stop ∧ ∃ i : uint32_t, i < n ∧ p a i = true) ∨
        (s.1 = none ∧ ∀ i : uint32_t, i < n → p a i = false)⌝
  all_goals (try simp only [WhileVariant.eval] at *)
  case vc1 =>
    rename_i s _ hi hp hinv
    exact .inl ⟨trivial, s.2.2, hi, hinv.2.2.1 ▸ hp⟩
  case vc2 =>
    rename_i s _ hi hp hinv
    obtain ⟨hs, -⟩ := succ_u32 hi
    have := UInt32.lt_iff_toNat_lt.mp hi
    refine ⟨_, rfl, ?_, trivial, hinv.2.2.1, fun j hj => ?_⟩
    · have := hinv.1
      simp [hs] at this ⊢
      omega
    · rcases lt_succ_u32 hi hj with h | rfl
      · exact hinv.2.2.2 j h
      · simpa [hinv.2.2.1] using hp
  case vc3 =>
    rename_i hi hinv
    exact .inr ⟨trivial, fun j hj => hinv.2.2.2 j (UInt32.lt_of_lt_of_le hj (UInt32.not_lt.mp hi))⟩
  case vc4 => exact ⟨trivial, trivial, fun j hj => absurd hj (by simp)⟩
  case vc5 =>
    rename_i hinv
    rcases hinv with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1]
    · simp [h2]
    · have h3 : ¬ ∃ i : uint32_t, i < n ∧ p a i = true := fun ⟨i, hi, h⟩ => by simp [h2 i hi] at h
      rw [decide_eq_false h3]; cases stop <;> rfl
