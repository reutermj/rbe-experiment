module

public import CStyle
public import model.service.Cas.History
import Std.Tactic.Do

/-! Proof helpers: lemmas about the CAS that the properties' proofs use. Nobody reviewing the model
or its properties has to read them: the build checks them. -/

open Std.Do
-- `mvcgen` is being renamed `vcgen`; Lean v4.36's `vcgen` is still experimental.
set_option linter.deprecated.syntax false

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

theorem digest_equal_iff (a b : digest) : digest_equal a b = true ↔ a = b := by
  generalize h : digest_equal a b = r
  apply Id.of_wp_run_eq h
  mvcgen
  invariants
  | inv1 => fun s => ULift.up (32 - s.2.toNat)
  | inv2 => ⇓ r => match r with
    | .inl s => ⌜s.1 = none ∧ ∀ j : UInt32, j < s.2 → j < 32 →
        a.hash.bytes[j.toNat]! = b.hash.bytes[j.toNat]!⌝
    | .inr s => ⌜(s.1 = some false ∧ a ≠ b) ∨ (s.1 = none ∧ ∀ j : UInt32, j < 32 →
        a.hash.bytes[j.toNat]! = b.hash.bytes[j.toNat]!)⌝
  all_goals (try simp only [WhileVariant.eval] at *)
  case vc1 =>
    rename_i b _ i _ hi _ hne hinv
    refine .inl ⟨trivial, fun hab => ?_⟩
    simp [hab] at hne
  case vc2 =>
    rename_i s _ i _ hi _ heq hinv
    simp +zetaDelta only [CStyle.CIndex.toNat_uint32, decide_eq_true_eq] at hi heq
    have hi' := UInt32.lt_iff_toNat_lt.mp hi
    simp at hi'
    have hsum : (s.2 + 1).toNat = s.2.toNat + 1 := by rw [UInt32.toNat_add]; simp; omega
    refine ⟨_, rfl, ?_, trivial, fun j hj hj8 => ?_⟩
    · have := hinv.1
      simp +zetaDelta [hsum] at this ⊢
      omega
    · rcases lt_succ_u32 hi hj with h | h
      · exact hinv.2.2 j h hj8
      · subst h
        simpa [hi'] using heq
  case vc5 =>
    rename_i hge hinv
    refine .inr ⟨trivial, fun j hj => hinv.2.2 j ?_ hj⟩
    simp +zetaDelta only [decide_eq_true_eq, UInt32.not_lt] at hge
    exact UInt32.lt_of_lt_of_le hj hge
  case vc6 => exact ⟨trivial, fun j hj => absurd hj (by simp)⟩
  case vc7 =>
    rename_i x hx hinv
    rcases hinv with ⟨h1, h2⟩ | ⟨h1, -⟩
    · rw [h1] at hx
      simp [← Option.some.inj hx, h2]
    · simp [h1] at hx
  case vc8 =>
    rename_i hx hinv
    rcases hinv with ⟨h1, -⟩ | ⟨-, h2⟩
    · simp [h1] at hx
    · refine ⟨fun h => ?_, fun h => by simp [h]⟩
      refine digest.ext _ _ (sha256_hash.ext _ _ (Array.ext (by simp) fun k hk _ => ?_)) (by simpa using h)
      simp at hk
      have := h2 k.toUInt32 (by simp [UInt32.lt_iff_toNat_lt]; omega)
      have hkk : k.toUInt32.toNat = k := by simp; omega
      rw [hkk] at this
      simpa [getElem!_pos, hk] using this

theorem digest_equal_eq (a b : digest) : digest_equal a b = decide (a = b) := by
  rw [Bool.eq_iff_iff, digest_equal_iff, decide_eq_true_iff]

theorem digest_matches_eq (d : digest) (b : blob) :
    digest_matches d b = decide (d = digest_of b) := by
  simp [digest_matches, digest_equal_eq]

/-! What each call does, in terms of the map. -/

theorem cas_update_eq (cas : blob_map) (d : digest) (b : blob) :
    cas_update cas d b = if d = digest_of b then (RPC_OK, blob_map_put cas d b)
      else (RPC_INVALID_ARGUMENT, cas) := by
  by_cases h : d = digest_of b
  · simp only [cas_update, digest_matches_eq, h]
    simp
  · simp [cas_update, digest_matches_eq, h]

theorem cas_read_eq (cas : blob_map) (d : digest) (out : blob) :
    cas_read cas d out = if d = digest_of empty_blob then (RPC_OK, empty_blob)
      else match cas.find d with
        | some b => (RPC_OK, b)
        | none => (RPC_NOT_FOUND, out) := by
  by_cases h : d = digest_of empty_blob
  · simp [cas_read, digest_matches_eq, ← h]
  · cases hf : cas.find d <;>
      simp [cas_read, digest_matches_eq, h, blob_map_has, blob_map_get, hf]

theorem cas_is_missing_eq (cas : blob_map) (d : digest) :
    cas_is_missing cas d = (decide (d ≠ digest_of empty_blob) && (cas.find d).isNone) := by
  by_cases h : d = digest_of empty_blob
  · simp [cas_is_missing, digest_matches_eq, ← h]
  · cases hf : cas.find d <;> simp [cas_is_missing, digest_matches_eq, h, blob_map_has, hf]

/-- The store after one event. -/
def cas_step (cas : blob_map) (e : cas_event) : blob_map :=
  if e.kind == CAS_UPDATE then (cas_update cas e.d e.b).2 else (cas_evict cas e.d).2

/-- The store after the first `k` events. -/
def cas_after {S : Type} [CArray S cas_event] (cas : blob_map) (events : S) : Nat → blob_map
  | 0 => cas
  | k + 1 => cas_step (cas_after cas events k) (CArray.getU events (UInt32.toUSize (.ofNat k)))

theorem cas_run_eq {S : Type} [CArray S cas_event] (cas : blob_map) (events : S) (n : uint32_t) :
    (cas_run cas events n).2 = cas_after cas events n.toNat := by
  generalize h : cas_run cas events n = r
  apply Id.of_wp_run_eq h
  mvcgen
  invariants
  | inv1 => fun s => ULift.up (n.toNat - s.2.2.toNat)
  | inv2 => ⇓ r => match r with
    | .inl s => ⌜s.1 = cas_after cas events s.2.2.toNat ∧ s.2.1 = events ∧ s.2.2 ≤ n⌝
    | .inr s => ⌜s.1 = cas_after cas events n.toNat⌝
  all_goals (try simp only [WhileVariant.eval] at *)
  case vc1 | vc2 =>
    rename_i s _ _ _ _ i hi _ _ _ hk hinv
    simp +zetaDelta only [decide_eq_true_eq] at hi hk
    obtain ⟨hsum, hle⟩ := succ_u32 hi
    have hi' := UInt32.lt_iff_toNat_lt.mp hi
    refine ⟨_, rfl, ?_, ?_, hinv.2.2.1, hle⟩
    · have := hinv.1
      simp +zetaDelta [hsum] at this ⊢
      omega
    · rw [hinv.2.2.1] at hk
      simp +zetaDelta [hsum, cas_after, hinv.2.1, hinv.2.2.1, cas_step, hk]
  case vc5 =>
    rename_i s _ _ _ _ i hge hinv
    simp +zetaDelta only [decide_eq_true_eq, UInt32.not_lt] at hge
    rw [← UInt32.le_antisymm hinv.2.2.2 hge]
    exact hinv.2.1
  case vc6 => exact ⟨rfl, trivial, by simp [UInt32.le_iff_toNat_le]⟩

/-- What holds of a store, and is kept by each event, holds after any history. -/
theorem cas_run_induct {S : Type} [CArray S cas_event] (P : blob_map → Prop) (cas : blob_map)
    (events : S) (n : uint32_t) (h0 : P cas)
    (hstep : ∀ s, ∀ i : uint32_t, i < n → P s →
      P (cas_step s (CArray.getU events (UInt32.toUSize i)))) :
    P (cas_run cas events n).2 := by
  rw [cas_run_eq]
  suffices h : ∀ k, k ≤ n.toNat → P (cas_after cas events k) from h _ (Nat.le_refl _)
  intro k hk
  induction k with
  | zero => exact h0
  | succ k ih =>
    have := UInt32.toNat_lt n
    refine hstep _ _ (UInt32.lt_iff_toNat_lt.mpr ?_) (ih (by omega))
    rw [UInt32.toNat_ofNat_of_lt' (by have : UInt32.size = 4294967296 := rfl; omega)]
    omega

theorem cas_events_touch_eq_false {S : Type} [CArray S cas_event] (events : S) (n : uint32_t)
    (d : digest) : cas_events_touch events n d = false →
      ∀ i : uint32_t, i < n → (CArray.getU events (UInt32.toUSize i)).d ≠ d := by
  generalize h : cas_events_touch events n d = r
  apply Id.of_wp_run_eq h
  mvcgen
  invariants
  | inv1 => fun s => ULift.up (n.toNat - s.2.2.toNat)
  | inv2 => ⇓ r => match r with
    | .inl s => ⌜s.1 = none ∧ s.2.1 = events ∧
        ∀ i : uint32_t, i < s.2.2 → (CArray.getU events (UInt32.toUSize i)).d ≠ d⌝
    | .inr s => ⌜s.1 = some true ∨ (s.1 = none ∧
        ∀ i : uint32_t, i < n → (CArray.getU events (UInt32.toUSize i)).d ≠ d)⌝
  all_goals (try simp only [WhileVariant.eval] at *)
  case vc1 => exact .inl trivial
  case vc2 =>
    rename_i s _ _ _ i hi _ _ _ hne hinv
    simp +zetaDelta only [decide_eq_true_eq] at hi
    have hi' := UInt32.lt_iff_toNat_lt.mp hi
    have hn := UInt32.toNat_lt n
    have hsum : (s.2.2 + 1).toNat = s.2.2.toNat + 1 := by rw [UInt32.toNat_add]; simp; omega
    refine ⟨_, rfl, ?_, trivial, hinv.2.2.1, fun j hj => ?_⟩
    · have := hinv.1
      simp +zetaDelta [hsum] at this ⊢
      omega
    · rcases lt_succ_u32 hi hj with h | h
      · exact hinv.2.2.2 j h
      · subst h
        rw [← hinv.2.2.1]
        simpa +zetaDelta [digest_equal_eq] using hne
  case vc5 =>
    rename_i hge hinv
    refine .inr ⟨trivial, fun j hj => hinv.2.2.2 j ?_⟩
    simp +zetaDelta only [decide_eq_true_eq, UInt32.not_lt] at hge
    exact UInt32.lt_of_lt_of_le hj hge
  case vc6 => exact ⟨trivial, trivial, fun j hj => absurd hj (by simp)⟩
  case vc7 =>
    rename_i x hx hinv
    rcases hinv with h1 | ⟨h1, -⟩ <;> rw [h1] at hx <;> simp at hx
    simp [hx]
  case vc8 =>
    rename_i hx hinv
    rcases hinv with h1 | ⟨-, h2⟩
    · simp [h1] at hx
    · exact h2

/-! What holds of the store after any history. -/

/-- Every blob a store holds matches its digest. -/
def cas_matches (cas : blob_map) : Prop := ∀ d b, cas.find d = some b → d = digest_of b

theorem cas_step_matches (cas : blob_map) (e : cas_event) (h : cas_matches cas) :
    cas_matches (cas_step cas e) := by
  intro d b hb
  unfold cas_step at hb
  split at hb
  · rw [cas_update_eq] at hb
    split at hb
    · rename_i he
      simp only [blob_map_put] at hb
      split at hb
      · rename_i hd
        rw [hd, he, ← Option.some.inj hb]
      · exact h d b hb
    · exact h d b hb
  · simp only [cas_evict, blob_map_remove, Id.run_pure] at hb
    split at hb
    · simp at hb
    · exact h d b hb

theorem cas_step_find (cas : blob_map) (e : cas_event) (d : digest) (h : e.d ≠ d) :
    (cas_step cas e).find d = cas.find d := by
  have h' : d ≠ e.d := fun h' => h h'.symm
  unfold cas_step
  split
  · rw [cas_update_eq]
    split <;> simp [blob_map_put, h']
  · simp [cas_evict, blob_map_remove, h']

theorem cas_run_new_matches {S : Type} [CArray S cas_event] (events : S) (n : uint32_t) :
    cas_matches (cas_run cas_new events n).2 :=
  cas_run_induct _ _ _ _ (fun d b h => by simp [cas_new, blob_map_empty, default] at h)
    fun s _ _ hs => cas_step_matches s _ hs

theorem cas_run_find {S : Type} [CArray S cas_event] (cas : blob_map) (events : S) (n : uint32_t)
    (d : digest) (h : cas_events_touch events n d = false) :
    (cas_run cas events n).2.find d = cas.find d :=
  cas_run_induct (fun s => s.find d = cas.find d) _ _ _ rfl fun s i hi hs => by
    rw [cas_step_find _ _ _ (cas_events_touch_eq_false events n d h i hi), hs]

/-! Comparing blobs. -/

theorem blob_equal_of (a b : blob) (hs : a.size = b.size)
    (hd : ∀ i : UInt64, i < a.size → CArray.get a.data i.toNat = CArray.get b.data i.toNat) :
    blob_equal a b = true := by
  generalize h : blob_equal a b = r
  apply Id.of_wp_run_eq h
  mvcgen
  invariants
  | inv1 => fun s => ULift.up (a.size.toNat - s.2.toNat)
  | inv2 => ⇓ r => match r with
    | .inl s => ⌜s.1 = none⌝
    | .inr s => ⌜s.1 = none⌝
  all_goals (try simp only [WhileVariant.eval] at *)
  case vc1 => simp_all
  case vc2 =>
    rename_i i _ hi _ hne _
    simp +zetaDelta only [decide_eq_true_eq] at hi hne
    exact absurd (hd _ hi) (by simpa using hne)
  case vc3 =>
    rename_i s _ i _ hi _ _ hinv
    simp +zetaDelta only [decide_eq_true_eq] at hi
    have hi' := UInt64.lt_iff_toNat_lt.mp hi
    have hn := UInt64.toNat_lt a.size
    have hsum : (s.2 + 1).toNat = s.2.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
    refine ⟨_, rfl, ?_⟩
    have := hinv.1
    simp +zetaDelta [hsum] at this ⊢
    omega
  case vc8 => simp_all

theorem blob_equal_self (b : blob) : blob_equal b b = true :=
  blob_equal_of b b rfl fun _ _ => rfl

theorem empty_blob_size : empty_blob.size = 0 := rfl

/-- A blob with the empty blob's digest is empty, since a digest holds the size. -/
theorem blob_equal_empty (b : blob) (h : digest_of b = digest_of empty_blob) :
    blob_equal empty_blob b = true := by
  have h' : b.size.toInt64 = empty_blob.size.toInt64 := by
    simpa [digest_of, CStyle.CCast.cast] using congrArg digest.size_bytes h
  have hs : b.size = empty_blob.size := by simpa using congrArg Int64.toUInt64 h'
  refine blob_equal_of _ _ hs.symm fun i hi => ?_
  simp [empty_blob_size] at hi
