module

public import CStyle
public import impl.proofs.spec.Shared
public import spec.model.wire.Protobuf
import Std.Tactic.Do

/-! Proof helpers for the wire format. Nobody reviewing its properties has to read them: the build
checks them. -/

open Std.Do CStyle.Ext.Api
-- `mvcgen` is being renamed `vcgen`; Lean v4.36's `vcgen` is still experimental.
set_option linter.deprecated.syntax false

@[expose] public section

/-- Decodes a varint of at most `k` more bytes from `p`: its value, and where it ends. -/
def varint_at (byte : Nat → UInt8) (n : Nat) : Nat → Nat → Option (Nat × Nat)
  | 0, _ => none
  | k + 1, p =>
    if n ≤ p then none
    else if k = 0 ∧ 1 < (byte p).toNat then none
    else if (byte p).toNat < 128 then some ((byte p).toNat, p + 1)
    else (varint_at byte n k (p + 1)).map fun r => ((byte p).toNat % 128 + 128 * r.1, r.2)

/-- What a decoder returns when it finds `r`. -/
def varint_result (r : Option (Nat × Nat)) (pos value : UInt64) : Bool × UInt64 × UInt64 :=
  match r with
  | none => (false, pos, value)
  | some r => (true, .ofNat r.2, .ofNat r.1)

/-- The bits a byte adds to the value. -/
theorem payload_val (b : UInt8) (i : UInt32) (hi : i.toNat < 10) (h : i = 9 → ¬1 < b.toNat) :
    ((CStyle.CCast.cast ((CStyle.CCast.cast b : Int32) &&& 127) : UInt64) <<<
      (CStyle.CCast.cast (7 * i) : UInt64)).toNat = b.toNat % 128 * 128 ^ i.toNat := by
  have key : ∀ i : Fin 10, ∀ b : Fin 256, (i.val = 9 → ¬1 < b.val) →
      ((CStyle.CCast.cast ((CStyle.CCast.cast (UInt8.ofNat b.val) : Int32) &&& 127) : UInt64) <<<
        (CStyle.CCast.cast (7 * UInt32.ofNat i.val) : UInt64)).toNat = b.val % 128 * 128 ^ i.val := by
    decide +kernel
  have := key ⟨i.toNat, hi⟩ ⟨b.toNat, UInt8.toNat_lt b⟩ fun h' => h (UInt32.toNat_inj.mp h')
  simpa using this

theorem byte_checks (b : UInt8) (i : UInt32) :
    ((i == 9 && decide (b > 1)) = true) = (i.toNat = 9 ∧ 1 < b.toNat) := by
  simp [← UInt32.toNat_inj, UInt8.lt_iff_toNat_lt]

/-- `v`, the value so far, is followed by the bits of `r`. -/
def varint_more (v i : Nat) (r : Nat × Nat) : Nat × Nat := (v + 128 ^ i * r.1, r.2)

section
variable {byte : Nat → UInt8} {n p v i : Nat} {t : Option (Nat × Nat)}

theorem varint_step (hi : i < 10)
    (ht : t = (varint_at byte n (10 - i) p).map (varint_more v i)) :
    (n ≤ p → t = none) ∧ (¬n ≤ p → i = 9 ∧ 1 < (byte p).toNat → t = none) ∧
    (¬n ≤ p → ¬(i = 9 ∧ 1 < (byte p).toNat) → (byte p).toNat < 128 →
      t = some (v + (byte p).toNat % 128 * 128 ^ i, p + 1)) ∧
    (¬n ≤ p → ¬(i = 9 ∧ 1 < (byte p).toNat) → ¬(byte p).toNat < 128 → i < 9 ∧
      t = (varint_at byte n (10 - (i + 1)) (p + 1)).map
        (varint_more (v + (byte p).toNat % 128 * 128 ^ i) (i + 1))) := by
  obtain ⟨k, hk⟩ : ∃ k, 10 - i = k + 1 := ⟨9 - i, by omega⟩
  have hk' : 10 - (i + 1) = k := by omega
  have h9 : k = 0 ↔ i = 9 := by omega
  rw [hk, varint_at] at ht
  rw [hk', show (i = 9) = (k = 0) from propext h9.symm]
  refine ⟨fun h => by simp [ht, h], fun h h1 => by simp [ht, h, h1], fun h h1 h2 => ?_,
    fun h h1 h2 => ⟨by omega, ?_⟩⟩
  · rw [ht, ite_eq_right h, ite_eq_right h1, ite_eq_left h2]
    simp [varint_more, Nat.mod_eq_of_lt h2, Nat.mul_comm]
  · rw [ht, ite_eq_right h, ite_eq_right h1, ite_eq_right h2, Option.map_map]
    congr 1
    funext r
    simp only [Function.comp, varint_more, Nat.pow_succ, Nat.mul_add, Prod.mk.injEq, and_true]
    rw [Nat.add_assoc, Nat.mul_comm (128 ^ i) (_ % 128), Nat.mul_assoc (128 ^ i)]

theorem value_bound (b : Nat) (hv : v < 128 ^ i) :
    v + b % 128 * 128 ^ i < 128 ^ (i + 1) := by
  have h : b % 128 ≤ 127 := by omega
  have := Nat.mul_le_mul_right (128 ^ i) h
  rw [Nat.pow_succ]
  omega

/-- Adding a byte to the value does not overflow. -/
theorem value_fits {b : Nat} (hi : i < 10) (hv : v < 128 ^ i) (h : ¬(i = 9 ∧ 1 < b)) :
    v + b % 128 * 128 ^ i < 2 ^ 64 := by
  by_cases h9 : i = 9
  · subst h9
    have h1 : b % 128 ≤ 1 := by omega
    have := Nat.mul_le_mul_right (128 ^ 9) h1
    omega
  · have h1 := value_bound b hv
    have h2 : 128 ^ (i + 1) ≤ 128 ^ 9 := Nat.pow_le_pow_right (by omega) (by omega)
    omega

theorem value_step (v : UInt64) (b : UInt8) (i : UInt32) (hi : i.toNat < 10)
    (hb : ¬(i.toNat = 9 ∧ 1 < b.toNat)) (hf : v.toNat + b.toNat % 128 * 128 ^ i.toNat < 2 ^ 64) :
    (v + (CStyle.CCast.cast ((CStyle.CCast.cast b : Int32) &&& 127) : UInt64) <<<
      (CStyle.CCast.cast (7 * i) : UInt64)).toNat = v.toNat + b.toNat % 128 * 128 ^ i.toNat := by
  rw [UInt64.toNat_add, payload_val b i hi fun h h1 => hb ⟨by rw [h]; rfl, h1⟩]
  exact Nat.mod_eq_of_lt hf

end

theorem varint_decode_eq {S : Type} [CArray S UInt8] (data : S) (n pos value : UInt64) :
    varint_decode data n pos value =
      varint_result (varint_at (CArray.get data) n.toNat 10 pos.toNat) pos value := by
  generalize h : varint_decode data n pos value = r
  generalize ht : varint_at (CArray.get data) n.toNat 10 pos.toNat = t
  apply Id.of_wp_run_eq h
  mvcgen
  invariants
  | inv1 => fun s => ULift.up (10 - s.2.2.2.2.2.toNat)
  | inv2 => ⇓ r => match r with
    | .inl s => ⌜s.1 = none ∧ s.2.1 = pos ∧ s.2.2.1 = value ∧ s.2.2.2.2.2.toNat ≤ 10 ∧
        s.2.2.2.2.1.toNat < 128 ^ s.2.2.2.2.2.toNat ∧
        t = (varint_at (CArray.get data) n.toNat (10 - s.2.2.2.2.2.toNat) s.2.2.2.1.toNat).map
          (varint_more s.2.2.2.2.1.toNat s.2.2.2.2.2.toNat)⌝
    | .inr s => ⌜s.1 = some (varint_result t pos value) ∨
        (s.1 = none ∧ s.2.1 = pos ∧ s.2.2.1 = value ∧ t = none)⌝
  all_goals (try simp only [WhileVariant.eval] at *)
  case vc8 =>
    refine ⟨trivial, trivial, trivial, by simp, by simp, ?_⟩
    have : varint_more 0 0 = id := by funext r; simp [varint_more]
    simp [← ht, this]
  case vc9 => simp_all
  case vc10 =>
    rename_i hn hinv
    rcases hinv with h | h
    · simp [h] at hn
    · simp +zetaDelta [h, varint_result]
  case vc7 =>
    rename_i hi hinv
    simp +zetaDelta only [decide_eq_true_eq, VARINT_MAX_SIZE, UInt32.lt_iff_toNat_lt] at hi
    obtain ⟨-, -, h1, h2, hle, -, h⟩ := hinv
    have h10 : 10 - (_ : UInt32).toNat = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_not_lt hi)
    refine .inr ⟨trivial, h1, h2, ?_⟩
    rw [h, h10]
    rfl
  case vc1 =>
    rename_i s _ _ _ _ _ _ _ _ _ _ hi _ _ hp hinv
    simp +zetaDelta only [decide_eq_true_eq, VARINT_MAX_SIZE, UInt32.lt_iff_toNat_lt] at hi
    obtain ⟨hm, -, h1, h2, -, hv, h⟩ := hinv
    obtain ⟨c1, c2, c3, c4⟩ := varint_step (i := s.2.2.2.2.2.toNat) hi h
    simp +zetaDelta only [ge_iff_le, decide_eq_true_eq, UInt64.le_iff_toNat_le] at hp
    exact .inl (by simp +zetaDelta [c1 hp, h1, h2, varint_result])
  case vc2 =>
    rename_i s _ _ _ _ _ _ _ _ _ _ hi _ _ hp b hb hinv
    simp +zetaDelta only [decide_eq_true_eq, VARINT_MAX_SIZE, UInt32.lt_iff_toNat_lt] at hi
    obtain ⟨hm, -, h1, h2, -, hv, h⟩ := hinv
    obtain ⟨c1, c2, c3, c4⟩ := varint_step (i := s.2.2.2.2.2.toNat) hi h
    simp +zetaDelta only [ge_iff_le, decide_eq_true_eq, UInt64.le_iff_toNat_le] at hp
    simp +zetaDelta only [byte_checks] at hb
    exact .inl (by simp +zetaDelta [c2 hp hb, h1, h2, varint_result])
  case vc3 =>
    rename_i s _ _ _ _ _ _ _ _ _ _ hi _ _ hp b hb v' p' hl hinv
    simp +zetaDelta only [decide_eq_true_eq, VARINT_MAX_SIZE, UInt32.lt_iff_toNat_lt] at hi
    obtain ⟨hm, -, h1, h2, -, hv, h⟩ := hinv
    obtain ⟨c1, c2, c3, c4⟩ := varint_step (i := s.2.2.2.2.2.toNat) hi h
    simp +zetaDelta only [ge_iff_le, decide_eq_true_eq, UInt64.le_iff_toNat_le] at hp
    simp +zetaDelta only [byte_checks] at hb
    simp +zetaDelta only [decide_eq_true_eq, UInt8.lt_iff_toNat_lt] at hl
    have hf := value_fits hi hv hb
    rw [c3 hp hb hl]
    refine .inl ?_
    have hv' := value_step _ _ _ hi hb hf
    have hp' := (succ_u64 (UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_not_le hp))).1
    refine congrArg some (Prod.ext rfl (Prod.ext ?_ ?_))
    · exact (UInt64.ofNat_toNat.symm.trans (congrArg UInt64.ofNat hp'))
    · exact (UInt64.ofNat_toNat.symm.trans (congrArg UInt64.ofNat hv'))
  case vc4 =>
    rename_i s _ _ _ _ _ _ _ _ _ _ hi _ _ hp b hb v' p' hl hinv
    simp +zetaDelta only [decide_eq_true_eq, VARINT_MAX_SIZE, UInt32.lt_iff_toNat_lt] at hi
    obtain ⟨hm, -, h1, h2, -, hv, h⟩ := hinv
    obtain ⟨c1, c2, c3, c4⟩ := varint_step (i := s.2.2.2.2.2.toNat) hi h
    simp +zetaDelta only [ge_iff_le, decide_eq_true_eq, UInt64.le_iff_toNat_le] at hp
    simp +zetaDelta only [byte_checks] at hb
    simp +zetaDelta only [decide_eq_true_eq, UInt8.lt_iff_toNat_lt] at hl
    have hf := value_fits hi hv hb
    obtain ⟨h9, c4⟩ := c4 hp hb hl
    have hv' := value_step _ _ _ hi hb hf
    have hp' := (succ_u64 (UInt64.lt_iff_toNat_lt.mpr (Nat.lt_of_not_le hp))).1
    have hi' := (succ_u32 (n := 10) (UInt32.lt_iff_toNat_lt.mpr hi)).1
    have hvb := value_bound (CArray.get data (CStyle.CIndex.toNat s.2.2.2.1)).toNat hv
    refine ⟨_, rfl, ?_, trivial, h1, h2, ?_, ?_, ?_⟩
    · simp +zetaDelta only [hi'] at hm ⊢
      simp at hm
      omega
    · simp +zetaDelta only [hi']
      omega
    · rw [hi']
      exact hv'.symm ▸ hvb
    · rw [c4]
      rw [hi']
      exact congr (congrArg _ (congrArg (varint_more · _) hv'.symm))
        (congrArg (varint_at _ _ _) hp'.symm)

/-! Encoding. -/

/-- The bytes of a varint. -/
def varint_bytes (v : Nat) : List UInt8 :=
  if v < 128 then [.ofNat v] else .ofNat (v % 128 + 128) :: varint_bytes (v / 128)
termination_by v
decreasing_by omega

/-- `l` is what `byte` holds from `p` on. -/
def bytes_at (byte : Nat → UInt8) (p : Nat) (l : List UInt8) : Prop :=
  ∀ k, (h : k < l.length) → byte (p + k) = l[k]

theorem bytes_at_cons {byte : Nat → UInt8} {p : Nat} {b : UInt8} {l : List UInt8} :
    bytes_at byte p (b :: l) ↔ byte p = b ∧ bytes_at byte (p + 1) l := by
  constructor
  · intro h
    refine ⟨h 0 (by simp), fun k hk => ?_⟩
    have := h (k + 1) (by simpa using hk)
    simpa [Nat.add_assoc, Nat.add_comm 1 k] using this
  · rintro ⟨h0, h⟩ k hk
    cases k with
    | zero => simpa using h0
    | succ k =>
      have := h k (by simpa using hk)
      simpa [Nat.add_assoc, Nat.add_comm 1 k] using this

/-- Decoding the bytes of a varint gives its value. -/
theorem varint_at_bytes {byte : Nat → UInt8} {n : Nat} : ∀ k v p, v < 2 * 128 ^ k →
    bytes_at byte p (varint_bytes v) → p + (varint_bytes v).length ≤ n →
    varint_at byte n (k + 1) p = some (v, p + (varint_bytes v).length) := by
  intro k
  induction k with
  | zero =>
    intro v p hv hb hn
    have h128 : v < 128 := by omega
    rw [varint_bytes, ite_eq_left h128] at hb hn ⊢
    have h0 := (bytes_at_cons.mp hb).1
    simp at hn
    have h1 : (UInt8.ofNat v).toNat = v := by simp; omega
    simp [varint_at, h0, h1, h128, show ¬n ≤ p by omega]
    omega
  | succ k ih =>
    intro v p hv hb hn
    by_cases h128 : v < 128
    · rw [varint_bytes, ite_eq_left h128] at hb hn ⊢
      have h0 := (bytes_at_cons.mp hb).1
      simp at hn
      have h1 : (UInt8.ofNat v).toNat = v := by simp; omega
      simp [varint_at, h0, h1, h128, show ¬n ≤ p by omega]
    · rw [varint_bytes, ite_eq_right h128] at hb hn ⊢
      obtain ⟨h0, hb⟩ := bytes_at_cons.mp hb
      simp only [List.length_cons] at hn
      have h1 : (UInt8.ofNat (v % 128 + 128)).toNat = v % 128 + 128 := by simp; omega
      have hv' : v / 128 < 2 * 128 ^ k := by
        rw [Nat.pow_succ] at hv
        omega
      rw [varint_at, h0, h1, ite_eq_right (by omega), ite_eq_right (by simp), ite_eq_right (by omega),
        ih _ _ hv' hb (by omega)]
      simp
      omega

theorem varint_bytes_length : ∀ k v, v < 2 * 128 ^ k →
    0 < (varint_bytes v).length ∧ (varint_bytes v).length ≤ k + 1 := by
  intro k
  induction k with
  | zero =>
    intro v hv
    rw [varint_bytes, ite_eq_left (by omega)]
    simp
  | succ k ih =>
    intro v hv
    rw [varint_bytes]
    split
    · simp
    · have := ih (v / 128) (by rw [Nat.pow_succ] at hv; omega)
      simp
      omega

theorem varint_bytes_length_u64 (v : UInt64) :
    0 < (varint_bytes v.toNat).length ∧ (varint_bytes v.toNat).length ≤ 10 :=
  varint_bytes_length 9 _ (by have := UInt64.toNat_lt v; omega)

theorem shift_7 (v : UInt64) : (v >>> 7).toNat = v.toNat / 128 := by
  simp [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]

theorem varint_bytes_more {v : UInt64} (h : 128 ≤ v.toNat) :
    varint_bytes v.toNat = .ofNat (v.toNat % 128 + 128) :: varint_bytes (v >>> 7).toNat := by
  rw [varint_bytes, ite_eq_right (by omega), shift_7]

theorem varint_size_eq (value : UInt64) :
    (varint_size value).toNat = (varint_bytes value.toNat).length := by
  have hlen := varint_bytes_length_u64 value
  generalize h : varint_size value = r
  apply Id.of_wp_run_eq h
  mvcgen
  invariants
  | inv1 => fun s => ULift.up s.1.toNat
  | inv2 => ⇓ r => match r with
    | .inl s => ⌜s.2.toNat + (varint_bytes s.1.toNat).length =
        (varint_bytes value.toNat).length + 1⌝
    | .inr s => ⌜s.2.toNat = (varint_bytes value.toNat).length⌝
  all_goals (try simp only [WhileVariant.eval] at *)
  case vc1 =>
    rename_i s _ _ _ _ hv hinv
    simp +zetaDelta only [ge_iff_le, decide_eq_true_eq, UInt64.le_iff_toNat_le] at hv
    have hv : 128 ≤ s.1.toNat := hv
    obtain ⟨hm, hinv⟩ := hinv
    rw [varint_bytes_more hv, List.length_cons] at hinv
    have := varint_bytes_length_u64 (s.1 >>> 7)
    refine ⟨_, rfl, ?_, ?_⟩
    · simp +zetaDelta only [shift_7] at hm ⊢
      simp at hm
      omega
    · simp +zetaDelta only [UInt64.toNat_add]
      simp at hinv ⊢
      omega
  case vc3 =>
    rename_i s _ _ _ hv hinv
    simp +zetaDelta only [ge_iff_le, decide_eq_true_eq, UInt64.le_iff_toNat_le] at hv
    have hv : ¬128 ≤ s.1.toNat := hv
    have := hinv.2
    rw [varint_bytes, ite_eq_left (by omega)] at this
    simpa using this
  case vc4 => simp [Nat.add_comm]

/-- `out'` is `out` with the bytes `l` written at `p`. -/
def written (out : ByteArray) (p : Nat) (l : List UInt8) (out' : ByteArray) : Prop :=
  out'.size = out.size ∧ bytes_at (CArray.get out') p l ∧
    ∀ j, j < out.size → (j < p ∨ p + l.length ≤ j) → CArray.get out' j = CArray.get out j

theorem written_nil (out : ByteArray) (p : Nat) : written out p [] out :=
  ⟨rfl, fun _ h => absurd h (by simp), fun _ _ _ => rfl⟩

theorem written_snoc {out out' : ByteArray} {p : Nat} {l : List UInt8} (b : UInt8)
    (h : written out p l out') (hfit : p + l.length < out.size) :
    written out p (l ++ [b]) (CArray.modify out' (p + l.length) fun _ => b) := by
  obtain ⟨hs, hb, ho⟩ := h
  refine ⟨by rw [bytes_size_modify, hs], fun k hk => ?_, fun j hj hout => ?_⟩
  · simp only [List.length_append, List.length_singleton] at hk
    rw [bytes_get_modify _ _ _ _ (by omega)]
    by_cases h : k < l.length
    · rw [ite_eq_right (by omega), hb k h, List.getElem_append_left h]
    · have : k = l.length := by omega
      subst this
      simp
  · simp only [List.length_append, List.length_singleton] at hout
    rw [bytes_get_modify _ _ _ _ (by omega), ite_eq_right (by omega), ho j hj (by omega)]

theorem varint_byte (v : UInt64) : ∃ x : Fin 128, x.val = v.toNat % 128 ∧
    v &&& 127 = UInt64.ofNat x.val := by
  refine ⟨⟨v.toNat % 128, Nat.mod_lt _ (by omega)⟩, rfl, ?_⟩
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and, UInt64.toNat_ofNat_of_lt' (by
    have : UInt64.size = 18446744073709551616 := rfl
    have := Nat.mod_lt v.toNat (y := 128) (by omega)
    simp only
    omega)]
  exact Nat.and_two_pow_sub_one_eq_mod v.toNat 7

theorem varint_encode_spec (out : ByteArray) (pos value : UInt64)
    (hfit : pos.toNat + (varint_bytes value.toNat).length ≤ out.size) (hsize : out.size < 2 ^ 64) :
    (varint_encode out pos value).2.2.toNat = pos.toNat + (varint_bytes value.toNat).length ∧
    written out pos.toNat (varint_bytes value.toNat) (varint_encode out pos value).2.1 := by
  generalize h : varint_encode out pos value = r
  apply Id.of_wp_run_eq h
  mvcgen
  invariants
  | inv1 => fun s => ULift.up s.2.2.toNat
  | inv2 => ⇓ r => match r with
    | .inl s => ⌜∃ l, varint_bytes value.toNat = l ++ varint_bytes s.2.2.toNat ∧
        s.2.1.toNat = pos.toNat + l.length ∧ written out pos.toNat l s.1⌝
    | .inr s => ⌜s.2.2.toNat < 128 ∧ ∃ l, varint_bytes value.toNat = l ++ [.ofNat s.2.2.toNat] ∧
        s.2.1.toNat = pos.toNat + l.length ∧ written out pos.toNat l s.1⌝
  all_goals (try simp only [WhileVariant.eval] at *)
  case vc1 =>
    rename_i s _ _ _ _ _ hv _ hinv
    simp +zetaDelta only [ge_iff_le, decide_eq_true_eq, UInt64.le_iff_toNat_le] at hv
    have hv : 128 ≤ s.2.2.toNat := hv
    obtain ⟨hm, l, hl, hp, hw⟩ := hinv
    rw [varint_bytes_more hv] at hl
    have hlen := congrArg List.length hl
    have := varint_bytes_length_u64 (s.2.2 >>> 7)
    simp only [List.length_append, List.length_cons] at hlen
    refine ⟨_, rfl, ?_, l ++ [.ofNat (s.2.2.toNat % 128 + 128)], by simpa using hl, ?_, ?_⟩
    · simp +zetaDelta only [shift_7] at hm ⊢
      simp at hm
      omega
    · simp +zetaDelta only [UInt64.toNat_add, hp, List.length_append, List.length_singleton]
      simp
      omega
    · have hb : (CStyle.CCast.cast (s.2.2 &&& 127) : UInt8) ||| 128 =
          .ofNat (s.2.2.toNat % 128 + 128) := by
        obtain ⟨x, hx, hx'⟩ := varint_byte s.2.2
        rw [hx', ← hx]
        clear hx hx'
        revert x
        decide +kernel
      have := written_snoc (.ofNat (s.2.2.toNat % 128 + 128)) hw (by omega)
      rw [← hb, ← hp] at this
      rw [← hb]
      exact this
  case vc3 =>
    rename_i s _ _ _ _ _ hv hinv
    simp +zetaDelta only [ge_iff_le, decide_eq_true_eq, UInt64.le_iff_toNat_le] at hv
    have hv : ¬128 ≤ s.2.2.toNat := hv
    obtain ⟨-, l, hl, hp, hw⟩ := hinv
    rw [varint_bytes.eq_def s.2.2.toNat, ite_eq_left (by omega)] at hl
    exact ⟨Nat.lt_of_not_le hv, l, hl, hp, hw⟩
  case vc4 => exact ⟨[], rfl, rfl, written_nil _ _⟩
  case vc5 =>
    rename_i s _ _ _ _ _ _ hinv
    obtain ⟨hv, l, hl, hp, hw⟩ := hinv
    have hlen := congrArg List.length hl
    simp only [List.length_append, List.length_singleton] at hlen
    constructor
    · simp +zetaDelta only [UInt64.toNat_add, hp, hlen]
      simp
      omega
    · have := written_snoc (.ofNat s.2.2.toNat) hw (by omega)
      rw [← hp, ← hl] at this
      exact this

/-- The last byte of a varint is needed. -/
theorem varint_bytes_short (v : Nat) : (varint_bytes v).length = 1 ∨
    v / 128 ^ ((varint_bytes v).length - 1) ≠ 0 := by
  induction v using Nat.strongRecOn with
  | _ v ih =>
    by_cases h : v < 128
    · rw [varint_bytes, ite_eq_left h]
      exact .inl rfl
    · refine .inr ?_
      have hpos : 0 < (varint_bytes (v / 128)).length := by
        rw [varint_bytes]
        split <;> simp
      rw [varint_bytes, ite_eq_right h, List.length_cons, Nat.add_sub_cancel]
      rcases ih (v / 128) (by omega) with h1 | h1
      · rw [h1]
        omega
      · rwa [show (varint_bytes (v / 128)).length = (varint_bytes (v / 128)).length - 1 + 1 by omega,
          Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]

/-- A varint has bytes for all bits of its value. -/
theorem varint_bytes_enough (v : Nat) : v < 128 ^ (varint_bytes v).length := by
  induction v using Nat.strongRecOn with
  | _ v ih =>
    rw [varint_bytes]
    split
    · simpa
    · have := ih (v / 128) (by omega)
      rw [List.length_cons, Nat.pow_succ]
      omega

/-- What was written for `value` decodes to it, whatever follows. -/
theorem varint_decode_written {out out' : ByteArray} {pos value n : UInt64} (v0 : UInt64)
    (hw : written out pos.toNat (varint_bytes value.toNat) out')
    (hn : pos.toNat + (varint_bytes value.toNat).length ≤ n.toNat) :
    varint_decode out' n pos v0 =
      (true, .ofNat (pos.toNat + (varint_bytes value.toNat).length), value) := by
  have hv : value.toNat < 2 * 128 ^ 9 := by have := UInt64.toNat_lt value; omega
  rw [varint_decode_eq, varint_at_bytes 9 _ _ hv hw.2.1 hn]
  simp [varint_result]

/-! What a varint's bytes say about its value. -/

theorem varint_at_spec {byte : Nat → UInt8} {n : Nat} : ∀ k p v e,
    varint_at byte n k p = some (v, e) →
    p < e ∧ e ≤ n ∧ e ≤ p + k ∧ v < 2 * 128 ^ (k - 1) ∧ v < 128 ^ (e - p) ∧
    ∀ i, p + i < e → (128 ≤ (byte (p + i)).toNat ↔ p + i + 1 < e) ∧
      v / 128 ^ i % 128 = (byte (p + i)).toNat % 128 := by
  intro k
  induction k with
  | zero => intro p v e h; simp [varint_at] at h
  | succ k ih =>
    intro p v e h
    rw [varint_at] at h
    split at h
    · simp at h
    split at h
    · simp at h
    rename_i hn h1
    split at h
    · rename_i h128
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨by omega, by omega, by omega, ?_, by simpa using h128, fun i hi => ?_⟩
      · cases k with
        | zero => simp at h1 ⊢; omega
        | succ k => rw [Nat.add_sub_cancel, Nat.pow_succ]; have := Nat.pow_pos (n := k) (show 0 < 128 by omega); omega
      · have : i = 0 := by omega
        subst this
        simp
        omega
    · rename_i h128
      cases hr : varint_at byte n k (p + 1) with
      | none => simp [hr] at h
      | some r =>
        obtain ⟨v', e'⟩ := r
        simp only [hr, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨a1, a2, a3, a4, a5, a6⟩ := ih _ _ _ hr
        have hpow : 128 ^ (e' - p) = 128 * 128 ^ (e' - (p + 1)) := by
          rw [show e' - p = (e' - (p + 1)) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
        refine ⟨by omega, a2, by omega, ?_, by rw [hpow]; omega, fun i hi => ?_⟩
        · cases k with
          | zero => simp [varint_at] at hr
          | succ k =>
            simp only [Nat.add_sub_cancel] at a4 ⊢
            rw [Nat.pow_succ]
            omega
        · cases i with
          | zero => simp; omega
          | succ i =>
            have := a6 i (by omega)
            rw [show p + (i + 1) = p + 1 + i by omega]
            refine ⟨by rw [this.1], ?_⟩
            rw [← this.2, Nat.pow_succ, Nat.mul_comm (128 ^ i), ← Nat.div_div_eq_div_mul]
            congr 2
            omega

/-- A byte that may end a varint has one end there, or before. -/
theorem varint_at_accepts {byte : Nat → UInt8} {n : Nat} : ∀ k p i, i < k → p + i < n →
    (byte (p + i)).toNat < 128 → (i + 1 = k → (byte (p + i)).toNat ≤ 1) →
    (varint_at byte n k p).isSome = true := by
  intro k
  induction k with
  | zero => intro p i hi; omega
  | succ k ih =>
    intro p i hi hn hb h1
    rw [varint_at, ite_eq_right (by omega)]
    split
    · rename_i h
      have : i = 0 := by omega
      subst this
      have := h1 (by omega)
      simp at this
      omega
    split
    · rfl
    · cases i with
      | zero => simp at hb; omega
      | succ i =>
        rw [Option.isSome_map]
        rw [show p + (i + 1) = p + 1 + i by omega] at hn hb h1
        exact ih _ i (by omega) hn hb fun h => h1 (by omega)

/-- Only one value and end fit the bytes. -/
theorem varint_at_unique {byte : Nat → UInt8} {n : Nat} : ∀ k p v e, p < e → e ≤ n → e ≤ p + k →
    v < 128 ^ (e - p) → (e = p + k → (byte (e - 1)).toNat ≤ 1) →
    (∀ i, p + i < e → (128 ≤ (byte (p + i)).toNat ↔ p + i + 1 < e) ∧
      v / 128 ^ i % 128 = (byte (p + i)).toNat % 128) →
    varint_at byte n k p = some (v, e) := by
  intro k
  induction k with
  | zero => intro p v e h1 h2 h3; omega
  | succ k ih =>
    intro p v e h1 h2 h3 h4 h5 h6
    have h0 := h6 0 (by omega)
    simp only [Nat.add_zero, Nat.pow_zero, Nat.div_one] at h0
    rw [varint_at, ite_eq_right (by omega), ite_eq_right (by
      rintro ⟨rfl, hb⟩
      have : e = p + 1 := by omega
      subst this
      have := h5 rfl
      simp at this
      omega)]
    by_cases hl : e = p + 1
    · subst hl
      simp at h4 h0
      rw [ite_eq_left h0.1, ← Nat.mod_eq_of_lt h0.1, ← h0.2, Nat.mod_eq_of_lt h4]
    · have hb : ¬(byte p).toNat < 128 := by omega
      have hr := ih (p + 1) (v / 128) e (by omega) h2 (by omega)
        (by
          rw [show e - p = e - (p + 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm] at h4
          exact Nat.div_lt_of_lt_mul h4)
        (fun h => h5 (by omega))
        (fun i hi => by
          have := h6 (i + 1) (by omega)
          rw [show p + (i + 1) = p + 1 + i by omega, Nat.pow_succ, Nat.mul_comm (128 ^ i),
            ← Nat.div_div_eq_div_mul] at this
          exact this)
      rw [ite_eq_right hb, hr]
      simp
      omega

/-! The same, in C's types. -/

/-- What a successful decoding tells: where the varint ends, and what its value is made of. -/
theorem varint_decode_ok {S : Type} [CArray S UInt8] (data : S) (n start v0 : UInt64) :
    varint_decode data n start v0 = (false, start, v0) ∨
    ∃ e v : UInt64, varint_decode data n start v0 = (true, e, v) ∧
      varint_at (CArray.get data) n.toNat 10 start.toNat = some (v.toNat, e.toNat) := by
  rw [varint_decode_eq]
  cases h : varint_at (CArray.get data) n.toNat 10 start.toNat with
  | none => exact .inl rfl
  | some r =>
    obtain ⟨v, e⟩ := r
    obtain ⟨-, a2, -, a4, -, -⟩ := varint_at_spec _ _ _ _ h
    have hn := UInt64.toNat_lt n
    refine .inr ⟨.ofNat e, .ofNat v, rfl, ?_⟩
    have h64 : UInt64.size = 18446744073709551616 := rfl
    rw [UInt64.toNat_ofNat_of_lt' (by omega), UInt64.toNat_ofNat_of_lt' (by omega)]

theorem varint_decode_found {S : Type} [CArray S UInt8] {data : S} {n start v0 e v : UInt64}
    (h : varint_decode data n start v0 = (true, e, v)) :
    varint_at (CArray.get data) n.toNat 10 start.toNat = some (v.toNat, e.toNat) := by
  rcases varint_decode_ok data n start v0 with h' | ⟨e', v', h', hv⟩
  · simp [h] at h'
  · rw [h] at h'
    simp only [Prod.mk.injEq, true_and] at h'
    rw [h'.1, h'.2]
    exact hv

theorem continues_eq (b : UInt8) :
    ((CStyle.CCast.cast b : Int32) &&& 128 != 0) = decide (128 ≤ b.toNat) := by
  have key : ∀ b : Fin 256, ((CStyle.CCast.cast (UInt8.ofNat b.val) : Int32) &&& 128 != 0) =
      decide (128 ≤ b.val) := by decide +kernel
  simpa using key ⟨b.toNat, UInt8.toNat_lt b⟩

theorem payload_eq (b : UInt8) : ((CStyle.CCast.cast ((CStyle.CCast.cast b : Int32) &&& 127) :
    UInt64)).toNat = b.toNat % 128 := by
  have key : ∀ b : Fin 256, ((CStyle.CCast.cast ((CStyle.CCast.cast (UInt8.ofNat b.val) : Int32)
      &&& 127) : UInt64)).toNat = b.val % 128 := by decide +kernel
  simpa using key ⟨b.toNat, UInt8.toNat_lt b⟩

theorem shift_7_mul (v i : UInt64) (hi : i.toNat < 10) :
    (v >>> (7 * i)).toNat = v.toNat / 128 ^ i.toNat := by
  have h : (7 * i).toNat = 7 * i.toNat := by
    rw [UInt64.toNat_mul]
    simp
    omega
  rw [UInt64.toNat_shiftRight, h, Nat.mod_eq_of_lt (by omega), Nat.shiftRight_eq_div_pow,
    Nat.pow_mul]

theorem and_127 (v : UInt64) : (v &&& 127).toNat = v.toNat % 128 := by
  rw [UInt64.toNat_and]
  exact Nat.and_two_pow_sub_one_eq_mod v.toNat 7

/-! Fields. -/

theorem tag_parts (t : UInt64) : ((t >>> 3) <<< 3) ||| (t &&& 7) = t ∧ t &&& 7 ≤ 7 := by
  have h7 : (t &&& 7).toNat = t.toNat % 8 := by
    rw [UInt64.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod t.toNat 3
  have h3 : ((t >>> 3) <<< 3).toNat = 2 ^ 3 * (t.toNat / 8) := by
    have := UInt64.toNat_lt t
    simp [UInt64.toNat_shiftLeft, UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow,
      Nat.shiftLeft_eq]
    omega
  constructor
  · apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_or, h7, h3, ← Nat.two_pow_add_eq_or_of_lt (by omega)]
    omega
  · rw [UInt64.le_iff_toNat_le, h7]
    simp
    omega

theorem le_of_varint {S : Type} [CArray S UInt8] {data : S} {n start e v : UInt64}
    (h : varint_at (CArray.get data) n.toNat 10 start.toNat = some (v.toNat, e.toNat)) : e ≤ n :=
  UInt64.le_iff_toNat_le.mpr (varint_at_spec _ _ _ _ h).2.1

/-- A varint that follows another is in what the first leaves of the data. -/
theorem payload_fits {S : Type} [CArray S UInt8] {data : S} {n start p t q v : UInt64}
    (h : varint_at (CArray.get data) n.toNat 10 start.toNat = some (t.toNat, p.toNat))
    (h' : varint_at (CArray.get data) n.toNat 10 p.toNat = some (v.toNat, q.toNat)) :
    ¬n - p < q - p := by
  have hpq : p ≤ q := UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt (varint_at_spec _ _ _ _ h').1)
  have h1 := UInt64.le_iff_toNat_le.mp (le_of_varint h')
  have h2 := UInt64.le_iff_toNat_le.mp (le_of_varint h)
  rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le _ _ hpq,
    UInt64.toNat_sub_of_le _ _ (le_of_varint h)]
  omega

theorem tag_type (t : UInt64) : t &&& 7 = 0 ∨ t &&& 7 = 1 ∨ t &&& 7 = 2 ∨ t &&& 7 = 3 ∨
    t &&& 7 = 4 ∨ t &&& 7 = 5 ∨ t &&& 7 = 6 ∨ t &&& 7 = 7 := by
  have h := UInt64.le_iff_toNat_le.mp (tag_parts t).2
  simp only [← UInt64.toNat_inj]
  generalize (t &&& 7).toNat = k at h ⊢
  have h : k ≤ 7 := h
  show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7
  omega

theorem field_default : (default : pb_field).value = 0 ∧ (default : pb_field).size = 0 := by
  decide

theorem wire_types : (CStyle.CCast.cast WIRE_VARINT : UInt64) = 0 ∧
    (CStyle.CCast.cast WIRE_I64 : UInt64) = 1 ∧ (CStyle.CCast.cast WIRE_LEN : UInt64) = 2 ∧
    (CStyle.CCast.cast WIRE_I32 : UInt64) = 5 := by
  decide
