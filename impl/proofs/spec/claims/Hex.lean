module

public import spec.claims.Hex
import all spec.claims.Hex
import all impl.Messages
import all spec.model.service.Sha256
public import impl.proofs.Messages
import all impl.proofs.Messages
import all CStyle

/-! Proves the properties of `spec.claims.Hex`. The build checks these proofs: review the properties. -/

open CStyle.Ext.Api Hex

public section

namespace Messages

/-- Byte `j` of a number, the first one lowest. -/
def byteOf (w : UInt64) (j : Nat) : UInt8 := (w >>> (8 * j).toUInt64).toUInt8

theorem and_mask (x : UInt8) : x &&& ((-1 : UInt64) >>> 56).toUInt8 = x := by
  have h : ((-1 : UInt64) >>> 56).toUInt8 = -1 := by decide
  rw [h]
  exact UInt8.and_neg_one

/-- The bytes of a hash are those of its four numbers, eight in each, the first one lowest. -/
theorem bytes_ofWords (w0 w1 w2 w3 : UInt64) (k : Nat) (hk : k < 32) :
    (ofWords w0 w1 w2 w3).bytes[k]! =
      byteOf (if k < 8 then w0 else if k < 16 then w1 else if k < 24 then w2 else w3) (k % 8) := by
  simp only [ofWords, sha256_hash.bytes, CStyle.CValue.read]
  rw [getElem!_pos _ _ (by simpa using hk)]
  simp only [Array.getElem_ofFn]
  iterate 32
    rcases k with _ | k
    · simp [byteOf, CStyle.CStorage.readBits, CStyle.getWordBits, CStyle.CValue.bits, CStyle.CBitField.ofBits, CStyle.Words.get,
        CStyle.lowBits, and_mask]
  omega

/-- A byte of a number that is put together from eight. -/
theorem byteOf_pack (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) (j : Nat) (hj : j < 8) :
    byteOf (pack b0 b1 b2 b3 b4 b5 b6 b7) j = [b0, b1, b2, b3, b4, b5, b6, b7][j]! := by
  have := b0.toNat_lt; have := b1.toNat_lt; have := b2.toNat_lt; have := b3.toNat_lt
  have := b4.toNat_lt; have := b5.toNat_lt; have := b6.toNat_lt; have := b7.toNat_lt
  iterate 8
    rcases j with _ | j
    · apply UInt8.toNat_inj.mp
      simp only [byteOf, UInt64.toNat_toUInt8, UInt64.toNat_shiftRight, pack_toNat]
      simp
      omega
  omega

/-- Which bytes are digits, and what `impl.Hex` makes of one, in the words of the properties. -/
theorem hexDigit_digit (c : UInt8) : hexDigit c < 16 ↔ is_digit_of_a_hash c = true := by
  have h : ∀ n : Fin 256, decide (hexDigit (.ofFin n) < 16) = is_digit_of_a_hash (.ofFin n) := by decide +kernel
  have e : decide (hexDigit c < 16) = is_digit_of_a_hash c := h c.toFin
  rw [← e]
  simp

theorem value_digit (c : UInt8) (h : is_digit_of_a_hash c = true) : value c = value_of_digit c := by
  have h' : ∀ n : Fin 256, is_digit_of_a_hash (.ofFin n) = true → value (.ofFin n) = value_of_digit (.ofFin n) := by decide +kernel
  exact h' c.toFin h

/-- Two values as one byte. -/
theorem two_values (c d : UInt8) : value c <<< 4 ||| value d = 16 * value c + value d := by
  have key : ∀ x y : Fin 16, (UInt8.ofNat x.val <<< 4 ||| UInt8.ofNat y.val) = 16 * UInt8.ofNat x.val + UInt8.ofNat y.val := by
    decide
  have := key ⟨(value c).toNat, value_lt c⟩ ⟨(value d).toNat, value_lt d⟩
  simpa using this

/-- Whether 16 bytes are digits. -/
theorem hexWord_digits (hex : ByteArray) (i : Nat) : (hexWord hex i).2 < 16 ↔ ∀ k < 16, is_digit_of_a_hash hex[i + k]! = true := by
  simp only [hexWord, or_lt, hexDigit_digit, and_assoc]
  constructor
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ k hk
    match k, hk with
    | 0, _ => exact h0
    | 1, _ => exact h1
    | 2, _ => exact h2
    | 3, _ => exact h3
    | 4, _ => exact h4
    | 5, _ => exact h5
    | 6, _ => exact h6
    | 7, _ => exact h7
    | 8, _ => exact h8
    | 9, _ => exact h9
    | 10, _ => exact h10
    | 11, _ => exact h11
    | 12, _ => exact h12
    | 13, _ => exact h13
    | 14, _ => exact h14
    | 15, _ => exact h15
    | k + 16, hk => omega
  · intro h
    exact ⟨h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega), h 4 (by omega), h 5 (by omega), h 6 (by omega), h 7 (by omega),
      h 8 (by omega), h 9 (by omega), h 10 (by omega), h 11 (by omega), h 12 (by omega), h 13 (by omega), h 14 (by omega), h 15 (by omega)⟩

/-- What a hash is read from. -/
theorem hashAt_some (hex : ByteArray) (i : Nat) :
    hashAt hex i =
      if (hexWord hex i).2 < 16 ∧ (hexWord hex (i + 16)).2 < 16 ∧ (hexWord hex (i + 32)).2 < 16 ∧ (hexWord hex (i + 48)).2 < 16
      then some (ofWords (hexWord hex i).1 (hexWord hex (i + 16)).1 (hexWord hex (i + 32)).1 (hexWord hex (i + 48)).1) else none := by
  rw [hashAt_eq]
  simp only [hashAtSimple, or_lt, and_assoc]

/-- A hash is read just if there are 64 digits. -/
theorem hashAt_isSome (hex : ByteArray) (i : Nat) : (hashAt hex i).isSome = true ↔ ∀ k < 64, is_digit_of_a_hash hex[i + k]! = true := by
  rw [hashAt_some]
  simp only [hexWord_digits]
  constructor
  · intro h k hk
    split at h
    · next hd =>
      obtain ⟨h0, h1, h2, h3⟩ := hd
      by_cases c0 : k < 16
      · exact h0 k c0
      by_cases c1 : k < 32
      · have := h1 (k - 16) (by omega); rwa [show i + 16 + (k - 16) = i + k by omega] at this
      by_cases c2 : k < 48
      · have := h2 (k - 32) (by omega); rwa [show i + 32 + (k - 32) = i + k by omega] at this
      · have := h3 (k - 48) (by omega); rwa [show i + 48 + (k - 48) = i + k by omega] at this
    · simp at h
  · intro h
    have hd : (∀ k < 16, is_digit_of_a_hash hex[i + k]! = true) ∧ (∀ k < 16, is_digit_of_a_hash hex[i + 16 + k]! = true)
        ∧ (∀ k < 16, is_digit_of_a_hash hex[i + 32 + k]! = true) ∧ ∀ k < 16, is_digit_of_a_hash hex[i + 48 + k]! = true := by
      refine ⟨fun k hk => h k (by omega), fun k hk => ?_, fun k hk => ?_, fun k hk => ?_⟩
      · rw [Nat.add_assoc]; exact h (16 + k) (by omega)
      · rw [Nat.add_assoc]; exact h (32 + k) (by omega)
      · rw [Nat.add_assoc]; exact h (48 + k) (by omega)
    split
    · rfl
    · next hn => exact absurd hd hn

/-- Each byte of eight that are read from 16 digits is what two of them stand for. -/
theorem hexWord_bytes (hex : ByteArray) (i : Nat) (h : (hexWord hex i).2 < 16) (j : Nat) (hj : j < 8) :
    byteOf (hexWord hex i).1 j = byte_of_digits hex[i + 2 * j]! hex[i + 2 * j + 1]! := by
  have d := (hexWord_digits hex i).mp h
  rw [hexWord_eq hex i h, packAt, packAt, values_pack, values_pack, join_pack, byteOf_pack _ _ _ _ _ _ _ _ j hj]
  simp only [two_values, byte_of_digits]
  have v : ∀ k < 16, value hex[i + k]! = value_of_digit hex[i + k]! := fun k hk => value_digit _ (d k hk)
  have v0 : value hex[i]! = value_of_digit hex[i]! := v 0 (by omega)
  iterate 8
    rcases j with _ | j
    · simp [Nat.add_assoc, v0, v 1 (by omega), v 2 (by omega), v 3 (by omega), v 4 (by omega), v 5 (by omega),
        v 6 (by omega), v 7 (by omega), v 8 (by omega), v 9 (by omega), v 10 (by omega),
        v 11 (by omega), v 12 (by omega), v 13 (by omega), v 14 (by omega), v 15 (by omega)]
  omega

/-- Each byte of a hash that is read is what two of the digits stand for. -/
theorem hashAt_bytes (hex : ByteArray) (i : Nat) (hash : sha256_hash) (h : hashAt hex i = some hash) (k : Nat) (hk : k < 32) :
    hash.bytes[k]! = byte_of_digits hex[i + 2 * k]! hex[i + 2 * k + 1]! := by
  rw [hashAt_some] at h
  split at h
  · next hd =>
    obtain ⟨h0, h1, h2, h3⟩ := hd
    simp only [Option.some.injEq] at h
    subst h
    rw [bytes_ofWords _ _ _ _ k hk]
    by_cases c0 : k < 8
    · simp only [c0, ↓reduceIte]
      rw [hexWord_bytes hex i h0 _ (Nat.mod_lt _ (by omega)), Nat.mod_eq_of_lt c0]
    by_cases c1 : k < 16
    · simp only [c0, c1, ↓reduceIte]
      rw [hexWord_bytes hex _ h1 _ (Nat.mod_lt _ (by omega)), show i + 16 + 2 * (k % 8) = i + 2 * k by omega]
    by_cases c2 : k < 24
    · simp only [c0, c1, c2, ↓reduceIte]
      rw [hexWord_bytes hex _ h2 _ (Nat.mod_lt _ (by omega)), show i + 32 + 2 * (k % 8) = i + 2 * k by omega]
    · simp only [c0, c1, c2, ↓reduceIte]
      rw [hexWord_bytes hex _ h3 _ (Nat.mod_lt _ (by omega)), show i + 48 + 2 * (k % 8) = i + 2 * k by omega]
  · cases h

end Messages

open Messages

#property prop_a_hash_is_read_just_if_there_are_64_digits by
  intro hex start
  have h := hashAt_isSome hex start.toNat
  have e : hash_is_read hex start = are_64_digits hex start := by
    rw [Bool.eq_iff_iff]
    simpa [hash_is_read, are_64_digits] using h
  simp [prop_a_hash_is_read_just_if_there_are_64_digits, e]

#property prop_each_byte_of_the_hash_is_two_digits by
  intro hex start k
  simp only [prop_each_byte_of_the_hash_is_two_digits]
  split
  · rfl
  · next hc =>
    have hc : hash_is_read hex start = true ∧ k < 32 := by simpa [CStyle.CCond.isTrue] using hc
    have hk : k.toNat < 32 := by simpa [UInt64.lt_iff_toNat_lt] using hc.2
    obtain ⟨hash, hs⟩ := Option.isSome_iff_exists.mp hc.1
    have hb := hashAt_bytes hex start.toNat hash hs k.toNat hk
    have e1 : (2 * k).toNat = 2 * k.toNat := by rw [UInt64.toNat_mul]; simp; omega
    have e2 : (2 * k + 1).toNat = 2 * k.toNat + 1 := by rw [UInt64.toNat_add, e1]; simp; omega
    have e3 : hash_read hex start = hash := by simp [hash_read, hs]
    simp only [byte_at, e1, e2, e3, ← Nat.add_assoc, ← hb]
    have e4 : CStyle.CIndex.toNat k = k.toNat := rfl
    simp [e4, hk]
