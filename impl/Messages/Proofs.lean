module

public import impl.Hex.Proofs
import all impl.Messages
public import impl.Messages

/-! That the fast paths of `impl.Messages` answer as the simple ones do. So far, for hashes. -/

public section

namespace Messages

open Hex

/-- `hexDigit` in terms of `value` and `digit`, for each of the 256 characters. -/
theorem hexDigit_eq (c : UInt8) :
    hexDigit c = if digit (value c) = c then (value c).toUInt64 else 16 := by
  have h : ∀ n : Fin 256, hexDigit (.ofFin n) =
      if digit (value (.ofFin n)) = .ofFin n then (value (.ofFin n)).toUInt64 else 16 := by
    decide +kernel
  exact h c.toFin

theorem or_lt {x y : UInt64} : x ||| y < 16 ↔ x < 16 ∧ y < 16 := by
  simp only [UInt64.lt_iff_toNat_lt, UInt64.toNat_or, UInt64.reduceToNat]
  constructor
  · intro h
    exact ⟨Nat.lt_of_le_of_lt Nat.left_le_or h, Nat.lt_of_le_of_lt Nat.right_le_or h⟩
  · rintro ⟨h1, h2⟩
    exact Nat.or_lt_two_pow (n := 4) h1 h2

theorem hexDigit_lt (c : UInt8) : hexDigit c < 16 ↔ digit (value c) = c := by
  rw [hexDigit_eq]
  split
  · next h => simpa [h, UInt64.lt_iff_toNat_lt] using value_lt c
  · next h => simp [h]

/-- The eight bytes of `hex` at `i`. -/
def packAt (hex : ByteArray) (i : Nat) : UInt64 :=
  pack hex[i]! hex[i + 1]! hex[i + 2]! hex[i + 3]! hex[i + 4]! hex[i + 5]! hex[i + 6]! hex[i + 7]!

theorem load_eq (hex : ByteArray) (i : Nat) (h : i + 64 ≤ hex.size) (hs : hex.size < USize.size)
    (h' : i.toUSize.toNat + 64 ≤ hex.size) (k : USize) (hk : k.toNat + 8 ≤ 64) :
    load hex i.toUSize h' hs k hk = packAt hex (i + k.toNat) := by
  have hi : i.toUSize.toNat = i := USize.toNat_ofNat_of_lt' (by omega)
  have key (j : USize) (hj : j.toNat < 8) (p) :
      hex.uget (i.toUSize + k + j) p = hex[i + k.toNat + j.toNat]! := by
    have hk' : (i.toUSize + k).toNat = i + k.toNat := by
      rw [USize.toNat_add, hi, Nat.mod_eq_of_lt (by unfold USize.size at hs; omega)]
    have hj' : (i.toUSize + k + j).toNat = i + k.toNat + j.toNat := by
      rw [USize.toNat_add, hk', Nat.mod_eq_of_lt (by unfold USize.size at hs; omega)]
    rw [getElem!_pos hex _ (by omega)]
    show hex.data[(i.toUSize + k + j).toNat]'_ = _
    simp only [hj']
    rfl
  simp only [load, packAt, pack]
  rw [key 0 (by simp), key 1 (by simp), key 2 (by simp), key 3 (by simp), key 4 (by simp),
    key 5 (by simp), key 6 (by simp), key 7 (by simp)]
  simp

theorem hexWord_lt (hex : ByteArray) (i : Nat) :
    (hexWord hex i).2 < 16 ↔ digits (values (packAt hex i)) ^^^ packAt hex i = 0 ∧
      digits (values (packAt hex (i + 8))) ^^^ packAt hex (i + 8) = 0 := by
  simp only [packAt, digits_values, hexWord, or_lt, hexDigit_lt, Nat.add_assoc, Nat.reduceAdd,
    Nat.add_zero, and_assoc]

theorem hexDigit_of_lt {c : UInt8} (h : hexDigit c < 16) : hexDigit c = (value c).toUInt64 := by
  rw [hexDigit_eq, ite_eq_left ((hexDigit_lt c).mp h)]

/-- What the simple decoder makes of 16 digits is what the fast one does. -/
theorem hexWord_eq (hex : ByteArray) (i : Nat) (h : (hexWord hex i).2 < 16) :
    (hexWord hex i).1 =
      join (values (packAt hex i)) ||| join (values (packAt hex (i + 8))) <<< 32 := by
  simp only [hexWord, or_lt, and_assoc] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  rw [packAt, packAt, values_pack, values_pack, join_pack, ← pairs, hexWord]
  dsimp only
  rw [hexDigit_of_lt h0, hexDigit_of_lt h1, hexDigit_of_lt h2, hexDigit_of_lt h3, hexDigit_of_lt h4,
    hexDigit_of_lt h5, hexDigit_of_lt h6, hexDigit_of_lt h7, hexDigit_of_lt h8, hexDigit_of_lt h9,
    hexDigit_of_lt h10, hexDigit_of_lt h11, hexDigit_of_lt h12, hexDigit_of_lt h13,
    hexDigit_of_lt h14, hexDigit_of_lt h15]
  simp only [Nat.add_assoc, Nat.reduceAdd, Nat.add_zero]

/-- The fast decoder is the simple one. -/
theorem hashAt_eq (hex : ByteArray) (i : Nat) : hashAt hex i = hashAtSimple hex i := by
  unfold hashAt
  split
  · next h =>
    have v0 := hexWord_lt hex i
    have v1 := hexWord_lt hex (i + 16)
    have v2 := hexWord_lt hex (i + 32)
    have v3 := hexWord_lt hex (i + 48)
    have e0 := hexWord_eq hex i
    have e1 := hexWord_eq hex (i + 16)
    have e2 := hexWord_eq hex (i + 32)
    have e3 := hexWord_eq hex (i + 48)
    simp only [Nat.add_assoc, Nat.reduceAdd] at v0 v1 v2 v3 e0 e1 e2 e3
    simp only [decode, load_eq hex i h.2 h.1, USize.reduceToNat, Nat.add_zero, hashAtSimple, or_lt,
      UInt64.or_eq_zero_iff, v0, v1, v2, v3, and_assoc]
    split
    · next hd =>
      obtain ⟨d0, d1, d2, d3, d4, d5, d6, d7⟩ := hd
      rw [e0 (v0.mpr ⟨d0, d1⟩), e1 (v1.mpr ⟨d2, d3⟩), e2 (v2.mpr ⟨d4, d5⟩), e3 (v3.mpr ⟨d6, d7⟩)]
    · rfl
  · rfl

end Messages
