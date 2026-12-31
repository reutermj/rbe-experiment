module

public import impl.Hex

/-! That `impl.Hex` does to each of eight bytes what `value` and `digit` do to one. -/

@[expose] public section

namespace Hex

/-- The number whose bytes are these, `b0` the lowest. -/
def pack (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) : UInt64 :=
  b0.toUInt64 ||| b1.toUInt64 <<< 8 ||| b2.toUInt64 <<< 16 ||| b3.toUInt64 <<< 24
    ||| b4.toUInt64 <<< 32 ||| b5.toUInt64 <<< 40 ||| b6.toUInt64 <<< 48 ||| b7.toUInt64 <<< 56

/-- `values`, for one digit. -/
def value (c : UInt8) : UInt8 := ((c &&& (15 : UInt8)) + (9 : UInt8) * (c >>> 6 &&& (1 : UInt8))) &&& (15 : UInt8)

/-- `digits`, for one value. -/
def digit (v : UInt8) : UInt8 := v + (48 : UInt8) + (39 : UInt8) * ((v + (6 : UInt8)) >>> 4 &&& (1 : UInt8))

/-- Proves that two 64-bit numbers are the same by looking at each bit. -/
local macro "each_bit" "[" ls:Lean.Parser.Tactic.simpLemma,* "]" : tactic => `(tactic| (
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  iterate 64
    rcases i with _ | i
    · simp [-UInt8.toUInt64_shiftLeft, $ls,*]
  omega))

theorem or_shift (x k : Nat) (b : UInt8) (hx : x < 2 ^ k) (hk : k + 8 ≤ 64) :
    x ||| (b.toNat <<< k) % 2 ^ 64 = x + 2 ^ k * b.toNat := by
  have h1 : b.toNat <<< k = 2 ^ k * b.toNat := by rw [Nat.shiftLeft_eq, Nat.mul_comm]
  have h2 : b.toNat <<< k < 2 ^ 64 := by
    rw [h1]
    calc 2 ^ k * b.toNat < 2 ^ k * 2 ^ 8 := Nat.mul_lt_mul_of_pos_left b.toNat_lt (Nat.two_pow_pos k)
      _ = 2 ^ (k + 8) := (Nat.pow_add ..).symm
      _ ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) hk
  rw [Nat.mod_eq_of_lt h2, Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt hx, h1, Nat.add_comm]

theorem pack_toNat (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8) :
    (pack b0 b1 b2 b3 b4 b5 b6 b7).toNat = b0.toNat + 2 ^ 8 * b1.toNat + 2 ^ 16 * b2.toNat +
      2 ^ 24 * b3.toNat + 2 ^ 32 * b4.toNat + 2 ^ 40 * b5.toNat + 2 ^ 48 * b6.toNat +
      2 ^ 56 * b7.toNat := by
  have := b0.toNat_lt; have := b1.toNat_lt; have := b2.toNat_lt; have := b3.toNat_lt
  have := b4.toNat_lt; have := b5.toNat_lt; have := b6.toNat_lt; have := b7.toNat_lt
  simp only [pack, UInt64.toNat_or, UInt64.toNat_shiftLeft, UInt8.toNat_toUInt64, UInt64.reduceToNat,
    Nat.reduceMod]
  rw [or_shift _ 8 _ (by omega) (by omega), or_shift _ 16 _ (by omega) (by omega),
    or_shift _ 24 _ (by omega) (by omega), or_shift _ 32 _ (by omega) (by omega),
    or_shift _ 40 _ (by omega) (by omega), or_shift _ 48 _ (by omega) (by omega),
    or_shift _ 56 _ (by omega) (by omega)]

theorem pack_inj {a0 a1 a2 a3 a4 a5 a6 a7 b0 b1 b2 b3 b4 b5 b6 b7 : UInt8} :
    pack a0 a1 a2 a3 a4 a5 a6 a7 = pack b0 b1 b2 b3 b4 b5 b6 b7 ↔
      a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 ∧ a4 = b4 ∧ a5 = b5 ∧ a6 = b6 ∧ a7 = b7 := by
  have := a0.toNat_lt; have := a1.toNat_lt; have := a2.toNat_lt; have := a3.toNat_lt
  have := a4.toNat_lt; have := a5.toNat_lt; have := a6.toNat_lt; have := a7.toNat_lt
  have := b0.toNat_lt; have := b1.toNat_lt; have := b2.toNat_lt; have := b3.toNat_lt
  have := b4.toNat_lt; have := b5.toNat_lt; have := b6.toNat_lt; have := b7.toNat_lt
  simp only [← UInt64.toNat_inj, ← UInt8.toNat_inj, pack_toNat]
  omega

theorem pack_and15 (a0 a1 a2 a3 a4 a5 a6 a7 : UInt8) :
    pack a0 a1 a2 a3 a4 a5 a6 a7 &&& each 15 =
      pack (a0 &&& 15) (a1 &&& 15) (a2 &&& 15) (a3 &&& 15) (a4 &&& 15) (a5 &&& 15) (a6 &&& 15)
        (a7 &&& 15) := by
  rw [show each 15 = pack 15 15 15 15 15 15 15 15 by decide]
  each_bit [pack]

theorem pack_bit6 (a0 a1 a2 a3 a4 a5 a6 a7 : UInt8) :
    pack a0 a1 a2 a3 a4 a5 a6 a7 >>> 6 &&& each 1 =
      pack (a0 >>> 6 &&& 1) (a1 >>> 6 &&& 1) (a2 >>> 6 &&& 1) (a3 >>> 6 &&& 1) (a4 >>> 6 &&& 1)
        (a5 >>> 6 &&& 1) (a6 >>> 6 &&& 1) (a7 >>> 6 &&& 1) := by
  rw [show each 1 = pack 1 1 1 1 1 1 1 1 by decide]
  each_bit [pack]

theorem pack_bit4 (a0 a1 a2 a3 a4 a5 a6 a7 : UInt8) :
    pack a0 a1 a2 a3 a4 a5 a6 a7 >>> 4 &&& each 1 =
      pack (a0 >>> 4 &&& 1) (a1 >>> 4 &&& 1) (a2 >>> 4 &&& 1) (a3 >>> 4 &&& 1) (a4 >>> 4 &&& 1)
        (a5 >>> 4 &&& 1) (a6 >>> 4 &&& 1) (a7 >>> 4 &&& 1) := by
  rw [show each 1 = pack 1 1 1 1 1 1 1 1 by decide]
  each_bit [pack]

theorem and_le (a m : UInt8) : (a &&& m).toNat ≤ m.toNat := by
  rw [UInt8.toNat_and]; exact Nat.and_le_right

theorem sum_toNat (x y : UInt8) :
    ((x &&& 15) + (9 : UInt8) * (y &&& 1)).toNat = (x &&& 15).toNat + 9 * (y &&& 1).toNat := by
  have := and_le x 15
  have := and_le y 1
  simp only [UInt8.toNat_add, UInt8.toNat_mul, UInt8.reduceToNat] at *
  omega

theorem values_pack (a0 a1 a2 a3 a4 a5 a6 a7 : UInt8) :
    values (pack a0 a1 a2 a3 a4 a5 a6 a7) =
      pack (value a0) (value a1) (value a2) (value a3) (value a4) (value a5) (value a6) (value a7) := by
  -- No byte's sum carries into the next.
  have h (x0 x1 x2 x3 x4 x5 x6 x7 y0 y1 y2 y3 y4 y5 y6 y7 : UInt8) :
      pack (x0 &&& 15) (x1 &&& 15) (x2 &&& 15) (x3 &&& 15) (x4 &&& 15) (x5 &&& 15) (x6 &&& 15)
          (x7 &&& 15) + (9 : UInt64) *
        pack (y0 &&& 1) (y1 &&& 1) (y2 &&& 1) (y3 &&& 1) (y4 &&& 1) (y5 &&& 1) (y6 &&& 1) (y7 &&& 1) =
      pack ((x0 &&& 15) + (9 : UInt8) * (y0 &&& 1)) ((x1 &&& 15) + (9 : UInt8) * (y1 &&& 1))
        ((x2 &&& 15) + (9 : UInt8) * (y2 &&& 1)) ((x3 &&& 15) + (9 : UInt8) * (y3 &&& 1))
        ((x4 &&& 15) + (9 : UInt8) * (y4 &&& 1)) ((x5 &&& 15) + (9 : UInt8) * (y5 &&& 1))
        ((x6 &&& 15) + (9 : UInt8) * (y6 &&& 1)) ((x7 &&& 15) + (9 : UInt8) * (y7 &&& 1)) := by
    have hx (x : UInt8) : (x &&& 15).toNat ≤ 15 := and_le x 15
    have hy (y : UInt8) : (y &&& 1).toNat ≤ 1 := and_le y 1
    have := hx x0; have := hx x1; have := hx x2; have := hx x3
    have := hx x4; have := hx x5; have := hx x6; have := hx x7
    have := hy y0; have := hy y1; have := hy y2; have := hy y3
    have := hy y4; have := hy y5; have := hy y6; have := hy y7
    simp only [← UInt64.toNat_inj, UInt64.toNat_add, UInt64.toNat_mul, pack_toNat, sum_toNat,
      UInt64.reduceToNat]
    omega
  rw [values, pack_and15, pack_bit6, h, pack_and15]
  rfl

theorem digit_toNat {v y : UInt8} (hv : v.toNat < 16) (hy : y.toNat ≤ 1) :
    (v + 48 + (39 : UInt8) * y).toNat = v.toNat + 48 + 39 * y.toNat := by
  simp only [UInt8.toNat_add, UInt8.toNat_mul, UInt8.reduceToNat]
  omega

theorem digits_pack {a0 a1 a2 a3 a4 a5 a6 a7 : UInt8} (h0 : a0.toNat < 16) (h1 : a1.toNat < 16)
    (h2 : a2.toNat < 16) (h3 : a3.toNat < 16) (h4 : a4.toNat < 16) (h5 : a5.toNat < 16)
    (h6 : a6.toNat < 16) (h7 : a7.toNat < 16) :
    digits (pack a0 a1 a2 a3 a4 a5 a6 a7) =
      pack (digit a0) (digit a1) (digit a2) (digit a3) (digit a4) (digit a5) (digit a6) (digit a7) := by
  have h : pack a0 a1 a2 a3 a4 a5 a6 a7 + each 6 =
      pack (a0 + 6) (a1 + 6) (a2 + 6) (a3 + 6) (a4 + 6) (a5 + 6) (a6 + 6) (a7 + 6) := by
    simp only [show each 6 = 0x0606060606060606 by decide, ← UInt64.toNat_inj, UInt64.toNat_add,
      UInt8.toNat_add, pack_toNat, UInt64.reduceToNat, UInt8.reduceToNat]
    omega
  rw [digits, h, pack_bit4]
  have hy (y : UInt8) : (y &&& 1).toNat ≤ 1 := and_le y 1
  have y0 := hy ((a0 + 6) >>> 4); have y1 := hy ((a1 + 6) >>> 4); have y2 := hy ((a2 + 6) >>> 4)
  have y3 := hy ((a3 + 6) >>> 4); have y4 := hy ((a4 + 6) >>> 4); have y5 := hy ((a5 + 6) >>> 4)
  have y6 := hy ((a6 + 6) >>> 4); have y7 := hy ((a7 + 6) >>> 4)
  simp only [digit, show each 48 = 0x3030303030303030 by decide, ← UInt64.toNat_inj,
    UInt64.toNat_add, UInt64.toNat_mul, pack_toNat, UInt64.reduceToNat]
  rw [digit_toNat h0 y0, digit_toNat h1 y1, digit_toNat h2 y2, digit_toNat h3 y3, digit_toNat h4 y4,
    digit_toNat h5 y5, digit_toNat h6 y6, digit_toNat h7 y7]
  omega

/-- Two values in each byte, of four bytes. -/
theorem join_low (a0 a1 a2 a3 a4 a5 a6 a7 : UInt8) :
    join (pack (a0 &&& 15) (a1 &&& 15) (a2 &&& 15) (a3 &&& 15) (a4 &&& 15) (a5 &&& 15) (a6 &&& 15)
        (a7 &&& 15)) =
      pack ((a0 &&& 15) <<< 4 ||| (a1 &&& 15)) ((a2 &&& 15) <<< 4 ||| (a3 &&& 15))
        ((a4 &&& 15) <<< 4 ||| (a5 &&& 15)) ((a6 &&& 15) <<< 4 ||| (a7 &&& 15)) 0 0 0 0 := by
  simp only [join]
  each_bit [pack]

theorem pack_halves (a0 a1 a2 a3 b0 b1 b2 b3 : UInt8) :
    pack a0 a1 a2 a3 0 0 0 0 ||| pack b0 b1 b2 b3 0 0 0 0 <<< 32 = pack a0 a1 a2 a3 b0 b1 b2 b3 := by
  each_bit [pack]

/-- A value has four bits. -/
theorem value_and (c : UInt8) : value c = value c &&& 15 := by
  rw [value, UInt8.and_assoc]; rfl

/-- And of eight. -/
theorem join_pack (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : UInt8) :
    join (pack (value c0) (value c1) (value c2) (value c3) (value c4) (value c5) (value c6) (value c7))
      ||| join (pack (value c8) (value c9) (value c10) (value c11) (value c12) (value c13) (value c14)
        (value c15)) <<< 32 =
      pack (value c0 <<< 4 ||| value c1) (value c2 <<< 4 ||| value c3) (value c4 <<< 4 ||| value c5)
        (value c6 <<< 4 ||| value c7) (value c8 <<< 4 ||| value c9) (value c10 <<< 4 ||| value c11)
        (value c12 <<< 4 ||| value c13) (value c14 <<< 4 ||| value c15) := by
  have h (a0 a1 a2 a3 a4 a5 a6 a7 : UInt8) := join_low (value a0) (value a1) (value a2) (value a3)
    (value a4) (value a5) (value a6) (value a7)
  simp only [← value_and] at h
  rw [h, h, pack_halves]

theorem value_lt (c : UInt8) : (value c).toNat < 16 := by
  rw [value_and]
  exact Nat.lt_succ_of_le (and_le _ 15)

/-- Whether all eight are digits. -/
theorem digits_values (a0 a1 a2 a3 a4 a5 a6 a7 : UInt8) :
    digits (values (pack a0 a1 a2 a3 a4 a5 a6 a7)) ^^^ pack a0 a1 a2 a3 a4 a5 a6 a7 = 0 ↔
      digit (value a0) = a0 ∧ digit (value a1) = a1 ∧ digit (value a2) = a2 ∧ digit (value a3) = a3 ∧
        digit (value a4) = a4 ∧ digit (value a5) = a5 ∧ digit (value a6) = a6 ∧
        digit (value a7) = a7 := by
  rw [UInt64.xor_eq_zero_iff, values_pack, digits_pack (value_lt _) (value_lt _) (value_lt _)
    (value_lt _) (value_lt _) (value_lt _) (value_lt _) (value_lt _), pack_inj]

/-- `join_pack`'s bytes, put together from the values. -/
theorem pairs (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : UInt8) :
    (value c0).toUInt64 <<< 4 ||| (value c1).toUInt64 ||| (value c2).toUInt64 <<< 12 |||
      (value c3).toUInt64 <<< 8 ||| (value c4).toUInt64 <<< 20 ||| (value c5).toUInt64 <<< 16
      ||| (value c6).toUInt64 <<< 28 ||| (value c7).toUInt64 <<< 24 ||| (value c8).toUInt64
      <<< 36 ||| (value c9).toUInt64 <<< 32 ||| (value c10).toUInt64 <<< 44 ||| (value
      c11).toUInt64 <<< 40 ||| (value c12).toUInt64 <<< 52 ||| (value c13).toUInt64 <<< 48 |||
      (value c14).toUInt64 <<< 60 ||| (value c15).toUInt64 <<< 56 =
      pack (value c0 <<< 4 ||| value c1) (value c2 <<< 4 ||| value c3) (value c4 <<< 4 |||
        value c5) (value c6 <<< 4 ||| value c7) (value c8 <<< 4 ||| value c9) (value c10 <<<
        4 ||| value c11) (value c12 <<< 4 ||| value c13) (value c14 <<< 4 ||| value c15) := by
  rw [value_and c0, value_and c1, value_and c2, value_and c3, value_and c4, value_and c5,
    value_and c6, value_and c7, value_and c8, value_and c9, value_and c10, value_and c11,
    value_and c12, value_and c13, value_and c14, value_and c15]
  generalize value c0 = v0, value c1 = v1, value c2 = v2, value c3 = v3, value c4 = v4,
    value c5 = v5, value c6 = v6, value c7 = v7, value c8 = v8, value c9 = v9, value c10 = v10,
    value c11 = v11, value c12 = v12, value c13 = v13, value c14 = v14, value c15 = v15
  each_bit [pack]

end Hex
