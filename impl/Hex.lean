module

public import Init.Data.ByteArray
public import Init.Data.UInt

/-! Hexadecimal digits, eight at a time: each is a byte of a 64-bit number, the first one lowest. `impl.proofs.Hex` proves that this decodes
each digit, and `spec.claims.Hex` says what is proved of the hash that is read with it. -/

@[expose] public section

namespace Hex

/-- `b` in each byte. -/
@[inline] def each (b : UInt64) : UInt64 := b * 0x0101010101010101

/-- The value of each digit. Of other characters it is some value below 16. -/
@[inline] def values (w : UInt64) : UInt64 :=
  ((w &&& each 15) + (9 : UInt64) * (w >>> 6 &&& each 1)) &&& each 15

/-- The digit for each value below 16, in lowercase. -/
@[inline] def digits (v : UInt64) : UInt64 :=
  v + each 48 + (39 : UInt64) * ((v + each 6) >>> 4 &&& each 1)

/-- The four bytes that eight values stand for, the first one lowest. -/
@[inline] def join (v : UInt64) : UInt64 :=
  let v := (v <<< 4 ||| v >>> 8) &&& 0x00ff00ff00ff00ff
  let v := (v ||| v >>> 8) &&& 0x0000ffff0000ffff
  (v ||| v >>> 16) &&& 0x00000000ffffffff

/-- The eight bytes at `i`, the first one lowest. -/
@[inline] def load (data : ByteArray) (i : USize) (h : i.toNat + 64 ≤ data.size)
    (hs : data.size < USize.size) (k : USize) (hk : k.toNat + 8 ≤ 64) : UInt64 :=
  let at' (j : USize) (hj : j.toNat < 8) : UInt64 := (data.uget (i + k + j) (by
    have hk' : (i + k).toNat = i.toNat + k.toNat := by
      rw [USize.toNat_add, Nat.mod_eq_of_lt (by unfold USize.size at hs; omega)]
    rw [USize.toNat_add, hk', Nat.mod_eq_of_lt (by unfold USize.size at hs; omega)]
    omega)).toUInt64
  at' 0 (by simp) ||| at' 1 (by simp) <<< 8 ||| at' 2 (by simp) <<< 16 ||| at' 3 (by simp) <<< 24
    ||| at' 4 (by simp) <<< 32 ||| at' 5 (by simp) <<< 40 ||| at' 6 (by simp) <<< 48
    ||| at' 7 (by simp) <<< 56

/-- The 32 bytes that the 64 digits at `i` stand for, eight in each number, or `none` if one is not a lowercase digit. -/
@[inline] def decode (data : ByteArray) (i : USize) (h : i.toNat + 64 ≤ data.size)
    (hs : data.size < USize.size) (ok : UInt64 → UInt64 → UInt64 → UInt64 → α) (bad : α) : α :=
  let w0 := load data i h hs 0 (by simp); let w1 := load data i h hs 8 (by simp)
  let w2 := load data i h hs 16 (by simp); let w3 := load data i h hs 24 (by simp)
  let w4 := load data i h hs 32 (by simp); let w5 := load data i h hs 40 (by simp)
  let w6 := load data i h hs 48 (by simp); let w7 := load data i h hs 56 (by simp)
  let v0 := values w0; let v1 := values w1; let v2 := values w2; let v3 := values w3
  let v4 := values w4; let v5 := values w5; let v6 := values w6; let v7 := values w7
  if digits v0 ^^^ w0 ||| digits v1 ^^^ w1 ||| digits v2 ^^^ w2 ||| digits v3 ^^^ w3
      ||| digits v4 ^^^ w4 ||| digits v5 ^^^ w5 ||| digits v6 ^^^ w6 ||| digits v7 ^^^ w7 = 0
  then ok (join v0 ||| join v1 <<< 32) (join v2 ||| join v3 <<< 32) (join v4 ||| join v5 <<< 32)
    (join v6 ||| join v7 <<< 32)
  else bad

end Hex
