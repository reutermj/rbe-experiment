module

public import Kraken.Mem
public import Kraken.X64.Sha256
public import impl.asm.Sha256.Plain

/-! What the functions of `Kraken.X64.SIMD` and `Kraken.X64.Sha256` do to registers that hold four words. -/

@[expose] public section

namespace Sha256.Asm

open Kraken.X64

/-- A register with four words in it, the first one the lowest. -/
def pack (w0 w1 w2 w3 : UInt32) : BitVec 128 :=
  .ofBitVec32x4 (w0.toBitVec, w1.toBitVec, w2.toBitVec, w3.toBitVec)

/-- What the instructions of these names do to registers of 128 bits, `pshufd` with 14 and `palignr` with 4. -/
def paddd (a b : BitVec 128) : BitVec 128 := BitVec.packedBinOp (simdW := .W128) .W32 (· + ·) a b
def pshufb (a m : BitVec 128) : BitVec 128 := BitVec.shuffleBytes (w := .W128) a m
def pshufd (a : BitVec 128) : BitVec 128 := BitVec.shuffleDwords (w := .W128) a 14
def palignr (hi lo : BitVec 128) : BitVec 128 := BitVec.alignBytes (w := .W128) hi lo 4

/-! ## Lanes -/

theorem getLsbD_lane {w : Nat} (c i j : Nat) (x : BitVec w) (hj : j < c) :
    (x.lane c i).getLsbD j = x.getLsbD (c * i + j) := by
  simp [BitVec.lane, hj]

theorem lane_ofLanes (w : AvxWidth) (laneW : LaneWidth) (f : Fin (w.bits / laneW.bits) → BitVec laneW.bits)
    (h : laneW.bits ≤ w.bits) (i : Nat) (hi : i < w.bits / laneW.bits) :
    (BitVec.ofLanes w laneW f h).lane laneW.bits i = f ⟨i, hi⟩ := by
  have hpos : 0 < laneW.bits := by cases laneW <;> decide
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [getLsbD_lane _ _ _ _ hj, BitVec.ofLanes, BitVec.getLsbD_cast, BitVec.getLsbD_flattenList]
  have hlt : laneW.bits * i + j < laneW.bits * (w.bits / laneW.bits) :=
    Nat.lt_of_lt_of_le (by rw [Nat.mul_succ]; omega) (Nat.mul_le_mul_left laneW.bits hi)
  have e : w.bits / laneW.bits - 1 - (w.bits / laneW.bits - 1 - i) = i := by omega
  simp [Nat.mul_add_div hpos, Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj, hlt, e,
    show w.bits / laneW.bits - 1 - i < w.bits / laneW.bits by omega]

/-- Registers are equal if all their bytes are. -/
theorem bytes_ext {x y : BitVec 128} (h : ∀ i < 16, x.lane 8 i = y.lane 8 i) : x = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have e := congrArg (·.getLsbD (j % 8)) (h (j / 8) (by omega))
  simp only [getLsbD_lane _ _ _ _ (show j % 8 < 8 by omega)] at e
  rwa [show 8 * (j / 8) + j % 8 = j by omega] at e

/-- Registers are equal if all their words are. -/
theorem words_ext {x y : BitVec 128} (h : ∀ i < 4, x.lane 32 i = y.lane 32 i) : x = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have e := congrArg (·.getLsbD (j % 32)) (h (j / 32) (by omega))
  simp only [getLsbD_lane _ _ _ _ (show j % 32 < 32 by omega)] at e
  rwa [show 32 * (j / 32) + j % 32 = j by omega] at e

theorem lane_lane {w : Nat} (x : BitVec w) (i j : Nat) (hj : j < 4) : (x.lane 32 i).lane 8 j = x.lane 8 (4 * i + j) := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [getLsbD_lane _ _ _ _ hk, getLsbD_lane _ _ _ _ (by omega), getLsbD_lane _ _ _ _ hk]
  congr 1; omega

theorem forall_lt_four {P : Nat → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ i < 4, P i
  | 0, _ => h0 | 1, _ => h1 | 2, _ => h2 | 3, _ => h3 | _ + 4, h => by omega

theorem pack_lane (w0 w1 w2 w3 : UInt32) : (pack w0 w1 w2 w3).lane 32 0 = w0.toBitVec ∧ (pack w0 w1 w2 w3).lane 32 1 = w1.toBitVec ∧
    (pack w0 w1 w2 w3).lane 32 2 = w2.toBitVec ∧ (pack w0 w1 w2 w3).lane 32 3 = w3.toBitVec := by
  have h (i : Nat) (hi : i < 4) := lane_ofLanes .W128 .W32
    (Lanes.get (laneW := .W32) (simdW := .W128) (w0.toBitVec, w1.toBitVec, w2.toBitVec, w3.toBitVec)) (by decide) i hi
  exact ⟨h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide)⟩

/-- A register whose words are these. -/
theorem eq_pack {x : BitVec 128} {w0 w1 w2 w3 : UInt32} (h0 : x.lane 32 0 = w0.toBitVec) (h1 : x.lane 32 1 = w1.toBitVec)
    (h2 : x.lane 32 2 = w2.toBitVec) (h3 : x.lane 32 3 = w3.toBitVec) : x = pack w0 w1 w2 w3 := by
  obtain ⟨p0, p1, p2, p3⟩ := pack_lane w0 w1 w2 w3
  exact words_ext (forall_lt_four (h0.trans p0.symm) (h1.trans p1.symm) (h2.trans p2.symm) (h3.trans p3.symm))

theorem unpack (w0 w1 w2 w3 : UInt32) :
    (pack w0 w1 w2 w3).toBitVec32x4 = (w0.toBitVec, w1.toBitVec, w2.toBitVec, w3.toBitVec) := by
  obtain ⟨p0, p1, p2, p3⟩ := pack_lane w0 w1 w2 w3
  show ((pack w0 w1 w2 w3).lane 32 0, (pack w0 w1 w2 w3).lane 32 1, (pack w0 w1 w2 w3).lane 32 2, (pack w0 w1 w2 w3).lane 32 3) = _
  rw [p0, p1, p2, p3]

theorem paddd_pack (a0 a1 a2 a3 b0 b1 b2 b3 : UInt32) :
    paddd (pack a0 a1 a2 a3) (pack b0 b1 b2 b3) =
      pack (a0 + b0) (a1 + b1) (a2 + b2) (a3 + b3) := by
  have ha := unpack a0 a1 a2 a3
  have hb := unpack b0 b1 b2 b3
  simp only [BitVec.toBitVec32x4] at ha hb
  rw [paddd, BitVec.packedBinOp, ha, hb]
  rfl

/-- It takes the upper two words down. -/
theorem pshufd_pack (a0 a1 a2 a3 : UInt32) :
    pshufd (pack a0 a1 a2 a3) = pack a2 a3 a0 a0 := by
  obtain ⟨p0, p1, p2, p3⟩ := pack_lane a0 a1 a2 a3
  have h (i : Nat) (hi : i < 4) := lane_ofLanes .W128 .W32
    (fun ⟨i, _⟩ => (pack a0 a1 a2 a3).lane 32 (4 * (i / 4) + ((14 : BitVec 8).toNat >>> (2 * (i % 4))) % 4)) (by decide) i hi
  exact eq_pack ((h 0 (by decide)).trans p2) ((h 1 (by decide)).trans p3) ((h 2 (by decide)).trans p0) ((h 3 (by decide)).trans p0)

/-- It takes three words of `lo`, and then one of `hi`. -/
theorem palignr_pack (a0 a1 a2 a3 b0 b1 b2 b3 : UInt32) :
    palignr (pack a0 a1 a2 a3) (pack b0 b1 b2 b3) = pack b1 b2 b3 a0 := by
  obtain ⟨p0, -, -, -⟩ := pack_lane a0 a1 a2 a3
  obtain ⟨-, q1, q2, q3⟩ := pack_lane b0 b1 b2 b3
  have h (i : Nat) (hi : i < 16) := lane_ofLanes .W128 .W8
    (fun ⟨i, _⟩ =>
      let j := i % 16 + (4 : BitVec 8).toNat
      if j < 16 then (pack b0 b1 b2 b3).lane 8 (16 * (i / 16) + j)
      else if j < 32 then (pack a0 a1 a2 a3).lane 8 (16 * (i / 16) + j - 16)
      else 0#8) (by decide) i hi
  have key (i : Nat) (hi : i < 4) : (BitVec.alignBytes (w := .W128) (pack a0 a1 a2 a3) (pack b0 b1 b2 b3) 4).lane 32 i =
      if i < 3 then (pack b0 b1 b2 b3).lane 32 (i + 1) else (pack a0 a1 a2 a3).lane 32 (i - 3) := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    have e := congrArg (·.getLsbD (j % 8)) (h (4 * i + j / 8) (by omega))
    simp only [LaneWidth.bits] at e
    rw [getLsbD_lane _ _ _ _ (by omega)] at e
    rw [getLsbD_lane _ _ _ _ hj, show 32 * i + j = 8 * (4 * i + j / 8) + j % 8 by omega]
    refine e.trans ?_
    have e4 : (4 : BitVec 8).toNat = 4 := rfl
    simp only [e4, show (4 * i + j / 8) % 16 = 4 * i + j / 8 by omega, show (4 * i + j / 8) / 16 = 0 by omega]
    split
    · rw [ite_eq_left (by omega), getLsbD_lane _ _ _ _ (by omega), getLsbD_lane _ _ _ _ hj]
      congr 1; omega
    · rw [ite_eq_left (by omega), ite_eq_right (by omega), getLsbD_lane _ _ _ _ (by omega), getLsbD_lane _ _ _ _ hj]
      congr 1; omega
  exact eq_pack ((key 0 (by decide)).trans q1) ((key 1 (by decide)).trans q2) ((key 2 (by decide)).trans q3)
    ((key 3 (by decide)).trans p0)

/-! ## Bytes -/

theorem ofBytes_nat (bs : List UInt8) : Int.ofBytes bs = (Nat.ofBytes bs : Int) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => rw [Int.ofBytes_cons, Nat.ofBytes_cons, ih]; simp

theorem ofBytes_div (bs : List UInt8) (i : Nat) : Nat.ofBytes bs / 256 ^ i % 256 = (bs[i]?.getD 0).toNat := by
  induction bs generalizing i with
  | nil => simp [Nat.ofBytes]
  | cons b bs ih =>
    have := b.toNat_lt
    cases i with
    | zero => simp [Nat.ofBytes_cons]
    | succ i =>
      rw [Nat.ofBytes_cons, Nat.pow_succ', ← Nat.div_div_eq_div_mul, show (Nat.ofBytes bs * 256 + b.toNat) / 256 = Nat.ofBytes bs by omega,
        ih]
      simp

theorem ofBytes_lane (bs : List UInt8) (i : Nat) (hi : i < 16) :
    (BitVec.ofBytes 128 bs).lane 8 i = (bs[i]?.getD 0).toBitVec := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have h := congrArg (·.testBit j) (ofBytes_div bs i)
  simp only [show 256 = 2 ^ 8 from rfl, ← Nat.pow_mul, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, hj, decide_true,
    Bool.true_and] at h
  rw [getLsbD_lane _ _ _ _ hj, BitVec.ofBytes, ofBytes_nat, BitVec.ofInt_natCast, BitVec.getLsbD_ofNat,
    decide_eq_true (show 8 * i + j < 128 by omega), Bool.true_and, Nat.add_comm, h]
  rfl

theorem leBytes_get (x : UInt32) : ∀ j < 4, ((leBytes x)[j]?.getD 0).toBitVec = BitVec.lane 8 j x.toBitVec := by
  apply forall_lt_four <;>
  · apply BitVec.eq_of_toNat_eq
    simp [leBytes, BitVec.lane, Nat.shiftRight_eq_div_pow]

/-- The bytes of four words, loaded. -/
theorem ofBytes_pack (w0 w1 w2 w3 : UInt32) :
    BitVec.ofBytes 128 (leBytes w0 ++ leBytes w1 ++ leBytes w2 ++ leBytes w3) = pack w0 w1 w2 w3 := by
  have l (x : UInt32) : (leBytes x).length = 4 := rfl
  have word (i : Nat) (hi : i < 4) (w : UInt32)
      (h : ∀ j < 4, (leBytes w0 ++ leBytes w1 ++ leBytes w2 ++ leBytes w3)[4 * i + j]? = (leBytes w)[j]?) :
      (BitVec.ofBytes 128 (leBytes w0 ++ leBytes w1 ++ leBytes w2 ++ leBytes w3)).lane 32 i = w.toBitVec := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    have e := congrArg (·.getLsbD (j % 8)) (leBytes_get w (j / 8) (by omega))
    rw [← h _ (by omega), ← ofBytes_lane _ _ (by omega), ← lane_lane _ _ _ (by omega)] at e
    simp only [getLsbD_lane 8 _ _ _ (show j % 8 < 8 by omega)] at e
    rwa [show 8 * (j / 8) + j % 8 = j by omega] at e
  apply eq_pack
  · exact word 0 (by decide) w0 (forall_lt_four rfl rfl rfl rfl)
  · exact word 1 (by decide) w1 (forall_lt_four rfl rfl rfl rfl)
  · exact word 2 (by decide) w2 (forall_lt_four rfl rfl rfl rfl)
  · exact word 3 (by decide) w3 (forall_lt_four rfl rfl rfl rfl)

/-- Storing four words writes their bytes. -/
theorem toBytes_pack (w0 w1 w2 w3 : UInt32) :
    (pack w0 w1 w2 w3).toBytes 16 = leBytes w0 ++ leBytes w1 ++ leBytes w2 ++ leBytes w3 := by
  rw [← ofBytes_pack, BitVec.toBytes, BitVec.ofBytes, BitVec.toInt_ofInt]
  exact Int.toBytes_bmod_ofBytes 16 _ rfl

theorem word_toNat (b0 b1 b2 b3 : UInt8) :
    (word b0 b1 b2 b3).toNat = b0.toFin.val <<< 24 ||| b1.toFin.val <<< 16 ||| b2.toFin.val <<< 8
      ||| b3.toFin.val := by
  have shift (b : UInt8) (n : Nat) (hn : n ≤ 24) : b.toNat <<< n % 2 ^ 32 = b.toNat <<< n := by
    apply Nat.mod_eq_of_lt
    rw [Nat.shiftLeft_eq]
    have := b.toNat_lt
    calc b.toNat * 2 ^ n ≤ b.toNat * 2 ^ 24 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hn)
      _ < 2 ^ 32 := by omega
  simp [word, UInt32.toNat_or, UInt32.toNat_shiftLeft, shift]

theorem word_sum (b0 b1 b2 b3 : UInt8) :
    (word b0 b1 b2 b3).toNat = b3.toNat + 256 * b2.toNat + 65536 * b1.toNat + 16777216 * b0.toNat := by
  have h0 := b0.toNat_lt; have h1 := b1.toNat_lt; have h2 := b2.toNat_lt; have h3 := b3.toNat_lt
  rw [word_toNat]
  have fin (b : UInt8) : b.toFin.val = b.toNat := rfl
  simp only [fin]
  rw [Nat.or_assoc, Nat.or_assoc, ← Nat.shiftLeft_add_eq_or_of_lt (i := 8) (by omega),
    ← Nat.shiftLeft_add_eq_or_of_lt (i := 16) (by simp only [Nat.shiftLeft_eq]; omega),
    ← Nat.shiftLeft_add_eq_or_of_lt (i := 24) (by simp only [Nat.shiftLeft_eq]; omega)]
  simp only [Nat.shiftLeft_eq]
  omega

theorem leBytes_word (b0 b1 b2 b3 : UInt8) : leBytes (word b0 b1 b2 b3) = [b3, b2, b1, b0] := by
  have h0 := b0.toNat_lt; have h1 := b1.toNat_lt; have h2 := b2.toNat_lt; have h3 := b3.toNat_lt
  simp only [leBytes, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · apply UInt8.toNat_inj.mp
    simp [word_sum, Nat.shiftRight_eq_div_pow]
    try omega

/-- A word is the one that its bytes make. -/
theorem word_leBytes (x : UInt32) : word (x >>> 24).toUInt8 (x >>> 16).toUInt8 (x >>> 8).toUInt8 x.toUInt8 = x := by
  apply UInt32.toNat_inj.mp
  have := x.toNat_lt
  simp [word_sum, Nat.shiftRight_eq_div_pow]
  omega

/-- What `pshufb` takes to reverse the bytes of each word. -/
def reversed : List UInt8 := [3, 2, 1, 0, 7, 6, 5, 4, 11, 10, 9, 8, 15, 14, 13, 12]

/-- Sixteen bytes, loaded and each four reversed, are four big-endian words. -/
theorem pshufb_bytes (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : UInt8) :
    pshufb (.ofBytes 128 [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15])
        (.ofBytes 128 reversed) =
      pack (word b0 b1 b2 b3) (word b4 b5 b6 b7) (word b8 b9 b10 b11) (word b12 b13 b14 b15) := by
  rw [← ofBytes_pack]
  simp only [leBytes_word]
  apply bytes_ext
  intro i hi
  have h := lane_ofLanes .W128 .W8
    (fun ⟨i, _⟩ =>
      let index := (BitVec.ofBytes 128 reversed).lane 8 i
      if index.msb then 0#8
      else (BitVec.ofBytes 128 [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15]).lane 8
        (16 * (i / 16) + index.toNat % 16)) (by decide) i hi
  refine h.trans ?_
  simp only [ofBytes_lane _ i hi]
  have r : ∀ i < 16, (reversed[i]?.getD 0).toBitVec.msb = false ∧
      16 * (i / 16) + (reversed[i]?.getD 0).toBitVec.toNat % 16 = 4 * (i / 4) + 3 - i % 4 := by decide
  rw [(r i hi).1, (r i hi).2]
  simp only [Bool.false_eq_true, ite_false]
  rw [ofBytes_lane _ _ (by omega)]
  congr 1
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ => rfl
  | _ + 16, h => omega

/-! ## SHA-256's instructions -/

theorem rotr_toBitVec (x n m : UInt32) (k : Nat) (hn : n.toNat = k) (hm : m.toNat = 32 - k) (hk : 0 < k ∧ k < 32) :
    (rotr x n m).toBitVec = x.toBitVec.rotateRight k := by
  have e1 : (n.toBitVec % 32).toNat = k := by simp [hn]; omega
  have e2 : (m.toBitVec % 32).toNat = 32 - k := by simp [hm]; omega
  rw [BitVec.rotateRight_def, Nat.mod_eq_of_lt hk.2, rotr, UInt32.toBitVec_or, UInt32.toBitVec_shiftRight, UInt32.toBitVec_shiftLeft,
    BitVec.ushiftRight_eq', BitVec.shiftLeft_eq', e1, e2]

/-- The state, as the instructions want it: A, B, E and F in one register, the rest in another. -/
def abef (s : State) : BitVec 128 := pack s.f s.e s.b s.a
def cdgh (s : State) : BitVec 128 := pack s.h s.g s.d s.c

/-- The state as the instructions' description has it. -/
def vars (s : State) : Sha256.WorkingVars :=
  ⟨s.a.toBitVec, s.b.toBitVec, s.c.toBitVec, s.d.toBitVec, s.e.toBitVec, s.f.toBitVec, s.g.toBitVec, s.h.toBitVec⟩

theorem iteration_eq (s : State) (k w : UInt32) : (vars s).iteration 0 (k + w).toBitVec = vars (round s k w) := by
  have hn : ~~~s.e.toBitVec = s.e.toBitVec ^^^ 0xffffffff#32 := BitVec.xor_allOnes.symm
  simp only [Sha256.WorkingVars.iteration, vars, round, Sha256.Sigma0, Sha256.Sigma1, Sha256.ch, Sha256.maj, hn, UInt32.toBitVec_add,
    UInt32.toBitVec_xor, UInt32.toBitVec_and, rotr_toBitVec _ 6 26 6 rfl rfl (by decide), rotr_toBitVec _ 11 21 11 rfl rfl (by decide),
    rotr_toBitVec _ 25 7 25 rfl rfl (by decide), rotr_toBitVec _ 2 30 2 rfl rfl (by decide),
    rotr_toBitVec _ 13 19 13 rfl rfl (by decide), rotr_toBitVec _ 22 10 22 rfl rfl (by decide), UInt32.toBitVec_ofNat,
    Sha256.WorkingVars.mk.injEq, and_true, true_and]
  constructor <;> ac_rfl

/-- `sha256rnds2` does two rounds. -/
theorem rounds2_pack (s : State) (k0 k1 w0 w1 x2 x3 : UInt32) :
    Sha256.rounds2 (cdgh s) (abef s) (pack (k0 + w0) (k1 + w1) x2 x3) = abef (round (round s k0 w0) k1 w1) := by
  have e : ((vars s).iteration 0 (k0 + w0).toBitVec).iteration 0 (k1 + w1).toBitVec = vars (round (round s k0 w0) k1 w1) := by
    rw [iteration_eq, iteration_eq]
  rw [Sha256.rounds2, cdgh, abef, unpack, unpack, unpack]
  show (let v := ((vars s).iteration 0 (k0 + w0).toBitVec).iteration 0 (k1 + w1).toBitVec
    BitVec.ofBitVec32x4 (v.f, v.e, v.b, v.a)) = _
  rw [e]
  rfl

theorem sigma0_eq (x : UInt32) : Sha256.sigma0 x.toBitVec = (rotr x 7 25 ^^^ rotr x 18 14 ^^^ x >>> 3).toBitVec := by
  simp only [Sha256.sigma0, UInt32.toBitVec_xor, rotr_toBitVec _ 7 25 7 rfl rfl (by decide),
    rotr_toBitVec _ 18 14 18 rfl rfl (by decide), UInt32.toBitVec_shiftRight]
  rfl

theorem sigma1_eq (x : UInt32) : Sha256.sigma1 x.toBitVec = (rotr x 17 15 ^^^ rotr x 19 13 ^^^ x >>> 10).toBitVec := by
  simp only [Sha256.sigma1, UInt32.toBitVec_xor, rotr_toBitVec _ 17 15 17 rfl rfl (by decide),
    rotr_toBitVec _ 19 13 19 rfl rfl (by decide), UInt32.toBitVec_shiftRight]
  rfl

theorem nextWord_eq (w0 w1 w9 w14 : UInt32) :
    w0 + (rotr w1 7 25 ^^^ rotr w1 18 14 ^^^ w1 >>> 3) + w9 + (rotr w14 17 15 ^^^ rotr w14 19 13 ^^^ w14 >>> 10) =
      nextWord w0 w1 w9 w14 := by
  simp only [nextWord]
  ac_rfl

/-- `sha256msg1`, `paddd` with the words seven places back, and `sha256msg2` give the next four words of the schedule. -/
theorem msg_pack (a0 a1 a2 a3 b0 b1 b2 b3 c1 c2 c3 d0 d1 d2 d3 : UInt32) :
    Sha256.msg2 (paddd (Sha256.msg1 (pack a0 a1 a2 a3) (pack b0 b1 b2 b3)) (pack c1 c2 c3 d0))
        (pack d0 d1 d2 d3) =
      (let x0 := nextWord a0 a1 c1 d2
       let x1 := nextWord a1 a2 c2 d3
       let x2 := nextWord a2 a3 c3 x0
       let x3 := nextWord a3 b0 d0 x1
       pack x0 x1 x2 x3) := by
  have e : Sha256.msg1 (pack a0 a1 a2 a3) (pack b0 b1 b2 b3) =
      pack (a0 + (rotr a1 7 25 ^^^ rotr a1 18 14 ^^^ a1 >>> 3)) (a1 + (rotr a2 7 25 ^^^ rotr a2 18 14 ^^^ a2 >>> 3))
        (a2 + (rotr a3 7 25 ^^^ rotr a3 18 14 ^^^ a3 >>> 3)) (a3 + (rotr b0 7 25 ^^^ rotr b0 18 14 ^^^ b0 >>> 3)) := by
    rw [Sha256.msg1, unpack, unpack]
    simp only [sigma0_eq, ← UInt32.toBitVec_add]
    rfl
  rw [e, paddd_pack, Sha256.msg2, unpack, unpack]
  simp only [sigma1_eq, ← UInt32.toBitVec_add, nextWord_eq]
  rfl

end Sha256.Asm
