module

public import asm.Sha256.Call

/-! Proof that running `Sha256.Asm.program` computes `blocksBytes`, by the instructions' meaning in
`asm.X86`. -/

@[expose] public section

namespace Sha256.Asm

open X86 X86.Instr

/-! ## Rounds and message schedule -/

theorem ror_eq (x n m : UInt32) (h : 32 - n = m) : ror x n = rotr x n m := by
  subst h; rfl

/-- What `sha256rnds2` calls a round is one, for the constant and word added up. -/
theorem shaRound_eq (s : State) (k w : UInt32) :
    shaRound (k + w) s.a s.b s.c s.d s.e s.f s.g s.h = ((round s k w).a, (round s k w).e) := by
  have hn : ~~~s.e = s.e ^^^ 0xffffffff := by
    apply UInt32.toBitVec_inj.mp
    exact BitVec.xor_allOnes.symm
  simp only [shaRound, round, hn, ror_eq _ 6 26 (by decide), ror_eq _ 11 21 (by decide),
    ror_eq _ 25 7 (by decide), ror_eq _ 2 30 (by decide), ror_eq _ 13 19 (by decide),
    ror_eq _ 22 10 (by decide), Prod.mk.injEq]
  constructor <;> ac_rfl

/-- Four rounds. -/
def four (s : State) (k w : V) : State :=
  round (round (round (round s k.x0 w.x0) k.x1 w.x1) k.x2 w.x2) k.x3 w.x3

theorem rnds2_eq (s : State) (k0 k1 w0 w1 : UInt32) (wk : V) (h0 : wk.x0 = k0 + w0)
    (h1 : wk.x1 = k1 + w1) :
    rnds2 (cdgh s) (abef s) wk = abef (round (round s k0 w0) k1 w1) := by
  have e1 := shaRound_eq s k0 w0
  have e2 := shaRound_eq (round s k0 w0) k1 w1
  simp only [rnds2, abef, cdgh, h0, h1, e1]
  have hb : (round s k0 w0).b = s.a := rfl
  have hc : (round s k0 w0).c = s.b := rfl
  have hd : (round s k0 w0).d = s.c := rfl
  have hf : (round s k0 w0).f = s.e := rfl
  have hg : (round s k0 w0).g = s.f := rfl
  have hh : (round s k0 w0).h = s.g := rfl
  rw [hb, hc, hd, hf, hg, hh] at e2
  simp only [e2]
  rfl

/-- After two rounds, the old A, B, E and F are the new C, D, G and H. -/
theorem abef_two (s : State) (k0 k1 w0 w1 : UInt32) :
    abef s = cdgh (round (round s k0 w0) k1 w1) := rfl

/-- The next four words of the schedule. -/
def nextQuarter (w0 w1 w2 w3 : V) : V :=
  let x0 := nextWord w0.x0 w0.x1 w2.x1 w3.x2
  let x1 := nextWord w0.x1 w0.x2 w2.x2 w3.x3
  let x2 := nextWord w0.x2 w0.x3 w2.x3 x0
  let x3 := nextWord w0.x3 w1.x0 w3.x0 x1
  ⟨x0, x1, x2, x3⟩

theorem nextWord_eq (w0 w1 w9 w14 : UInt32) :
    w0 + (ror w1 7 ^^^ ror w1 18 ^^^ w1 >>> 3) + w9 +
      (ror w14 17 ^^^ ror w14 19 ^^^ w14 >>> 10) = nextWord w0 w1 w9 w14 := by
  simp only [nextWord, ror_eq _ 7 25 (by decide), ror_eq _ 18 14 (by decide),
    ror_eq _ 17 15 (by decide), ror_eq _ 19 13 (by decide)]
  ac_rfl

theorem msg_eq (w0 w1 w2 w3 : V) :
    msg2 ((msg1 w0 w1).add ⟨w2.x1, w2.x2, w2.x3, w3.x0⟩) w3 = nextQuarter w0 w1 w2 w3 := by
  simp only [msg2, msg1, V.add, nextWord_eq, nextQuarter]

/-! ## Runs -/

theorem run_append (m : Machine) (a b : List Instr) : run m (a ++ b) = run (run m a) b :=
  List.foldl_append

theorem run_cons (m : Machine) (i : Instr) (is : List Instr) : run m (i :: is) = run (i.exec m) is :=
  rfl

theorem run_nil (m : Machine) : run m [] = m := rfl

theorem fourRounds_run (m : Machine) (s : State) (k : V) (w : Fin 16)
    (hw0 : w ≠ 0)
    (h1 : m.xmm 1 = abef s) (h2 : m.xmm 2 = cdgh s) :
    let m' := run m (fourRounds k w)
    m'.xmm 1 = abef (four s k (m.xmm w)) ∧ m'.xmm 2 = cdgh (four s k (m.xmm w)) ∧
      (∀ r : Fin 16, r ≠ 0 → r ≠ 1 → r ≠ 2 → m'.xmm r = m.xmm r) ∧
      m'.gpr = m.gpr ∧ m'.mem = m.mem := by
  have e1 := rnds2_eq s k.x0 k.x1 (m.xmm w).x0 (m.xmm w).x1 (k.add (m.xmm w)) rfl rfl
  have e2 := rnds2_eq (round (round s k.x0 (m.xmm w).x0) k.x1 (m.xmm w).x1) k.x2 k.x3
    (m.xmm w).x2 (m.xmm w).x3
    ⟨(k.add (m.xmm w)).x2, (k.add (m.xmm w)).x3, (k.add (m.xmm w)).x0, (k.add (m.xmm w)).x0⟩ rfl rfl
  rw [← abef_two] at e2
  simp only [fourRounds, run_cons, run_nil, exec, Machine.set]
  refine ⟨?_, ?_, fun r r0 r1 r2 => ?_, trivial, trivial⟩
  · simp [hw0, h1, h2, e1, e2, V.lane, four]
  · simp [hw0, h1, h2, e1]
    rfl
  · simp [r0, r1, r2]

theorem schedule_run (m : Machine) (w0 w1 w2 w3 : Fin 16) (h7 : 7 ∉ [w0, w1, w2, w3])
    (h2 : w2 ≠ w0) (h3 : w3 ≠ w0) :
    let m' := run m (schedule w0 w1 w2 w3)
    m'.xmm w0 = nextQuarter (m.xmm w0) (m.xmm w1) (m.xmm w2) (m.xmm w3) ∧
      (∀ r : Fin 16, r ≠ w0 → r ≠ 7 → m'.xmm r = m.xmm r) ∧
      m'.gpr = m.gpr ∧ m'.mem = m.mem := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at h7
  obtain ⟨h70, -, h72, h73⟩ := h7
  simp only [schedule, run_cons, run_nil, exec, Machine.set]
  refine ⟨?_, fun r r0 r7 => ?_, trivial, trivial⟩
  · simp [Ne.symm h70, Ne.symm h72, Ne.symm h73, h2, h3, ← msg_eq]
  · simp [r0, r7]

/-- That the machine holds the state `s` and these words, and otherwise what `m0` did, but for the
registers the program computes in. -/
structure Holds (m0 m : Machine) (s : State) (w0 w1 w2 w3 : V) : Prop where
  state1 : m.xmm 1 = abef s
  state2 : m.xmm 2 = cdgh s
  words3 : m.xmm 3 = w0
  words4 : m.xmm 4 = w1
  words5 : m.xmm 5 = w2
  words6 : m.xmm 6 = w3
  rest : ∀ r : Fin 16, 8 ≤ r → m.xmm r = m0.xmm r
  gpr : m.gpr = m0.gpr
  mem : m.mem = m0.mem

theorem Holds.fourRounds {m0 m : Machine} {s : State} {w0 w1 w2 w3 : V}
    (h : Holds m0 m s w0 w1 w2 w3) (k : V) (r : Fin 16) (hr : r ≠ 0) :
    Holds m0 (run m (fourRounds k r)) (four s k (m.xmm r)) w0 w1 w2 w3 := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := fourRounds_run m s k r hr h.state1 h.state2
  have other (q : Fin 16) (hq : 3 ≤ q) : (run m (Asm.fourRounds k r)).xmm q = m.xmm q :=
    e3 q (by omega) (by omega) (by omega)
  exact ⟨e1, e2, (other 3 (by decide)).trans h.words3, (other 4 (by decide)).trans h.words4,
    (other 5 (by decide)).trans h.words5, (other 6 (by decide)).trans h.words6,
    fun q hq => (other q (by omega)).trans (h.rest q hq), e4.trans h.gpr, e5.trans h.mem⟩

/-- `rounds`, in quarters. -/
def quarterRounds (s : State) (k : Words) (w0 w1 w2 w3 : V) : State :=
  four (four (four (four s ⟨k.w0, k.w1, k.w2, k.w3⟩ w0) ⟨k.w4, k.w5, k.w6, k.w7⟩ w1)
    ⟨k.w8, k.w9, k.w10, k.w11⟩ w2) ⟨k.w12, k.w13, k.w14, k.w15⟩ w3

theorem Holds.firstRounds {m0 m : Machine} {s : State} {w0 w1 w2 w3 : V}
    (h : Holds m0 m s w0 w1 w2 w3) (k : Words) :
    Holds m0 (run m (firstRounds k)) (quarterRounds s k w0 w1 w2 w3) w0 w1 w2 w3 := by
  simp only [Asm.firstRounds, run_append]
  have a := h.fourRounds ⟨k.w0, k.w1, k.w2, k.w3⟩ 3 (by decide)
  rw [h.words3] at a
  have b := a.fourRounds ⟨k.w4, k.w5, k.w6, k.w7⟩ 4 (by decide)
  rw [a.words4] at b
  have c := b.fourRounds ⟨k.w8, k.w9, k.w10, k.w11⟩ 5 (by decide)
  rw [b.words5] at c
  have d := c.fourRounds ⟨k.w12, k.w13, k.w14, k.w15⟩ 6 (by decide)
  rw [c.words6] at d
  exact d

theorem Holds.schedule {m0 m : Machine} {s : State} {w0 w1 w2 w3 : V}
    (h : Holds m0 m s w0 w1 w2 w3) (r0 r1 r2 r3 : Fin 16) (hr : r0 ≠ 7 ∧ r1 ≠ 7 ∧ r2 ≠ 7 ∧ r3 ≠ 7)
    (h2 : r2 ≠ r0) (h3 : r3 ≠ r0) (h0 : 3 ≤ r0 ∧ r0 ≤ 6) :
    let m' := run m (schedule r0 r1 r2 r3)
    let x := nextQuarter (m.xmm r0) (m.xmm r1) (m.xmm r2) (m.xmm r3)
    Holds m0 m' s (if r0 = 3 then x else w0) (if r0 = 4 then x else w1)
      (if r0 = 5 then x else w2) (if r0 = 6 then x else w3) := by
  obtain ⟨e1, e2, e3, e4⟩ := schedule_run m r0 r1 r2 r3
    (by simp [Ne.symm hr.1, Ne.symm hr.2.1, Ne.symm hr.2.2.1, Ne.symm hr.2.2.2]) h2 h3
  intro m' x
  have word (q : Fin 16) (v : V) (hq : m.xmm q = v) (h7 : q ≠ 7) :
      m'.xmm q = if r0 = q then x else v := by
    split
    · next h => exact h ▸ e1
    · next h => exact (e2 q (Ne.symm h) h7).trans hq
  refine ⟨(e2 1 (by omega) (by decide)).trans h.state1, (e2 2 (by omega) (by decide)).trans h.state2,
    word 3 _ h.words3 (by decide), word 4 _ h.words4 (by decide), word 5 _ h.words5 (by decide),
    word 6 _ h.words6 (by decide), fun q hq => (e2 q (by omega) (by omega)).trans (h.rest q hq),
    e3.trans h.gpr, e4.trans h.mem⟩

/-- The four quarters of a block. -/
def q0 (w : Words) : V := ⟨w.w0, w.w1, w.w2, w.w3⟩
def q1 (w : Words) : V := ⟨w.w4, w.w5, w.w6, w.w7⟩
def q2 (w : Words) : V := ⟨w.w8, w.w9, w.w10, w.w11⟩
def q3 (w : Words) : V := ⟨w.w12, w.w13, w.w14, w.w15⟩

theorem quarterRounds_eq (s : State) (k w : Words) :
    quarterRounds s k (q0 w) (q1 w) (q2 w) (q3 w) = rounds s k w := rfl

theorem Holds.nextRounds {m0 m : Machine} {s : State} {w : Words}
    (h : Holds m0 m s (q0 w) (q1 w) (q2 w) (q3 w)) (k : Words) :
    let w' := nextWords w
    Holds m0 (run m (nextRounds k)) (rounds s k w') (q0 w') (q1 w') (q2 w') (q3 w') := by
  simp only [Asm.nextRounds, run_append]
  have a := h.schedule 3 4 5 6 (by decide) (by decide) (by decide) (by decide)
  simp only [h.words3, h.words4, h.words5, h.words6] at a
  have a' := a.fourRounds ⟨k.w0, k.w1, k.w2, k.w3⟩ 3 (by decide)
  rw [a.words3] at a'
  have b := a'.schedule 4 5 6 3 (by decide) (by decide) (by decide) (by decide)
  simp only [a'.words3, a'.words4, a'.words5, a'.words6] at b
  have b' := b.fourRounds ⟨k.w4, k.w5, k.w6, k.w7⟩ 4 (by decide)
  rw [b.words4] at b'
  have c := b'.schedule 5 6 3 4 (by decide) (by decide) (by decide) (by decide)
  simp only [b'.words3, b'.words4, b'.words5, b'.words6] at c
  have c' := c.fourRounds ⟨k.w8, k.w9, k.w10, k.w11⟩ 5 (by decide)
  rw [c.words5] at c'
  have d := c'.schedule 6 3 4 5 (by decide) (by decide) (by decide) (by decide)
  simp only [c'.words3, c'.words4, c'.words5, c'.words6] at d
  have d' := d.fourRounds ⟨k.w12, k.w13, k.w14, k.w15⟩ 6 (by decide)
  rw [d.words6] at d'
  exact d'

/-! ## Bytes -/

theorem le_toNat (b0 b1 b2 b3 : UInt8) :
    (le b0 b1 b2 b3).toNat = b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat := by
  have := b0.toNat_lt; have := b1.toNat_lt; have := b2.toNat_lt; have := b3.toNat_lt
  simp only [le, UInt32.toNat_ofNat']
  omega

theorem byte_le (b0 b1 b2 b3 : UInt8) : byte (le b0 b1 b2 b3) 0 = b0 ∧ byte (le b0 b1 b2 b3) 1 = b1 ∧
    byte (le b0 b1 b2 b3) 2 = b2 ∧ byte (le b0 b1 b2 b3) 3 = b3 := by
  have := b0.toNat_lt; have := b1.toNat_lt; have := b2.toNat_lt; have := b3.toNat_lt
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · apply UInt8.toNat_inj.mp
    simp only [byte, le_toNat, UInt8.toNat_ofNat']
    omega

theorem le_byte (x : UInt32) : le (byte x 0) (byte x 1) (byte x 2) (byte x 3) = x := by
  apply UInt32.toNat_inj.mp
  have := x.toNat_lt
  simp only [le_toNat, byte, UInt8.toNat_ofNat']
  omega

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

theorem le_eq_word (b0 b1 b2 b3 : UInt8) : le b3 b2 b1 b0 = word b0 b1 b2 b3 := by
  apply UInt32.toNat_inj.mp
  have h0 := b0.toNat_lt; have h1 := b1.toNat_lt; have h2 := b2.toNat_lt; have h3 := b3.toNat_lt
  rw [le_toNat, word_toNat]
  have fin (b : UInt8) : b.toFin.val = b.toNat := rfl
  simp only [fin]
  rw [Nat.or_assoc, Nat.or_assoc, ← Nat.shiftLeft_add_eq_or_of_lt (i := 8) (by omega),
    ← Nat.shiftLeft_add_eq_or_of_lt (i := 16) (by simp only [Nat.shiftLeft_eq]; omega),
    ← Nat.shiftLeft_add_eq_or_of_lt (i := 24) (by simp only [Nat.shiftLeft_eq]; omega)]
  simp only [Nat.shiftLeft_eq]
  omega

/-- Loading 16 bytes and swapping them gives four big-endian words. -/
theorem shuffle_load (mem : Mem) (a : UInt64) :
    (mem.load a).shuffle swapBytes =
      ⟨word (mem (a + 0)) (mem (a + 1)) (mem (a + 2)) (mem (a + 3)),
        word (mem (a + 4)) (mem (a + 5)) (mem (a + 6)) (mem (a + 7)),
        word (mem (a + 8)) (mem (a + 9)) (mem (a + 10)) (mem (a + 11)),
        word (mem (a + 12)) (mem (a + 13)) (mem (a + 14)) (mem (a + 15))⟩ := by
  simp only [← le_eq_word]
  have key (v : V) : v.shuffle swapBytes =
      ⟨le (byte v.x0 3) (byte v.x0 2) (byte v.x0 1) (byte v.x0 0),
        le (byte v.x1 3) (byte v.x1 2) (byte v.x1 1) (byte v.x1 0),
        le (byte v.x2 3) (byte v.x2 2) (byte v.x2 1) (byte v.x2 0),
        le (byte v.x3 3) (byte v.x3 2) (byte v.x3 1) (byte v.x3 0)⟩ := rfl
  simp [key, Mem.load, byte_le]

/-! ## The loop -/

/-- That `mem` holds bytes `i` to `i + len - 1` of `data` at `a`. -/
def At (mem : Mem) (a : UInt64) (data : ByteArray) (i len : Nat) : Prop :=
  ∀ k, k < len → mem (a + k.toUInt64) = data.data[i + k]?.getD 0

theorem loadBlock_run (m : Machine) (data : ByteArray) (i : Nat)
    (hmem : At m.mem (m.gpr .rsi) data i 64) (h10 : m.xmm 10 = swapBytes) :
    let m' := run m loadBlock
    let w := Sha256.load data i
    m'.xmm 3 = q0 w ∧ m'.xmm 4 = q1 w ∧ m'.xmm 5 = q2 w ∧ m'.xmm 6 = q3 w ∧
      (∀ r : Fin 16, r < 3 ∨ 6 < r → m'.xmm r = m.xmm r) ∧ m'.gpr = m.gpr ∧ m'.mem = m.mem := by
  simp only [loadBlock, run_cons, run_nil, exec, Machine.set]
  have b (o k : UInt64) (n : Nat) (hn : n < 64) (h : o + k = n.toUInt64) :
      m.mem (m.gpr .rsi + o + k) = data.data[i + n]?.getD 0 := by
    rw [UInt64.add_assoc, h]; exact hmem n hn
  refine ⟨?_, ?_, ?_, ?_, fun r hr => ?_, trivial, trivial⟩
  · simp only [Fin.isValue, h10, ↓reduceIte, Fin.reduceEq, shuffle_load]
    rw [b 0 0 0 (by omega) (by decide), b 0 1 1 (by omega) (by decide), b 0 2 2 (by omega) (by decide),
      b 0 3 3 (by omega) (by decide), b 0 4 4 (by omega) (by decide), b 0 5 5 (by omega) (by decide),
      b 0 6 6 (by omega) (by decide), b 0 7 7 (by omega) (by decide), b 0 8 8 (by omega) (by decide),
      b 0 9 9 (by omega) (by decide), b 0 10 10 (by omega) (by decide), b 0 11 11 (by omega) (by decide),
      b 0 12 12 (by omega) (by decide), b 0 13 13 (by omega) (by decide),
      b 0 14 14 (by omega) (by decide), b 0 15 15 (by omega) (by decide)]
    rfl
  · simp only [Fin.isValue, h10, ↓reduceIte, Fin.reduceEq, shuffle_load]
    rw [b 16 0 16 (by omega) (by decide), b 16 1 17 (by omega) (by decide), b 16 2 18 (by omega) (by decide),
      b 16 3 19 (by omega) (by decide), b 16 4 20 (by omega) (by decide), b 16 5 21 (by omega) (by decide),
      b 16 6 22 (by omega) (by decide), b 16 7 23 (by omega) (by decide), b 16 8 24 (by omega) (by decide),
      b 16 9 25 (by omega) (by decide), b 16 10 26 (by omega) (by decide), b 16 11 27 (by omega) (by decide),
      b 16 12 28 (by omega) (by decide), b 16 13 29 (by omega) (by decide),
      b 16 14 30 (by omega) (by decide), b 16 15 31 (by omega) (by decide)]
    rfl
  · simp only [Fin.isValue, h10, ↓reduceIte, Fin.reduceEq, shuffle_load]
    rw [b 32 0 32 (by omega) (by decide), b 32 1 33 (by omega) (by decide), b 32 2 34 (by omega) (by decide),
      b 32 3 35 (by omega) (by decide), b 32 4 36 (by omega) (by decide), b 32 5 37 (by omega) (by decide),
      b 32 6 38 (by omega) (by decide), b 32 7 39 (by omega) (by decide), b 32 8 40 (by omega) (by decide),
      b 32 9 41 (by omega) (by decide), b 32 10 42 (by omega) (by decide), b 32 11 43 (by omega) (by decide),
      b 32 12 44 (by omega) (by decide), b 32 13 45 (by omega) (by decide),
      b 32 14 46 (by omega) (by decide), b 32 15 47 (by omega) (by decide)]
    rfl
  · simp only [Fin.isValue, h10, ↓reduceIte, Fin.reduceEq, shuffle_load]
    rw [b 48 0 48 (by omega) (by decide), b 48 1 49 (by omega) (by decide), b 48 2 50 (by omega) (by decide),
      b 48 3 51 (by omega) (by decide), b 48 4 52 (by omega) (by decide), b 48 5 53 (by omega) (by decide),
      b 48 6 54 (by omega) (by decide), b 48 7 55 (by omega) (by decide), b 48 8 56 (by omega) (by decide),
      b 48 9 57 (by omega) (by decide), b 48 10 58 (by omega) (by decide), b 48 11 59 (by omega) (by decide),
      b 48 12 60 (by omega) (by decide), b 48 13 61 (by omega) (by decide),
      b 48 14 62 (by omega) (by decide), b 48 15 63 (by omega) (by decide)]
    rfl
  · have h3 : r ≠ 3 := by omega
    have h4 : r ≠ 4 := by omega
    have h5 : r ≠ 5 := by omega
    have h6 : r ≠ 6 := by omega
    simp [h3, h4, h5, h6]

/-- That a loop's body compresses one block. -/
def Compresses (body : List Instr) : Prop :=
  ∀ (m : Machine) (s : State) (data : ByteArray) (i : Nat), At m.mem (m.gpr .rsi) data i 64 →
    m.xmm 10 = swapBytes → m.xmm 1 = abef s → m.xmm 2 = cdgh s →
    let m' := run m body
    let t := compress s (Sha256.load data i)
    m'.xmm 1 = abef t ∧ m'.xmm 2 = cdgh t ∧ m'.xmm 10 = swapBytes ∧
      m'.gpr .rsi = m.gpr .rsi + 64 ∧ m'.gpr .rdi = m.gpr .rdi ∧ m'.gpr .rdx = m.gpr .rdx ∧
      m'.mem = m.mem

theorem body_run : Compresses program.body := by
  intro m s data i hmem h10 h1 h2
  simp only [program, run_append]
  generalize hm1 : run m [mov 8 1, mov 9 2] = m1
  have a1 : m1.xmm 1 = abef s := by simp [← hm1, run_cons, run_nil, exec, Machine.set, h1]
  have a2 : m1.xmm 2 = cdgh s := by simp [← hm1, run_cons, run_nil, exec, Machine.set, h2]
  have a8 : m1.xmm 8 = abef s := by simp [← hm1, run_cons, run_nil, exec, Machine.set, h1]
  have a9 : m1.xmm 9 = cdgh s := by simp [← hm1, run_cons, run_nil, exec, Machine.set, h2]
  have a10 : m1.xmm 10 = swapBytes := by simp [← hm1, run_cons, run_nil, exec, Machine.set, h10]
  have ag : m1.gpr = m.gpr := by rw [← hm1]; rfl
  have am : m1.mem = m.mem := by rw [← hm1]; rfl
  obtain ⟨b3, b4, b5, b6, br, bg, bm⟩ := loadBlock_run m1 data i (by rw [ag, am]; exact hmem) a10
  generalize run m1 loadBlock = m2 at *
  have h0 : Holds m2 m2 s (q0 (Sha256.load data i)) (q1 (Sha256.load data i))
      (q2 (Sha256.load data i)) (q3 (Sha256.load data i)) :=
    ⟨(br 1 (by decide)).trans a1, (br 2 (by decide)).trans a2, b3, b4, b5, b6, fun _ _ => rfl, rfl, rfl⟩
  have h1 := h0.firstRounds k0
  rw [quarterRounds_eq] at h1
  have h2 := h1.nextRounds k1
  have h3 := h2.nextRounds k2
  have h4 := h3.nextRounds k3
  generalize run (run (run (run m2 (Asm.firstRounds k0)) (Asm.nextRounds k1)) (Asm.nextRounds k2))
    (Asm.nextRounds k3) = m3 at *
  have c8 : m3.xmm 8 = abef s := (h4.rest 8 (by decide)).trans ((br 8 (by decide)).trans a8)
  have c9 : m3.xmm 9 = cdgh s := (h4.rest 9 (by decide)).trans ((br 9 (by decide)).trans a9)
  have c10 : m3.xmm 10 = swapBytes := (h4.rest 10 (by decide)).trans ((br 10 (by decide)).trans a10)
  have cg : m3.gpr = m.gpr := h4.gpr.trans (bg.trans ag)
  have cm : m3.mem = m.mem := h4.mem.trans (bm.trans am)
  have e1 := h4.state1
  have e2 := h4.state2
  simp only [run_cons, run_nil, exec, Machine.set]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, cm⟩
  · simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, e1, c8]
    simp only [V.add, abef, compress, V.mk.injEq]
    exact ⟨UInt32.add_comm .., UInt32.add_comm .., UInt32.add_comm .., UInt32.add_comm ..⟩
  · simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, e2, c9]
    simp only [V.add, cdgh, compress, V.mk.injEq]
    exact ⟨UInt32.add_comm .., UInt32.add_comm .., UInt32.add_comm .., UInt32.add_comm ..⟩
  · simp [c10]
  · simp [cg]
  · simp [cg]
  · simp [cg]

theorem dec_gpr (m : Machine) : m.dec.gpr .rdx = m.gpr .rdx - 1 ∧ m.dec.gpr .rsi = m.gpr .rsi ∧
    m.dec.gpr .rdi = m.gpr .rdi := ⟨rfl, rfl, rfl⟩

theorem one_sub_one : (0 + 1 : Nat).toUInt64 - 1 = 0 := by decide

theorem succ_sub_one (k : Nat) :
    (k + 1 + 1).toUInt64 - 1 = (k + 1).toUInt64 := by
  have h : (k + 1 + 1).toUInt64 = (k + 1).toUInt64 + 1 := UInt64.ofNat_add (k + 1) 1
  rw [h, UInt64.add_sub_cancel]

theorem succ_ne_zero (k : Nat) (hk : k + 1 < 2 ^ 64) : (k + 1).toUInt64 ≠ 0 := by
  intro h
  have h := congrArg UInt64.toNat h
  rw [Nat.toUInt64_eq, UInt64.toNat_ofNat_of_lt' hk] at h
  exact Nat.succ_ne_zero k h

/-- Memory that holds some bytes holds, `n` further, the bytes from the `n`th on. -/
theorem At.drop {mem : Mem} {a : UInt64} {data : ByteArray} {i len : Nat} (n : Nat)
    (h : At mem a data i (n + len)) : At mem (a + n.toUInt64) data (i + n) len := by
  intro j hj
  have e : a + n.toUInt64 + j.toUInt64 = a + (n + j).toUInt64 := by
    rw [UInt64.add_assoc]
    exact congrArg (a + ·) (UInt64.ofNat_add n j).symm
  rw [e, h (n + j) (Nat.add_lt_add_left hj n), Nat.add_assoc]

theorem At.take {mem : Mem} {a : UInt64} {data : ByteArray} {i len : Nat} (n : Nat)
    (h : At mem a data i len) (hn : n ≤ len) : At mem a data i n :=
  fun k hk => h k (Nat.lt_of_lt_of_le hk hn)

/-- The loop compresses all blocks, and ends after as many rounds. -/
theorem loop_run {body : List Instr} (hb : Compresses body) (data : ByteArray) (k : Nat)
    (hk : k + 1 < 2 ^ 64) (m : Machine) (s : State) (i : Nat)
    (hrdx : m.gpr .rdx = (k + 1).toUInt64)
    (hmem : At m.mem (m.gpr .rsi) data i (64 * (k + 1))) (h10 : m.xmm 10 = swapBytes)
    (h1 : m.xmm 1 = abef s) (h2 : m.xmm 2 = cdgh s) :
    ∃ m', loop body (k + 1) m = some m' ∧ m'.xmm 1 = abef (blocks data (k + 1) i s) ∧
      m'.xmm 2 = cdgh (blocks data (k + 1) i s) ∧ m'.gpr .rdi = m.gpr .rdi ∧ m'.mem = m.mem := by
  induction k generalizing m s i with
  | zero =>
    obtain ⟨b1, b2, -, -, bi, bx, bm⟩ := hb m s data i (hmem.take 64 (by omega)) h10 h1 h2
    have h0 : (run m body).dec.gpr .rdx = 0 := by rw [(dec_gpr _).1, bx, hrdx, one_sub_one]
    refine ⟨(run m body).dec, ?_, ?_, ?_, bi, bm⟩
    · rw [loop]; exact ite_eq_left h0
    · rw [blocks, blocks]; exact b1
    · rw [blocks, blocks]; exact b2
  | succ k ih =>
    obtain ⟨b1, b2, b10, bs, bi, bx, bm⟩ := hb m s data i (hmem.take 64 (by omega)) h10 h1 h2
    have hx : (run m body).dec.gpr .rdx = (k + 1).toUInt64 := by
      rw [(dec_gpr _).1, bx, hrdx, succ_sub_one k]
    have hne : (run m body).dec.gpr .rdx ≠ 0 := by rw [hx]; exact succ_ne_zero k (by omega)
    have hmem' : At (run m body).dec.mem ((run m body).dec.gpr .rsi) data (i + 64) (64 * (k + 1)) := by
      rw [show (run m body).dec.mem = m.mem from bm, (dec_gpr _).2.1, bs]
      rw [show 64 * (k + 1 + 1) = 64 + 64 * (k + 1) by omega] at hmem
      exact hmem.drop 64
    obtain ⟨m', e, r1, r2, ri, rm⟩ := ih (by omega) (run m body).dec
      (compress s (Sha256.load data i)) (i + 64) hx hmem' b10 b1 b2
    refine ⟨m', ?_, ?_, ?_, ri.trans bi, rm.trans bm⟩
    · rw [loop]; exact (ite_eq_right hne).trans e
    · rw [blocks]; exact r1
    · rw [blocks]; exact r2

/-! ## The state in memory -/

theorem encode_get (s : State) (k : Nat) (hk : k < 32) :
    (encode s).data[k]?.getD 0 = if k < 16 then (abef s).byte k else (cdgh s).byte (k - 16) := by
  simp only [encode, V.bytes, List.getElem?_toArray]
  split
  · next h => rw [List.getElem?_append_left (by simpa using h)]; simp [h]
  · next h =>
    rw [List.getElem?_append_right (by simpa using h)]
    simp [show k - 16 < 16 by omega]

theorem decode_encode (s : State) : decode (encode s) = s := by
  have g := encode_get s
  simp only [decode, g _ (show 0 < 32 by omega), g _ (show 1 < 32 by omega), g _ (show 2 < 32 by omega),
    g _ (show 3 < 32 by omega), g _ (show 4 < 32 by omega), g _ (show 5 < 32 by omega),
    g _ (show 6 < 32 by omega), g _ (show 7 < 32 by omega), g _ (show 8 < 32 by omega),
    g _ (show 9 < 32 by omega), g _ (show 10 < 32 by omega), g _ (show 11 < 32 by omega),
    g _ (show 12 < 32 by omega), g _ (show 13 < 32 by omega), g _ (show 14 < 32 by omega),
    g _ (show 15 < 32 by omega), g _ (show 16 < 32 by omega), g _ (show 17 < 32 by omega),
    g _ (show 18 < 32 by omega), g _ (show 19 < 32 by omega), g _ (show 20 < 32 by omega),
    g _ (show 21 < 32 by omega), g _ (show 22 < 32 by omega), g _ (show 23 < 32 by omega),
    g _ (show 24 < 32 by omega), g _ (show 25 < 32 by omega), g _ (show 26 < 32 by omega),
    g _ (show 27 < 32 by omega), g _ (show 28 < 32 by omega), g _ (show 29 < 32 by omega),
    g _ (show 30 < 32 by omega), g _ (show 31 < 32 by omega)]
  exact State.ext (le_byte s.a) (le_byte s.b) (le_byte s.c) (le_byte s.d) (le_byte s.e) (le_byte s.f)
    (le_byte s.g) (le_byte s.h)

theorem load_state (mem : Mem) (a : UInt64) (state : ByteArray) (h : At mem a state 0 32) :
    mem.load a = abef (decode state) ∧ mem.load (a + 16) = cdgh (decode state) := by
  have b (k : UInt64) (n : Nat) (hn : n < 32) (hk : k = n.toUInt64) :
      mem (a + k) = state.data[n]?.getD 0 := by
    rw [hk]; simpa using h n hn
  constructor
  · simp only [Mem.load]
    rw [b 0 0 (by omega) rfl, b 1 1 (by omega) rfl, b 2 2 (by omega) rfl, b 3 3 (by omega) rfl,
      b 4 4 (by omega) rfl, b 5 5 (by omega) rfl, b 6 6 (by omega) rfl, b 7 7 (by omega) rfl,
      b 8 8 (by omega) rfl, b 9 9 (by omega) rfl, b 10 10 (by omega) rfl, b 11 11 (by omega) rfl,
      b 12 12 (by omega) rfl, b 13 13 (by omega) rfl, b 14 14 (by omega) rfl, b 15 15 (by omega) rfl]
    rfl
  · simp only [Mem.load, UInt64.add_assoc]
    rw [b (16 + 0) 16 (by omega) rfl, b (16 + 1) 17 (by omega) rfl, b (16 + 2) 18 (by omega) rfl,
      b (16 + 3) 19 (by omega) rfl, b (16 + 4) 20 (by omega) rfl, b (16 + 5) 21 (by omega) rfl,
      b (16 + 6) 22 (by omega) rfl, b (16 + 7) 23 (by omega) rfl, b (16 + 8) 24 (by omega) rfl,
      b (16 + 9) 25 (by omega) rfl, b (16 + 10) 26 (by omega) rfl, b (16 + 11) 27 (by omega) rfl,
      b (16 + 12) 28 (by omega) rfl, b (16 + 13) 29 (by omega) rfl, b (16 + 14) 30 (by omega) rfl,
      b (16 + 15) 31 (by omega) rfl]
    rfl

theorem store_state (mem : Mem) (a : UInt64) (s : State) :
    At ((mem.store (a + 0) (abef s)).store (a + 16) (cdgh s)) a (encode s) 0 32 := by
  intro k hk
  rw [Nat.zero_add, encode_get s k hk]
  have e0 : a + k.toUInt64 - (a + 0) = k.toUInt64 := by grind
  have e16 : a + k.toUInt64 - (a + 16) = k.toUInt64 - 16 := by grind
  simp only [Mem.store, e0, e16]
  have key : ∀ k < 32, (k.toUInt64 - 16 < 16 ↔ ¬k < 16) ∧ (k.toUInt64 < 16 ↔ k < 16) ∧
      k.toUInt64.toNat = k ∧ (16 ≤ k → (k.toUInt64 - 16).toNat = k - 16) := by decide +kernel
  obtain ⟨k1, k2, k3, k4⟩ := key k hk
  by_cases h : k < 16
  · simp only [k1, k2, h, not_true_eq_false, ite_false, ite_true, k3]
  · simp only [k1, h, not_false_eq_true, ite_true, ite_false, k4 (by omega)]

/-- **The program computes `blocksBytes`.** Called with the state at `rdi`, and at `rsi` the blocks
of `data` from byte `i` on, `n` of them, it ends, leaves the new state at `rdi`, and changes no
other memory. -/
theorem program_correct (m : Machine) (state data : ByteArray) (i n : USize)
    (hstate : At m.mem (m.gpr .rdi) state 0 32)
    (hdata : At m.mem (m.gpr .rsi) data i.toNat (64 * n.toNat))
    (hn : m.gpr .rdx = n.toUInt64)
    (hs : state.size = 32) (h0 : n ≠ 0) (hi : i.toNat + 64 * n.toNat ≤ data.size) :
    ∃ m', program.exec n.toNat m = some m' ∧
      At m'.mem (m.gpr .rdi) (blocksBytes state data i n) 0 32 ∧
      ∀ p, 32 ≤ p - m.gpr .rdi → m'.mem p = m.mem p := by
  have hpos : n.toNat ≠ 0 := fun h => h0 (USize.toNat_inj.mp h)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos
  have hlt : n.toNat < 2 ^ 64 := by rw [← USize.toNat_toUInt64]; exact UInt64.toNat_lt _
  obtain ⟨l1, l2⟩ := load_state m.mem (m.gpr .rdi) state hstate
  generalize hm1 : run m program.before = m1
  have a1 : m1.xmm 1 = abef (decode state) := by
    simp [← hm1, program, run_cons, run_nil, exec, Machine.set, l1]
  have a2 : m1.xmm 2 = cdgh (decode state) := by
    simp [← hm1, program, run_cons, run_nil, exec, Machine.set, l2]
  have a10 : m1.xmm 10 = swapBytes := by
    simp [← hm1, program, run_cons, run_nil, exec, Machine.set]
  have ag : m1.gpr = m.gpr := by rw [← hm1]; rfl
  have am : m1.mem = m.mem := by rw [← hm1]; rfl
  obtain ⟨m2, e, r1, r2, ri, rm⟩ := loop_run body_run data k (by omega) m1 (decode state) i.toNat
    (by rw [ag, hn]; apply UInt64.toNat_inj.mp; simp; omega)
    (by rw [ag, am]; rw [hk] at hdata; exact hdata) a10 a1 a2
  refine ⟨run m2 program.after, by simp only [Program.exec, hm1, hk, e, Option.map_some], ?_, ?_⟩
  · have : blocksBytes state data i n = encode (blocks data (k + 1) i.toNat (decode state)) := by
      rw [blocksBytes, ite_eq_left ⟨hs, h0, hi⟩, hk]
    rw [this]
    simp only [program, run_cons, run_nil, exec, r1, r2, ri, rm, ag, am]
    exact store_state _ _ _
  · intro p hp
    simp only [program, run_cons, run_nil, exec, ri, rm, ag, am, Mem.store]
    have h32 := UInt64.le_iff_toNat_le.mp hp
    have e0 : p - (m.gpr .rdi + 0) = p - m.gpr .rdi := by grind
    have e16 : p - (m.gpr .rdi + 16) = p - m.gpr .rdi - 16 := by grind
    have n0 : ¬p - m.gpr .rdi < 16 := by
      rw [UInt64.lt_iff_toNat_lt]
      simp only [UInt64.reduceToNat] at h32 ⊢
      omega
    have n16 : ¬p - m.gpr .rdi - 16 < 16 := by
      rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by
        simp only [UInt64.reduceToNat] at h32 ⊢; omega))]
      simp only [UInt64.reduceToNat] at h32 ⊢
      omega
    rw [e16, ite_eq_right n16, e0, ite_eq_right n0]

end Sha256.Asm
