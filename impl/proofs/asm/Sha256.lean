module

public import impl.proofs.asm.Machine

/-! Proof that running `Sha256.Asm.program` computes `blocksPlain` or jumps to it, by what Kraken says that the instructions do. -/

@[expose] public section

namespace Sha256.Asm

open Kraken (Labels WellFormedLayout)
open Kraken.X64 LeanObject Std.ExtHashMap
open Claims (Writes step)

-- Where the program may write.
variable {W : BitVec 64 → Prop}

/-! ## Rounds and message schedule -/

/-- Four words: what a register holds of a block, of the schedule or of the constants. -/
structure Four where
  (x0 x1 x2 x3 : UInt32)

def Four.pack (w : Four) : BitVec 128 := Asm.pack w.x0 w.x1 w.x2 w.x3
def Four.bytes (w : Four) : List UInt8 := leBytes w.x0 ++ leBytes w.x1 ++ leBytes w.x2 ++ leBytes w.x3

theorem Four.bytes_length (w : Four) : w.bytes.length = 16 := rfl

/-- Four rounds. -/
def four (s : State) (k w : Four) : State :=
  round (round (round (round s k.x0 w.x0) k.x1 w.x1) k.x2 w.x2) k.x3 w.x3

/-- After two rounds, the old A, B, E and F are the new C, D, G and H. -/
theorem abef_two (s : State) (k0 k1 w0 w1 : UInt32) :
    abef s = cdgh (round (round s k0 w0) k1 w1) := rfl

/-- The next four words of the schedule. -/
def nextQuarter (w0 w1 w2 w3 : Four) : Four :=
  let x0 := nextWord w0.x0 w0.x1 w2.x1 w3.x2
  let x1 := nextWord w0.x1 w0.x2 w2.x2 w3.x3
  let x2 := nextWord w0.x2 w0.x3 w2.x3 x0
  let x3 := nextWord w0.x3 w1.x0 w3.x0 x1
  ⟨x0, x1, x2, x3⟩

section

variable [Labels]

theorem fourRounds_runs (s : MachineData) (st : State) (o : Nat) (k w : Four) (r : RegMm) (hr : r ≠ .mm0)
    (hw : reg s r = w.pack) (hk : s.dmem.loadInt (s.regs.get64 .rax + .ofNat 64 o) 16 = some (Int.ofBytes k.bytes))
    (h1 : reg s .mm1 = abef st) (h2 : reg s .mm2 = cdgh st) :
    ∃ t, Runs W (fourRounds o r) s t ∧ reg t .mm1 = abef (four st k w) ∧ reg t .mm2 = cdgh (four st k w) ∧
      (∀ q, q ≠ .mm0 → q ≠ .mm1 → q ≠ .mm2 → reg t q = reg s q) ∧ Same s t := by
  have e1 := rounds2_pack st k.x0 k.x1 w.x0 w.x1 (k.x2 + w.x2) (k.x3 + w.x3)
  have e2 := rounds2_pack (round (round st k.x0 w.x0) k.x1 w.x1) k.x2 k.x3 w.x2 w.x3 (k.x0 + w.x0) (k.x0 + w.x0)
  rw [← abef_two] at e2
  have hk' : BitVec.ofBytes 128 k.bytes = k.pack := ofBytes_pack ..
  refine ⟨_, ⟨_, does_load s .mm0 .rax o _ hk, _, does_paddd _ _ _, _, does_sha256rnds2 _ _ _, _, does_pshufd _ _ _, _,
    does_sha256rnds2 _ _ _, rfl⟩, ?_, ?_, fun q q0 q1 q2 => ?_, ⟨rfl, rfl, rfl⟩⟩
  · simp [reg_put, hr, h1, h2, hk', hw, Four.pack, paddd_pack, pshufd_pack, e1, e2, four]
  · simp [reg_put, hr, h1, h2, hk', hw, Four.pack, paddd_pack, e1]
    rfl
  · simp [reg_put, q0, q1, q2]

theorem schedule_runs (s : MachineData) (r0 r1 r2 r3 : RegMm) (w0 w1 w2 w3 : Four)
    (h7 : r0 ≠ .mm7 ∧ r1 ≠ .mm7 ∧ r2 ≠ .mm7 ∧ r3 ≠ .mm7) (h2 : r2 ≠ r0) (h3 : r3 ≠ r0)
    (e0 : reg s r0 = w0.pack) (e1 : reg s r1 = w1.pack) (e2 : reg s r2 = w2.pack) (e3 : reg s r3 = w3.pack) :
    ∃ t, Runs W (schedule r0 r1 r2 r3) s t ∧ reg t r0 = (nextQuarter w0 w1 w2 w3).pack ∧
      (∀ q, q ≠ r0 → q ≠ .mm7 → reg t q = reg s q) ∧ Same s t := by
  obtain ⟨h70, -, h72, h73⟩ := h7
  have e := msg_pack w0.x0 w0.x1 w0.x2 w0.x3 w1.x0 w1.x1 w1.x2 w1.x3 w2.x1 w2.x2 w2.x3 w3.x0 w3.x1 w3.x2 w3.x3
  refine ⟨_, ⟨_, does_sha256msg1 _ _ _, _, does_movdqa _ _ _, _, does_palignr _ _ _, _, does_paddd _ _ _, _,
    does_sha256msg2 _ _ _, rfl⟩, ?_, fun q q0 q7 => ?_, ⟨rfl, rfl, rfl⟩⟩
  · simp [reg_put, h70, h72, h73, h2, h3, e0, e1, e2, e3, Four.pack, palignr_pack, e]
    rfl
  · simp [reg_put, q0, q7]

/-! ## A block -/

/-- That the machine holds the state `st` and these words, and otherwise what `s0` did, but for the registers the program computes in. -/
structure Has (s0 s : MachineData) (st : State) (w0 w1 w2 w3 : Four) : Prop where
  state1 : reg s .mm1 = abef st
  state2 : reg s .mm2 = cdgh st
  words3 : reg s .mm3 = w0.pack
  words4 : reg s .mm4 = w1.pack
  words5 : reg s .mm5 = w2.pack
  words6 : reg s .mm6 = w3.pack
  rest8 : reg s .mm8 = reg s0 .mm8
  rest9 : reg s .mm9 = reg s0 .mm9
  rest10 : reg s .mm10 = reg s0 .mm10
  same : Same s0 s

/-- That the constants are in memory where `rax` points to. -/
def Constants (s : MachineData) : Prop := Holds s.dmem (s.regs.get64 .rax) constants

omit [Labels] in
theorem Constants.same {s t : MachineData} (h : Constants s) (e : Same s t) : Constants t := by
  rw [Constants, e.dmem, e.regs]; exact h

omit [Labels] in
theorem constants_length : constants.length = 272 := by decide +kernel

omit [Labels] in
theorem Constants.load {s : MachineData} (h : Constants s) (o : Nat) (ho : o + 16 ≤ 272) (k : Four)
    (e : (constants.drop o).take 16 = k.bytes) :
    s.dmem.loadInt (s.regs.get64 .rax + .ofNat 64 o) 16 = some (Int.ofBytes k.bytes) := by
  rw [← e]; exact Holds.load h o 16 (by rw [constants_length]; exact ho) (by rw [constants_length]; decide)

theorem Has.fourRounds {s0 s : MachineData} {st : State} {w0 w1 w2 w3 : Four} (h : Has s0 s st w0 w1 w2 w3) (hc : Constants s0)
    (o : Nat) (ho : o + 16 ≤ 272) (k : Four) (e : (constants.drop o).take 16 = k.bytes) (r : RegMm) (w : Four)
    (hr : r ≠ .mm0) (hw : reg s r = w.pack) : ∃ t, Runs W (Asm.fourRounds o r) s t ∧ Has s0 t (four st k w) w0 w1 w2 w3 := by
  obtain ⟨t, a1, a2, a3, a4, a5⟩ := fourRounds_runs s st o k w r hr hw ((hc.same h.same).load o ho k e) h.state1 h.state2
  have ka4 (q : RegMm) (h : q ≠ .mm0 ∧ q ≠ .mm1 ∧ q ≠ .mm2 := by decide) := a4 q h.1 h.2.1 h.2.2
  exact ⟨t, a1, a2, a3, (ka4 _).trans h.words3, (ka4 _).trans h.words4,
    (ka4 _).trans h.words5, (ka4 _).trans h.words6, (ka4 _).trans h.rest8,
    (ka4 _).trans h.rest9, (ka4 _).trans h.rest10, h.same.trans a5⟩

/-- The four quarters of a block. -/
def q0 (w : Words) : Four := ⟨w.w0, w.w1, w.w2, w.w3⟩
def q1 (w : Words) : Four := ⟨w.w4, w.w5, w.w6, w.w7⟩
def q2 (w : Words) : Four := ⟨w.w8, w.w9, w.w10, w.w11⟩
def q3 (w : Words) : Four := ⟨w.w12, w.w13, w.w14, w.w15⟩

/-- That the constants have those of `k` from byte `o` on. -/
structure At (o : Nat) (k : Words) : Prop where
  fits : o + 64 ≤ 272
  k0 : (constants.drop o).take 16 = (q0 k).bytes
  k1 : (constants.drop (o + 16)).take 16 = (q1 k).bytes
  k2 : (constants.drop (o + 32)).take 16 = (q2 k).bytes
  k3 : (constants.drop (o + 48)).take 16 = (q3 k).bytes

omit [Labels] in
theorem at_k0 : At 0 k0 := ⟨by decide, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
omit [Labels] in
theorem at_k1 : At 64 k1 := ⟨by decide, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
omit [Labels] in
theorem at_k2 : At 128 k2 := ⟨by decide, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
omit [Labels] in
theorem at_k3 : At 192 k3 := ⟨by decide, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

theorem Has.firstRounds {s0 s : MachineData} {st : State} {w : Words} (h : Has s0 s st (q0 w) (q1 w) (q2 w) (q3 w))
    (hc : Constants s0) (k : Words) (hk : At 0 k) :
    ∃ t, Runs W Asm.firstRounds s t ∧ Has s0 t (rounds st k w) (q0 w) (q1 w) (q2 w) (q3 w) := by
  have := hk.fits
  obtain ⟨a, ra, ha⟩ := h.fourRounds hc 0 (by omega) _ hk.k0 .mm3 _ nofun h.words3
  obtain ⟨b, rb, hb⟩ := ha.fourRounds hc 16 (by omega) _ hk.k1 .mm4 _ nofun ha.words4
  obtain ⟨c, rc, hc'⟩ := hb.fourRounds hc 32 (by omega) _ hk.k2 .mm5 _ nofun hb.words5
  obtain ⟨d, rd, hd⟩ := hc'.fourRounds hc 48 (by omega) _ hk.k3 .mm6 _ nofun hc'.words6
  exact ⟨d, ra.append (rb.append (rc.append rd)), hd⟩

theorem Has.nextRounds {s0 s : MachineData} {st : State} {w : Words} (h : Has s0 s st (q0 w) (q1 w) (q2 w) (q3 w))
    (hc : Constants s0) (o : Nat) (k : Words) (hk : At o k) :
    let w' := nextWords w
    ∃ t, Runs W (Asm.nextRounds o) s t ∧ Has s0 t (rounds st k w') (q0 w') (q1 w') (q2 w') (q3 w') := by
  have := hk.fits
  obtain ⟨a, ra, a1, a2, a3⟩ := schedule_runs s .mm3 .mm4 .mm5 .mm6 _ _ _ _ (by decide) nofun nofun h.words3 h.words4 h.words5 h.words6
  have ka2 (q : RegMm) (h : q ≠ .mm3 ∧ q ≠ .mm7 := by decide) := a2 q h.1 h.2
  have ha : Has s0 a st (q0 (nextWords w)) (q1 w) (q2 w) (q3 w) :=
    ⟨(ka2 _).trans h.state1, (ka2 _).trans h.state2, a1, (ka2 _).trans h.words4,
      (ka2 _).trans h.words5, (ka2 _).trans h.words6, (ka2 _).trans h.rest8,
      (ka2 _).trans h.rest9, (ka2 _).trans h.rest10, h.same.trans a3⟩
  obtain ⟨a', ra', ha'⟩ := ha.fourRounds hc o (by omega) _ hk.k0 .mm3 _ nofun ha.words3
  obtain ⟨b, rb, b1, b2, b3⟩ :=
    schedule_runs a' .mm4 .mm5 .mm6 .mm3 _ _ _ _ (by decide) nofun nofun ha'.words4 ha'.words5 ha'.words6 ha'.words3
  have kb2 (q : RegMm) (h : q ≠ .mm4 ∧ q ≠ .mm7 := by decide) := b2 q h.1 h.2
  have hb : Has s0 b _ (q0 (nextWords w)) (q1 (nextWords w)) (q2 w) (q3 w) :=
    ⟨(kb2 _).trans ha'.state1, (kb2 _).trans ha'.state2, (kb2 _).trans ha'.words3, b1,
      (kb2 _).trans ha'.words5, (kb2 _).trans ha'.words6, (kb2 _).trans ha'.rest8,
      (kb2 _).trans ha'.rest9, (kb2 _).trans ha'.rest10, ha'.same.trans b3⟩
  obtain ⟨b', rb', hb'⟩ := hb.fourRounds hc (o + 16) (by omega) _ hk.k1 .mm4 _ nofun hb.words4
  obtain ⟨c, rc, c1, c2, c3⟩ :=
    schedule_runs b' .mm5 .mm6 .mm3 .mm4 _ _ _ _ (by decide) nofun nofun hb'.words5 hb'.words6 hb'.words3 hb'.words4
  have kc2 (q : RegMm) (h : q ≠ .mm5 ∧ q ≠ .mm7 := by decide) := c2 q h.1 h.2
  have hc' : Has s0 c _ (q0 (nextWords w)) (q1 (nextWords w)) (q2 (nextWords w)) (q3 w) :=
    ⟨(kc2 _).trans hb'.state1, (kc2 _).trans hb'.state2, (kc2 _).trans hb'.words3,
      (kc2 _).trans hb'.words4, c1, (kc2 _).trans hb'.words6, (kc2 _).trans hb'.rest8,
      (kc2 _).trans hb'.rest9, (kc2 _).trans hb'.rest10, hb'.same.trans c3⟩
  obtain ⟨c', rc', hc''⟩ := hc'.fourRounds hc (o + 32) (by omega) _ hk.k2 .mm5 _ nofun hc'.words5
  obtain ⟨d, rd, d1, d2, d3⟩ :=
    schedule_runs c' .mm6 .mm3 .mm4 .mm5 _ _ _ _ (by decide) nofun nofun hc''.words6 hc''.words3 hc''.words4 hc''.words5
  have kd2 (q : RegMm) (h : q ≠ .mm6 ∧ q ≠ .mm7 := by decide) := d2 q h.1 h.2
  have hd : Has s0 d _ (q0 (nextWords w)) (q1 (nextWords w)) (q2 (nextWords w)) (q3 (nextWords w)) :=
    ⟨(kd2 _).trans hc''.state1, (kd2 _).trans hc''.state2, (kd2 _).trans hc''.words3,
      (kd2 _).trans hc''.words4, (kd2 _).trans hc''.words5, d1, (kd2 _).trans hc''.rest8,
      (kd2 _).trans hc''.rest9, (kd2 _).trans hc''.rest10, hc''.same.trans d3⟩
  obtain ⟨d', rd', hd'⟩ := hd.fourRounds hc (o + 48) (by omega) _ hk.k3 .mm6 _ nofun hd.words6
  exact ⟨d', ra.append (ra'.append (rb.append (rb'.append (rc.append (rc'.append (rd.append rd')))))), hd'⟩

omit [Labels] in
theorem list_sixteen : ∀ l : List UInt8, 16 ≤ l.length → l.take 16 = [l[0]?.getD 0, l[1]?.getD 0, l[2]?.getD 0, l[3]?.getD 0,
    l[4]?.getD 0, l[5]?.getD 0, l[6]?.getD 0, l[7]?.getD 0, l[8]?.getD 0, l[9]?.getD 0, l[10]?.getD 0, l[11]?.getD 0,
    l[12]?.getD 0, l[13]?.getD 0, l[14]?.getD 0, l[15]?.getD 0]
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _, _ => rfl
  | [], h | [_], h | [_, _], h | [_, _, _], h | [_, _, _, _], h | [_, _, _, _, _], h | [_, _, _, _, _, _], h
  | [_, _, _, _, _, _, _], h | [_, _, _, _, _, _, _, _], h | [_, _, _, _, _, _, _, _, _], h | [_, _, _, _, _, _, _, _, _, _], h
  | [_, _, _, _, _, _, _, _, _, _, _], h | [_, _, _, _, _, _, _, _, _, _, _, _], h | [_, _, _, _, _, _, _, _, _, _, _, _, _], h
  | [_, _, _, _, _, _, _, _, _, _, _, _, _, _], h | [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _], h => by simp at h

omit [Labels] in
/-- Sixteen bytes of `data`, loaded and each four reversed. -/
theorem load_reversed (data : ByteArray) (j : Nat) (hj : j + 16 ≤ data.size) :
    let at' (k : Nat) := data.data[j + k]?.getD 0
    pshufb (.ofBytes 128 ((data.data.toList.drop j).take 16)) (.ofBytes 128 reversed) =
      (⟨word (at' 0) (at' 1) (at' 2) (at' 3), word (at' 4) (at' 5) (at' 6) (at' 7), word (at' 8) (at' 9) (at' 10) (at' 11),
        word (at' 12) (at' 13) (at' 14) (at' 15)⟩ : Four).pack := by
  have hl : data.data.toList.length = data.size := rfl
  rw [list_sixteen _ (by rw [List.length_drop, hl]; omega), pshufb_bytes]
  simp only [List.getElem?_drop, Array.getElem?_toList]
  rfl

/-- Loads four words of a block. -/
theorem loadWords_runs (s : MachineData) (o : Nat) (r : RegMm) (hr : r ≠ .mm10) (bs : List UInt8) (w : Four)
    (hl : s.dmem.loadInt (s.regs.get64 .rsi + .ofNat 64 o) 16 = some (Int.ofBytes bs)) (h10 : reg s .mm10 = .ofBytes 128 reversed)
    (hw : pshufb (.ofBytes 128 bs) (.ofBytes 128 reversed) = w.pack) :
    ∃ t, Runs W [load r (at' .rsi o), avx (.pshufb (xmm r) (xmm .mm10))] s t ∧ reg t r = w.pack ∧ (∀ q, q ≠ r → reg t q = reg s q) ∧
      Same s t := by
  refine ⟨_, ⟨_, does_load s r .rsi o bs hl, _, does_pshufb _ _ _, rfl⟩, ?_, fun q hq => ?_, ⟨rfl, rfl, rfl⟩⟩
  · simp [reg_put, Ne.symm hr, h10, hw]
  · simp [reg_put, hq]

theorem loadBlock_runs (s : MachineData) (data : ByteArray) (a : BitVec 64) (i : Nat) (hm : Holds s.dmem a data.data.toList)
    (hb : data.size < 2 ^ 64) (hs : s.regs.get64 .rsi = a + .ofNat 64 i) (hi : i + 64 ≤ data.size)
    (h10 : reg s .mm10 = .ofBytes 128 reversed) :
    let w := Sha256.load data i
    ∃ t, Runs W loadBlock s t ∧ reg t .mm3 = (q0 w).pack ∧ reg t .mm4 = (q1 w).pack ∧ reg t .mm5 = (q2 w).pack ∧
      reg t .mm6 = (q3 w).pack ∧ (∀ q, q ≠ .mm3 → q ≠ .mm4 → q ≠ .mm5 → q ≠ .mm6 → reg t q = reg s q) ∧ Same s t := by
  have hl : data.data.toList.length = data.size := rfl
  have l (u : MachineData) (e : Same s u) (o : Nat) (ho : o + 16 ≤ 64) : u.dmem.loadInt (u.regs.get64 .rsi + .ofNat 64 o) 16 =
      some (Int.ofBytes ((data.data.toList.drop (i + o)).take 16)) := by
    rw [e.regs, e.dmem, hs, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hm.load (i + o) 16 (by omega) (by omega)
  have r (o : Nat) (ho : o + 16 ≤ 64) := load_reversed data (i + o) (by omega)
  obtain ⟨t1, r1, a1, b1, c1⟩ := loadWords_runs s 0 .mm3 (by decide) _ _ (l s (.refl s) 0 (by decide)) h10 (r 0 (by decide))
  have d1 := c1
  obtain ⟨t2, r2, a2, b2, c2⟩ := loadWords_runs t1 16 .mm4 (by decide) _ _ (l t1 d1 16 (by decide))
    ((b1 _ (by decide)).trans h10) (r 16 (by decide))
  have d2 := d1.trans c2
  obtain ⟨t3, r3, a3, b3, c3⟩ := loadWords_runs t2 32 .mm5 (by decide) _ _ (l t2 d2 32 (by decide))
    ((b2 _ (by decide)).trans ((b1 _ (by decide)).trans h10)) (r 32 (by decide))
  have d3 := d2.trans c3
  obtain ⟨t4, r4, a4, b4, c4⟩ := loadWords_runs t3 48 .mm6 (by decide) _ _ (l t3 d3 48 (by decide))
    ((b3 _ (by decide)).trans ((b2 _ (by decide)).trans ((b1 _ (by decide)).trans h10))) (r 48 (by decide))
  refine ⟨t4, r1.append (r2.append (r3.append r4)), ?_, ?_, ?_, a4, fun q q3 q4 q5 q6 => ?_, d3.trans c4⟩
  · exact (b4 _ (by decide)).trans ((b3 _ (by decide)).trans ((b2 _ (by decide)).trans a1))
  · exact (b4 _ (by decide)).trans ((b3 _ (by decide)).trans a2)
  · exact (b4 _ (by decide)).trans a3
  · exact (b4 _ q6).trans ((b3 _ q5).trans ((b2 _ q4).trans (b1 _ q3)))

theorem block_runs (s : MachineData) (st : State) (data : ByteArray) (a : BitVec 64) (i : Nat) (hc : Constants s)
    (hm : Holds s.dmem a data.data.toList) (hb : data.size < 2 ^ 64) (hs : s.regs.get64 .rsi = a + .ofNat 64 i)
    (hi : i + 64 ≤ data.size) (h10 : reg s .mm10 = .ofBytes 128 reversed) (h1 : reg s .mm1 = abef st) (h2 : reg s .mm2 = cdgh st) :
    let st' := compress st (Sha256.load data i)
    ∃ t, Runs W block s t ∧ reg t .mm1 = abef st' ∧ reg t .mm2 = cdgh st' ∧ reg t .mm10 = .ofBytes 128 reversed ∧ Same s t := by
  let s' := put (put s .mm8 (reg s .mm1)) .mm9 (reg (put s .mm8 (reg s .mm1)) .mm2)
  have r0 : Runs W [avx (.movdqa (xmm .mm8) (xmm .mm1)), avx (.movdqa (xmm .mm9) (xmm .mm2))] s s' :=
    ⟨_, does_movdqa _ _ _, _, does_movdqa _ _ _, rfl⟩
  have a8 : reg s' .mm8 = abef st := by simp [s', reg_put, h1]
  have a9 : reg s' .mm9 = cdgh st := by simp [s', reg_put, h2]
  have a1 : reg s' .mm1 = abef st := by simp [s', reg_put, h1]
  have a2 : reg s' .mm2 = cdgh st := by simp [s', reg_put, h2]
  have a10 : reg s' .mm10 = .ofBytes 128 reversed := by simp [s', reg_put, h10]
  have as : Same s s' := ⟨rfl, rfl, rfl⟩
  obtain ⟨t, rt, b3, b4, b5, b6, br, bs⟩ := loadBlock_runs s' data a i hm hb hs hi a10
  have kbr (q : RegMm) (h : q ≠ .mm3 ∧ q ≠ .mm4 ∧ q ≠ .mm5 ∧ q ≠ .mm6 := by decide) := br q h.1 h.2.1 h.2.2.1 h.2.2.2
  have h0 : Has t t st (q0 (Sha256.load data i)) (q1 (Sha256.load data i)) (q2 (Sha256.load data i)) (q3 (Sha256.load data i)) :=
    ⟨(kbr _).trans a1, (kbr _).trans a2, b3, b4, b5, b6, rfl, rfl, rfl, Same.refl t⟩
  have hct := hc.same (as.trans bs)
  obtain ⟨u1, ru1, hu1⟩ := h0.firstRounds hct k0 at_k0
  obtain ⟨u2, ru2, hu2⟩ := hu1.nextRounds hct 64 k1 at_k1
  obtain ⟨u3, ru3, hu3⟩ := hu2.nextRounds hct 128 k2 at_k2
  obtain ⟨u4, ru4, hu4⟩ := hu3.nextRounds hct 192 k3 at_k3
  have c8 : reg u4 .mm8 = abef st := hu4.rest8.trans ((kbr _).trans a8)
  have c9 : reg u4 .mm9 = cdgh st := hu4.rest9.trans ((kbr _).trans a9)
  have c10 : reg u4 .mm10 = .ofBytes 128 reversed := hu4.rest10.trans ((kbr _).trans a10)
  refine ⟨_, r0.append (rt.append (ru1.append (ru2.append (ru3.append (ru4.append ⟨_, does_paddd _ _ _, _, does_paddd _ _ _, rfl⟩))))),
    ?_, ?_, ?_, (as.trans bs).trans (hu4.same.trans ⟨rfl, rfl, rfl⟩)⟩
  · simp only [reg_put, reduceCtorEq, ite_true, ite_false, hu4.state1, c8, abef, paddd_pack]
    simp only [compress, UInt32.add_comm]
  · simp only [reg_put, reduceCtorEq, ite_true, ite_false, hu4.state2, c9, cdgh, paddd_pack]
    simp only [compress, UInt32.add_comm]
  · simp [reg_put, c10]

end

/-! ## The loop -/

theorem ofNat_sub_one (k : Nat) : BitVec.ofNat 64 (k + 1) - 1 = BitVec.ofNat 64 k := by
  rw [BitVec.ofNat_add]; exact BitVec.add_sub_cancel _ _

/-- The loop, and what follows it. -/
def loopThen (rest : Program) : Program :=
  .label ".Lblock" :: (block ++ (regular (.add (.reg (.low .rsi .W64)) (.imm (.int64 64))) ::
    regular (.sub (.reg (.low .rcx .W64)) (.imm (.int64 1))) :: regular (.jcc .ne ".Lblock") :: rest))

/-- That the machine is where the loop starts, with `k` blocks to do from byte `i` of `data` on, which is at `a`. -/
structure Ready (data : ByteArray) (a : BitVec 64) (st : State) (i k : Nat) (s : MachineData) : Prop where
  constants : Constants s
  data : Holds s.dmem a data.data.toList
  next : s.regs.get64 .rsi = a + .ofNat 64 i
  count : s.regs.get64 .rcx = .ofNat 64 k
  reversed : reg s .mm10 = .ofBytes 128 reversed
  state1 : reg s .mm1 = abef st
  state2 : reg s .mm2 = cdgh st

/-- That the loop left all else as it was. -/
structure Kept (s t : MachineData) : Prop where
  dmem : t.dmem = s.dmem
  df : t.df = s.df
  regs : ∀ r, r ≠ .rsi → r ≠ .rcx → t.regs.get64 r = s.regs.get64 r

/-- Once around. -/
theorem eventually_once {p : Program} [WellFormedLayout p] (pre rest : Program) (hp : p = pre ++ loopThen rest)
    (hl : p.toExecutable.labels.label! ".Lblock" = p.toExecutable.addrOf pre.length)
    (data : ByteArray) (a : BitVec 64) (hb : data.size < 2 ^ 64) {post : Post} (k : Nat) (hk : k < 2 ^ 64) (s : MachineData)
    (st : State) (i : Nat) (hs : Ready data a st i (k + 1) s) (hi : i + 64 ≤ data.size)
    (h : ∀ t, Ready data a (compress st (Sha256.load data i)) (i + 64) k t → Kept s t →
      Eventually (step W p.toExecutable) post
        ⟨t, if k = 0 then p.toExecutable.addrOf (pre.length + block.length + 4) else p.toExecutable.addrOf pre.length⟩) :
    Eventually (step W p.toExecutable) post ⟨s, p.toExecutable.addrOf pre.length⟩ := by
  letI := p.toExecutable.labels
  obtain ⟨t, rt, t1, t2, t10, ts⟩ := block_runs s st data a i hs.constants hs.data hb hs.next hi hs.reversed hs.state1 hs.state2
  obtain ⟨f1, d1⟩ := does_add t .rsi 64
  generalize hu : ({ t with regs := t.regs.set64 .rsi (t.regs.get64 .rsi + (64 : Int64).toBitVec), status := f1 } : MachineData) = u
    at d1
  obtain ⟨f2, z2, d2⟩ := does_sub u .rcx 1
  generalize hv : ({ u with regs := u.regs.set64 .rcx (u.regs.get64 .rcx - (1 : Int64).toBitVec), status := f2 } : MachineData) = v
    at d2
  have gr (r : Reg64) (h1 : r ≠ .rsi) (h2 : r ≠ .rcx) : v.regs.get64 r = s.regs.get64 r := by
    rw [← hv, ← hu, ← ts.regs]; simp [get64_set64, h1, h2]
  have gs : v.regs.get64 .rsi = s.regs.get64 .rsi + 64 := by rw [← hv, ← hu, ← ts.regs]; simp [get64_set64]
  have gu : u.regs.get64 .rcx = s.regs.get64 .rcx := by rw [← hu, ← ts.regs]; simp [get64_set64]
  have gx : v.regs.get64 .rcx = u.regs.get64 .rcx - 1 := by rw [← hv]; simp [get64_set64]
  have gm : v.dmem = s.dmem := by rw [← hv, ← hu]; exact ts.dmem
  have gz : v.status.zf = (BitVec.ofNat 64 k == 0) := by
    rw [show v.status = f2 by rw [← hv], z2, gu, hs.count]; exact congrArg (· == 0) (ofNat_sub_one k)
  have ready : Ready data a (compress st (Sha256.load data i)) (i + 64) k v :=
    { constants := by rw [Constants, gm, gr _ (by decide) (by decide)]; exact hs.constants
      data := by rw [gm]; exact hs.data
      next := by rw [gs, hs.next, BitVec.ofNat_add, BitVec.add_assoc]; rfl
      count := by rw [gx, gu, hs.count, ofNat_sub_one]
      reversed := by rw [← t10, ← hv, ← hu]; rfl
      state1 := by rw [← t1, ← hv, ← hu]; rfl
      state2 := by rw [← t2, ← hv, ← hu]; rfl }
  let once : Program := .label ".Lblock" :: (block ++ [regular (.add (.reg (.low .rsi .W64)) (.imm (.int64 64))),
    regular (.sub (.reg (.low .rcx .W64)) (.imm (.int64 1)))])
  have run : Runs W once s v := ⟨s, fun _ _ _ _ h => h, rt.append ⟨u, d1, v, d2, rfl⟩⟩
  have len : pre.length + once.length + 1 = pre.length + block.length + 4 := by simp [once]; omega
  refine eventually_runs pre once (regular (.jcc .ne ".Lblock") :: rest) (by simp [hp, loopThen, once]) run ?_
  rw [← List.length_append]
  refine eventually_jcc (pre ++ once) rest .ne ".Lblock" (by simp [hp, loopThen, once]) ?_
  rw [List.length_append, len]
  have := h v ready ⟨gm, by rw [← hv, ← hu]; exact ts.df, gr⟩
  by_cases h0 : k = 0
  · have c : CondCode.interp .ne v.status = false := by simp [CondCode.interp, gz, h0]
    rw [c]; rw [ite_eq_left h0] at this; exact this
  · have ne : (BitVec.ofNat 64 k == 0) = false := by
      rw [beq_eq_false_iff_ne]
      intro e
      have e := congrArg BitVec.toNat e
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk] at e
      exact h0 e
    have c : CondCode.interp .ne v.status = true := by
      show (!v.status.zf) = true
      rw [gz, ne]; rfl
    rw [c, ite_eq_left rfl, hl]; rw [ite_eq_right h0] at this; exact this

/-- The loop compresses all blocks, and then goes on after it. -/
theorem eventually_loop {p : Program} [WellFormedLayout p] (pre rest : Program) (hp : p = pre ++ loopThen rest)
    (hl : p.toExecutable.labels.label! ".Lblock" = p.toExecutable.addrOf pre.length)
    (data : ByteArray) (a : BitVec 64) (hb : data.size < 2 ^ 64) {post : Post} (k : Nat) (hk : k + 1 < 2 ^ 64) (s : MachineData)
    (st : State) (i : Nat) (hs : Ready data a st i (k + 1) s) (hi : i + 64 * (k + 1) ≤ data.size)
    (h : ∀ t, reg t .mm1 = abef (blocks data (k + 1) i st) → reg t .mm2 = cdgh (blocks data (k + 1) i st) → Kept s t →
      Eventually (step W p.toExecutable) post ⟨t, p.toExecutable.addrOf (pre.length + block.length + 4)⟩) :
    Eventually (step W p.toExecutable) post ⟨s, p.toExecutable.addrOf pre.length⟩ := by
  induction k generalizing s st i with
  | zero =>
    refine eventually_once pre rest hp hl data a hb 0 (by omega) s st i hs hi fun t ht kt => ?_
    rw [ite_eq_left rfl]
    exact h t (by rw [blocks, blocks]; exact ht.state1) (by rw [blocks, blocks]; exact ht.state2) kt
  | succ k ih =>
    refine eventually_once pre rest hp hl data a hb (k + 1) (by omega) s st i hs (by omega) fun t ht kt => ?_
    rw [ite_eq_right (Nat.succ_ne_zero k)]
    exact ih (by omega) t _ _ ht (by omega) fun u u1 u2 ku => h u (by rw [blocks]; exact u1) (by rw [blocks]; exact u2)
      ⟨ku.dmem.trans kt.dmem, ku.df.trans kt.df, fun r a b => (ku.regs r a b).trans (kt.regs r a b)⟩

/-! ## The state in memory -/

theorem encode_bytes (s : State) : (encode s).data.toList =
    (⟨s.f, s.e, s.b, s.a⟩ : Four).bytes ++ (⟨s.h, s.g, s.d, s.c⟩ : Four).bytes := by
  simp [encode, Four.bytes]

theorem decode_encode (s : State) : decode (encode s) = s :=
  by simp [decode, encode, leBytes, word_leBytes]

theorem ofBytes_words (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 b13 b14 b15 : UInt8) :
    BitVec.ofBytes 128 [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15] =
      pack (word b3 b2 b1 b0) (word b7 b6 b5 b4) (word b11 b10 b9 b8) (word b15 b14 b13 b12) := by
  rw [← ofBytes_pack]; simp only [leBytes_word, List.cons_append, List.nil_append]

theorem decode_bytes (b : ByteArray) (h : b.size = 32) :
    BitVec.ofBytes 128 ((b.data.toList.drop 0).take 16) = abef (decode b) ∧
      BitVec.ofBytes 128 ((b.data.toList.drop 16).take 16) = cdgh (decode b) := by
  have hl : b.data.toList.length = 32 := h
  constructor
  · rw [list_sixteen _ (by simp [hl]), ofBytes_words]
    simp only [List.getElem?_drop, Array.getElem?_toList]
    rfl
  · rw [list_sixteen _ (by simp [hl]), ofBytes_words]
    simp only [List.getElem?_drop, Array.getElem?_toList]
    rfl

/-- The two stores replace the 32 bytes of the state. -/
theorem store_state (m : DataMem) (a : BitVec 64) (old : List UInt8) (hl : old.length = 32) (R : DataMem → Prop)
    (h : m =⋆ Eq (old.At a) ⋆ R) (s : State) :
    let m1 := m.storeInt (a + .ofNat 64 0) 16 (abef s).toInt
    let m2 := m1.storeInt (a + .ofNat 64 16) 16 (cdgh s).toInt
    (∃ i, m.loadInt (a + .ofNat 64 0) 16 = some i) ∧ (∃ i, m1.loadInt (a + .ofNat 64 16) 16 = some i) ∧
      (m2 =⋆ Eq ((encode s).data.toList.At a) ⋆ R) := by
  intro m1 m2
  have e0 : a + BitVec.ofNat 64 0 = a := BitVec.add_zero a
  have l1 : (old.take 16).length = 16 := by simp [hl]
  have l2 : (old.drop 16).length = 16 := by simp [hl]
  have b1 : Int.toBytes 16 (abef s).toInt = (⟨s.f, s.e, s.b, s.a⟩ : Four).bytes := toBytes_pack ..
  have b2 : Int.toBytes 16 (cdgh s).toInt = (⟨s.h, s.g, s.d, s.c⟩ : Four).bytes := toBytes_pack ..
  have split := Mem.At_append_sep (old.take 16) (old.drop 16) a (by rw [l1, l2]; decide)
  rw [List.take_append_drop, l1] at split
  rw [split, sep_assoc] at h
  have h1 := Mem.storeInt_sep a 16 _ _ m ⟨h, l1⟩ (abef s).toInt
  rw [b1, sep_comm_l, ← e0, e0] at h1
  have h2 := Mem.storeInt_sep (a + .ofNat 64 16) 16 _ _ _ ⟨h1, l2⟩ (cdgh s).toInt
  have i1 := Mem.loadInt_sep _ _ 16 _ m h l1 (by decide)
  have i2 := Mem.loadInt_sep _ _ 16 _ _ h1 l2 (by decide)
  refine ⟨⟨_, by rw [e0]; exact i1⟩, ⟨_, by simp only [m1, e0]; exact i2⟩, ?_⟩
  · have join := Mem.At_append_sep (⟨s.f, s.e, s.b, s.a⟩ : Four).bytes (⟨s.h, s.g, s.d, s.c⟩ : Four).bytes a
      (by rw [Four.bytes_length, Four.bytes_length]; decide)
    rw [encode_bytes, join, sep_assoc, sep_comm_l]
    simp only [m2, m1, e0]
    rw [b2] at h2
    exact h2

/-! ## The checks -/

/-- The size that an object has, as it is loaded. -/
theorem size_loaded {m : DataMem} {a : BitVec 64} {n : Nat} (h : Holds m a (Int.toBytes 8 n)) (hn : n < 2 ^ 64) :
    m.loadInt (a + .ofNat 64 0) 8 = some (n : Int) := by
  have e := h.load 0 8 (by rw [Int.toBytes_length]; decide) (by rw [Int.toBytes_length]; decide)
  rw [e, List.drop_zero, List.take_of_length_le (by rw [Int.toBytes_length]; decide), ofBytes_toBytes]
  congr 1
  show (n : Int) % (2 : Int) ^ 64 = n
  omega

theorem count_loaded {m : DataMem} {a : BitVec 64} {c : Int32} (h : Holds m a (Int.toBytes 4 c.toInt)) :
    ∃ i, m.loadInt (a + .ofNat 64 0) 4 = some i ∧ BitVec.ofInt 32 i = c.toBitVec := by
  have e := h.load 0 4 (by rw [Int.toBytes_length]; decide) (by rw [Int.toBytes_length]; decide)
  rw [List.drop_zero, List.take_of_length_le (by rw [Int.toBytes_length]; decide)] at e
  exact ⟨_, e, BitVec.ofInt_ofBytes_toBytes 32 4 rfl c.toBitVec⟩

/-- What an array has in memory: its size and its bytes. -/
structure Object (m : DataMem) (a : BitVec 64) (b : ByteArray) : Prop where
  fits : b.size < 2 ^ 64
  size : m.loadInt (a + .ofNat 64 sizeOffset) 8 = some (b.size : Int)
  bytes : Holds m (a + .ofNat 64 dataOffset) b.data.toList

theorem Object.of_part {m : DataMem} {a : BitVec 64} {b : ByteArray} (h : Part (HasBytes a b) m) : Object m a b := by
  obtain ⟨hf, p⟩ := h.fact
  have p8 := size_loaded p.left hf
  rw [BitVec.add_assoc] at p8
  exact ⟨hf, p8, p.right⟩

/-- A count, as it is loaded. -/
def Counted (m : DataMem) (a : BitVec 64) (c : Int32) : Prop :=
  ∃ i, m.loadInt (a + .ofNat 64 rcOffset) 4 = some i ∧ BitVec.ofInt 32 i = c.toBitVec

theorem Counted.of_part {m : DataMem} {a : BitVec 64} {c : Int32} (h : Part (HasCount a c) m) : Counted m a c := by
  have p0 := count_loaded h
  rwa [BitVec.add_assoc] at p0

theorem hasCount_eq (a : BitVec 64) (c : Int32) : HasCount a c = Eq ((Int.toBytes 4 c.toInt).At (a + .ofNat 64 rcOffset)) := rfl

theorem hasBytes_eq {b : ByteArray} (h : b.size < 2 ^ 64) (a : BitVec 64) :
    HasBytes a b = Eq ((Int.toBytes 8 b.size).At (a + .ofNat 64 sizeOffset)) ⋆ Eq (b.data.toList.At (a + .ofNat 64 dataOffset)) :=
  funext fun _ => propext ⟨fun h => h.2, fun h' => ⟨h, h'⟩⟩

/-- That only `rax` and the flags differ. -/
def Near (s t : MachineData) : Prop := ∃ v status, t = { s with regs := s.regs.set64 .rax v, status }

theorem Near.refl (s : MachineData) : Near s s := ⟨s.regs.get64 .rax, s.status, rfl⟩

theorem Near.status {s t : MachineData} (h : Near s t) (status : StatusFlags) : Near s { t with status } := by
  obtain ⟨v, f, rfl⟩ := h; exact ⟨v, status, rfl⟩

theorem Near.rax {s t : MachineData} (h : Near s t) (v : BitVec 64) (status : StatusFlags) :
    Near s { t with regs := t.regs.set64 .rax v, status } := by
  obtain ⟨w, f, rfl⟩ := h; exact ⟨v, status, rfl⟩

theorem Near.regs {s t : MachineData} (h : Near s t) (r : Reg64) (hr : r ≠ .rax) : t.regs.get64 r = s.regs.get64 r := by
  obtain ⟨v, f, rfl⟩ := h; exact (get64_set64 _ _ _ _).trans (ite_eq_right hr)

theorem Near.dmem {s t : MachineData} (h : Near s t) : t.dmem = s.dmem := by obtain ⟨v, f, rfl⟩ := h; rfl

/-- The program up to where its checks are done. -/
def checks : Program :=
  [.align 32 (some 0x90), .label "rbe_sha256_blocks_bytes",
    .instr (.regular .W64 .W32 (.cmp (.mem (at' .rdi rcOffset)) (.imm (.int64 1)))), regular (.jcc .ne plain),
    regular (.cmp (.mem (at' .rdi sizeOffset)) (.imm (.int64 32))), regular (.jcc .ne plain),
    regular (.mov (.reg (.low .rax .W64)) (.mem (at' .rsi sizeOffset))),
    regular (.sub (.reg (.low .rax .W64)) (.reg (.low .rdx .W64))), regular (.jcc .b plain),
    regular (.shr (.reg (.low .rax .W64)) (.imm8 (.int64 6))),
    regular (.cmp (.reg (.low .rax .W64)) (.reg (.low .rcx .W64))), regular (.jcc .b plain),
    regular (.cmp (.reg (.low .rcx .W64)) (.imm (.int64 0))), regular (.jcc .e plain)]

/-- From the checks to the loop. -/
def entry : Program :=
  [regular (.add (.reg (.low .rsi .W64)) (.reg (.low .rdx .W64))),
    regular (.add (.reg (.low .rsi .W64)) (.imm (.int64 (.ofNat dataOffset)))),
    regular (.lea (.low .rax .W64) (address ".Lconstants")),
    load .mm1 (at' .rdi dataOffset), load .mm2 (at' .rdi (dataOffset + 16)), load .mm10 (at' .rax 256), .align 32 (some 0x90)]

/-- What follows the loop. -/
def exit : Program :=
  [store (at' .rdi dataOffset) .mm1, store (at' .rdi (dataOffset + 16)) .mm2,
    regular (.mov (.reg (.low .rax .W64)) (.reg (.low .rdi .W64)))]

def rest : Program := [.align 16 none, .label ".Lconstants", .byteArray ⟨constants.toArray⟩]

theorem program_eq : program = checks ++ (entry ++ loopThen (exit ++ (regular .ret :: rest))) := by
  simp [program, code, checks, entry, loopThen, exit, rest]

/-- That the assembly does a call: nobody else has the state, which has the size of one, and there are blocks, as many as it is to do. -/
def InPlace (c : Int32) (state data : ByteArray) (i n : Nat) : Prop :=
  c = 1 ∧ state.size = 32 ∧ n ≠ 0 ∧ i + 64 * n ≤ data.size

/-- One instruction, and then the rest. -/
theorem eventually_does {p : Program} [WellFormedLayout p] (pre rest : Program) (d : Directive) (hp : p = pre ++ (d :: rest)) {post : Post}
    {s t : MachineData} (h : @Does W p.toExecutable.labels d s t)
    (hk : Eventually (step W p.toExecutable) post ⟨t, p.toExecutable.addrOf (pre.length + 1)⟩) :
    Eventually (step W p.toExecutable) post ⟨s, p.toExecutable.addrOf pre.length⟩ :=
  eventually_runs pre [d] rest hp ⟨t, h, rfl⟩ hk

/-- The checks go on just if the assembly does the call, and else to `plain`, with no more changed than `rax` and the flags. -/
theorem eventually_checks [WellFormedLayout program] (s : MachineData) (state data : ByteArray) (i n : Nat) (a d : BitVec 64)
    (c : Int32) (hc : Counted s.dmem a c) (ho : Object s.dmem a state) (hd : Object s.dmem d data) (hdi : s.regs.get64 .rdi = a)
    (hsi : s.regs.get64 .rsi = d) (hdx : (s.regs.get64 .rdx).toNat = i) (hcx : (s.regs.get64 .rcx).toNat = n) {post : Post}
    (yes : InPlace c state data i n → ∀ t, Near s t → Eventually (step W program.toExecutable) post ⟨t, program.toExecutable.addrOf 14⟩)
    (no : ¬InPlace c state data i n → ∀ t, Near s t →
      Eventually (step W program.toExecutable) post ⟨t, program.toExecutable.labels.label! plain⟩) :
    Eventually (step W program.toExecutable) post ⟨s, program.toExecutable.addrOf 2⟩ := by
  letI := program.toExecutable.labels
  -- The count.
  obtain ⟨_, l0, c0⟩ := hc
  obtain ⟨f1, z1, d1⟩ := does_cmp_mem s .W32 .rdi rcOffset 1 _ (by rw [hdi]; exact l0)
  refine eventually_does (checks.take 2) _ _ (by rw [program_eq]; rfl) d1 ?_
  refine eventually_jcc (checks.take 3) _ .ne plain (by rw [program_eq]; rfl) ?_
  have n1 : Near s { s with status := f1 } := (Near.refl s).status f1
  have b1 : f1.zf = decide (c = 1) := by
    rw [z1, show BitVec.ofInt Width.W32.bits _ = c.toBitVec from c0, Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq, ← Int32.toBitVec_inj]
    exact sub_eq_zero _ _
  by_cases h1 : c = 1
  case neg =>
    rw [show CondCode.interp .ne f1 = true by show (!f1.zf) = true; rw [b1, decide_eq_false h1]; rfl, ite_eq_left rfl]
    exact no (fun h => h1 h.1) _ n1
  rw [show CondCode.interp .ne f1 = false by show (!f1.zf) = false; rw [b1, decide_eq_true h1]; rfl, ite_eq_right Bool.false_ne_true]
  -- The size of the state.
  generalize { s with status := f1 } = t1 at n1
  obtain ⟨f2, z2, d2⟩ := does_cmp_mem t1 .W64 .rdi sizeOffset 32 _ (by rw [n1.regs _ (by decide), n1.dmem, hdi]; exact ho.size)
  refine eventually_does (checks.take 4) _ _ (by rw [program_eq]; rfl) d2 ?_
  refine eventually_jcc (checks.take 5) _ .ne plain (by rw [program_eq]; rfl) ?_
  have n2 : Near s { t1 with status := f2 } := n1.status f2
  have b2 : f2.zf = decide (state.size = 32) := by
    have := ho.fits
    rw [z2, Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq]
    refine (sub_eq_zero _ _).trans ?_
    rw [← BitVec.toNat_inj]
    show (BitVec.ofInt 64 (state.size : Int)).toNat = 32 ↔ _
    rw [BitVec.ofInt_natCast, BitVec.toNat_ofNat]
    omega
  by_cases h2 : state.size = 32
  case neg =>
    rw [show CondCode.interp .ne f2 = true by show (!f2.zf) = true; rw [b2, decide_eq_false h2]; rfl, ite_eq_left rfl]
    exact no (fun h => h2 h.2.1) _ n2
  rw [show CondCode.interp .ne f2 = false by show (!f2.zf) = false; rw [b2, decide_eq_true h2]; rfl, ite_eq_right Bool.false_ne_true]
  -- The number of blocks.
  generalize { t1 with status := f2 } = t2 at n2
  have d3 := does_mov_mem (W := W) t2 .rax .rsi sizeOffset _ (by rw [n2.regs _ (by decide), n2.dmem, hsi]; exact hd.size)
  refine eventually_does (checks.take 6) _ _ (by rw [program_eq]; rfl) d3 ?_
  have n3 := n2.rax (.ofInt 64 (data.size : Int)) t2.status
  have a3 : (Reg64s.get64 (t2.regs.set64 .rax (.ofInt 64 (data.size : Int))) .rax).toNat = data.size := by
    rw [get64_set64, ite_eq_left rfl, BitVec.ofInt_natCast, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt hd.fits
  generalize ht3 : ({ t2 with regs := t2.regs.set64 .rax (.ofInt 64 (data.size : Int)) } : MachineData) = t3
  rw [show ({ t2 with regs := t2.regs.set64 .rax (.ofInt 64 (data.size : Int)), status := t2.status } : MachineData) = t3 from ht3] at n3
  rw [show t2.regs.set64 .rax (.ofInt 64 (data.size : Int)) = t3.regs by rw [← ht3]] at a3
  obtain ⟨f4, z4, d4⟩ := does_sub_reg t3 .rax .rdx
  refine eventually_does (checks.take 7) _ _ (by rw [program_eq]; rfl) d4 ?_
  refine eventually_jcc (checks.take 8) _ .b plain (by rw [program_eq]; rfl) ?_
  have n4 := n3.rax (t3.regs.get64 .rax - t3.regs.get64 .rdx) f4
  rw [a3, n3.regs _ (by decide), hdx] at z4
  by_cases h3 : data.size < i
  case pos =>
    rw [show CondCode.interp .b f4 = true by show f4.cf = true; rw [z4, decide_eq_true h3], ite_eq_left rfl]
    exact no (fun h => by have := h.2.2.2; omega) _ n4
  rw [show CondCode.interp .b f4 = false by show f4.cf = false; rw [z4, decide_eq_false h3], ite_eq_right Bool.false_ne_true]
  refine eventually_shr (checks.take 9) _ .rax (by rw [program_eq]; rfl) fun f5 => ?_
  have a5 : ((t3.regs.get64 .rax - t3.regs.get64 .rdx) >>> 6).toNat = (data.size - i) / 64 := by
    have e : (t3.regs.get64 .rdx).toNat = i := by rw [n3.regs _ (by decide)]; exact hdx
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_sub_of_le (by rw [BitVec.le_def, a3, e]; omega), a3, e, Nat.shiftRight_eq_div_pow]
  have n5 := n4.rax (Reg64s.get64 (t3.regs.set64 .rax (t3.regs.get64 .rax - t3.regs.get64 .rdx)) .rax >>> 6) f5
  have a5' : ((Reg64s.get64 (t3.regs.set64 .rax (t3.regs.get64 .rax - t3.regs.get64 .rdx)) .rax) >>> 6).toNat = (data.size - i) / 64 := by
    rw [get64_set64, ite_eq_left rfl]; exact a5
  generalize Reg64s.get64 (t3.regs.set64 .rax (t3.regs.get64 .rax - t3.regs.get64 .rdx)) .rax >>> 6 = v5 at n5 a5' ⊢
  generalize ht5 : MachineData.mk (Reg64s.set64 _ .rax v5) _ f5 _ _ = t5 at n5 ⊢
  have a6 : (t5.regs.get64 .rax).toNat = (data.size - i) / 64 := by
    rw [← ht5]; show (Reg64s.get64 (Reg64s.set64 _ .rax v5) .rax).toNat = _
    rw [get64_set64, ite_eq_left rfl]; exact a5'
  obtain ⟨f6, z6, d6⟩ := does_cmp_reg t5 .rax .rcx
  refine eventually_does (checks.take 10) _ _ (by rw [program_eq]; rfl) d6 ?_
  refine eventually_jcc (checks.take 11) _ .b plain (by rw [program_eq]; rfl) ?_
  have n6 := n5.status f6
  rw [a6, n5.regs _ (by decide), hcx] at z6
  by_cases h4 : (data.size - i) / 64 < n
  case pos =>
    rw [show CondCode.interp .b f6 = true by show f6.cf = true; rw [z6, decide_eq_true h4], ite_eq_left rfl]
    exact no (fun h => by have := h.2.2.2; omega) _ n6
  rw [show CondCode.interp .b f6 = false by show f6.cf = false; rw [z6, decide_eq_false h4], ite_eq_right Bool.false_ne_true]
  -- That there is one.
  generalize { t5 with status := f6 } = t6 at n6
  obtain ⟨f7, z7, d7⟩ := does_cmp_zero t6 .rcx
  refine eventually_does (checks.take 12) _ _ (by rw [program_eq]; rfl) d7 ?_
  refine eventually_jcc (checks.take 13) _ .e plain (by rw [program_eq]; rfl) ?_
  have n7 := n6.status f7
  have b7 : f7.zf = decide (n = 0) := by
    rw [z7, n6.regs _ (by decide), Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq, ← hcx]
    refine (sub_eq_zero _ _).trans ?_
    rw [← BitVec.toNat_inj]; rfl
  by_cases h5 : n = 0
  case pos =>
    rw [show CondCode.interp .e f7 = true by show f7.zf = true; rw [b7, decide_eq_true h5], ite_eq_left rfl]
    exact no (fun h => h.2.2.1 h5) _ n7
  rw [show CondCode.interp .e f7 = false by show f7.zf = false; rw [b7, decide_eq_false h5], ite_eq_right Bool.false_ne_true]
  exact yes ⟨h1, h2, h5, by omega⟩ _ n7

/-! ## The whole program -/

theorem does_align [Labels] (s : MachineData) (n : Nat) : Does W (.align n (some 0x90)) s s := by
  intro p next jmp post hn
  show Writes W post (if n == 0 then next s else if p.lower == p.upper then next s else
    if (0x90 : Nat) == 0x90 then Kraken.Effects.require_exec_access p (fun _ => next s) else _)
  split
  · exact hn
  · split <;> exact hn

theorem address_loop [WellFormedLayout program] :
    program.toExecutable.labels.label! ".Lblock" = program.toExecutable.addrOf (checks ++ entry).length :=
  Labels.label!_of_label? (Kraken.label?_eq_some_addrOf (by rw [program_eq]; decide +kernel))

theorem constants_reversed : (constants.drop 256).take 16 = reversed := by decide +kernel

theorem second_half (x a : BitVec 64) (h : (x - (a + .ofNat 64 16)).toNat < 16) : (x - a).toNat < 32 := by
  rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat] at h
  rw [BitVec.toNat_sub]; omega

/-- Once the checks are done, the program does the call. -/
theorem eventually_computes [WellFormedLayout program] (state data : ByteArray) (i n : Nat) (a d : BitVec 64) (ra : Int64)
    (F : DataMem → Prop) (hsl : state.size = 32) (h0 : n ≠ 0) (hi : i + 64 * n ≤ data.size) (hb : data.size < 2 ^ 64)
    (s : MachineData) (hm : s.dmem =⋆ Eq (state.data.toList.At a) ⋆ (Stack.RetCell ra (s.regs.get64 .rsp) ⋆ F))
    (hdm : Holds s.dmem d data.data.toList)
    (hcm : Holds s.dmem (program.toExecutable.labels.label! ".Lconstants").toBitVec constants)
    (hdi : s.regs.get64 .rdi + .ofNat 64 dataOffset = a) (hsi : s.regs.get64 .rsi + .ofNat 64 dataOffset = d)
    (hdx : (s.regs.get64 .rdx).toNat = i) (hcx : (s.regs.get64 .rcx).toNat = n) (hW : ∀ x, (x - a).toNat < 32 → W x) :
    Eventually (step W program.toExecutable)
      (fun st => st.pc = ra ∧ st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8 ∧ st.data.df = s.df ∧
        st.data.regs.get64 .rax = s.regs.get64 .rdi ∧
        (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], st.data.regs.get64 r = s.regs.get64 r) ∧
        (st.data.dmem =⋆ Eq ((encode (blocks data n i (decode state))).data.toList.At a) ⋆ (Stack.RetCell ra (s.regs.get64 .rsp) ⋆ F)))
      ⟨s, program.toExecutable.addrOf 14⟩ := by
  letI := program.toExecutable.labels
  generalize hC : (Kraken.label! ".Lconstants").toBitVec = C at *
  have hsl' : state.data.toList.length = 32 := hsl
  have hst : Holds s.dmem a state.data.toList := ⟨_, hm⟩
  obtain ⟨e1, e2⟩ := decode_bytes state hsl
  -- Up to the loop.
  obtain ⟨f1, d1⟩ := does_add_reg s .rsi .rdx
  generalize hu1 : ({ s with regs := s.regs.set64 .rsi (s.regs.get64 .rsi + s.regs.get64 .rdx), status := f1 } : MachineData) = u1 at d1
  obtain ⟨f2, d2⟩ := does_add u1 .rsi (.ofNat dataOffset)
  generalize hu2 : ({ u1 with regs := u1.regs.set64 .rsi (u1.regs.get64 .rsi + (Int64.ofNat dataOffset).toBitVec), status := f2 } :
    MachineData) = u2 at d2
  have d3 := does_lea (W := W) u2 .rax ".Lconstants"
  rw [hC] at d3
  generalize hu3 : ({ u2 with regs := u2.regs.set64 .rax C } : MachineData) = s1 at d3
  have gm : s1.dmem = s.dmem := by rw [← hu3, ← hu2, ← hu1]
  have gd : s1.df = s.df := by rw [← hu3, ← hu2, ← hu1]
  have gr (r : Reg64) (h1 : r ≠ .rsi) (h2 : r ≠ .rax) : s1.regs.get64 r = s.regs.get64 r := by
    rw [← hu3, ← hu2, ← hu1]; simp [get64_set64, h1, h2]
  have gax : s1.regs.get64 .rax = C := by rw [← hu3]; simp [get64_set64]
  have gsi : s1.regs.get64 .rsi = d + .ofNat 64 i := by
    have : s1.regs.get64 .rsi = s.regs.get64 .rsi + s.regs.get64 .rdx + .ofNat 64 dataOffset := by
      rw [← hu3, ← hu2, ← hu1]; simp [get64_set64]
    rw [this, ← hsi, ← hdx, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_assoc, BitVec.add_comm (s.regs.get64 .rdx), BitVec.add_assoc]
  have gdi : s1.regs.get64 .rdi = s.regs.get64 .rdi := gr .rdi (by decide) (by decide)
  have a16 : s.regs.get64 .rdi + .ofNat 64 (dataOffset + 16) = a + .ofNat 64 16 := by rw [← hdi, BitVec.add_assoc]; rfl
  have a0 : s.regs.get64 .rdi + .ofNat 64 dataOffset = a + .ofNat 64 0 := by rw [hdi]; exact (BitVec.add_zero a).symm
  let s2 := put s1 .mm1 (abef (decode state))
  let s3 := put s2 .mm2 (cdgh (decode state))
  let s4 := put s3 .mm10 (.ofBytes 128 reversed)
  have runs : Runs W entry s s4 := by
    refine ⟨u1, d1, u2, d2, s1, d3, s2, ?_, s3, ?_, s4, ?_, s4, does_align s4 32, rfl⟩
    · rw [show s2 = put s1 .mm1 _ from rfl, ← e1]
      exact does_load s1 .mm1 .rdi dataOffset _ (by rw [gdi, gm, a0]; exact hst.load 0 16 (by rw [hsl']; decide) (by rw [hsl']; decide))
    · rw [show s3 = put s2 .mm2 _ from rfl, ← e2]
      refine does_load s2 .mm2 .rdi (dataOffset + 16) _ ?_
      rw [show s2.regs = s1.regs from rfl, show s2.dmem = s1.dmem from rfl, gdi, gm, a16]
      exact hst.load 16 16 (by rw [hsl']; decide) (by rw [hsl']; decide)
    · rw [show s4 = put s3 .mm10 _ from rfl, ← constants_reversed]
      refine does_load s3 .mm10 .rax 256 _ ?_
      rw [show s3.regs = s1.regs from rfl, show s3.dmem = s1.dmem from rfl, gax, gm]
      exact hcm.load 256 16 (by rw [constants_length]; decide) (by rw [constants_length]; decide)
  refine eventually_runs checks entry _ program_eq runs ?_
  rw [← List.length_append]
  -- The loop.
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
  have ready : Ready data d (decode state) i (k + 1) s4 :=
    { constants := by
        show Holds s1.dmem (s1.regs.get64 .rax) constants
        rw [gm, gax]; exact hcm
      data := by show Holds s1.dmem _ _; rw [gm]; exact hdm
      next := gsi
      count := by
        show s1.regs.get64 .rcx = _
        apply BitVec.eq_of_toNat_eq
        rw [gr .rcx (by decide) (by decide), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k + 1 < 2 ^ 64 by omega)]
        exact hcx.trans hk
      reversed := by simp [s4, reg_put]
      state1 := by simp [s4, s3, s2, reg_put]
      state2 := by simp [s4, s3, reg_put] }
  refine eventually_loop (checks ++ entry) (exit ++ (regular .ret :: rest)) (by rw [program_eq, List.append_assoc]) address_loop data d hb k
    (by omega) s4 _ _ ready (by omega) fun t t1 t2 kt => ?_
  rw [show k + 1 = n from hk.symm] at t1 t2
  -- After it.
  have tr (r : Reg64) (h1 : r ≠ .rsi) (h2 : r ≠ .rcx) (h3 : r ≠ .rax) : t.regs.get64 r = s.regs.get64 r :=
    (kt.regs r h1 h2).trans (gr r h1 h3)
  have tdi : t.regs.get64 .rdi = s.regs.get64 .rdi := tr .rdi (by decide) (by decide) (by decide)
  have tsp : t.regs.get64 .rsp = s.regs.get64 .rsp := tr .rsp (by decide) (by decide) (by decide)
  obtain ⟨⟨_, l1⟩, ⟨_, l2⟩, hm2⟩ :=
    store_state t.dmem a _ hsl' _ (by rw [kt.dmem]; exact gm ▸ hm) (blocks data n i (decode state))
  rw [← a0, ← tdi] at l1 l2 hm2
  rw [← t1, ← a16, ← tdi] at l2 hm2
  rw [← t2] at hm2
  have g1 := does_store (W := W) t .mm1 .rdi dataOffset _ l1 fun x hx => hW x (by
    rw [tdi, a0, BitVec.add_zero] at hx; omega)
  generalize hv1 : ({ t with dmem := t.dmem.storeInt (t.regs.get64 .rdi + .ofNat 64 dataOffset) 16 (reg t .mm1).toInt } : MachineData) = v1
    at g1
  have vm1 : v1.dmem = t.dmem.storeInt (t.regs.get64 .rdi + .ofNat 64 dataOffset) 16 (reg t .mm1).toInt := by rw [← hv1]
  have vr1 : v1.regs = t.regs := by rw [← hv1]
  have v2 : reg v1 .mm2 = reg t .mm2 := by rw [← hv1]; rfl
  have g2 := does_store (W := W) v1 .mm2 .rdi (dataOffset + 16) _ (by rw [vr1, vm1]; exact l2) fun x hx =>
    hW x (second_half x a (by rw [vr1, tdi, a16] at hx; exact hx))
  generalize hw1 : ({ v1 with dmem := v1.dmem.storeInt (v1.regs.get64 .rdi + .ofNat 64 (dataOffset + 16)) 16 (reg v1 .mm2).toInt } :
    MachineData) = w1 at g2
  have wm1 : w1.dmem = v1.dmem.storeInt (v1.regs.get64 .rdi + .ofNat 64 (dataOffset + 16)) 16 (reg v1 .mm2).toInt := by rw [← hw1]
  have wr1 : w1.regs = t.regs := by rw [← hw1]; exact vr1
  rw [vr1, v2, vm1] at wm1
  rw [← wm1] at hm2
  have g3 := does_mov (W := W) w1 .rax .rdi
  generalize hx1 : ({ w1 with regs := w1.regs.set64 .rax (w1.regs.get64 .rdi) } : MachineData) = x1 at g3
  have xm : x1.dmem = w1.dmem := by rw [← hx1]
  have xr (r : Reg64) (h : r ≠ .rax) : x1.regs.get64 r = t.regs.get64 r := by rw [← hx1, ← wr1]; simp [get64_set64, h]
  have xax : x1.regs.get64 .rax = s.regs.get64 .rdi := by rw [← tdi, ← hx1, ← wr1]; simp [get64_set64]
  have xd : x1.df = s.df := by rw [← hx1, ← hw1, ← hv1]; exact kt.df.trans gd
  let pre : Program := (checks ++ entry) ++ loopThen []
  have hpre : pre.length = (checks ++ entry).length + block.length + 4 := by simp [pre, loopThen]; omega
  rw [← hpre]
  refine eventually_runs pre exit (regular .ret :: rest) (by rw [program_eq]; simp [pre, loopThen])
    (⟨v1, g1, w1, g2, x1, g3, rfl⟩ : Runs W exit t x1) ?_
  rw [← List.length_append]
  have xsp : x1.regs.get64 .rsp = s.regs.get64 .rsp := (xr .rsp (by decide)).trans tsp
  refine eventually_ret (pre ++ exit) rest (by rw [program_eq]; simp [pre, loopThen]) (ra := ra)
    (R := Eq ((encode (blocks data n i (decode state))).data.toList.At a) ⋆ F) ?_
    ⟨rfl, ?_, xd, ?_, fun r hr => ?_, ?_⟩
  · rw [xsp, xm, sep_comm_l]; exact hm2
  · show (x1.regs.set64 .rsp (x1.regs.get64 .rsp + 8)).get64 .rsp = _
    rw [get64_set64, ite_eq_left rfl, xsp]
  · show (x1.regs.set64 .rsp (x1.regs.get64 .rsp + 8)).get64 .rax = _
    rw [get64_set64, ite_eq_right (by decide), xax]
  · have h : r ≠ .rsi ∧ r ≠ .rcx ∧ r ≠ .rax ∧ r ≠ .rsp := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro rfl <;> simp at hr
    show (x1.regs.set64 .rsp (x1.regs.get64 .rsp + 8)).get64 r = _
    rw [get64_set64, ite_eq_right h.2.2.2, xr r h.2.2.1, tr r h.1 h.2.1 h.2.2.1]
  · rw [← xm] at hm2; exact hm2

/-- To get past the label. -/
theorem eventually_start [WellFormedLayout program] {post : Post} {s : MachineData}
    (h : Eventually (step W program.toExecutable) post ⟨s, program.toExecutable.addrOf 2⟩) :
    Eventually (step W program.toExecutable) post ⟨s, program.toExecutable.addrOf 1⟩ :=
  letI := program.toExecutable.labels
  eventually_does (checks.take 1) _ (.label "rbe_sha256_blocks_bytes") (by rw [program_eq]; rfl) (t := s) (fun _ _ _ _ h => h) h

/-- **In place.** -/
theorem program_returns [WellFormedLayout program] (state data : ByteArray) (i n : USize) (a d : BitVec 64) (ra : Int64)
    (R : DataMem → Prop) (h : state.size = 32 ∧ n ≠ 0 ∧ i.toNat + 64 * n.toNat ≤ data.size) :
    let constants := Eq (constants.At (program.toExecutable.labels.label! ".Lconstants").toBitVec)
    Kraken.CallSpec (step fun x => (x - (a + .ofNat 64 dataOffset)).toNat < 32) program (some "rbe_sha256_blocks_bytes") ra
      (fun s => SysV.Call 0 (HasCount a 1 ⋆ HasBytes a state ⋆ HasBytes d data ⋆ constants ⋆ R) ra s ∧
        s.regs.rdi.toBitVec = a ∧ s.regs.rsi.toBitVec = d ∧ s.regs.rdx.toNat = i.toNat ∧ s.regs.rcx.toNat = n.toNat)
      (fun s t => SysV.Ret 0 (HasCount a 1 ⋆ HasBytes a (blocksPlain state data i n) ⋆ HasBytes d data ⋆ constants ⋆ R) ra s t ∧
        t.regs.rax.toBitVec = a)
      (by decide +kernel) := by
  intro K
  rw [Kraken.CallSpec.eq_of_findIdx? (k := 1) (by decide +kernel)]
  rintro s ⟨⟨-, hdf, hm⟩, hrdi, hrsi, hrdx, hrcx⟩
  simp only [Stack.Owned.zero, emp_sep] at hm ⊢
  have hpos : n.toNat ≠ 0 := fun e => h.2.1 (USize.toNat_inj.mp e)
  have parts := (Part.all hm).right
  have hc := Counted.of_part parts.left.left.left.left
  have ho := Object.of_part parts.left.left.left.right
  have hd := Object.of_part parts.left.left.right
  have hk : Holds s.dmem _ _ := parts.left.right
  refine eventually_start (eventually_checks s state data i.toNat n.toNat a d 1 hc ho hd hrdi hrsi hrdx hrcx (fun _ t nt => ?_)
    (fun no => absurd ⟨rfl, h.1, hpos, h.2.2⟩ no))
  have e : blocksPlain state data i n = encode (blocks data n.toNat i.toNat (decode state)) := by rw [blocksPlain, ite_eq_left h]
  -- The bytes of the state, and all else.
  let F : DataMem → Prop := HasCount a 1 ⋆ Eq ((Int.toBytes 8 (32 : Nat)).At (a + .ofNat 64 sizeOffset)) ⋆ (HasBytes d data ⋆ K ⋆ R)
  have split (b : ByteArray) (hb : b.size = 32) (r : DataMem → Prop) :
      r ⋆ (HasCount a 1 ⋆ HasBytes a b ⋆ HasBytes d data ⋆ K ⋆ R) = Eq (b.data.toList.At (a + .ofNat 64 dataOffset)) ⋆ (r ⋆ F) := by
    rw [hasBytes_eq (by rw [hb]; decide), hb]
    simp only [F]
    ac_rfl
  have sp : t.regs.get64 .rsp = s.regs.rsp.toBitVec := nt.regs .rsp (by decide)
  have run := eventually_computes state data i.toNat n.toNat (a + .ofNat 64 dataOffset) (d + .ofNat 64 dataOffset) ra F h.1 hpos h.2.2
    hd.fits t (by rw [sp, nt.dmem, ← split state h.1]; exact hm) (by rw [nt.dmem]; exact hd.bytes) (by rw [nt.dmem]; exact hk)
    (by rw [nt.regs _ (by decide)]; exact congrArg (· + _) hrdi) (by rw [nt.regs _ (by decide)]; exact congrArg (· + _) hrsi)
    (by rw [nt.regs _ (by decide)]; exact hrdx) (by rw [nt.regs _ (by decide)]; exact hrcx) fun _ h => h
  refine eventually_weaken _ _ _ _ ?_ run
  rintro u ⟨upc, usp, ud, uax, ur, um⟩
  have saved (r : Reg64) (hr : r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15]) : u.data.regs.get64 r = s.regs.get64 r :=
    (ur r hr).trans (nt.regs r (by rintro rfl; simp at hr))
  refine ⟨upc, ⟨usp.trans (congrArg (· + 8) sp), ud.trans ((by obtain ⟨_, _, rfl⟩ := nt; rfl : t.df = s.df).trans hdf),
    ⟨UInt64.toBitVec_inj.mp (saved .rbx (by simp)), UInt64.toBitVec_inj.mp (saved .rbp (by simp)),
      UInt64.toBitVec_inj.mp (saved .r12 (by simp)), UInt64.toBitVec_inj.mp (saved .r13 (by simp)),
      UInt64.toBitVec_inj.mp (saved .r14 (by simp)), UInt64.toBitVec_inj.mp (saved .r15 (by simp))⟩, ?_⟩,
    uax.trans ((nt.regs .rdi (by decide)).trans hrdi)⟩
  rw [sp, ← split _ rfl, ← e] at um
  simp only [Stack.Owned.zero, emp_sep]
  exact Stack.Owned.intro um (Int.toBytes_length 8 _)

/-- **Handed on.** -/
theorem program_hands_on [WellFormedLayout program] (state data : ByteArray) (i n : USize) (a d : BitVec 64) (c : Int32)
    (h : ¬(c = 1 ∧ state.size = 32 ∧ n ≠ 0 ∧ i.toNat + 64 * n.toNat ≤ data.size)) :
    Kraken.CallSpec (step fun _ => False) program (some "rbe_sha256_blocks_bytes") (program.toExecutable.labels.label! plain)
      (fun s => (∃ R, s.dmem =⋆ HasCount a c ⋆ HasBytes a state ⋆ R) ∧ (∃ R, s.dmem =⋆ HasBytes d data ⋆ R) ∧
        s.regs.rdi.toBitVec = a ∧ s.regs.rsi.toBitVec = d ∧ s.regs.rdx.toNat = i.toNat ∧ s.regs.rcx.toNat = n.toNat)
      (fun s t => t = { s with regs := { s.regs with rax := t.regs.rax }, status := t.status })
      (by decide +kernel) := by
  rw [Kraken.CallSpec.eq_of_findIdx? (k := 1) (by decide +kernel)]
  rintro s ⟨ho, hd, hrdi, hrsi, hrdx, hrcx⟩
  refine eventually_start (eventually_checks s state data i.toNat n.toNat a d c
    (.of_part (Part.left ho)) (.of_part (Part.right ho)) (.of_part hd) hrdi hrsi hrdx hrcx
    (fun yes => absurd ⟨yes.1, yes.2.1, fun e => yes.2.2.1 (by rw [e]; rfl), yes.2.2.2⟩ h) (fun _ t nt => .done _ ⟨rfl, ?_⟩))
  obtain ⟨v, status, rfl⟩ := nt
  rfl

/-! ## That there is such a call -/

/-- Pieces of memory one after the other. -/
def Row (a : BitVec 64) : List (List UInt8) → DataMem → Prop
  | [] => emp
  | l :: ls => Eq (l.At a) ⋆ Row (a + .ofNat 64 l.length) ls

theorem row_exists (ls : List (List UInt8)) (a : BitVec 64) (h : ls.flatten.length ≤ 2 ^ 64) : Row a ls (ls.flatten.At a) := by
  induction ls generalizing a with
  | nil => rw [Row, ← Stack.Owned.zero a]; exact ⟨[], rfl, rfl⟩
  | cons l ls ih =>
    rw [List.flatten_cons, List.length_append] at h
    have e := Mem.At_append_sep l ls.flatten a h
    have : (Eq (l.At a) ⋆ Eq (ls.flatten.At (a + .ofNat 64 l.length))) ((l ++ ls.flatten).At a) := by rw [← e]
    rw [List.flatten_cons, Row]
    exact sep_mono (fun _ h => h) (fun _ h => h ▸ ih _ (by omega)) this

/-- What `program_returns` asks of a call can be so, for every state and data that fit memory. -/
theorem call_exists [WellFormedLayout program] (state data : ByteArray) (i n : USize) (ra : Int64)
    (h : state.size + data.size < 2 ^ 63) :
    ∃ (a d : BitVec 64) (R : DataMem → Prop) (s : MachineData),
      SysV.Call 0 (HasCount a 1 ⋆ HasBytes a state ⋆ HasBytes d data ⋆
        Eq (constants.At (program.toExecutable.labels.label! ".Lconstants").toBitVec) ⋆ R) ra s ∧
      s.regs.rdi.toBitVec = a ∧ s.regs.rsi.toBitVec = d ∧ s.regs.rdx.toNat = i.toNat ∧ s.regs.rcx.toNat = n.toNat := by
  generalize (program.toExecutable.labels.label! ".Lconstants").toBitVec = C
  -- The return address, room for the stack to be aligned, both objects with the rest of their headers, and the constants.
  let x := C - .ofNat 64 (56 + state.size + data.size)
  let k := (x.toNat + 8) % 16
  let sp := x - .ofNat 64 k
  let a := sp + .ofNat 64 (8 + k)
  let d := a + .ofNat 64 (24 + state.size)
  let pad (n : Nat) : List UInt8 := List.replicate n 0
  let object (b : ByteArray) : List (List UInt8) := [Int.toBytes 4 (1 : Int32).toInt, pad 4, Int.toBytes 8 b.size, pad 8, b.data.toList]
  let row := [Int.toBytes 8 ra.toBitVec.toInt, pad k] ++ object state ++ object data ++ [constants]
  have hs : state.data.toList.length = state.size := rfl
  have hd : data.data.toList.length = data.size := rfl
  have hr := row_exists row sp (by
    simp only [row, object, pad, List.flatten_cons, List.flatten_nil, List.cons_append, List.nil_append, List.length_append,
      Int.toBytes_length, List.length_replicate, constants_length, hs, hd, List.length_nil]
    omega)
  have sum (p q : Nat) : sp + .ofNat 64 p + .ofNat 64 q = sp + .ofNat 64 (p + q) := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hC : C = sp + .ofNat 64 (56 + k + state.size + data.size) := by
    rw [show 56 + k + state.size + data.size = k + (56 + state.size + data.size) by omega, ← sum]
    simp only [sp, x, BitVec.sub_add_cancel]
  have hsp : sp.toNat % 16 = 8 := by
    have := x.isLt
    simp only [sp, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have ha (o : Nat) : a + .ofNat 64 o = sp + .ofNat 64 (8 + k + o) := sum _ _
  have hd' (o : Nat) : d + .ofNat 64 o = sp + .ofNat 64 (8 + k + (24 + state.size) + o) := by
    rw [show d = sp + .ofNat 64 (8 + k + (24 + state.size)) from ha _, sum]
  have a0 : sp = sp + .ofNat 64 0 := (BitVec.add_zero sp).symm
  let R : DataMem → Prop := Eq ((pad k).At (sp + .ofNat 64 8)) ⋆ Eq ((pad 4).At (a + .ofNat 64 4)) ⋆ Eq ((pad 8).At (a + .ofNat 64 16)) ⋆
    HasCount d 1 ⋆ Eq ((pad 4).At (d + .ofNat 64 4)) ⋆ Eq ((pad 8).At (d + .ofNat 64 16))
  let regs : Reg64s := { rsp := .ofBitVec sp, rdi := .ofBitVec a, rsi := .ofBitVec d, rdx := i.toUInt64, rcx := n.toUInt64 }
  refine ⟨a, d, R, { regs, dmem := row.flatten.At sp }, ⟨hsp, rfl, ?_⟩, rfl, rfl, USize.toNat_toUInt64 i, USize.toNat_toUInt64 n⟩
  simp only [Stack.Owned.zero, emp_sep]
  rw [hasBytes_eq (by omega), hasBytes_eq (by omega)]
  simp only [R, hasCount_eq, ha, hd', hC, rcOffset, sizeOffset, dataOffset]
  simp only [row, object, List.cons_append, List.nil_append, Row, Int.toBytes_length, List.length_replicate, pad, hs, hd, sum,
    sep_emp, Nat.add_zero] at hr ⊢
  simp only [show 8 + k + 4 + 4 = 8 + k + 8 by omega, show 8 + k + 8 + 8 = 8 + k + 16 by omega, show 8 + k + 16 + 8 = 8 + k + 24 by omega,
    Nat.add_assoc (8 + k) 24] at hr
  generalize hD : 8 + k + (24 + state.size) = D at hr ⊢
  simp only [show D + 4 + 4 = D + 8 by omega, show D + 8 + 8 = D + 16 by omega, show D + 16 + 8 = D + 24 by omega] at hr
  rw [show 56 + k + state.size + data.size = D + 24 + data.size by omega]
  rw [show Stack.RetCell ra regs.rsp.toBitVec = Eq ((Int.toBytes 8 ra.toBitVec.toInt).At sp) from rfl]
  generalize Int.toBytes 4 (1 : Int32).toInt = one at hr ⊢
  refine (congrFun ?_ _).mp hr
  ac_rfl

/-- The program can be put into memory: its labels have different names, and it is not too long. -/
def layout : WellFormedLayout program where
  start := 0
  instrSize _ := 1
  instrSize_pos _ := Nat.one_pos
  alignSize _ := 0
  no_overflow := by decide +kernel
  unique_labels := by decide +kernel

end Sha256.Asm
