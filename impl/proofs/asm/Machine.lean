module

public import Kraken.X64.OmniSemantics
public import Kraken.X64.Sep
public import Kraken.X64.SysV
public import impl.asm.Sha256
import all Kraken.Separation
public import impl.proofs.asm.Words
public import spec.claims.Assembly.Steps

/-! What the instructions of `impl.asm.Sha256` do to the machine as Kraken has it, one by one and in a row. -/

@[expose] public section

namespace Sha256.Asm

open Kraken (Labels WellFormedLayout)
open Kraken.X64
open Std.ExtHashMap
open Claims (Writes step)

-- Where the program may write.
variable {W : BitVec 64 → Prop}

/-! ## Registers -/

/-- What a register holds. -/
def reg (s : MachineData) (r : RegMm) : BitVec 128 := s.zmms.get (.xmm r)

/-- The machine with another value in the lower half of a register, as instructions of SSE leave the rest. -/
def put (s : MachineData) (r : RegMm) (v : BitVec 128) : MachineData := s.setAvxLegacyReg (w := .W128) (.xmm r) v

theorem take_replaceLow (old : BitVec 512) (v : BitVec 128) : (old.replaceLow v).take 128 = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  show (((BitVec.drop old 128 ++ v).setWidth 512).extractLsb' 0 128).getLsbD i = _
  rw [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append]
  simp [hi, show i < 512 by omega]

theorem get512_set512 (z : RegZmms) (r q : RegMm) (v : BitVec 512) :
    (z.set512 r v).get512 q = if q = r then v else z.get512 q := by
  cases r <;> cases q <;> rfl

theorem reg_put (s : MachineData) (r q : RegMm) (v : BitVec 128) : reg (put s r v) q = if q = r then v else reg s q := by
  show BitVec.take ((s.zmms.set512 r ((s.zmms.get512 r).replaceLow v)).get512 q) 128 = _
  rw [get512_set512]
  split
  · exact take_replaceLow _ _
  · rfl

/-- That only vector registers differ. -/
structure Same (s t : MachineData) : Prop where
  regs : t.regs = s.regs
  dmem : t.dmem = s.dmem
  df : t.df = s.df

theorem Same.refl (s : MachineData) : Same s s := ⟨rfl, rfl, rfl⟩
theorem Same.trans {s t u : MachineData} (h : Same s t) (h' : Same t u) : Same s u :=
  ⟨h'.regs.trans h.regs, h'.dmem.trans h.dmem, h'.df.trans h.df⟩
theorem Same.put (s : MachineData) (r : RegMm) (v : BitVec 128) : Same s (put s r v) := ⟨rfl, rfl, rfl⟩

/-! ## Instructions -/

/-- That `d` goes on to the next instruction, with the machine as in `t`. -/
def Does (W : BitVec 64 → Prop) [Labels] (d : Directive) (s t : MachineData) : Prop :=
  ∀ (p : Std.Rco Int64) (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects) (post : MachineState → Prop),
    Writes W post (next t) → Writes W post (d.interp s p next jmp)

/-- That `ds` do so one after the other. -/
def Runs (W : BitVec 64 → Prop) [Labels] : Program → MachineData → MachineData → Prop
  | [], s, t => t = s
  | d :: ds, s, t => ∃ u, Does W d s u ∧ Runs W ds u t

theorem Runs.append [Labels] {a b : Program} {s t u : MachineData} (h : Runs W a s t) (h' : Runs W b t u) : Runs W (a ++ b) s u := by
  induction a generalizing s with
  | nil => cases h; exact h'
  | cons d ds ih => obtain ⟨v, hv, hr⟩ := h; exact ⟨v, hv, ih hr⟩

theorem does_movdqa [Labels] (s : MachineData) (d r : RegMm) : Does W (avx (.movdqa (xmm d) (xmm r))) s (put s d (reg s r)) :=
  fun _ _ _ _ h => h
theorem does_paddd [Labels] (s : MachineData) (d r : RegMm) :
    Does W (avx (.padd .W32 (xmm d) (xmm r))) s (put s d (paddd (reg s d) (reg s r))) :=
  fun _ _ _ _ h => h
theorem does_pshufb [Labels] (s : MachineData) (d r : RegMm) :
    Does W (avx (.pshufb (xmm d) (xmm r))) s (put s d (pshufb (reg s d) (reg s r))) :=
  fun _ _ _ _ h => h
theorem does_pshufd [Labels] (s : MachineData) (d r : RegMm) :
    Does W (avx (.pshufd (xmm d) (xmm r) (.int64 14))) s (put s d (pshufd (reg s r))) :=
  fun _ _ _ _ h => h
theorem does_palignr [Labels] (s : MachineData) (d r : RegMm) :
    Does W (avx (.palignr (xmm d) (xmm r) (.int64 4))) s (put s d (palignr (reg s d) (reg s r))) :=
  fun _ _ _ _ h => h
theorem does_sha256rnds2 [Labels] (s : MachineData) (d r : RegMm) :
    Does W (avx (.sha256rnds2 (xmm d) (xmm r))) s (put s d (Kraken.X64.Sha256.rounds2 (reg s d) (reg s r) (reg s .mm0))) :=
  fun _ _ _ _ h => h
theorem does_sha256msg1 [Labels] (s : MachineData) (d r : RegMm) :
    Does W (avx (.sha256msg1 (xmm d) (xmm r))) s (put s d (Kraken.X64.Sha256.msg1 (reg s d) (reg s r))) :=
  fun _ _ _ _ h => h
theorem does_sha256msg2 [Labels] (s : MachineData) (d r : RegMm) :
    Does W (avx (.sha256msg2 (xmm d) (xmm r))) s (put s d (Kraken.X64.Sha256.msg2 (reg s d) (reg s r))) :=
  fun _ _ _ _ h => h

/-! ## Memory -/

theorem writes_read (a : BitVec 64) (n : UInt64) (next : Unit → Effects) (post : MachineState → Prop) :
    Writes W post (Kraken.require_access .require_read_access a n next) = Writes W post (next ()) := by
  dsimp only [Kraken.require_access]
  split <;> rfl

theorem writes_write {a : BitVec 64} {n : UInt64} {next : Unit → Effects} {post : MachineState → Prop}
    (hW : ∀ x, (x - a).toNat < n.toNat → W x) (h : Writes W post (next ())) :
    Writes W post (Kraken.require_access .require_write_access a n next) := by
  have ha := a.isLt
  have hn := n.toNat_lt
  dsimp only [Kraken.require_access]
  split
  · refine ⟨fun x h1 h2 => hW x ?_, h⟩
    replace h1 : a.toNat ≤ x.toNat := h1
    replace h2 : x.toNat < a.toNat + n.toNat := h2
    rw [BitVec.toNat_sub]; omega
  · next hs =>
    replace hs : ¬a.toNat + n.toNat ≤ UInt64.size := hs
    refine ⟨fun x h1 h2 => hW x ?_, fun x h1 h2 => hW x ?_, h⟩
    · replace h1 : a.toNat ≤ x.toNat := h1
      have := x.isLt
      have e : UInt64.size = 2 ^ 64 := rfl
      rw [BitVec.toNat_sub]; omega
    · replace h2 : x.toNat < a.toNat + n.toNat - UInt64.size := h2
      have e : UInt64.size = 2 ^ 64 := rfl
      rw [BitVec.toNat_sub]; omega

theorem writes_loadAvx {s : MachineData} {a : BitVec 64} {i : Int} {ret : BitVec 128 → MachineData → Effects}
    {post : MachineState → Prop} (h : s.dmem.loadInt a 16 = some i) (hk : Writes W post (ret (.ofInt _ i) s)) :
    Writes W post (s.loadAvx a .W128 ret false) := by
  unfold MachineData.loadAvx MachineData.loadBytes Kraken.Effects.loadBytes
  rw [Bool.false_and, ite_eq_right Bool.false_ne_true, writes_read]
  rcases Option.map_eq_some_iff.mp h with ⟨bs, hbs, rfl⟩
  simp only [hbs]
  exact hk

theorem writes_storeAvx {s : MachineData} {a : BitVec 64} {v : BitVec 128} {i : Int} {ret : MachineData → Effects}
    {post : MachineState → Prop} (hW : ∀ x, (x - a).toNat < 16 → W x) (h : s.dmem.loadInt a 16 = some i)
    (hk : Writes W post (ret { s with dmem := s.dmem.storeInt a 16 v.toInt })) :
    Writes W post (s.storeAvx a (w := .W128) v ret false) := by
  unfold MachineData.storeAvx MachineData.storeBytes Kraken.Effects.storeBytes
  rw [Bool.false_and, ite_eq_right Bool.false_ne_true, Int.toBytes_length]
  refine writes_write hW ?_
  rcases Option.map_eq_some_iff.mp h with ⟨bs, hbs, _⟩
  simp only [hbs]
  exact hk

/-- That memory has these bytes at `a`, and may have anything elsewhere. -/
def Holds (m : DataMem) (a : BitVec 64) (bs : List UInt8) : Prop := ∃ R, m =⋆ Eq (bs.At a) ⋆ R

/-- What is loaded from the middle of it. -/
theorem Holds.load {m : DataMem} {a : BitVec 64} {bs : List UInt8} (h : Holds m a bs) (i n : Nat) (hi : i + n ≤ bs.length)
    (hb : bs.length ≤ 2 ^ 64) : m.loadInt (a + .ofNat 64 i) n = some (Int.ofBytes ((bs.drop i).take n)) := by
  obtain ⟨R, h⟩ := h
  have e1 := Mem.At_append_sep (bs.take i) (bs.drop i) a (by simp; omega)
  have e2 := Mem.At_append_sep ((bs.drop i).take n) ((bs.drop i).drop n) (a + .ofNat 64 (bs.take i).length) (by simp; omega)
  rw [List.take_append_drop] at e1 e2
  rw [e1, e2, List.length_take_of_le (by omega), sep_comm (Eq _), sep_assoc, sep_assoc] at h
  exact Mem.loadInt_sep _ _ n _ m h (by simp; omega) (by omega)

theorem get64_toAddress (a : BitVec 64) (o : Int64) :
    (BitVec.ofInt 64 ((BitVec.toAddressSize (address_size := ⟨.W64⟩) a).signed + 0 + o.toInt)).zeroExtend 64 = a + o.toBitVec := by
  have e : (BitVec.toAddressSize (address_size := ⟨.W64⟩) a).signed = a.toInt := by
    show (a.extractLsb' 0 64).toInt = a.toInt
    rw [BitVec.extractLsb'_eq_self]
  rw [e, Int.add_zero, BitVec.ofInt_add, BitVec.ofInt_toInt, ← Int64.toInt_toBitVec, BitVec.ofInt_toInt]
  exact BitVec.setWidth_eq _

theorem at'_interp [Labels] (b : Reg64) (o : Nat) (r : Reg64s) (p : Std.Rco Int64) :
    ((at' b o).interp (address_size := ⟨.W64⟩) r p).zeroExtend 64 = r.get64 b + .ofNat 64 o := by
  refine (get64_toAddress (r.get64 b) (.ofNat o)).trans ?_
  rw [Int64.toBitVec_ofNat']

theorem does_load [Labels] (s : MachineData) (d : RegMm) (b : Reg64) (o : Nat) (bs : List UInt8)
    (h : s.dmem.loadInt (s.regs.get64 b + .ofNat 64 o) 16 = some (Int.ofBytes bs)) :
    Does W (Asm.load d (at' b o)) s (put s d (.ofBytes 128 bs)) := by
  intro p next jmp post hn
  letI : AddressSize := ⟨.W64⟩
  show Writes W post (MachineData.loadAvx s (((at' b o).interp (address_size := ⟨.W64⟩) s.regs p).zeroExtend 64) .W128
    (fun v s => MachineData.setAvxLegacy s (xmm d) v p next) false)
  rw [at'_interp]
  exact writes_loadAvx h hn

theorem does_store [Labels] (s : MachineData) (r : RegMm) (b : Reg64) (o : Nat) (i : Int)
    (h : s.dmem.loadInt (s.regs.get64 b + .ofNat 64 o) 16 = some i) (hW : ∀ x, (x - (s.regs.get64 b + .ofNat 64 o)).toNat < 16 → W x) :
    Does W (store (at' b o) r) s { s with dmem := s.dmem.storeInt (s.regs.get64 b + .ofNat 64 o) 16 (reg s r).toInt } := by
  intro p next jmp post hn
  letI : AddressSize := ⟨.W64⟩
  show Writes W post (MachineData.storeAvx s (((at' b o).interp (address_size := ⟨.W64⟩) s.regs p).zeroExtend 64) (w := .W128) (reg s r)
    next false)
  rw [at'_interp]
  exact writes_storeAvx hW h hn

/-! ## General registers -/

theorem sub_eq_zero {w : Nat} (a b : BitVec w) : a - b = 0 ↔ a = b := by
  constructor
  · intro h
    have e := BitVec.sub_add_cancel a b
    rw [h] at e
    exact e.symm.trans (BitVec.zero_add b)
  · rintro rfl; exact BitVec.sub_self a

theorem get64_set64 (r : Reg64s) (a b : Reg64) (v : BitVec 64) : (r.set64 a v).get64 b = if b = a then v else r.get64 b := by
  cases a <;> cases b <;> rfl

theorem get_low (r : Reg64s) (a : Reg64) : r.get (.low a .W64) = r.get64 a := by
  show ((r.get64 a).extractLsb' 0 64).extractLsb' 0 64 = _
  rw [BitVec.extractLsb'_eq_self, BitVec.extractLsb'_eq_self]

theorem does_lea [Labels] (s : MachineData) (r : Reg64) (l : Label) :
    Does W (regular (.lea (.low r .W64) (address l))) s { s with regs := s.regs.set64 r (Kraken.label! l).toBitVec } := by
  intro p next jmp post hn
  have e (x y : Int64) : (BitVec.ofInt 64 (x.toInt + 0 + (y - x).toInt)).zeroExtend 64 = y.toBitVec := by grind
  show Writes W post (next { s with
    regs := s.regs.set64 r ((BitVec.ofInt 64 (p.upper.toInt + 0 + (Kraken.label! l - p.upper).toInt)).zeroExtend 64) })
  rw [e]
  exact hn

theorem does_add [Labels] (s : MachineData) (r : Reg64) (v : Int64) :
    ∃ status, Does W (regular (.add (.reg (.low r .W64)) (.imm (.int64 v)))) s
      { s with regs := s.regs.set64 r (s.regs.get64 r + v.toBitVec), status } := by
  have h : ∃ status, Does W (regular (.add (.reg (.low r .W64)) (.imm (.int64 v)))) s
      { s with regs := s.regs.set64 r (v.toBitVec.truncate 64 + s.regs.get (.low r .W64)), status } :=
    let a : BitVec 64 := v.toBitVec.truncate 64
    let b : BitVec 64 := s.regs.get (.low r .W64)
    ⟨.from_result (a + b) {
      cf := (a + b).unsigned != a.unsigned + b.unsigned
      af := ((a + b).take 4).unsigned != (a.take 4).unsigned + (b.take 4).unsigned
      of := (a + b).signed != a.signed + b.signed }, fun _ _ _ _ h => h⟩
  rwa [get_low, show v.toBitVec.truncate 64 = v.toBitVec from BitVec.setWidth_eq _, BitVec.add_comm] at h

theorem does_sub [Labels] (s : MachineData) (r : Reg64) (v : Int64) :
    ∃ status : StatusFlags, status.zf = (s.regs.get64 r - v.toBitVec == 0) ∧
      Does W (regular (.sub (.reg (.low r .W64)) (.imm (.int64 v)))) s
        { s with regs := s.regs.set64 r (s.regs.get64 r - v.toBitVec), status } := by
  have h : ∃ status : StatusFlags, status.zf = (s.regs.get (.low r .W64) - v.toBitVec.truncate 64 == 0) ∧
      Does W (regular (.sub (.reg (.low r .W64)) (.imm (.int64 v)))) s
        { s with regs := s.regs.set64 r (s.regs.get (.low r .W64) - v.toBitVec.truncate 64), status } :=
    let a : BitVec 64 := v.toBitVec.truncate 64
    let b : BitVec 64 := s.regs.get (.low r .W64)
    ⟨.from_result (b - a) {
      cf := (b - a).unsigned != b.unsigned - a.unsigned
      af := ((b - a).take 4).unsigned != (b.take 4).unsigned - (a.take 4).unsigned
      of := (b - a).signed != b.signed - a.signed }, rfl, fun _ _ _ _ h => h⟩
  rwa [get_low, show v.toBitVec.truncate 64 = v.toBitVec from BitVec.setWidth_eq _] at h

theorem does_add_reg [Labels] (s : MachineData) (r q : Reg64) :
    ∃ status, Does W (regular (.add (.reg (.low r .W64)) (.reg (.low q .W64)))) s
      { s with regs := s.regs.set64 r (s.regs.get64 r + s.regs.get64 q), status } := by
  have h : ∃ status, Does W (regular (.add (.reg (.low r .W64)) (.reg (.low q .W64)))) s
      { s with regs := s.regs.set64 r (s.regs.get (.low q .W64) + s.regs.get (.low r .W64)), status } :=
    let a : BitVec 64 := s.regs.get (.low q .W64)
    let b : BitVec 64 := s.regs.get (.low r .W64)
    ⟨.from_result (a + b) {
      cf := (a + b).unsigned != a.unsigned + b.unsigned
      af := ((a + b).take 4).unsigned != (a.take 4).unsigned + (b.take 4).unsigned
      of := (a + b).signed != a.signed + b.signed }, fun _ _ _ _ h => h⟩
  rwa [get_low, get_low, BitVec.add_comm] at h

theorem borrow_iff (a b : BitVec 64) : ((a - b).unsigned != a.unsigned - b.unsigned) = decide (a.toNat < b.toNat) := by
  have ha := a.isLt
  have hb := b.isLt
  rw [Bool.eq_iff_iff, decide_eq_true_iff, bne_iff_ne]
  simp only [BitVec.unsigned, BitVec.toNat_sub]
  omega

theorem does_sub_reg [Labels] (s : MachineData) (r q : Reg64) :
    ∃ status : StatusFlags, status.cf = decide ((s.regs.get64 r).toNat < (s.regs.get64 q).toNat) ∧
      Does W (regular (.sub (.reg (.low r .W64)) (.reg (.low q .W64)))) s
        { s with regs := s.regs.set64 r (s.regs.get64 r - s.regs.get64 q), status } := by
  have h : ∃ status : StatusFlags,
      status.cf = ((s.regs.get (.low r .W64) - s.regs.get (.low q .W64)).unsigned !=
        (s.regs.get (.low r .W64)).unsigned - (s.regs.get (.low q .W64)).unsigned) ∧
      Does W (regular (.sub (.reg (.low r .W64)) (.reg (.low q .W64)))) s
        { s with regs := s.regs.set64 r (s.regs.get (.low r .W64) - s.regs.get (.low q .W64)), status } :=
    let a : BitVec 64 := s.regs.get (.low q .W64)
    let b : BitVec 64 := s.regs.get (.low r .W64)
    ⟨.from_result (b - a) {
      cf := (b - a).unsigned != b.unsigned - a.unsigned
      af := ((b - a).take 4).unsigned != (b.take 4).unsigned - (a.take 4).unsigned
      of := (b - a).signed != b.signed - a.signed }, rfl, fun _ _ _ _ h => h⟩
  rwa [get_low, get_low, borrow_iff] at h

theorem does_cmp_reg [Labels] (s : MachineData) (r q : Reg64) :
    ∃ status : StatusFlags, status.cf = decide ((s.regs.get64 r).toNat < (s.regs.get64 q).toNat) ∧
      Does W (regular (.cmp (.reg (.low r .W64)) (.reg (.low q .W64)))) s { s with status } := by
  have h : ∃ status : StatusFlags,
      status.cf = ((s.regs.get (.low r .W64) - s.regs.get (.low q .W64)).unsigned !=
        (s.regs.get (.low r .W64)).unsigned - (s.regs.get (.low q .W64)).unsigned) ∧
      Does W (regular (.cmp (.reg (.low r .W64)) (.reg (.low q .W64)))) s { s with status } :=
    let a : BitVec 64 := s.regs.get (.low r .W64)
    let b : BitVec 64 := s.regs.get (.low q .W64)
    ⟨.from_result (a - b) {
      cf := (a - b).unsigned != a.unsigned - b.unsigned
      af := ((a - b).take 4).unsigned != (a.take 4).unsigned - (b.take 4).unsigned
      of := (a - b).signed != a.signed - b.signed }, rfl, fun _ _ _ _ h => h⟩
  rwa [get_low, get_low, borrow_iff] at h

theorem does_cmp_zero [Labels] (s : MachineData) (r : Reg64) :
    ∃ status : StatusFlags, status.zf = (s.regs.get64 r - 0 == 0) ∧
      Does W (regular (.cmp (.reg (.low r .W64)) (.imm (.int64 0)))) s { s with status } := by
  have h : ∃ status : StatusFlags, status.zf = (s.regs.get (.low r .W64) - 0 == 0) ∧
      Does W (regular (.cmp (.reg (.low r .W64)) (.imm (.int64 0)))) s { s with status } :=
    let a : BitVec 64 := s.regs.get (.low r .W64)
    let b : BitVec 64 := 0
    ⟨.from_result (a - b) {
      cf := (a - b).unsigned != a.unsigned - b.unsigned
      af := ((a - b).take 4).unsigned != (a.take 4).unsigned - (b.take 4).unsigned
      of := (a - b).signed != a.signed - b.signed }, rfl, fun _ _ _ _ h => h⟩
  rwa [get_low] at h

theorem does_mov [Labels] (s : MachineData) (r q : Reg64) :
    Does W (regular (.mov (.reg (.low r .W64)) (.reg (.low q .W64)))) s { s with regs := s.regs.set64 r (s.regs.get64 q) } := by
  have h : Does W (regular (.mov (.reg (.low r .W64)) (.reg (.low q .W64)))) s
      { s with regs := s.regs.set64 r (s.regs.get (.low q .W64)) } := fun _ _ _ _ h => h
  rwa [get_low] at h

theorem writes_load {s : MachineData} {a : BitVec 64} {w : Width} {i : Int} {ret : w.type → MachineData → Effects}
    {post : MachineState → Prop} (h : s.dmem.loadInt a w.bytes = some i) (hk : Writes W post (ret (.ofInt _ i) s)) :
    Writes W post (s.load a w ret) := by
  unfold MachineData.load MachineData.loadBytes Kraken.Effects.loadBytes
  rw [writes_read]
  rcases Option.map_eq_some_iff.mp h with ⟨bs, hbs, rfl⟩
  simp only [hbs]
  exact hk

theorem does_mov_mem [Labels] (s : MachineData) (r b : Reg64) (o : Nat) (i : Int)
    (h : s.dmem.loadInt (s.regs.get64 b + .ofNat 64 o) 8 = some i) :
    Does W (regular (.mov (.reg (.low r .W64)) (.mem (at' b o)))) s { s with regs := s.regs.set64 r (.ofInt 64 i) } := by
  intro p next jmp post hn
  letI : AddressSize := ⟨.W64⟩
  show Writes W post (MachineData.load s (((at' b o).interp (address_size := ⟨.W64⟩) s.regs p).zeroExtend 64) .W64
    (fun v s => next { s with regs := s.regs.set64 r v }))
  rw [at'_interp]
  exact writes_load h hn

/-- Comparing a number in memory to a constant. -/
theorem does_cmp_mem [Labels] (s : MachineData) (w : Width) (b : Reg64) (o : Nat) (c : Int64) (i : Int)
    (h : s.dmem.loadInt (s.regs.get64 b + .ofNat 64 o) w.bytes = some i) :
    ∃ status : StatusFlags, status.zf = (BitVec.ofInt w.bits i - c.toBitVec.truncate w.bits == 0) ∧
      Does W (.instr (.regular .W64 w (.cmp (.mem (at' b o)) (.imm (.int64 c))))) s { s with status } := by
  let x : BitVec w.bits := .ofInt w.bits i
  let y : BitVec w.bits := c.toBitVec.truncate w.bits
  refine ⟨.from_result (x - y) {
      cf := (x - y).unsigned != x.unsigned - y.unsigned
      af := ((x - y).take 4).unsigned != (x.take 4).unsigned - (y.take 4).unsigned
      of := (x - y).signed != x.signed - y.signed }, rfl, ?_⟩
  intro p next jmp post hn
  letI : AddressSize := ⟨.W64⟩
  show Writes W post (MachineData.load s (((at' b o).interp (address_size := ⟨.W64⟩) s.regs p).zeroExtend 64) w
    (fun x s => next { s with status := .from_result (x - y) {
      cf := (x - y).unsigned != x.unsigned - y.unsigned
      af := ((x - y).take 4).unsigned != (x.take 4).unsigned - (y.take 4).unsigned
      of := (x - y).signed != x.signed - y.signed } }))
  rw [at'_interp]
  exact writes_load h hn

/-! ## Parts of memory -/

/-- That memory has such a part, whatever there is elsewhere. -/
def Part (P : DataMem → Prop) (m : DataMem) : Prop := ∃ R, m =⋆ P ⋆ R

theorem Part.left {P Q : DataMem → Prop} {m : DataMem} (h : Part (P ⋆ Q) m) : Part P m :=
  let ⟨R, h⟩ := h; ⟨Q ⋆ R, by rwa [sep_assoc] at h⟩

theorem Part.right {P Q : DataMem → Prop} {m : DataMem} (h : Part (P ⋆ Q) m) : Part Q m :=
  let ⟨R, h⟩ := h; ⟨P ⋆ R, by rwa [sep_comm P Q, sep_assoc] at h⟩

theorem Part.all {P : DataMem → Prop} {m : DataMem} (h : P m) : Part P m := ⟨emp, by rwa [sep_emp]⟩

/-- What a part says of anything but memory is so. -/
theorem Part.fact {P : DataMem → Prop} {φ : Prop} {m : DataMem} (h : Part (fun m => φ ∧ P m) m) : φ ∧ Part P m :=
  let ⟨R, x, y, hu, hd, ⟨hf, hx⟩, hy⟩ := h; ⟨hf, R, x, y, hu, hd, hx, hy⟩

/-! ## The program -/

/-- To go on with a directive of the program, as Kraken's `step_at` does. -/
theorem step_at {p : Program} [l : WellFormedLayout p] {k : Nat} {d : Directive} (hd : p[k]? = some d) {post : Post} {s : MachineData}
    (h : letI := p.toExecutable.labels
      Writes W (Eventually (step W p.toExecutable) post) (d.interp s ⟨p.toExecutable.addrOf k, p.toExecutable.addrOf (k + 1)⟩
        (fun t => .done ⟨t, p.toExecutable.addrOf (k + 1)⟩) (fun a t => .done ⟨t, a⟩))) :
    Eventually (step W p.toExecutable) post ⟨s, p.toExecutable.addrOf k⟩ := by
  have hc : p.toExecutable.program[k]? = some { directive := d, size := l.size k } := by simp [Kraken.Layout.apply_getElem?, hd]
  have hsucc := p.toExecutable.addrOf_succ hc
  letI : Labels := p.toExecutable.labels
  match hsize : l.size k with
  | 0 =>
    have haddr : p.toExecutable.addrOf (k + 1) = p.toExecutable.addrOf k := by simpa [hsize] using hsucc
    simpa [haddr, inert_of_size_zero hd hsize _ ⟨_, _⟩ rfl, Writes] using h
  | _ + 1 =>
    refine .step _ _ ?_ fun _ => id
    show Writes W _ (Directives.interp (p.toExecutable.directivesAtAddress (p.toExecutable.addrOf k)) s (p.toExecutable.addrOf k)
      fun pc s => .done ⟨s, pc⟩)
    rw [Directives.interp_directivesAtAddress_of_zeroSizePrefix (Kraken.Program.directivesAtAddress_addrOf p hd (by omega))]
    simpa [Directives.interp, hsucc, hsize] using h

/-- To get to where `is` ends in the program, and then on. -/
theorem eventually_runs {p : Program} [WellFormedLayout p] (pre is rest : Program) (hp : p = pre ++ (is ++ rest))
    {post : Post} {s t : MachineData} (h : @Runs W p.toExecutable.labels is s t)
    (hk : Eventually (step W p.toExecutable) post ⟨t, p.toExecutable.addrOf (pre.length + is.length)⟩) :
    Eventually (step W p.toExecutable) post ⟨s, p.toExecutable.addrOf pre.length⟩ := by
  induction is generalizing pre s with
  | nil => cases h; exact hk
  | cons d ds ih =>
    obtain ⟨u, hd, hr⟩ := h
    refine step_at (d := d) (by simp [hp]) (hd _ _ _ _ ?_)
    have := ih (pre ++ [d]) (by simp [hp]) hr (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hk)
    show Eventually _ _ _
    simpa using this

/-- Shifting right by 6 leaves the flags as the processor likes. -/
theorem eventually_shr {p : Program} [WellFormedLayout p] (pre rest : Program) (r : Reg64)
    (hp : p = pre ++ (regular (.shr (.reg (.low r .W64)) (.imm8 (.int64 6))) :: rest)) {post : Post} {s : MachineData}
    (h : ∀ status, Eventually (step W p.toExecutable) post
      ⟨{ s with regs := s.regs.set64 r (s.regs.get64 r >>> 6), status }, p.toExecutable.addrOf (pre.length + 1)⟩) :
    Eventually (step W p.toExecutable) post ⟨s, p.toExecutable.addrOf pre.length⟩ := by
  refine step_at (d := regular (.shr (.reg (.low r .W64)) (.imm8 (.int64 6)))) (by simp [hp]) ?_
  have e : (s.regs.get (.low r .W64)).ushiftRight 6 = s.regs.get64 r >>> 6 := by rw [get_low]; rfl
  rw [← e] at h
  letI := p.toExecutable.labels
  have c (q : Std.Rco Int64) : ShiftCountExpr.interpMasked (.imm8 (.int64 6)) s q .W64 = 6 := by
    simp only [ShiftCountExpr.interpMasked, ShiftCountExpr.interp, ConstExpr.interp!]; decide
  simp only [regular, Directive.interp, Instr.interp, Operation.interp, RegOrMem.interp, c]
  exact fun _ _ => h _

/-- A conditional jump goes to its label, or on. -/
theorem eventually_jcc {p : Program} [WellFormedLayout p] (pre rest : Program) (cc : CondCode) (l : Label)
    (hp : p = pre ++ (regular (.jcc cc l) :: rest)) {post : Post} {s : MachineData}
    (h : Eventually (step W p.toExecutable) post
      ⟨s, if cc.interp s.status then p.toExecutable.labels.label! l else p.toExecutable.addrOf (pre.length + 1)⟩) :
    Eventually (step W p.toExecutable) post ⟨s, p.toExecutable.addrOf pre.length⟩ := by
  refine step_at (d := regular (.jcc cc l)) (by simp [hp]) ?_
  letI := p.toExecutable.labels
  show Writes W _ (if cc.interp s.status = true then Kraken.Effects.done (⟨s, Kraken.label! l⟩ : MachineState)
    else .done ⟨s, p.toExecutable.addrOf (pre.length + 1)⟩)
  split at h <;> rename_i hc
  · rw [ite_eq_left hc]; exact h
  · rw [ite_eq_right hc]; exact h

/-- `ret` goes to the address that the stack has. -/
theorem eventually_ret {p : Program} [WellFormedLayout p] (pre rest : Program) (hp : p = pre ++ (regular .ret :: rest)) {post : Post}
    {s : MachineData} {ra : Int64} {R : DataMem → Prop} (hm : s.dmem =⋆ Stack.RetCell ra (s.regs.get64 .rsp) ⋆ R)
    (h : post ⟨{ s with regs := s.regs.set64 .rsp (s.regs.get64 .rsp + 8) }, ra⟩) :
    Eventually (step W p.toExecutable) post ⟨s, p.toExecutable.addrOf pre.length⟩ := by
  refine step_at (d := regular .ret) (by simp [hp]) ?_
  show Writes W _ (MachineData.load s (s.regs.get64 .rsp) .W64 (fun a s => Kraken.Effects.done
    (⟨{ s with regs := s.regs.set64 .rsp (s.regs.get64 .rsp + 8) }, .ofBitVec a⟩ : MachineState)))
  rw [load_sep s _ .W64 _ _ R hm (Int.toBytes_length 8 _), writes_read,
    BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  exact .done _ h

end Sha256.Asm
