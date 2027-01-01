module

public import Kraken.X64.OmniSemantics
public import Kraken.X64.Sep
public import Kraken.X64.SysV
public import impl.asm.Sha256
public import impl.proofs.asm.Words

/-! What the instructions of `impl.asm.Sha256` do to the machine as Kraken has it, one by one and in a row. -/

@[expose] public section

namespace Sha256.Asm

open Kraken (Labels WellFormedLayout)
open Kraken.X64
open Std.ExtHashMap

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
def Does [Labels] (d : Directive) (s t : MachineData) : Prop :=
  ∀ (p : Std.Rco Int64) (next : MachineData → Effects) (jmp : Int64 → MachineData → Effects) (post : MachineState → Prop),
    (next t).All post → (d.interp s p next jmp).All post

/-- That `ds` do so one after the other. -/
def Runs [Labels] : Program → MachineData → MachineData → Prop
  | [], s, t => t = s
  | d :: ds, s, t => ∃ u, Does d s u ∧ Runs ds u t

theorem Runs.append [Labels] {a b : Program} {s t u : MachineData} (h : Runs a s t) (h' : Runs b t u) : Runs (a ++ b) s u := by
  induction a generalizing s with
  | nil => cases h; exact h'
  | cons d ds ih => obtain ⟨v, hv, hr⟩ := h; exact ⟨v, hv, ih hr⟩

theorem does_movdqa [Labels] (s : MachineData) (d r : RegMm) : Does (avx (.movdqa (xmm d) (xmm r))) s (put s d (reg s r)) :=
  fun _ _ _ _ h => h
theorem does_paddd [Labels] (s : MachineData) (d r : RegMm) :
    Does (avx (.padd .W32 (xmm d) (xmm r))) s (put s d (paddd (reg s d) (reg s r))) :=
  fun _ _ _ _ h => h
theorem does_pshufb [Labels] (s : MachineData) (d r : RegMm) :
    Does (avx (.pshufb (xmm d) (xmm r))) s (put s d (pshufb (reg s d) (reg s r))) :=
  fun _ _ _ _ h => h
theorem does_pshufd [Labels] (s : MachineData) (d r : RegMm) :
    Does (avx (.pshufd (xmm d) (xmm r) (.int64 14))) s (put s d (pshufd (reg s r))) :=
  fun _ _ _ _ h => h
theorem does_palignr [Labels] (s : MachineData) (d r : RegMm) :
    Does (avx (.palignr (xmm d) (xmm r) (.int64 4))) s (put s d (palignr (reg s d) (reg s r))) :=
  fun _ _ _ _ h => h
theorem does_sha256rnds2 [Labels] (s : MachineData) (d r : RegMm) :
    Does (avx (.sha256rnds2 (xmm d) (xmm r))) s (put s d (Kraken.X64.Sha256.rounds2 (reg s d) (reg s r) (reg s .mm0))) :=
  fun _ _ _ _ h => h
theorem does_sha256msg1 [Labels] (s : MachineData) (d r : RegMm) :
    Does (avx (.sha256msg1 (xmm d) (xmm r))) s (put s d (Kraken.X64.Sha256.msg1 (reg s d) (reg s r))) :=
  fun _ _ _ _ h => h
theorem does_sha256msg2 [Labels] (s : MachineData) (d r : RegMm) :
    Does (avx (.sha256msg2 (xmm d) (xmm r))) s (put s d (Kraken.X64.Sha256.msg2 (reg s d) (reg s r))) :=
  fun _ _ _ _ h => h

/-! ## Memory -/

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
    Does (Asm.load d (at' b o)) s (put s d (.ofBytes 128 bs)) := by
  intro p next jmp post hn
  letI : AddressSize := ⟨.W64⟩
  show (MachineData.loadAvx s (((at' b o).interp (address_size := ⟨.W64⟩) s.regs p).zeroExtend 64) .W128
    (fun v s => MachineData.setAvxLegacy s (xmm d) v p next) false).All post
  rw [at'_interp]
  exact Effects.All_loadAvx (by simp) h hn

theorem does_store [Labels] (s : MachineData) (r : RegMm) (b : Reg64) (o : Nat) (i : Int)
    (h : s.dmem.loadInt (s.regs.get64 b + .ofNat 64 o) 16 = some i) :
    Does (store (at' b o) r) s { s with dmem := s.dmem.storeInt (s.regs.get64 b + .ofNat 64 o) 16 (reg s r).toInt } := by
  intro p next jmp post hn
  letI : AddressSize := ⟨.W64⟩
  show (MachineData.storeAvx s (((at' b o).interp (address_size := ⟨.W64⟩) s.regs p).zeroExtend 64) (w := .W128) (reg s r) next
    false).All post
  rw [at'_interp]
  exact Effects.All_storeAvx (by simp) h hn

/-! ## General registers -/

theorem get64_set64 (r : Reg64s) (a b : Reg64) (v : BitVec 64) : (r.set64 a v).get64 b = if b = a then v else r.get64 b := by
  cases a <;> cases b <;> rfl

theorem get_low (r : Reg64s) (a : Reg64) : r.get (.low a .W64) = r.get64 a := by
  show ((r.get64 a).extractLsb' 0 64).extractLsb' 0 64 = _
  rw [BitVec.extractLsb'_eq_self, BitVec.extractLsb'_eq_self]

theorem does_lea [Labels] (s : MachineData) (r : Reg64) (l : Label) :
    Does (regular (.lea (.low r .W64) (address l))) s { s with regs := s.regs.set64 r (Kraken.label! l).toBitVec } := by
  intro p next jmp post hn
  have e (x y : Int64) : (BitVec.ofInt 64 (x.toInt + 0 + (y - x).toInt)).zeroExtend 64 = y.toBitVec := by grind
  show (next { s with
    regs := s.regs.set64 r ((BitVec.ofInt 64 (p.upper.toInt + 0 + (Kraken.label! l - p.upper).toInt)).zeroExtend 64) }).All post
  rw [e]
  exact hn

theorem does_add [Labels] (s : MachineData) (r : Reg64) (v : Int64) :
    ∃ status, Does (regular (.add (.reg (.low r .W64)) (.imm (.int64 v)))) s
      { s with regs := s.regs.set64 r (s.regs.get64 r + v.toBitVec), status } := by
  have h : ∃ status, Does (regular (.add (.reg (.low r .W64)) (.imm (.int64 v)))) s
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
      Does (regular (.sub (.reg (.low r .W64)) (.imm (.int64 v)))) s
        { s with regs := s.regs.set64 r (s.regs.get64 r - v.toBitVec), status } := by
  have h : ∃ status : StatusFlags, status.zf = (s.regs.get (.low r .W64) - v.toBitVec.truncate 64 == 0) ∧
      Does (regular (.sub (.reg (.low r .W64)) (.imm (.int64 v)))) s
        { s with regs := s.regs.set64 r (s.regs.get (.low r .W64) - v.toBitVec.truncate 64), status } :=
    let a : BitVec 64 := v.toBitVec.truncate 64
    let b : BitVec 64 := s.regs.get (.low r .W64)
    ⟨.from_result (b - a) {
      cf := (b - a).unsigned != b.unsigned - a.unsigned
      af := ((b - a).take 4).unsigned != (b.take 4).unsigned - (a.take 4).unsigned
      of := (b - a).signed != b.signed - a.signed }, rfl, fun _ _ _ _ h => h⟩
  rwa [get_low, show v.toBitVec.truncate 64 = v.toBitVec from BitVec.setWidth_eq _] at h

/-! ## The program -/

/-- To get to where `is` ends in the program, and then on. -/
theorem eventually_runs {p : Program} [WellFormedLayout p] (pre is rest : Program) (hp : p = pre ++ (is ++ rest))
    {post : Post} {s t : MachineData} (h : @Runs p.toExecutable.labels is s t)
    (hk : Eventually (step1 p.toExecutable) post ⟨t, p.toExecutable.addrOf (pre.length + is.length)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf pre.length⟩ := by
  induction is generalizing pre s with
  | nil => cases h; exact hk
  | cons d ds ih =>
    obtain ⟨u, hd, hr⟩ := h
    refine step_at (d := d) (by simp [hp]) (hd _ _ _ _ ?_)
    have := ih (pre ++ [d]) (by simp [hp]) hr (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hk)
    show Eventually _ _ _
    simpa using this

/-- A conditional jump goes to its label, or on. -/
theorem eventually_jcc {p : Program} [WellFormedLayout p] (pre rest : Program) (cc : CondCode) (l : Label)
    (hp : p = pre ++ (regular (.jcc cc l) :: rest)) {post : Post} {s : MachineData}
    (h : Eventually (step1 p.toExecutable) post
      ⟨s, if cc.interp s.status then p.toExecutable.labels.label! l else p.toExecutable.addrOf (pre.length + 1)⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf pre.length⟩ := by
  refine step_at (d := regular (.jcc cc l)) (by simp [hp]) ?_
  letI := p.toExecutable.labels
  show (if cc.interp s.status = true then Kraken.Effects.done (⟨s, Kraken.label! l⟩ : MachineState)
    else .done ⟨s, p.toExecutable.addrOf (pre.length + 1)⟩).All _
  split at h <;> rename_i hc
  · rw [ite_eq_left hc]; exact h
  · rw [ite_eq_right hc]; exact h

/-- `ret` goes to the address that the stack has. -/
theorem eventually_ret {p : Program} [WellFormedLayout p] (pre rest : Program) (hp : p = pre ++ (regular .ret :: rest)) {post : Post}
    {s : MachineData} {ra : Int64} {R : DataMem → Prop} (hm : s.dmem =⋆ Stack.RetCell ra (s.regs.get64 .rsp) ⋆ R)
    (h : post ⟨{ s with regs := s.regs.set64 .rsp (s.regs.get64 .rsp + 8) }, ra⟩) :
    Eventually (step1 p.toExecutable) post ⟨s, p.toExecutable.addrOf pre.length⟩ := by
  refine step_at (d := regular .ret) (by simp [hp]) ?_
  show (MachineData.load s (s.regs.get64 .rsp) .W64 (fun a s => Kraken.Effects.done
    (⟨{ s with regs := s.regs.set64 .rsp (s.regs.get64 .rsp + 8) }, .ofBitVec a⟩ : MachineState))).All _
  rw [load_sep s _ .W64 _ _ R hm (Int.toBytes_length 8 _), Kraken.Effects.All_require_read_access,
    BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  exact .done _ h

end Sha256.Asm
