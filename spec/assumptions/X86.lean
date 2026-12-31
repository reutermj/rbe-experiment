module

/-! The x86-64 instructions our assembly uses: what each does, and how it is written.

This file is trusted. Proofs about a program hold for the processor as far as `Instr.exec` says what the Intel 64 and IA-32 Architectures
Software Developer's Manual, volume 2, does, and as far as `Program.print` writes the instructions it is given. Each case has the manual's
name for it. -/

@[expose] public section

namespace X86

/-- An `xmm` register: four 32-bit lanes, `x0` the lowest. -/
@[ext] structure V where
  (x0 x1 x2 x3 : UInt32)
deriving DecidableEq, Inhabited

/-- Four bytes as a number, `b0` the lowest: how memory holds 32 bits. -/
def le (b0 b1 b2 b3 : UInt8) : UInt32 :=
  UInt32.ofNat (b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat)

/-- Byte `i` of a number, 0 the lowest. -/
def byte (x : UInt32) (i : Nat) : UInt8 := UInt8.ofNat (x.toNat / 256 ^ i)

def V.lane (v : V) (i : Nat) : UInt32 :=
  match i with
  | 0 => v.x0
  | 1 => v.x1
  | 2 => v.x2
  | _ => v.x3

/-- Byte `i` of a register, of 16. -/
def V.byte (v : V) (i : Nat) : UInt8 := X86.byte (v.lane (i / 4)) (i % 4)

/-- `ror`, on 32 bits, for `0 < n < 32`. -/
def ror (x n : UInt32) : UInt32 := x >>> n ||| x <<< (32 - n)

inductive Gpr where
  | rdi | rsi | rdx

abbrev Mem := UInt64 → UInt8

structure Machine where
  xmm : Fin 16 → V
  gpr : Gpr → UInt64
  mem : Mem

inductive Instr where
  /-- `movdqu xmm, [base + offset]` -/
  | loadu (dst : Fin 16) (base : Gpr) (offset : UInt64)
  /-- `movdqu [base + offset], xmm` -/
  | storeu (base : Gpr) (offset : UInt64) (src : Fin 16)
  /-- `movdqa xmm, [constant]`; printing puts the constant into read-only data. -/
  | const (dst : Fin 16) (value : V)
  /-- `movdqa xmm, xmm` -/
  | mov (dst src : Fin 16)
  | paddd (dst src : Fin 16)
  /-- `pshufd` with the lanes to take, lowest first. -/
  | pshufd (dst src : Fin 16) (i0 i1 i2 i3 : Fin 4)
  | pshufb (dst src : Fin 16)
  /-- `palignr` by one lane: 4 bytes. -/
  | palignr4 (dst src : Fin 16)
  /-- The third operand is always `xmm0`. -/
  | sha256rnds2 (dst src : Fin 16)
  | sha256msg1 (dst src : Fin 16)
  | sha256msg2 (dst src : Fin 16)
  /-- `add` of a constant; it sets flags, which nothing here reads. -/
  | add (dst : Gpr) (value : UInt32)

/-- PADDD -/
def V.add (a b : V) : V := ⟨a.x0 + b.x0, a.x1 + b.x1, a.x2 + b.x2, a.x3 + b.x3⟩

/-- PSHUFB: "If the most significant bit (bit[7]) of each byte of the shuffle control mask is set, then constant zero is written in the
result byte." Otherwise its low four bits pick a byte. -/
def pshufbByte (dst src : V) (i : Nat) : UInt8 :=
  let c := (src.byte i).toNat
  if c ≥ 128 then 0 else dst.byte (c % 16)

def V.shuffle (dst src : V) : V :=
  let b := pshufbByte dst src
  ⟨le (b 0) (b 1) (b 2) (b 3), le (b 4) (b 5) (b 6) (b 7), le (b 8) (b 9) (b 10) (b 11),
    le (b 12) (b 13) (b 14) (b 15)⟩

/-- One round, on the variables A to H, as SHA256RNDS2 does two of. -/
def shaRound (wk a b c d e f g h : UInt32) : UInt32 × UInt32 :=
  let ch := (e &&& f) ^^^ (~~~e &&& g)
  let s1 := ror e 6 ^^^ ror e 11 ^^^ ror e 25
  let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
  let s0 := ror a 2 ^^^ ror a 13 ^^^ ror a 22
  -- The next A, and the next E.
  (ch + s1 + wk + h + maj + s0, ch + s1 + wk + h + d)

/-- SHA256RNDS2, where `src1` is the destination operand. -/
def rnds2 (src1 src2 wk : V) : V :=
  let a := src2.x3; let b := src2.x2; let c := src1.x3; let d := src1.x2
  let e := src2.x1; let f := src2.x0; let g := src1.x1; let h := src1.x0
  let (a1, e1) := shaRound wk.x0 a b c d e f g h
  let (a2, e2) := shaRound wk.x1 a1 a b c e1 e f g
  { x3 := a2, x2 := a1, x1 := e2, x0 := e1 }

/-- SHA256MSG1 -/
def msg1 (src1 src2 : V) : V :=
  let s0 (x : UInt32) := ror x 7 ^^^ ror x 18 ^^^ x >>> 3
  { x3 := src1.x3 + s0 src2.x0, x2 := src1.x2 + s0 src1.x3
    x1 := src1.x1 + s0 src1.x2, x0 := src1.x0 + s0 src1.x1 }

/-- SHA256MSG2 -/
def msg2 (src1 src2 : V) : V :=
  let s1 (x : UInt32) := ror x 17 ^^^ ror x 19 ^^^ x >>> 10
  let w16 := src1.x0 + s1 src2.x2
  let w17 := src1.x1 + s1 src2.x3
  let w18 := src1.x2 + s1 w16
  let w19 := src1.x3 + s1 w17
  { x3 := w19, x2 := w18, x1 := w17, x0 := w16 }

/-- The 16 bytes at `a`. -/
def Mem.load (m : Mem) (a : UInt64) : V :=
  let b (i : UInt64) := m (a + i)
  ⟨le (b 0) (b 1) (b 2) (b 3), le (b 4) (b 5) (b 6) (b 7), le (b 8) (b 9) (b 10) (b 11),
    le (b 12) (b 13) (b 14) (b 15)⟩

def Mem.store (m : Mem) (a : UInt64) (v : V) : Mem :=
  fun p => if p - a < 16 then v.byte (p - a).toNat else m p

def Machine.set (m : Machine) (r : Fin 16) (v : V) : Machine :=
  { m with xmm := fun q => if q = r then v else m.xmm q }

def Instr.exec (m : Machine) : Instr → Machine
  | loadu d b o => m.set d (m.mem.load (m.gpr b + o))
  | storeu b o s => { m with mem := m.mem.store (m.gpr b + o) (m.xmm s) }
  | const d v => m.set d v
  | mov d s => m.set d (m.xmm s)
  | paddd d s => m.set d ((m.xmm d).add (m.xmm s))
  | pshufd d s i0 i1 i2 i3 =>
    let v := m.xmm s
    m.set d ⟨v.lane i0, v.lane i1, v.lane i2, v.lane i3⟩
  | pshufb d s => m.set d ((m.xmm d).shuffle (m.xmm s))
  | palignr4 d s =>
    m.set d ⟨(m.xmm s).x1, (m.xmm s).x2, (m.xmm s).x3, (m.xmm d).x0⟩
  | sha256rnds2 d s => m.set d (rnds2 (m.xmm d) (m.xmm s) (m.xmm 0))
  | sha256msg1 d s => m.set d (msg1 (m.xmm d) (m.xmm s))
  | sha256msg2 d s => m.set d (msg2 (m.xmm d) (m.xmm s))
  | add d v => { m with gpr := fun
      | .rdi => if d matches .rdi then m.gpr .rdi + v.toUInt64 else m.gpr .rdi
      | .rsi => if d matches .rsi then m.gpr .rsi + v.toUInt64 else m.gpr .rsi
      | .rdx => if d matches .rdx then m.gpr .rdx + v.toUInt64 else m.gpr .rdx }

def run (m : Machine) (is : List Instr) : Machine := is.foldl Instr.exec m

/-- A function that does `before`, then `body` until `rdx`, one less each time, is zero, then `after`. -/
structure Program where
  before : List Instr
  body : List Instr
  after : List Instr

/-- Takes one off `rdx`. -/
def Machine.dec (m : Machine) : Machine :=
  { m with gpr := fun | .rdx => m.gpr .rdx - 1 | r => m.gpr r }

/-- The loop, for at most `fuel` rounds. -/
def loop (body : List Instr) : Nat → Machine → Option Machine
  | 0, _ => none
  | fuel + 1, m =>
    let m := (run m body).dec
    if m.gpr .rdx = 0 then some m else loop body fuel m

/-- The machine when the program is done, or `none` if its loop goes on for more than `fuel` rounds. -/
def Program.exec (p : Program) (fuel : Nat) (m : Machine) : Option Machine :=
  (loop p.body fuel (run m p.before)).map (run · p.after)

/-! ## Printing, in Intel's syntax -/

def Gpr.print : Gpr → String
  | rdi => "rdi" | rsi => "rsi" | rdx => "rdx"

def printXmm (r : Fin 16) : String := s!"xmm{r.val}"
def printAddress (b : Gpr) (o : UInt64) : String := s!"xmmword ptr [{b.print} + {o}]"

/-- An instruction, given what constants there are so far. -/
def Instr.print (i : Instr) (constants : Array V) : String × Array V :=
  match i with
  | loadu d b o => (s!"movdqu {printXmm d}, {printAddress b o}", constants)
  | storeu b o s => (s!"movdqu {printAddress b o}, {printXmm s}", constants)
  | const d v =>
    (s!"movdqa {printXmm d}, xmmword ptr [rip + .Lconstants + {16 * constants.size}]",
      constants.push v)
  | mov d s => (s!"movdqa {printXmm d}, {printXmm s}", constants)
  | paddd d s => (s!"paddd {printXmm d}, {printXmm s}", constants)
  | pshufd d s i0 i1 i2 i3 =>
    (s!"pshufd {printXmm d}, {printXmm s}, {i0.val + 4 * i1.val + 16 * i2.val + 64 * i3.val}",
      constants)
  | pshufb d s => (s!"pshufb {printXmm d}, {printXmm s}", constants)
  | palignr4 d s => (s!"palignr {printXmm d}, {printXmm s}, 4", constants)
  | sha256rnds2 d s => (s!"sha256rnds2 {printXmm d}, {printXmm s}, xmm0", constants)
  | sha256msg1 d s => (s!"sha256msg1 {printXmm d}, {printXmm s}", constants)
  | sha256msg2 d s => (s!"sha256msg2 {printXmm d}, {printXmm s}", constants)
  | add d v => (s!"add {d.print}, {v}", constants)

/-- An assembly file with the program as the function `name`, which follows the System V calling convention: its arguments are in `rdi`,
`rsi` and `rdx`, and the registers it changes are the caller's to save. -/
def Program.print (p : Program) (name : String) : String := Id.run do
  let mut lines := #[".intel_syntax noprefix", ".text", s!".globl {name}",
    s!".type {name}, @function", ".p2align 5", s!"{name}:"]
  let mut constants := #[]
  for (is, label, ending) in [(p.before, #[], #[]), (p.body, #[".p2align 5", ".Lloop:"],
      #["  sub rdx, 1", "  jnz .Lloop"]), (p.after, #[], #["  ret"])] do
    lines := lines ++ label
    for i in is do
      let (line, next) := i.print constants
      lines := lines.push ("  " ++ line)
      constants := next
    lines := lines ++ ending
  lines := lines ++
    #[s!".size {name}, . - {name}", ".section .rodata", ".p2align 4", ".Lconstants:"]
  for v in constants do
    lines := lines.push s!"  .long {v.x0}, {v.x1}, {v.x2}, {v.x3}"
  lines := lines.push ".section .note.GNU-stack,\"\",@progbits"
  return "\n".intercalate lines.toList ++ "\n"

end X86
