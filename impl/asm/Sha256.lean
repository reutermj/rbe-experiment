module

public import Kraken.X64.Syntax
public import impl.Sha256.Blocks

/-! SHA-256's blocks with the processor's SHA instructions. `impl.proofs.asm.Sha256` proves that the program computes `blocks`. -/

@[expose] public section

namespace Sha256.Asm

open Kraken.X64

def avx (op : AvxOperation .W128) : Directive := .instr (.avx .W64 .W128 op)
def regular (op : Operation .W64) : Directive := .instr (.regular .W64 .W64 op)
def xmm (r : RegMm) : AvxRegOrMem .W128 := .avx (.xmm r)

/-- The bytes that are `offset` after what `base` points to. -/
def at' (base : Reg64) (offset : Nat) : AddrExpr := { base := some (.reg base), idx := none, disp := .int64 (.ofNat offset) }

/-- The address of a label. -/
def address (l : Label) : AddrExpr := { base := some .rip, idx := none, disp := .sub (.label l) .after_current_instruction }

def load (dst : RegMm) (src : AddrExpr) : Directive := avx (.movdqu (xmm dst) (.mem src))
def store (dst : AddrExpr) (src : RegMm) : Directive := avx (.movdqu (.mem dst) (xmm src))

/-- Four rounds with the words in `w` and the four constants that are `k` bytes after `rax`. The state is in `xmm1` and `xmm2`. -/
def fourRounds (k : Nat) (w : RegMm) : Program :=
  [load .mm0 (at' .rax k), avx (.padd .W32 (xmm .mm0) (xmm w)), avx (.sha256rnds2 (xmm .mm2) (xmm .mm1)),
    avx (.pshufd (xmm .mm0) (xmm .mm0) (.int64 14)), avx (.sha256rnds2 (xmm .mm1) (xmm .mm2))]

/-- Replaces the words in `w0`, the oldest 4 of 16, with the 4 that come next. -/
def schedule (w0 w1 w2 w3 : RegMm) : Program :=
  [avx (.sha256msg1 (xmm w0) (xmm w1)), avx (.movdqa (xmm .mm7) (xmm w3)), avx (.palignr (xmm .mm7) (xmm w2) (.int64 4)),
    avx (.padd .W32 (xmm w0) (xmm .mm7)), avx (.sha256msg2 (xmm w0) (xmm w3))]

/-- Sixteen rounds with the words as they are, in `xmm3` to `xmm6`. -/
def firstRounds : Program :=
  fourRounds 0 .mm3 ++ (fourRounds 16 .mm4 ++ (fourRounds 32 .mm5 ++ fourRounds 48 .mm6))

/-- Sixteen rounds with the next 16 words, and the constants from `k` on. -/
def nextRounds (k : Nat) : Program :=
  schedule .mm3 .mm4 .mm5 .mm6 ++ (fourRounds k .mm3 ++ (schedule .mm4 .mm5 .mm6 .mm3 ++ (fourRounds (k + 16) .mm4 ++
    (schedule .mm5 .mm6 .mm3 .mm4 ++ (fourRounds (k + 32) .mm5 ++ (schedule .mm6 .mm3 .mm4 .mm5 ++ fourRounds (k + 48) .mm6))))))

/-- Loads the block at `rsi`, and makes its words big-endian. -/
def loadBlock : Program :=
  [load .mm3 (at' .rsi 0), avx (.pshufb (xmm .mm3) (xmm .mm10)), load .mm4 (at' .rsi 16), avx (.pshufb (xmm .mm4) (xmm .mm10)),
    load .mm5 (at' .rsi 32), avx (.pshufb (xmm .mm5) (xmm .mm10)), load .mm6 (at' .rsi 48), avx (.pshufb (xmm .mm6) (xmm .mm10))]

/-- Compresses the block at `rsi` into the state in `xmm1` and `xmm2`. -/
def block : Program :=
  [avx (.movdqa (xmm .mm8) (xmm .mm1)), avx (.movdqa (xmm .mm9) (xmm .mm2))] ++ (loadBlock ++ (firstRounds ++ (nextRounds 64 ++
    (nextRounds 128 ++ (nextRounds 192 ++ [avx (.padd .W32 (xmm .mm1) (xmm .mm8)), avx (.padd .W32 (xmm .mm2) (xmm .mm9))])))))

def Words.bytes (w : Words) : List UInt8 :=
  [w.w0, w.w1, w.w2, w.w3, w.w4, w.w5, w.w6, w.w7, w.w8, w.w9, w.w10, w.w11, w.w12, w.w13, w.w14, w.w15].flatMap leBytes

/-- SHA-256's constants, and then what `pshufb` takes to reverse the bytes of each word. -/
def constants : List UInt8 :=
  Words.bytes k0 ++ (Words.bytes k1 ++ (Words.bytes k2 ++ (Words.bytes k3 ++ [3, 2, 1, 0, 7, 6, 5, 4, 11, 10, 9, 8, 15, 14, 13, 12])))

/-- `rbe_sha256_blocks(state, data, n)`: the state is at `rdi`, and `rdx` blocks, not 0, at `rsi`. -/
def code : Program :=
  [.align 32 (some 0x90), .label "rbe_sha256_blocks",
    regular (.lea (.low .rax .W64) (address ".Lconstants")),
    load .mm1 (at' .rdi 0), load .mm2 (at' .rdi 16), load .mm10 (at' .rax 256),
    .align 32 (some 0x90), .label ".Lblock"] ++ (block ++
  [regular (.add (.reg (.low .rsi .W64)) (.imm (.int64 64))),
    regular (.sub (.reg (.low .rdx .W64)) (.imm (.int64 1))),
    regular (.jcc .ne ".Lblock"),
    store (at' .rdi 0) .mm1, store (at' .rdi 16) .mm2,
    regular .ret])

/-- The code, and after it the constants. -/
def program : Program := code ++ [.align 16 none, .label ".Lconstants", .byteArray ⟨constants.toArray⟩]

end Sha256.Asm
