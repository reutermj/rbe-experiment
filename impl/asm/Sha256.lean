module

public import spec.assumptions.X86
public import impl.Sha256.Blocks

/-! SHA-256's blocks with the processor's SHA instructions. `impl.proofs.asm.Sha256` proves that the program computes `blocks`. -/

@[expose] public section

namespace Sha256.Asm

open X86 X86.Instr

/-- The state, as the instructions want it: A, B, E and F in one register, the rest in another. -/
def abef (s : State) : V := ⟨s.f, s.e, s.b, s.a⟩
def cdgh (s : State) : V := ⟨s.h, s.g, s.d, s.c⟩

/-- The four quarters of 16 words. -/
def Words.quarters (w : Words) : List V :=
  [⟨w.w0, w.w1, w.w2, w.w3⟩, ⟨w.w4, w.w5, w.w6, w.w7⟩, ⟨w.w8, w.w9, w.w10, w.w11⟩,
    ⟨w.w12, w.w13, w.w14, w.w15⟩]

/-- Reverses the bytes of each lane. -/
def swapBytes : V := ⟨0x00010203, 0x04050607, 0x08090a0b, 0x0c0d0e0f⟩

/-- Four rounds with the constants `k` and the words in `w`. The state is in `xmm1`, `xmm2`. -/
def fourRounds (k : V) (w : Fin 16) : List Instr :=
  [const 0 k, paddd 0 w, sha256rnds2 2 1, pshufd 0 0 2 3 0 0, sha256rnds2 1 2]

/-- Replaces the words in `w0`, the oldest 4 of 16, with the 4 that come next. -/
def schedule (w0 w1 w2 w3 : Fin 16) : List Instr :=
  [sha256msg1 w0 w1, mov 7 w3, palignr4 7 w2, paddd w0 7, sha256msg2 w0 w3]

/-- Sixteen rounds with the words as they are, in `xmm3` to `xmm6`. -/
def firstRounds (k : Words) : List Instr :=
  fourRounds ⟨k.w0, k.w1, k.w2, k.w3⟩ 3 ++ (fourRounds ⟨k.w4, k.w5, k.w6, k.w7⟩ 4 ++
    (fourRounds ⟨k.w8, k.w9, k.w10, k.w11⟩ 5 ++ fourRounds ⟨k.w12, k.w13, k.w14, k.w15⟩ 6))

/-- Sixteen rounds with the next 16 words. -/
def nextRounds (k : Words) : List Instr :=
  schedule 3 4 5 6 ++ (fourRounds ⟨k.w0, k.w1, k.w2, k.w3⟩ 3 ++
    (schedule 4 5 6 3 ++ (fourRounds ⟨k.w4, k.w5, k.w6, k.w7⟩ 4 ++
      (schedule 5 6 3 4 ++ (fourRounds ⟨k.w8, k.w9, k.w10, k.w11⟩ 5 ++
        (schedule 6 3 4 5 ++ fourRounds ⟨k.w12, k.w13, k.w14, k.w15⟩ 6))))))

/-- Loads a block. -/
def loadBlock : List Instr :=
  [loadu 3 .rsi 0, pshufb 3 10, loadu 4 .rsi 16, pshufb 4 10, loadu 5 .rsi 32, pshufb 5 10,
    loadu 6 .rsi 48, pshufb 6 10]

/-- `blocks(state, data, n)`: the state is at `rdi`, and `rdx` blocks, not 0, at `rsi`. -/
def program : Program where
  before := [loadu 1 .rdi 0, loadu 2 .rdi 16, const 10 swapBytes]
  body := [mov 8 1, mov 9 2] ++ (loadBlock ++ (firstRounds k0 ++ (nextRounds k1 ++ (nextRounds k2 ++
    (nextRounds k3 ++ [paddd 1 8, paddd 2 9, add .rsi 64])))))
  after := [storeu .rdi 0 1, storeu .rdi 16 2]

/-! ## The state as bytes -/

def V.bytes (v : V) : List UInt8 := (List.range 16).map v.byte

/-- The state as the program reads and writes it. -/
def encode (s : State) : ByteArray := ⟨(V.bytes (abef s) ++ V.bytes (cdgh s)).toArray⟩

def decode (b : ByteArray) : State :=
  let at' (i : Nat) := b.data[i]?.getD 0
  let lane (i : Nat) := le (at' i) (at' (i + 1)) (at' (i + 2)) (at' (i + 3))
  { f := lane 0, e := lane 4, b := lane 8, a := lane 12
    h := lane 16, g := lane 20, d := lane 24, c := lane 28 }

end Sha256.Asm
