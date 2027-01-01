module

public import impl.Sha256.Blocks

/-! Calling the assembly from Lean. -/

@[expose] public section

namespace Sha256.Asm

/-- The state as the program reads and writes it: in the order that the processor's instructions want it. -/
def encode (s : State) : ByteArray :=
  ⟨(leBytes s.f ++ leBytes s.e ++ leBytes s.b ++ leBytes s.a ++ leBytes s.h ++ leBytes s.g ++ leBytes s.d ++ leBytes s.c).toArray⟩

def decode (b : ByteArray) : State :=
  let at' (i : Nat) := b.data[i]?.getD 0
  let lane (i : Nat) := word (at' (i + 3)) (at' (i + 2)) (at' (i + 1)) (at' i)
  { f := lane 0, e := lane 4, b := lane 8, a := lane 12
    h := lane 16, g := lane 20, d := lane 24, c := lane 28 }

/-- The state after the `n` blocks of `data` from byte `i` on. If there are none, or not that many, the state stays the same.

Compiled code calls `blocks_bytes` of `impl/asm/sha256.c`, which makes the same checks and runs the assembly. What proofs rest on is that it
does what this definition says. -/
@[extern "rbe_sha256_blocks_bytes"]
def blocksBytes (state : ByteArray) (data : @& ByteArray) (i n : USize) : ByteArray :=
  if state.size = 32 ∧ n ≠ 0 ∧ i.toNat + 64 * n.toNat ≤ data.size then
    encode (blocks data n.toNat i.toNat (decode state))
  else state

/-- Whether this processor has the instructions. Proofs assume nothing about the answer. -/
@[extern "rbe_has_sha_instructions"]
opaque hasInstructions : Unit → Bool

end Sha256.Asm
