module

public import impl.asm.Sha256

/-! Calling the assembly from Lean. -/

@[expose] public section

namespace Sha256.Asm

/-- The state after the `n` blocks of `data` from byte `i` on. If there are none, or not that many, the state stays the same.

Compiled code calls `blocks_bytes` of `impl/asm/sha256.c`, which makes the same checks and runs the assembly. What proofs rest on is that it
does what this definition says. -/
@[extern "rbe_sha256_blocks_bytes"]
def blocksBytes (state : ByteArray) (data : @& ByteArray) (i n : USize) : ByteArray :=
  if state.size = 32 ∧ n ≠ 0 ∧ i.toNat + 64 * n.toNat ≤ data.size then
    encode (blocks data n.toNat i.toNat (decode state))
  else state

/-- That `mem` holds bytes `i` to `i + len - 1` of `data` at `a`. -/
def At (mem : X86.Mem) (a : UInt64) (data : ByteArray) (i len : Nat) : Prop :=
  ∀ k, k < len → mem (a + k.toUInt64) = data.data[i + k]?.getD 0

/-- Whether this processor has the instructions. Proofs assume nothing about the answer. -/
@[extern "rbe_has_sha_instructions"]
opaque hasInstructions : Unit → Bool

end Sha256.Asm
