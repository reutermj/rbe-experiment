module

public import impl.asm.Sha256.Plain

/-! Calling the assembly from Lean. -/

@[expose] public section

namespace Sha256.Asm

/-- `blocksPlain`. Compiled code calls the assembly of `impl.asm.Sha256`, which needs the processor to have `instructions`. -/
@[extern "rbe_sha256_blocks_bytes"]
def blocksBytes (state : ByteArray) (data : @& ByteArray) (i n : USize) : ByteArray := blocksPlain state data i n

/-- The names that Linux has for the sets of instructions that the assembly uses, but for SSE2, which every x86-64 processor has. -/
def instructions : List String := ["ssse3", "sha_ni"]

/-- Whether the text of `/proc/cpuinfo` says that the processor has them: the first line that starts with `flags` is that of the first
processor, and has a word for each set that there is. -/
def offers (text : String) : Bool :=
  match (text.splitOn "\n").find? (·.startsWith "flags") with
  | some line => instructions.all (line.splitOn " ").contains
  | none => false

/-- Whether this processor has the instructions, by what the system says when the program starts. Proofs assume nothing of the answer: with
a wrong one the program ends at an instruction that is not there, or is slower, and computes no other hash. What the system says of one
processor is within the first 16 KiB, and no more than that is read. -/
initialize hasInstructions : Bool ← do
  try return offers ((String.fromUTF8? (← (← IO.FS.Handle.mk "/proc/cpuinfo" .read).read 16384)).getD "") catch _ => return false

end Sha256.Asm
