module

public import impl.asm.Sha256.Plain

/-! The symbol of the assembly, for systems that have none of it: what is not Linux on x86-64. -/

namespace Sha256.Asm

public def blocksElsewhere (state : ByteArray) (data : @& ByteArray) (i n : USize) : ByteArray := blocksPlain state data i n

attribute [export rbe_sha256_blocks_bytes] blocksElsewhere

end Sha256.Asm
