module

public import Kraken.X64.PrintIntel
public import impl.asm.Sha256

/-! Writes the assembly of `Sha256.Asm.program` to the file it is given, as Kraken prints its instructions. -/

public def main (args : List String) : IO UInt32 := do
  let [path] := args | IO.eprintln "usage: print_sha256 FILE"; return 1
  let lines := [".intel_syntax noprefix", ".text", ".globl rbe_sha256_blocks_bytes", ".type rbe_sha256_blocks_bytes, @function"] ++
    Sha256.Asm.program.map toString ++ [".section .note.GNU-stack,\"\",@progbits"]
  IO.FS.writeFile path ("\n".intercalate lines ++ "\n")
  return 0
