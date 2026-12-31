module

public import impl.asm.Sha256

/-! Writes the assembly of `Sha256.Asm.program` to the file it is given. -/

public def main (args : List String) : IO UInt32 := do
  let [path] := args | IO.eprintln "usage: print_sha256 FILE"; return 1
  IO.FS.writeFile path (Sha256.Asm.program.print "rbe_sha256_blocks")
  return 0
