module

meta import Lean.Compiler.LCNF.PhaseExt
meta import Lean.Compiler.ExportAttr
meta import Lean.Compiler.ExternAttr
import all impl.asm.Sha256.Call
import all impl.asm.Sha256.Elsewhere
import all impl.asm.Sha256

/-! The assembly jumps to the compiled `blocksPlain` with the call that `blocksBytes` was called with. So both have to take the same
arguments, and above all own the same of them: this fails to build if the compiler gave one of them another signature, or if a symbol is
not the one that the program names. Nothing links this: on Linux, `blocksElsewhere` has the symbol of the assembly. -/

open Lean Compiler Sha256.Asm

/-- For each parameter whether it is borrowed, and its type, and the type of the result. -/
meta def signature (f : Name) : CoreM (Array (Bool × Expr) × Expr) := do
  let some s ← LCNF.getImpureSignature? f | throwError "{f} is not compiled"
  return (s.params.map fun p => (p.borrow, p.type), s.type)

run_meta do
  let bytes ← signature ``blocksBytes
  for f in [``blocksPlain, ``blocksElsewhere] do
    unless (← signature f) == bytes do throwError "{f} takes other arguments than blocksBytes, or owns others of them"
  unless bytes.1.map (·.1) == #[false, true, false, false] do throwError "blocksBytes owns something else than its state"
  let env ← getEnv
  let symbol := "rbe_sha256_blocks_bytes"
  unless getExternNameFor env `c ``blocksBytes == some symbol && getExportNameFor? env ``blocksElsewhere == some (.mkSimple symbol) do
    throwError "the assembly has another symbol than what calls it"
  unless getExportNameFor? env ``blocksPlain == some (.mkSimple "rbe_sha256_blocks_plain") do
    throwError "blocksPlain has another symbol than the program jumps to"

example : plain = "rbe_sha256_blocks_plain" := rfl
example : .label "rbe_sha256_blocks_bytes" ∈ program := by simp [program, code]
