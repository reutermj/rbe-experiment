module

public import Kraken.X64.OmniSemantics

/-! What a step of the processor is in the claims about the assembly: Kraken's, with a say in what it writes. -/

@[expose] public section

namespace Claims

open Kraken Kraken.X64

/-- What one instruction does, in Kraken's words, is allowed, and leaves the machine as `post` says:
1. Each byte of memory that it writes is at an address that `allowed` has. That is so of a byte that gets the value it had, too.
2. It may load from the memory that there is, and run.
3. What Kraken leaves open has to be allowed for each value that it may have.
4. All else is not allowed: an access to memory that is not there, one that is not aligned, or an instruction that faults.

Why: Kraken's own `Effects.All` is the same without the first rule, and so says nothing of what is written and put back. -/
def Writes (allowed : BitVec 64 → Prop) (post : X64.MachineState → Prop) : X64.Effects → Prop
  | .require_write_access span next =>
    (∀ a : BitVec 64, span.lower.val ≤ a.toNat → a.toNat < span.upper.val → allowed a) ∧ Writes allowed post (next ())
  | .require_read_access _ next | .require_exec_access _ next => Writes allowed post (next ())
  | @Effects.undefined _ _ _ next => ∀ value, Writes allowed post (next value)
  | .done machine => post machine
  | _ => False

/-- One step of a program that writes only where it is allowed to. `CallSpec` with this has every step of a call so, and not only its
end. -/
def step (allowed : BitVec 64 → Prop) (program : X64.Executable) (machine : X64.MachineState) (post : X64.MachineState → Prop) : Prop :=
  Writes allowed post (program.step machine .done)

end Claims
