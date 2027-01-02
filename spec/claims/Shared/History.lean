module

public import impl.Shared

/-! What can happen to the input files that `impl.Shared` keeps: what the claims about them are about. -/

@[expose] public section

namespace Shared

/-- What can happen to the state. -/
inductive Op where
  | add (k : Kept)
  | use (digest : Digest) (executable : Bool)
  | forget (k : Kept)
  | shrink

/-- Gives the files to remove, too. -/
def Op.run (s : State) : Op → List Kept × State
  | add k => s.add k
  | use digest executable => let ((_, gone), s) := s.use digest executable; (gone, s)
  | forget k => s.forget k
  | shrink => s.shrink

/-- What came of some of them, one after the other. -/
def after (ops : List Op) : State := ops.foldl (fun s op => (op.run s).2) {}

end Shared
