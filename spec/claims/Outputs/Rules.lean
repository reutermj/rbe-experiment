module

/-! How deep the directories of an output may be. `impl.Outputs` uses this, and `spec.claims.Outputs` says what is proved of it. -/

@[expose] public section

namespace Execution

/-- How many directories may be in one another. The system has a limit for paths, which is reached before. -/
def maxDepth : Nat := 4096

end Execution
