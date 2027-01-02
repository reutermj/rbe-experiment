module

/-! When the input files that are kept are too much for the disk. `impl.Shared` asks this, and `spec.claims.Shared` says what is proved of
it. -/

@[expose] public section

namespace Shared

/-- Whether what is kept is too much if there is `free` left beside it, in bytes or in files. Of these three
together half may be taken. Once half of that is young, it is too much as well, so that the old goes. -/
def isTooMuch (young old free : Nat) : Bool :=
  let may := (young + old + free) / 2
  young > may / 2 || young + old > may

end Shared
