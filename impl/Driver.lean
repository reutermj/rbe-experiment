module

public import Std.Sync.Mutex

/-! A state that threads share, and that changes by steps. What a step decides is a function without threads, of which things can be
proved: the new state, and what is to be done about it. Here is the one place where such a step is given to threads.

Not proved, and the same for all that use it: that a step is taken with the lock, and that what it says is to be done is done before
the next step is taken, so that things are done in the order of the steps. `spec/tested/` says what tests check of that. -/

public section

structure Driver (σ : Type) where
  private mk ::
  private state : Std.Mutex σ

namespace Driver

def new {σ : Type} (state : σ) : BaseIO (Driver σ) := return { state := ← Std.Mutex.new state }

/-- Takes a step, and does what it says is to be done, all of that with the lock. Nobody else has the state meanwhile, so the step may
change it in place. -/
def step {σ ε α : Type} [Inhabited σ] (d : Driver σ) (act : σ → α × List ε × σ) (perform : ε → BaseIO Unit) : BaseIO α :=
  d.state.atomically do
    let (a, effects, state) := act (← modifyGet fun state => (state, default))
    set state
    for effect in effects do perform effect
    return a

/-- What something is in the state now. -/
def read {σ α : Type} (d : Driver σ) (f : σ → α) : BaseIO α := d.state.atomically do return f (← get)

end Driver
