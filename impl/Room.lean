module

public import Std.Data.HashMap
public import impl.Driver
public import spec.claims.Room.Rules

/-! Memory for calls in progress, which all connections share: `Room.State` in `spec.claims.Room.Rules` decides who gets how much and
when, and each of its steps is taken with a lock (`impl.Driver`). -/

public section

/-- What threads share: the state, and whom to tell of those that wait. -/
private structure Room.Shared where
  state : Room.State
  waiting : Std.HashMap Nat (IO.Promise Bool) := ∅
deriving Inhabited

structure Room where
  private mk ::
  private shared : Driver Room.Shared

namespace Room

def new (limit : Nat) : BaseIO Room := return { shared := ← Driver.new { state := { limit } } }

/-- Takes a step, and tells those that it says. `waiter` is who is to be told once there is something to tell the call that asks. Gives the
number that this has, if one does. -/
private def step (r : Room) (event : Event) (waiter : Option (IO.Promise Bool) := none) : BaseIO Nat :=
  r.shared.step (perform := fun (promise, got) => promise.resolve got) fun s =>
    let id := s.state.next
    let (state, told) := s.state.step event
    let waiting := if let some promise := waiter then s.waiting.insert id promise else s.waiting
    let (waiting, tell) := told.foldl (init := (waiting, [])) fun (waiting, tell) t =>
      let (id, got) := match t with
        | .given id => (id, true)
        | .refused id => (id, false)
      (waiting.erase id, if let some promise := waiting[id]? then (promise, got) :: tell else tell)
    (id, tell.reverse, { s with state, waiting })

/-- The room of one call, or its place among those that wait. -/
structure Ticket where
  private room : Room
  private id : Nat
  /-- How much it asked for. -/
  size : Nat
  /-- Is there once it is known whether the call has its room. -/
  got : Task Bool

/-- Asks for room for so many bytes. Once the call has that, and its memory is free again, it has to say that it is `done`. -/
def ask (r : Room) (size : Nat) : BaseIO Ticket := do
  let promise ← IO.Promise.new
  return { room := r, id := ← r.step (.ask size) promise, size, got := promise.result! }

/-- The call needs its room no more, or does not wait for it any more. Once is enough, and more does no harm. -/
def Ticket.done (t : Ticket) : BaseIO Unit := discard <| t.room.step (.done t.id)

/-- Whoever made the call has left: it does not wait any more. If it has its room, it is still to be `done`. -/
def Ticket.left (t : Ticket) : BaseIO Unit := discard <| t.room.step (.left t.id)

/-- How many bytes calls have, and how many calls wait. -/
def inUse (r : Room) : BaseIO (Nat × Nat) := r.shared.read fun s => (s.state.taken, s.state.waiting.length)

end Room
