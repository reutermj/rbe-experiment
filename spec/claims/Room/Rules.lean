module

public import Std.Data.TreeMap

/-! How much memory calls may take while they are in progress: what a client sent and the server has not stored yet, and what it is to
get and has not taken. Nothing here knows of threads or sockets: `impl.Room` takes each step with a lock, `impl.Http2` and `impl.Grpc`
ask here how much a client may send, and `impl.Cache` how much of a blob to send next.

- Each call may send 64 KiB without asking: the window that HTTP/2 gives a stream at first. One that needs more asks for room for all
  that it needs: an upload, once, for the blob that it names. Until it has that, its window is not opened further, so the client keeps
  what it has not sent. A call for a cached result may ask again, and gives back what it has before that.
- There is so much room and no more. A call for which there is none waits, behind those that came before it, until it has its own or its
  client gives it up. It is refused only if it asks for more than there is, or if very many wait already.
- Who has room never waits for more, so none of those waits for another. And a client that is to send something for such a call, or to take
  its answer, and does not for `silence`, has the call ended. So a client that stalls does not keep others waiting for ever. One that goes
  on, if slowly, does have them wait for as long as its call takes.
- A `Read` from the storage here needs no room: each step takes from the storage what the client can be sent at once, and nothing of the
  blob is kept in between. -/

@[expose] public section

namespace Room

/-! ## Who has room, and who waits -/

/-- The most calls that wait at once. -/
def maxWaiting : Nat := 10000

/-- A call that waits: its number, and the bytes that it needs. -/
structure Waiter where
  id : Nat
  size : Nat
deriving DecidableEq

structure State where
  /-- How many bytes there are. -/
  limit : Nat
  /-- How many of them calls have. -/
  taken : Nat := 0
  /-- The calls that have room, each with how much. -/
  given : Std.TreeMap Nat Nat := ∅
  /-- Those that wait, the one that came first at the front. -/
  waiting : List Waiter := []
  /-- The number for the next call. -/
  next : Nat := 0
deriving Inhabited

inductive Event where
  /-- A call needs so many bytes. Its number is the state's `next`. -/
  | ask (size : Nat)
  /-- A call needs its room no more, or does not wait any more. -/
  | done (id : Nat)
  /-- Whoever made a call has left: it does not wait any more. If it has room, it is still to be `done`. -/
  | left (id : Nat)

/-- What a call is told: it has its room, or it will not get any. -/
inductive Told where
  | given (id : Nat)
  | refused (id : Nat)
deriving DecidableEq

def State.give (s : State) (id size : Nat) : State := { s with taken := s.taken + size, given := s.given.insert id size }

/-- Gives room to those who wait, in order, up to the first for whom there is not enough. -/
def State.letIn (s : State) : List Waiter → State × List Told
  | [] => ({ s with waiting := [] }, [])
  | w :: rest =>
    if s.taken + w.size ≤ s.limit then
      let (s, told) := (s.give w.id w.size).letIn rest
      (s, .given w.id :: told)
    else ({ s with waiting := w :: rest }, [])

/-- Takes its room from a call, if it has any. -/
def State.free (s : State) (id : Nat) : State :=
  match s.given[id]? with
  | none => s
  | some size => { s with taken := s.taken - size, given := s.given.erase id }

/-- Has those not wait any more for whom `gone` holds, and lets in who fits then. -/
def State.without (s : State) (gone : Waiter → Bool) : State × List Told :=
  let (s', told) := s.letIn (s.waiting.filter (!gone ·))
  (s', (s.waiting.filter gone).map (.refused ·.id) ++ told)

/-- What an event does, and what calls are told then. -/
def State.step (s : State) : Event → State × List Told
  | .ask size =>
    let id := s.next
    let s := { s with next := id + 1 }
    if size > s.limit then (s, [.refused id])
    else if s.waiting.isEmpty && s.taken + size ≤ s.limit then (s.give id size, [.given id])
    else if s.waiting.length ≥ maxWaiting then (s, [.refused id])
    else ({ s with waiting := s.waiting ++ [{ id, size }] }, [])
  | .done id => (s.free id).without (·.id == id)
  | .left id => s.without (·.id == id)

/-- What came of some events. -/
def after (limit : Nat) (events : List Event) : State := events.foldl (fun s e => (s.step e).1) { limit }

/-! ## How much a client may send -/

/-- What a client may send on a stream before it is given more: what HTTP/2 has if nobody says otherwise. -/
def firstWindow : Nat := 65535

/-- What it may send on a stream that has room, and on the connection, at any time. -/
def fullWindow : Nat := 1048576

/-- How much of a full window the client uses before it gets that back. Small enough that the client never waits for it, large enough
that not every frame is answered. -/
def windowStep : Nat := 262144

/-- A window for what comes in, of a stream or of the connection. -/
structure Window where
  /-- How many bytes the client may still send. -/
  left : Nat := firstWindow
  /-- Whether it is opened again as bytes come in. -/
  wide : Bool := false
deriving Inhabited

/-- So many bytes came in. Nothing if the client may not send that many. Else also how much more it is now told that it may send. -/
def Window.take (w : Window) (n : Nat) : Option (Window × Nat) :=
  if n > w.left then none
  else if w.wide && w.left - n + windowStep ≤ fullWindow then some ({ w with left := fullWindow }, fullWindow - (w.left - n))
  else some ({ w with left := w.left - n }, 0)

/-- The window is kept open from now on. Also how much more the client is now told that it may send. -/
def Window.widen (w : Window) : Window × Nat :=
  if w.wide then (w, 0) else ({ left := max w.left fullWindow, wide := true }, fullWindow - w.left)

/-- What becomes of a call when bytes came in for it. -/
inductive Verdict where
  | goOn
  /-- It needs room now. -/
  | ask
  /-- It sends more than it has room for. -/
  | refuse
deriving DecidableEq

/-- A call when bytes came in for it. -/
structure Incoming where
  /-- Whether the client still sends the request, and whether the call waits for room. -/
  receiving : Bool
  waits : Bool
  /-- How much room the call asked for, once it has: it has that unless it `waits`. -/
  room : Option Nat
  /-- How many bytes the client may still send. -/
  left : Nat
  /-- How many bytes of the message that is coming in are there, of how many that it has. -/
  there : Nat
  message : Nat
  /-- How many bytes are to come after that message, as far as is known. -/
  more : Nat
  /-- How many bytes the call holds, of messages that are complete. -/
  held : Nat

/-- What becomes of a call when bytes came in for it. A client that may send nothing more is never let go on without room, as there may be a
message to come that only says that the call is complete. -/
def review (c : Incoming) : Verdict :=
  if !c.receiving || c.waits then .goOn
  else match c.room with
    | none => if c.left < max (c.message - c.there + c.more) 1 then .ask else .goOn
    | some size => if c.held + c.message > size + firstWindow then .refuse else .goOn

/-- What becomes of a call that is to ask for room, but does not say yet how much it needs, if its client may still send `left` bytes. -/
def reviewUnnamed (left : Nat) : Verdict := if left > 0 then .goOn else .refuse

/-! ## Calls that waited -/

/-- What becomes of the calls that waited for room, by their numbers. -/
structure Admitted where
  /-- They wait on. -/
  waiting : List Nat
  /-- They have room now, and go on. -/
  enters : List Nat
  refused : List Nat

/-- What becomes of calls that waited, each with what it was told: whether it has its room, or nothing yet. -/
def admit (calls : List (Nat × Option Bool)) : Admitted where
  waiting := (calls.filter (·.2 == none)).map (·.1)
  enters := (calls.filter (·.2 == some true)).map (·.1)
  refused := (calls.filter (·.2 == some false)).map (·.1)

/-! ## How much room a call needs -/

/-- How much room a call asks for that holds so many bytes: none if that is no more than each call has anyway. -/
def needs (bytes : Nat) : Nat := if bytes ≤ firstWindow then 0 else bytes

/-- How much room a call needs with one message of `message` bytes, and an answer that is no longer. -/
def forUnary (message : Nat) : Nat := 2 * message

/-- How much room an action's result needs, for itself and for one at a time of the trees that it refers to, by their sizes. No blob has
more than `most` bytes: so a tree that is said to have more is not there, and none is read for it. -/
def forResult (most size : Nat) (trees : List Nat) : Nat := needs (size + (trees.filter (· ≤ most)).foldl max 0)

/-! ## What a call does next that asks for room more than once

A call that answers with something whose size is not known fetches what fits into what it has. If it needs more, it gives all of that up,
also its room, and begins again with room for what it needs. -/

/-- What a call does next. -/
inductive Turn (α : Type) where
  /-- It asks for room for so many bytes, and waits until it is told whether it gets that. -/
  | ask (size : Nat)
  /-- It makes its answer, with at most so many bytes. -/
  | work (size : Nat)
  | answer (a : α)
  /-- It gets no room, and ends. -/
  | refused
  /-- Whoever made the call has left: it ends. -/
  | left

/-- How a call begins that needs so many bytes, as far as it knows: it asks for nothing if that is no more than each call has anyway. -/
def begin {α : Type} (hasLeft : Bool) (size : Nat) : Turn α :=
  if hasLeft then .left else if needs size = 0 then .work size else .ask size

/-- What a call does that asked for so many bytes, and was told whether it gets them. -/
def asked {α : Type} (size : Nat) (got : Bool) : Turn α := if got then .work size else .refused

/-- What a call does once its work is done: that gave the answer, or how many bytes it needs. -/
def worked {α : Type} (hasLeft : Bool) : Except Nat α → Turn α
  | .ok a => .answer a
  | .error more => begin hasLeft more

/-- Where the name of an upload is in its first message, which has it as its field 1, and first, as encoders write it. -/
inductive NameAt where
  /-- It is not all there yet. -/
  | later
  /-- It is not there, or is longer than any name of a blob. -/
  | nowhere
  | at (start stop : Nat)
deriving DecidableEq

/-- Where the name is in a message of which the first `size` bytes are there. The first three of them are `tag`, `one` and `two`: what comes
before a field of up to 16383 bytes is its tag, 10 for this one, and its length in one or two bytes. -/
def nameAt (size : Nat) (tag one two : UInt8) : NameAt :=
  if size = 0 then .later
  else if tag ≠ 10 then .nowhere
  else if size = 1 then .later
  else if one < 128 then (if 2 + one.toNat ≤ size then .at 2 (2 + one.toNat) else .later)
  else if size = 2 then .later
  else if two ≥ 128 then .nowhere
  else
    let n := one.toNat - 128 + 128 * two.toNat
    if 3 + n ≤ size then .at 3 (3 + n) else .later

/-! ## Clients that do nothing -/

/-- For how long a client may do nothing for a call when it is its turn, in milliseconds. -/
def silence : Nat := 60000

/-- What was seen of a call when someone last looked, or longer ago if nothing has moved since: whether its client was to do something, how
many bytes had come and gone for it, and for its whole connection, and when that was, in milliseconds. -/
structure Quiet where
  owed : Bool
  own : Nat
  all : Nat
  since : Nat
deriving Inhabited

/-- One look at a call. -/
structure Look where
  /-- Whether the client is to do something: to send the rest of the request, for which it need not wait, or to take some of the answer. -/
  owes : Bool
  /-- Whether the call would go on if the connection had nothing else to do: the client takes an answer as far as this call goes, but other
  calls use all that it takes on the connection. -/
  behind : Bool
  own : Nat
  all : Nat
  now : Nat

/-- A look at a call of which the client still sends the request (`receiving`), unless it `waits` for room, or has not taken all of the
answer that there is (`answers`). `window` is how much it can be sent of this call, if the connection had nothing else to do. -/
def Look.of (receiving waits answers : Bool) (window own all now : Nat) : Look :=
  { owes := (receiving && !waits) || answers, behind := answers && window > 0, own, all, now }

/-- Whether the time begins anew: the client owes nothing, or did not when someone last looked, or something moved for the call, or for
those that it is behind. -/
def Quiet.restarts (q : Quiet) (l : Look) : Bool := !l.owes || !q.owed || l.own != q.own || (l.behind && l.all != q.all)

/-- What is known after a look, given what was before, if anything, and whether the call is ended now, as its client did nothing. -/
def Quiet.look (q : Option Quiet) (l : Look) : Quiet × Bool :=
  let anew : Quiet := { owed := l.owes, own := l.own, all := l.all, since := l.now }
  match q with
  | none => (anew, false)
  | some q => if q.restarts l then (anew, false) else (q, q.since + silence ≤ l.now)

/-- The most connections of clients at once. Each has room for one in a `State` with this limit, and the next one waits. -/
def maxConnections : Nat := 1000

/-! ## How much of a blob to send next -/

/-- The bytes of a blob in each message of a `Read`. -/
def readPiece : Nat := 65536

/-- The most bytes that come before a piece in its message, and a few more. -/
def pieceHeader : Nat := 16

/-- How many pieces to send next to a client that can be sent `most` bytes now: as many as that has room for, and one at least. -/
def piecesFor (most : Nat) : Nat := max 1 (most / (readPiece + pieceHeader))

/-- The next pieces of a blob of `size` bytes from `pos` on, each from where and up to where: that many, if there are so many left. -/
def pieces (size pos : Nat) : (count : Nat) → List (Nat × Nat)
  | 0 => []
  | count + 1 => if pos < size then (pos, min size (pos + readPiece)) :: pieces size (min size (pos + readPiece)) count else []

/-! ## How much to send next of several blobs

Answers that are made step by step share the window of their connection. What is made of one and can be sent at once stays where the blob
is, as it is gone a moment later; anything else is a copy. So each is offered what is left of that window, and not all of it. -/

/-- The most bytes of an answer to send at once. The others then get a turn. Four messages of a `Read` fit, with what comes before
each. -/
def sendStep : Nat := 262208

/-- An answer on a connection: how many bytes of it are there and not sent, and how many the client can be sent of this one, if the
connection had nothing else to do. -/
structure Answer where
  unsent : Nat
  window : Nat

/-- How many bytes of an answer are sent next, if the client can still be sent `left` bytes on the connection. Each answer has its turn, in
the order of the calls' numbers. -/
def sends (left : Nat) (a : Answer) : Nat := min (min a.unsent sendStep) (min a.window left)

/-- How many more bytes of an answer the client can take: nothing of the next ones is made while some are not sent. -/
def takes (a : Answer) : Nat := if a.unsent > 0 then 0 else a.window

/-- How much the client can still be sent on the connection in this round, after what goes out of all answers. -/
structure Round where
  left : Nat

/-- Before anything is made, something of the answers that are there goes out. -/
def Round.begin (connection : Nat) (answers : List Answer) : Round :=
  { left := answers.foldl (fun left a => left - sends left a) connection }

/-- How many bytes to make next of an answer, if the client can be sent so many of this one. -/
def Round.offer (r : Round) (window : Nat) : Nat := min sendStep (min window r.left)

/-- So many bytes were made. -/
def Round.made (r : Round) (bytes : Nat) : Round := { left := r.left - bytes }

/-- Has the next of each answer made, in the order of the calls' numbers, if its client can be sent some of it. Each comes with how much it
takes. `make` is given how much is offered, and `size` says how much it made. -/
def feed {m : Type → Type} [Monad m] {α β : Type} (size : β → Nat) (make : α → Nat → m β) : Round → List (Nat × α) →
    m (List (α × Option β))
  | _, [] => return []
  | r, (window, a) :: rest => do
    let offer := r.offer window
    if offer = 0 then return (a, none) :: (← feed size make r rest)
    let made ← make a offer
    return (a, some made) :: (← feed size make (r.made (size made)) rest)

/-- Whether what was made has to be a copy, given how much was offered: it cannot all be sent at once. -/
def isCopied (offered bytes : Nat) : Bool := bytes > offered

end Room
