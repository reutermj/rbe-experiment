module

public import CStyle
public import spec.claims.Room.Rules

/-! What is proved of how much memory calls take while they are in progress: `Room` in `spec.claims.Room.Rules`, which says who gets
room and who waits, how much a client may send, when a call ends whose client does nothing, and which part of a blob is sent next. Each
property holds for every argument: the first lines say when it is about them.

A history is what happened to the room so far, over all connections, and what came of the steps of different threads in any order is a
history, too: each step is taken with a lock. The properties say what is so at first, what one more event does after any history, and
what is so after any history for that.

What is asked of the Lean code is in the functions of the next section. Most are one line.

What this comes to: a server takes no more than its room, and up to 64 KiB for what each call sends and as much for its answer. That is
little for most, but there may be 100 calls on a connection and 1000 connections, so it is 13 GB at the very most, if that many clients
send 64 KiB in each call and do not go on. What does not count:

- What an entry takes besides its bytes, and what the server makes of a message while it reads it, such as the digests of a
  `FindMissingBlobs`.
- What is on its way in or out of a connection: up to 256 KiB, and a frame, of what came in, and up to 256 KiB for each call of what goes
  out, until the system has taken it. And what a connection has anyway, such as its table of headers.
- What the process keeps of memory that was given back: it was seen to keep what large uploads had taken, and about 8 MB for each
  connection that stays open after an upload.
- Up to 1 MiB of an upload, and then some, that is copied to be hashed. And up to 4 MiB of it for a moment, when a message becomes part
  of its blob.
- What running actions takes: the `Action`, which `Execute` reads before it looks for a cached result, and which has 16 KiB at most
  (`spec.claims.Requested`), the command, the inputs, what workers send, and the answer of an action that ran. The command and each input
  directory have a limit too, 16 MiB and 128 MiB as they are encoded. `impl.Execution` has a limit for how many actions there are at once,
  5000, and none for the memory of all that they take. A cached result that is the answer does count, as for `GetActionResult`.
- Calls that the client gave up on and that still run. Each connection has at most 1000, as `impl.Grpc` has it, and they have their
  room until they end.

Not proved, as it is about threads, sockets, locks and the clock:

- That `impl.Room` takes each step with a lock, and tells those that a step says; and that a call says that it is done once its memory is
  free again, which `impl.Grpc` sees to, however the call ends.
- That someone looks at the calls of a connection, which `impl.Main` has done after a read that took all that had come, every 10 seconds
  while a call waits for other threads, and once a minute if nothing comes. So a call is ended one to two minutes after its client last
  did something for it, or later if its connection always has 256 KiB or more to read.
- That a client that is gone without a word is noticed: the system asks for it, as `impl/socket.c` has it do.
- That each connection has room for one of `maxConnections` before it is accepted, and until it has ended.

Not proved, and only tested, though no thread is in it: what carries these decisions out. This is a debt and could be proved.

- `impl.Http2`, which reads and writes frames: that it counts the bytes that come and go, and does with a window what `Window.take`,
  `widen` and `sends` say.
- `impl.Grpc`, which cuts messages out of what comes: that it tells `review` and `Look.of` what is so of a call, and does what they,
  `admit` and `feed` say.
- `impl.Cache`: that a call asks for as much as it holds. It takes the size from the name of an upload, which `nameAt` finds, or of a blob
  that a shard is to give, and that of a result from what was found: `spec.claims.Fetched` has what is proved of that.

`//impl:room_test` has clients for all of these: `spec/tested/Room.md`. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

-- A call needs room, it is done with it or waits no more, or whoever made it has left.
enum room_kind { ROOM_ASK, ROOM_DONE, ROOM_LEFT };

-- `size` is how many bytes a call needs, for the first kind. `call` is its number, for the other two: a call that asks gets the next
-- number.
typedef struct {
  enum room_kind kind;
  uint64_t size;
  uint64_t call;
} room_event;

typedef lean struct {
  room_event events[];
} room_history;

-- What becomes of a call that asks: it has its room, it waits, or it is refused.
enum room_answer { ROOM_GIVEN, ROOM_WAITS, ROOM_REFUSED };

-- What comes in on a stream: so many bytes, or its window is to be kept open from now on, which the number does not matter for.
typedef struct {
  bool widens;
  uint64_t bytes;
} window_event;

typedef lean struct {
  window_event events[];
} window_history;

-- A look at a call: whether the client still sends its request, whether that waits for room, and whether there is some of an answer that
-- the client has not taken. How much it can be sent of this call, if the connection had nothing else to do. How many bytes came and went,
-- for this call and for its whole connection. And when that is, in milliseconds.
typedef struct {
  bool receiving;
  bool waits;
  bool answers;
  uint64_t window;
  uint64_t own;
  uint64_t all;
  uint64_t now;
} call_look;

typedef lean struct {
  call_look looks[];
} look_history;

-- A call when bytes came in for it: whether the client still sends the request, whether the call waits for room, and how much it asked
-- for, once it has: it has that unless it waits. How many bytes the client may still send. Of the message that is coming in, how many
-- bytes are there, and how many it has. How many are to come after it, as far as is known. And how many bytes the call holds, of messages
-- that are complete.
typedef struct {
  bool receiving;
  bool waits;
  bool has_room;
  uint64_t room;
  uint64_t left;
  uint64_t there;
  uint64_t message;
  uint64_t more;
  uint64_t held;
} incoming_call;

-- Calls that waited for room, each with what it was told since: `ROOM_WAITS` is nothing.
typedef struct {
  uint64_t call;
  enum room_answer told;
} waiting_call;

typedef lean struct {
  waiting_call calls[];
} waiting_calls;

-- An answer on a connection, when a round begins: how many bytes of it are there and not sent, and how many the client can be sent of it,
-- if the connection had nothing else to do. Whether it is made step by step, and how many bytes its next step makes, if it is asked.
typedef struct {
  uint64_t unsent;
  uint64_t window;
  bool is_made;
  uint64_t makes;
} round_answer;

-- A round, with how much the client can be sent on the connection when it begins, and the answers in the order of their calls.
typedef lean struct {
  uint64_t connection;
  round_answer answers[];
} send_round;

-- The sizes of the trees that a result refers to.
typedef lean struct {
  uint64_t sizes[];
} tree_sizes;

namespace Room

/-! ## What the properties ask of the Lean code -/

/-- How many calls wait at most: what the README tells users. -/
def MAX_WAITING : UInt64 := 10000

def Event.ofC (e : room_event) : Event :=
  if e.kind == ROOM_ASK then .ask e.size.toNat else if e.kind == ROOM_DONE then .done e.call.toNat else .left e.call.toNat

/-- The state after a history, if there is so much room. -/
def stateOf (limit : UInt64) (h : room_history) : State := after limit.toNat (h.events.toList.map .ofC)

/-- The history with one more event. -/
def with_event (h : room_history) (e : room_event) : room_history := { h with events := h.events.push e }

/-- What calls are told by one more event. -/
def toldBy (limit : UInt64) (h : room_history) (e : room_event) : List Told := ((stateOf limit h).step (.ofC e)).2

/-- How much room is taken, and how much the calls that have some have together. -/
def taken (limit : UInt64) (h : room_history) : UInt64 := (stateOf limit h).taken.toUInt64
def sizes (rooms : Std.TreeMap Nat Nat) : Nat := (rooms.toList.map fun p => p.2).sum
def sum_of_rooms (limit : UInt64) (h : room_history) : UInt64 :=
  (sizes (stateOf limit h).given).toUInt64

/-- Whether a call has room, and how much: 0 if it has none. -/
def has_room (limit : UInt64) (h : room_history) (call : UInt64) : Bool := (stateOf limit h).given[call.toNat]?.isSome
def room_of (limit : UInt64) (h : room_history) (call : UInt64) : UInt64 := ((stateOf limit h).given[call.toNat]?.getD 0).toUInt64

/-- The call as it waits, if it does. Whether it does, and how much it asked for. -/
def waiter (limit : UInt64) (h : room_history) (call : UInt64) : Option Waiter :=
  (stateOf limit h).waiting.find? (·.id == call.toNat)
def waits (limit : UInt64) (h : room_history) (call : UInt64) : Bool := (waiter limit h call).isSome
def asked_for (limit : UInt64) (h : room_history) (call : UInt64) : UInt64 :=
  match waiter limit h call with
  | some w => w.size.toUInt64
  | none => 0

/-- How many calls wait, and whether the one that waits for longest fits into what is not taken: not if none waits. -/
def waiters (limit : UInt64) (h : room_history) : UInt64 := (stateOf limit h).waiting.length.toUInt64
def first_waiter_fits (limit : UInt64) (h : room_history) : Bool :=
  (stateOf limit h).waiting.head?.any fun w => (stateOf limit h).taken + w.size ≤ limit.toNat

/-- The number that the next call gets that asks. Whether that number fits a `uint64_t`, which it always does in practice. -/
def next_call (limit : UInt64) (h : room_history) : UInt64 := (stateOf limit h).next.toUInt64
def is_numbered (limit : UInt64) (h : room_history) : Bool := (stateOf limit h).next < 2 ^ 64 - 1

/-- Whether a call is told by an event that it has its room, and whether it is told that it gets none. -/
def is_told_given (limit : UInt64) (h : room_history) (e : room_event) (call : UInt64) : Bool :=
  (toldBy limit h e).contains (.given call.toNat)
def is_told_refused (limit : UInt64) (h : room_history) (e : room_event) (call : UInt64) : Bool :=
  (toldBy limit h e).contains (.refused call.toNat)

/-- A window for what comes in, after a history: how much the client may still send and whether the window is kept open, and how many bytes
came and how many more the client was told that it may send. What the client may not send ends the connection, and does not count. -/
structure Seen where
  window : Window := {}
  came : Nat := 0
  told : Nat := 0

def Seen.step (s : Seen) (e : window_event) : Seen :=
  if e.widens then { s with window := s.window.widen.1, told := s.told + s.window.widen.2 }
  else match s.window.take e.bytes.toNat with
    | none => s
    | some (window, more) => { s with window, came := s.came + e.bytes.toNat, told := s.told + more }
def seen (h : window_history) : Seen := h.events.toList.foldl Seen.step {}

def window_left (h : window_history) : UInt64 := (seen h).window.left.toUInt64
def is_wide (h : window_history) : Bool := (seen h).window.wide
def takes_bytes (h : window_history) (bytes : UInt64) : Bool := ((seen h).window.take bytes.toNat).isSome
def with_window_event (h : window_history) (e : window_event) : window_history := { h with events := h.events.push e }

/-- Whether the client and the server count alike: what came, and what may still come, is the first window and all that was told. -/
def is_counted_alike (h : window_history) : Bool := (seen h).came + (seen h).window.left == firstWindow + (seen h).told

/-- What becomes of a call when bytes came in for it. -/
def Incoming.ofC (c : incoming_call) : Incoming where
  receiving := c.receiving
  waits := c.waits
  room := if c.has_room then some c.room.toNat else none
  left := c.left.toNat
  there := c.there.toNat
  message := c.message.toNat
  more := c.more.toNat
  held := c.held.toNat
def asks_for_room (c : incoming_call) : Bool := review (.ofC c) == .ask
def is_refused_for_bytes (c : incoming_call) : Bool := review (.ofC c) == .refuse
def is_refused_unnamed (left : UInt64) : Bool := reviewUnnamed left.toNat == .refuse

/-- Whether the client may not send all that is still to come, as far as is known, or nothing at all. -/
def cannot_go_on (c : incoming_call) : Bool := c.left == 0 || c.left.toNat < c.message.toNat - c.there.toNat + c.more.toNat

/-- Whether what a call holds and the message that is coming in fit into its room and the first window. -/
def fits_its_room (c : incoming_call) : Bool := c.held.toNat + c.message.toNat ≤ c.room.toNat + firstWindow

/-- What a call was told, as `admit` takes it: nothing if it waits. Whether a call is among those that were told this, and whether it is
among those that wait on, go on or are refused then. -/
def toldOf (a : room_answer) : Option Bool := if a == ROOM_GIVEN then some true else if a == ROOM_REFUSED then some false else none
def was_told (h : waiting_calls) (call : UInt64) (a : room_answer) : Bool :=
  h.calls.any fun w => w.call == call && toldOf w.told == toldOf a
def admitted (h : waiting_calls) : Admitted := admit (h.calls.toList.map fun w => (w.call.toNat, toldOf w.told))
def waits_on (h : waiting_calls) (call : UInt64) : Bool := (admitted h).waiting.contains call.toNat
def goes_on (h : waiting_calls) (call : UInt64) : Bool := (admitted h).enters.contains call.toNat
def is_turned_away (h : waiting_calls) (call : UInt64) : Bool := (admitted h).refused.contains call.toNat

/-- What was seen of a call after some looks, if there were any: whether its client was to do something, how many bytes had come and gone
for it, and for its connection, and since when the time counts. And whether a look ends the call. -/
def Look.ofC (l : call_look) : Look := .of l.receiving l.waits l.answers l.window.toNat l.own.toNat l.all.toNat l.now.toNat
def quietAfter (h : look_history) : Option Quiet := h.looks.toList.foldl (fun q l => some (Quiet.look q (.ofC l)).1) none
def was_looked_at (h : look_history) : Bool := (quietAfter h).isSome
def was_owed (h : look_history) : Bool := (quietAfter h).any (·.owed)
def own_then (h : look_history) : UInt64 := ((quietAfter h).getD default).own.toUInt64
def all_then (h : look_history) : UInt64 := ((quietAfter h).getD default).all.toUInt64
def last_moved (h : look_history) : UInt64 := ((quietAfter h).getD default).since.toUInt64
def is_ended_by (h : look_history) (l : call_look) : Bool := (Quiet.look (quietAfter h) (.ofC l)).2
def with_look (h : look_history) (l : call_look) : look_history := { h with looks := h.looks.push l }

/-- How many connections of clients there are at most. -/
def most_connections : UInt64 := maxConnections.toUInt64

/-- The pieces of a blob that are sent next: whether each begins where the one before it ends, the first at `pos`, and has at least one
byte and at most 64 KiB; where the last one ends, which is `pos` if there are none; and how many there are. -/
def are_pieces_from (pos : Nat) : List (Nat × Nat) → Bool
  | [] => true
  | (start, stop) :: rest => start == pos && start < stop && stop ≤ start + 65536 && are_pieces_from stop rest
def are_next_pieces (size pos most : UInt64) : Bool := are_pieces_from pos.toNat (pieces size.toNat pos.toNat (piecesFor most.toNat))
def end_of_pieces (size pos most : UInt64) : UInt64 :=
  (((pieces size.toNat pos.toNat (piecesFor most.toNat)).getLast?.map (·.2)).getD pos.toNat).toUInt64
def count_of_pieces (size pos most : UInt64) : UInt64 := (pieces size.toNat pos.toNat (piecesFor most.toNat)).length.toUInt64

/-- What came of each answer in a round: how much it was offered and made, if it was asked for more, and how much of it goes out next, one
after the other in the same order. -/
def Answer.ofC (a : round_answer) : Answer := { unsent := a.unsent.toNat, window := a.window.toNat }
def fed (connection : Nat) (answers : List round_answer) : List (round_answer × Option (Nat × Nat)) :=
  Id.run <| feed (·.2) (fun a offer => pure (offer, a.makes.toNat)) (.begin connection (answers.map .ofC))
    (answers.map fun a => (if a.is_made then takes (.ofC a) else 0, a))
def goOut : Nat → List Answer → List Nat
  | _, [] => []
  | left, a :: rest => sends left a :: goOut (left - sends left a) rest
structure Outcome where
  answer : Answer
  made : Option (Nat × Nat)
  out : Nat
instance : Inhabited Outcome := ⟨⟨⟨0, 0⟩, none, 0⟩⟩
def Outcome.offer (o : Outcome) : Nat := (o.made.map (·.1)).getD 0
def Outcome.new (o : Outcome) : Nat := (o.made.map (·.2)).getD 0
def Outcome.bytes (o : Outcome) : Nat := o.answer.unsent + o.new
def outcomes (h : send_round) : List Outcome :=
  let made := (fed h.connection.toNat h.answers.toList).map fun (a, made) => { answer := .ofC a, made, out := 0 : Outcome }
  (made.zip (goOut h.connection.toNat (made.map fun o => { o.answer with unsent := o.bytes }))).map fun (o, out) => { o with out }
def outcome (h : send_round) (i : UInt64) : Outcome := (outcomes h)[i.toNat]!
def is_answer (h : send_round) (i : UInt64) : Bool := i.toNat < h.answers.size
def is_asked (h : send_round) (i : UInt64) : Bool := (outcome h i).made.isSome
def offered (h : send_round) (i : UInt64) : UInt64 := (outcome h i).offer.toUInt64
def made (h : send_round) (i : UInt64) : UInt64 := (outcome h i).new.toUInt64
def is_copied (h : send_round) (i : UInt64) : Bool := (outcome h i).made.any fun (offer, bytes) => isCopied offer bytes
def goes_out (h : send_round) (i : UInt64) : UInt64 := (outcome h i).out.toUInt64

/-- Whether the answers have as many bytes together, with what was made, as the client can be sent on the connection. -/
def is_used_up (h : send_round) : Bool := h.connection.toNat ≤ ((outcomes h).map (·.bytes)).sum
/-- Whether all that the client can be sent on the connection goes out of all answers together, and whether more does. -/
def is_connection_used (h : send_round) : Bool := h.connection.toNat ≤ ((outcomes h).map (·.out)).sum
def is_exceeded (h : send_round) : Bool := h.connection.toNat < ((outcomes h).map (·.out)).sum
/-- How much room a call asks for that holds so many bytes, one with a message of `message` bytes and an answer that is no longer, and one
for a result of `size` bytes that refers to trees of these sizes, if no blob has more than `most` bytes. -/
def room_needed (bytes : UInt64) : UInt64 := (needs bytes.toNat).toUInt64
def room_for_unary (message : UInt64) : UInt64 := (forUnary message.toNat).toUInt64
def room_for_result (most size : UInt64) (trees : tree_sizes) : UInt64 :=
  (forResult most.toNat size.toNat (trees.sizes.toList.map (·.toNat))).toUInt64
def with_tree (trees : tree_sizes) (size : UInt64) : tree_sizes := { trees with sizes := trees.sizes.push size }

/-- Where the name is in the first message of an upload, of which `size` bytes are there, the first three of them being these. -/
def is_name_awaited (size : UInt64) (tag one two : UInt8) : Bool := nameAt size.toNat tag one two == .later
def has_no_name (size : UInt64) (tag one two : UInt8) : Bool := nameAt size.toNat tag one two == .nowhere
def is_name_at (size : UInt64) (tag one two : UInt8) (start stop : UInt64) : Bool :=
  nameAt size.toNat tag one two == .at start.toNat stop.toNat

end Room

open Room

/-! ## How much is taken -/

-- At first no room is taken and nobody waits.
bool prop_no_room_is_taken_at_first(uint64_t limit) {
  room_history h = {};
  return taken(limit, h) == 0 && waiters(limit, h) == 0;
}

-- After any history, no more room is taken than there is.
--
-- Why: a client must not be able to take all of the server's memory.
bool prop_no_more_room_is_taken_than_there_is(uint64_t limit, room_history h) {
  return taken(limit, h) <= limit;
}

-- After any history, what is taken is what the calls have together that have room. So none is lost, and none is given back twice.
bool prop_the_room_taken_is_what_calls_have(uint64_t limit, room_history h) {
  return taken(limit, h) == sum_of_rooms(limit, h);
}

/-! ## A call that asks -/

-- A call that asks is given its room, waits, or is refused:
-- 1. If it asks for more than there is, it is refused.
-- 2. If nobody waits and it fits into what is not taken, it is given its room.
-- 3. Else it waits, unless MAX_WAITING do so already: then it is refused.
bool prop_a_call_that_asks_gets_room_if_it_fits(uint64_t limit, room_history h, uint64_t size) {
  if (!is_numbered(limit, h)) return true;
  room_event asks = { .kind = ROOM_ASK, .size = size };
  room_history then = with_event(h, asks);
  uint64_t call = next_call(limit, h);
  enum room_answer want = ROOM_WAITS;
  if (size > limit) want = ROOM_REFUSED;
  else if (waiters(limit, h) == 0 && size <= limit - taken(limit, h)) want = ROOM_GIVEN;
  else if (waiters(limit, h) >= MAX_WAITING) want = ROOM_REFUSED;
  return has_room(limit, then, call) == (want == ROOM_GIVEN) && waits(limit, then, call) == (want == ROOM_WAITS)
    && is_told_given(limit, h, asks, call) == (want == ROOM_GIVEN) && is_told_refused(limit, h, asks, call) == (want == ROOM_REFUSED);
}

-- A call has the room, or waits for the room, that it asked for.
bool prop_a_call_has_or_waits_for_what_it_asked_for(uint64_t limit, room_history h, uint64_t size) {
  if (!is_numbered(limit, h)) return true;
  room_event asks = { .kind = ROOM_ASK, .size = size };
  room_history then = with_event(h, asks);
  uint64_t call = next_call(limit, h);
  if (has_room(limit, then, call) && room_of(limit, then, call) != size) return false;
  return !waits(limit, then, call) || asked_for(limit, then, call) == size;
}

-- After any history, at most MAX_WAITING calls wait.
bool prop_only_so_many_calls_wait_for_room(uint64_t limit, room_history h) {
  return waiters(limit, h) <= MAX_WAITING;
}

/-! ## Who has room -/

-- A call that has room keeps it, all of it, until it is done, and has none from then on. Nothing else takes it away, such as that whoever
-- made the call has left: the server may still be working on it.
bool prop_a_call_has_its_room_until_it_is_done(uint64_t limit, room_history h, room_event e, uint64_t call) {
  if (!has_room(limit, h, call)) return true;
  room_history then = with_event(h, e);
  if (e.kind == ROOM_DONE && e.call == call) return !has_room(limit, then, call) && !waits(limit, then, call);
  return has_room(limit, then, call) && room_of(limit, then, call) == room_of(limit, h, call);
}

/-! ## Who waits -/

-- After any history, if anyone waits, the one that came first does not fit into what is not taken: nobody waits for nothing.
bool prop_nobody_waits_while_the_first_fits(uint64_t limit, room_history h) {
  return !first_waiter_fits(limit, h);
}

-- After any history, if no room is taken, nobody waits. So once all who have room are done, all who wait have theirs or had it: calls
-- cannot wait for each other for ever, as one that has room does not ask for more.
bool prop_nobody_waits_if_no_room_is_taken(uint64_t limit, room_history h) {
  return taken(limit, h) != 0 || waiters(limit, h) == 0;
}

-- A call that waits has one of these after one more event:
-- 1. It still waits, for as much as before, and is told nothing.
-- 2. It has the room that it asked for, and is told so.
-- 3. It is told that it gets none.
bool prop_a_call_that_waits_is_not_forgotten(uint64_t limit, room_history h, room_event e, uint64_t call) {
  if (!waits(limit, h, call)) return true;
  room_history then = with_event(h, e);
  uint64_t size = asked_for(limit, h, call);
  bool still = waits(limit, then, call);
  bool given = is_told_given(limit, h, e, call);
  bool refused = is_told_refused(limit, h, e, call);
  if (still) return !given && !refused && !has_room(limit, then, call) && asked_for(limit, then, call) == size;
  if (given) return !refused && has_room(limit, then, call) && room_of(limit, then, call) == size;
  return refused && !has_room(limit, then, call);
}

-- A call that waits is refused once it is done, or whoever made it has left, and not otherwise.
--
-- Why: who waits for long may as well wait on. Its client gives it up when it has waited for as long as it wants to, as Bazel does after
-- `--remote_timeout` but for `Execute`, while one that is refused has only few tries.
bool prop_a_call_waits_until_its_client_gives_it_up(uint64_t limit, room_history h, room_event e, uint64_t call) {
  if (e.kind > ROOM_LEFT || !waits(limit, h, call)) return true;
  return is_told_refused(limit, h, e, call) == (e.kind != ROOM_ASK && e.call == call);
}

-- Calls get their room in the order in which they asked: once a call that waited has its room, none waits that asked before it.
bool prop_calls_that_wait_get_room_in_order(uint64_t limit, room_history h, room_event e, uint64_t earlier, uint64_t later) {
  if (earlier >= later || !waits(limit, h, later)) return true;
  room_history then = with_event(h, e);
  return !has_room(limit, then, later) || !waits(limit, then, earlier);
}

-- A call waits until the room of another is given back, and then has its own: so the properties above are about real cases.
bool witness_a_call_waits_for_the_room_of_another(void) {
  room_event large = { .kind = ROOM_ASK, .size = 70 };
  room_event small = { .kind = ROOM_ASK, .size = 20 };
  room_event done = { .kind = ROOM_DONE, .call = 0 };
  room_event left = { .kind = ROOM_LEFT, .call = 1 };
  room_history h = {};
  h = with_event(with_event(with_event(h, large), large), small);
  if (!has_room(100, h, 0) || !waits(100, h, 1) || !waits(100, h, 2) || taken(100, h) != 70) return false;
  room_history then = with_event(h, done);
  if (has_room(100, then, 0) || !has_room(100, then, 1) || !has_room(100, then, 2) || taken(100, then) != 90) return false;
  return is_told_refused(100, h, left, 1) && is_told_given(100, h, left, 2);
}

/-! ## How much a client may send -/

-- A client may send 65535 bytes on a stream that has no room, in all: HTTP/2's first window, which is not opened again.
bool prop_a_stream_without_room_gets_no_more_than_the_first_window(window_history h, uint64_t bytes) {
  if (is_wide(h)) return true;
  window_event more = { .widens = false, .bytes = bytes };
  if (!takes_bytes(h, bytes)) return true;
  return window_left(h) <= 65535 && window_left(with_window_event(h, more)) == window_left(h) - bytes;
}

-- A client may send what it was told that it may, to the last byte, and no more. If it sends more, its connection ends.
bool prop_a_client_may_send_what_it_was_told(window_history h, uint64_t bytes) {
  return takes_bytes(h, bytes) == (bytes <= window_left(h));
}

-- After any history, a client may send at most 1 MiB before the server has read any of it.
bool prop_a_client_may_send_a_mebibyte_at_most(window_history h) {
  return window_left(h) <= 1048576;
}

-- A window that is kept open is never used up: so a client whose call has room can go on.
bool prop_a_window_that_is_kept_open_is_never_used_up(window_history h) {
  return !is_wide(h) || window_left(h) > 0;
}

-- The client is told of every byte more that it may send: it and the server always count alike. Otherwise one of them would wait for
-- ever, or end the connection.
bool prop_client_and_server_count_a_window_alike(window_history h) {
  return is_counted_alike(h);
}

-- At first a window is as HTTP/2 has it, which the client takes for granted, and is not kept open.
bool prop_a_window_is_first_what_the_client_takes_it_for(void) {
  window_history first = {};
  return window_left(first) == 65535 && !is_wide(first);
}

-- A window is kept open from when that is asked for, and not before.
bool prop_a_window_is_kept_open_once_it_is_widened(window_history h, window_event e) {
  return is_wide(with_window_event(h, e)) == (is_wide(h) || e.widens);
}

/-! ## A call for which bytes came in -/

-- A call that has no room asks for it as soon as its client may not send all that is still to come, and not while the client can go on. So
-- the client never waits for a server that waits for it, and a small call never waits for room.
bool prop_a_call_whose_client_cannot_go_on_asks_for_room(incoming_call c) {
  if (!c.receiving || c.waits || c.has_room) return true;
  return asks_for_room(c) == cannot_go_on(c);
}

-- A call is refused for its bytes only if it has its room and still sends: not while it waits, and not once its request is complete.
bool prop_only_a_call_with_room_is_refused_for_its_bytes(incoming_call c) {
  return (c.receiving && !c.waits && c.has_room) || !is_refused_for_bytes(c);
}

-- A call that has room is refused if what it holds, and the message that is coming in, do not fit that room and the first window, and not
-- otherwise. So no call holds more than it asked for.
bool prop_a_call_holds_no_more_than_its_room_and_the_first_window(incoming_call c) {
  if (!c.receiving || c.waits || !c.has_room) return true;
  return is_refused_for_bytes(c) == !fits_its_room(c);
}

-- A call asks once: not if it has room, waits for some, or is complete. So nobody who has room waits for more.
bool prop_a_call_asks_for_room_once(incoming_call c) {
  return !asks_for_room(c) || (c.receiving && !c.waits && !c.has_room);
}

-- A call that is to ask, but does not say yet how much it needs, is refused if its client may not send any more, and else not: what says it
-- may still come.
bool prop_a_call_that_cannot_say_what_it_needs_is_refused(uint64_t left) {
  return is_refused_unnamed(left) == (left == 0);
}

-- Calls that waited go on, are refused or wait on as each was told. So none is forgotten, and none goes on without room.
bool prop_calls_that_waited_go_on_as_they_were_told(waiting_calls h, uint64_t call) {
  return goes_on(h, call) == was_told(h, call, ROOM_GIVEN) && is_turned_away(h, call) == was_told(h, call, ROOM_REFUSED)
    && waits_on(h, call) == was_told(h, call, ROOM_WAITS);
}

/-! ## Clients that do nothing -/

namespace Room

-- Whether a client is to do something for a call: it still sends the request, and need not wait for room, or there is some of an answer
-- for it.
bool is_owed(call_look l) {
  return (l.receiving && !l.waits) || l.answers;
}

-- Whether it was the client's turn already at the look before, and it has done nothing since. If the client could be sent more of
-- this answer, bytes for other calls count too: then those only came first.
bool is_idle(look_history h, call_look l) {
  if (!is_owed(l) || !was_owed(h)) return false;
  return l.own == own_then(h) && (!l.answers || l.window == 0 || l.all == all_then(h));
}

end Room

-- A call is ended by a look if the client is to do something for it and has done nothing for 60 s, and not otherwise. So no call keeps its
-- room for ever because its client is stuck, also if other calls on its connection go on. One that waits for room, or whose answer is
-- being made, is not ended, however long that takes.
bool prop_a_call_is_ended_once_its_client_did_nothing_for_a_minute(look_history h, call_look l) {
  if (!was_looked_at(h)) return !is_ended_by(h, l);
  bool late = l.now >= last_moved(h) && l.now - last_moved(h) >= 60000;
  return is_ended_by(h, l) == (is_idle(h, l) && late);
}

-- The time counts from the last look at which something had moved, or it had become the client's turn. So it never counts what was before
-- that.
bool prop_the_minute_counts_from_when_it_is_the_clients_turn(look_history h, call_look l) {
  look_history then = with_look(h, l);
  if (!was_looked_at(then) || was_owed(then) != is_owed(l)) return false;
  if (!is_idle(h, l)) {
    return last_moved(then) == l.now && own_then(then) == l.own && all_then(then) == l.all;
  }
  return last_moved(then) == last_moved(h) && own_then(then) == own_then(h) && all_then(then) == all_then(h);
}

-- An upload that stops is ended, and one that waits for room is not: so the two properties above are about real cases.
bool witness_an_upload_that_stops_is_ended(void) {
  call_look first = { .receiving = true, .own = 10, .all = 10, .now = 5 };
  call_look stopped = { .receiving = true, .own = 10, .all = 999, .now = 60005 };
  call_look waiting = { .receiving = true, .waits = true, .own = 10, .all = 999, .now = 60005 };
  look_history h = {};
  h = with_look(h, first);
  return is_ended_by(h, stopped) && !is_ended_by(h, waiting);
}

-- At most 1000 clients are connected at once. Each connection takes one from a room of `most_connections()`, so the properties above hold
-- for it.
--
-- Why: our choice. Each has a thread and some memory. Bazel opens about one for each 100 calls that it makes at once.
bool prop_a_thousand_clients_are_connected_at_most(void) {
  return most_connections() == 1000;
}

/-! ## What is sent of a blob -/

-- The next pieces of a blob go on where the last ones ended, leave nothing out, and are of 64 KiB at most.
bool prop_pieces_of_a_blob_follow_each_other(uint64_t size, uint64_t pos, uint64_t most) {
  return are_next_pieces(size, pos, most);
}

-- Unless the blob is at its end, there is a next piece, and the pieces end at the end of the blob or before. So a client that goes on
-- taking them gets all of it.
bool prop_pieces_of_a_blob_come_to_its_end(uint64_t size, uint64_t pos, uint64_t most) {
  if (pos >= size) return count_of_pieces(size, pos, most) == 0 && end_of_pieces(size, pos, most) == pos;
  return end_of_pieces(size, pos, most) > pos && end_of_pieces(size, pos, most) <= size;
}

-- The pieces have no more bytes than the client can be sent, or there is only one. So little of a blob is copied for a client that is slow.
bool prop_pieces_of_a_blob_are_what_the_client_can_take(uint64_t size, uint64_t pos, uint64_t most) {
  return count_of_pieces(size, pos, most) <= 1 || end_of_pieces(size, pos, most) - pos <= most;
}

/-! ## What is made of several answers at once -/

-- No more goes out of an answer than its client can be sent of it, and of all together no more than on the connection.
bool prop_a_client_is_sent_no_more_than_it_can_take(send_round h, uint64_t i) {
  if (!is_answer(h, i)) return true;
  return goes_out(h, i) <= h.answers[i].window && !is_exceeded(h);
}

-- Something goes out of an answer if its client can take some, unless what goes out uses up the connection.
bool prop_an_answer_goes_out_if_its_client_can_take_some(send_round h, uint64_t i) {
  if (!is_answer(h, i) || h.answers[i].unsent == 0 || h.answers[i].window == 0) return true;
  return goes_out(h, i) > 0 || is_connection_used(h);
}

-- What is made of an answer, and is no copy, goes out right after, all of it, whatever other answers the connection has and whatever is
-- made of them. What is no copy is part of the stored blob, which stays in memory until it is sent. So no blob is kept in memory because
-- a client does not take the piece that was made of it.
bool prop_what_is_not_copied_goes_out_at_once(send_round h, uint64_t i) {
  if (!is_answer(h, i) || !is_asked(h, i) || is_copied(h, i)) return true;
  return goes_out(h, i) == made(h, i);
}

-- An answer is asked for more only if its client can take some, and is offered no more than that.
bool prop_an_answer_is_offered_what_its_client_can_take(send_round h, uint64_t i) {
  if (!is_answer(h, i) || !is_asked(h, i)) return true;
  return h.answers[i].unsent == 0 && offered(h, i) > 0 && offered(h, i) <= h.answers[i].window;
}

-- An answer that is made step by step, and whose client can take more, is asked for it, unless the answers have as many bytes already as
-- the client can be sent on the connection. So a client that takes what it is sent gets more.
bool prop_an_answer_goes_on_if_its_client_can_take_more(send_round h, uint64_t i) {
  if (!is_answer(h, i) || !h.answers[i].is_made || h.answers[i].unsent > 0 || h.answers[i].window == 0) return true;
  return is_asked(h, i) || is_used_up(h);
}

/-! ## How much room a call asks for -/

-- A call that holds at most 65535 bytes asks for none, and a larger one for all that it holds.
bool prop_a_small_call_needs_no_room(uint64_t bytes) {
  return room_needed(bytes) == (bytes <= 65535 ? 0 : bytes);
}

-- A call with one message has room for that and for an answer that is no longer. No message has more than 4 MiB.
bool prop_a_call_with_one_message_has_room_for_its_answer(uint64_t message, uint64_t answer) {
  if (message > 4194304 || answer > message) return true;
  return room_for_unary(message) >= message + answer;
}

-- The next two say what the answer with a result needs, for any number of trees: room for the result and for the largest of its trees, as
-- they are read one after the other. No blob has more than `most` bytes, which is at most 2^32.
--
-- 1. Without a tree, it needs what the result alone does.
bool prop_a_result_without_trees_needs_room_for_itself(uint64_t most, uint64_t size) {
  tree_sizes none = {};
  return room_for_result(most, size, none) == room_needed(size);
}

-- 2. With one more tree, it needs what it did before, or what the result and that tree do, if that is more. A tree of more than `most`
-- bytes is not there, and so needs nothing.
bool prop_a_result_needs_room_for_each_of_its_trees(uint64_t most, uint64_t size, tree_sizes trees, uint64_t tree) {
  if (most > 4294967296 || size > 4294967296) return true;
  uint64_t before = room_for_result(most, size, trees);
  uint64_t after = room_for_result(most, size, with_tree(trees, tree));
  if (tree > most) return after == before;
  uint64_t alone = room_needed(size + tree);
  return after == (alone > before ? alone : before);
}

/-! ## The name of an upload -/

-- The name of an upload is found in its first message if that begins with it, as encoders write it, as soon as all of it is there, and is
-- awaited until then. It has `length` bytes, before which come a tag and the length, in one byte or two with the lower half first. Of bytes
-- that are not there yet, something else may be said, `any`.
--
-- Not covered: a name of 16384 bytes or more, which none of a blob has.
bool prop_the_name_of_an_upload_is_found(uint64_t size, uint64_t length, uint8_t any) {
  if (length >= 16384) return true;
  uint64_t start = length < 128 ? 2 : 3;
  uint8_t tag = size > 0 ? 10 : any;
  uint8_t one = size <= 1 ? any : length < 128 ? (uint8_t)length : (uint8_t)(length % 128 + 128);
  uint8_t two = size <= 2 || length < 128 ? any : (uint8_t)(length / 128);
  if (size < start + length) return is_name_awaited(size, tag, one, two);
  return is_name_at(size, tag, one, two, start, start + length);
}

-- A message that begins with something else has none: then the upload is refused, and not awaited.
bool prop_a_message_without_a_name_is_not_awaited(uint64_t size, uint8_t tag, uint8_t one, uint8_t two) {
  return size == 0 || tag == 10 || has_no_name(size, tag, one, two);
}
