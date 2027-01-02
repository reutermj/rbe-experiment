module

public import CStyle
public import impl.ActionCache
public import impl.Shards
public import impl.Storage

/-! What is proved of how much memory a call takes for what it fetches from shards. A server with `--shards` stores nothing, so all that it
answers with comes over a connection, and is its own until it is sent. `spec.claims.Room` says who gets room, and here is that a call
fetches no more than it has room for.

- A `Read` has room for the size in the blob's name, `Shards.most`, and no more is taken from a shard, whatever that sends.
- `GetActionResult` does not know how large the result is, nor which trees it refers to, which are read to see whether all their files are
  there. So `ActionCache.getWithin` begins with the 64 KiB that each call has anyway. Where that is too little, it gives up what it has,
  and begins again with room for what it needs.
- `Execute` looks for a cached result first, and takes the same turns for that. The action runs if there is no such result, or no room.

Here a shard is anything that gives some bytes for a blob or a result, or none: also more bytes than the blob's name says. What it has does
not change while a call is answered. In the server it may, and then the call may ask again, each time that it needs more than it has.

Not covered:

- The memory of the connections to shards, and what the server makes of a result or a tree while it reads it, such as its digests. What
  comes is put in memory that grows with it, which may be twice as much for a moment. Nor the copies that are made while an answer is
  encoded: for `Execute` there may be three of the result for a moment.
- What else `Execute` reads: the `Action`, which it has before it asks for room and keeps, and the inputs. `spec.claims.Room` says so, too.

Not proved, and only tested, by `//impl:shards_test`: that `impl.Shards` reads how long an answer is before it takes any of it, and closes
the connection if `Shards.fits` says that it is too long. That `impl.Cache` carries out the turns that `Room.begin`, `Room.asked` and
`Room.worked` say, on threads, and gives `getWithin` the functions which ask shards. That it gives back the room that a call has before the
call asks again, and once its answer is sent, and that `Execute` gives it back before the action runs. That a call which waits for room is
told that it gets none once its client has left is tested, too, for `GetActionResult` by `//impl:room_test`.

Neither proved nor tested: that a tree is free again before the next one is fetched. `ActionCache.hasTree` does not use it any more once it
has the digests of its files. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

namespace Fetched

/-! ## What the properties ask of the Lean code -/

/-- What shards have: the result of the action that is asked for, if any, and blobs. -/
structure OnShards where
  result : Option ByteArray
  blob : Digest → Option ByteArray

abbrev on_shards := OnShards

/-- What a shard sends for a blob. -/
abbrev sent_bytes := ByteArray

/-- What a call holds: how many bytes of a result, and the most bytes that it had at once so far. -/
structure Held where
  result : Nat := 0
  most : Nat := 0

/-- What a shard has, if that is at most `most` bytes, as `Shards.getWithin` gives it. Else how many bytes it has. -/
def answer (most : Nat) : Option ByteArray → Except Nat (Option ByteArray)
  | none => .ok none
  | some data => if Shards.fits most data.size then .ok (some data) else .error data.size

/-- Fetches the result. The call keeps it until it is answered. -/
def result? (s : OnShards) (most : Nat) : StateM Held (Except Nat (Option ByteArray)) :=
  modifyGet fun held => match answer most s.result with
    | .ok (some data) => (.ok (some data), { result := data.size, most := max held.most data.size })
    | other => (other, held)

/-- Fetches a blob, next to the result. One that is longer than its name says counts as not there: the server answers `UNAVAILABLE` then.
-/
def blob? (s : OnShards) (d : Digest) : StateM Held (Option ByteArray) :=
  modifyGet fun held =>
    if d = Store.emptyDigest then (some .empty, held)
    else match answer (Shards.most (blobKey d)) (s.blob d) with
      | .ok (some data) => (some data, { held with most := max held.most (held.result + data.size) })
      | _ => (none, held)

/-- Whether some blobs are there, for which none is fetched. -/
def hasAll (s : OnShards) (digests : Array Digest) : StateM Held Bool :=
  return digests.all fun d => d = Store.emptyDigest || (s.blob d).isSome

/-- What a call for the result does that has room for so many bytes. -/
def call (s : OnShards) (room : Nat) : Except Nat (rpc_code × ByteArray) × Held :=
  (ActionCache.getWithin (blob? s) (hasAll s) (result? s) room).run {}

/-- Whether the call has at most so many bytes at once. Whether it gives up and asks for room, and whether that is for more than so many. -/
def holds_at_most (s : on_shards) (room bytes : UInt64) : Bool := (call s room.toNat).2.most ≤ bytes.toNat
def asks_for_room (s : on_shards) (room : UInt64) : Bool := !(call s room.toNat).1.toBool
def asks_for_more_than (s : on_shards) (room bytes : UInt64) : Bool := match (call s room.toNat).1 with
  | .error need => need > bytes.toNat
  | .ok _ => false

/-- Whether what shards have for the action is longer than so many bytes. Whether a call that gives up asks for room for as many bytes as
that has, and whether for what `Room.forResult` says of it and the trees that it refers to. -/
def is_result_longer_than (s : on_shards) (bytes : UInt64) : Bool := s.result.any (·.size > bytes.toNat)
def asks_for_the_result (s : on_shards) (room : UInt64) : Bool := match (call s room.toNat).1, s.result with
  | .error need, some result => need == result.size
  | _, _ => false
def asks_for_the_result_and_a_tree (s : on_shards) (room : UInt64) : Bool := match (call s room.toNat).1, ActionCache.find s.result with
  | .error need, some (result, blobs) =>
    need == Room.forResult MAX_CAS_BLOB_SIZE_BYTES.toNatClampNeg result.size (blobs.trees.toList.map (·.size_bytes.toNatClampNeg))
  | _, _ => false

/-- What a call does in turn, if nobody leaves and it gets all the room that it asks for: first it begins with what each call has. -/
def turn (s : OnShards) : Nat → Room.Turn (rpc_code × ByteArray)
  | 0 => Room.begin false Room.firstWindow
  | n + 1 => match turn s n with
    | .ask size => Room.asked size true
    | .work size => Room.worked false (call s size).1
    | other => other

/-- Whether the call works with more than so many bytes in turn `n`, counted from 0. Whether it asks for room in turn `n`, and works in the
next one with no more than that. -/
def works_with_more_than (s : on_shards) (n bytes : UInt64) : Bool := match turn s n.toNat with
  | .work size => size > bytes.toNat
  | _ => false
def asks_for_what_it_works_with_next (s : on_shards) (n : UInt64) : Bool := match turn s n.toNat, turn s (n.toNat + 1) with
  | .ask size, .work used => used ≤ size
  | _, _ => false

/-- What a call does that asked for so many bytes and gets none. What it does if it needs so many bytes, and its client has left. Whether
that is the end of it. -/
abbrev turn_of_a_call := Room.Turn (rpc_code × ByteArray)
def turn_without_room (size : UInt64) : turn_of_a_call := Room.asked size.toNat false
def turn_once_left (size : UInt64) : turn_of_a_call := Room.worked true (.error size.toNat)
def is_the_end (t : turn_of_a_call) : Bool := t matches .answer _ | .refused | .left

/-- Whether the call is answered with its sixth turn at the latest, and how often it has asked for room by then. -/
def is_answered (s : on_shards) : Bool := turn s 5 matches .answer _
def times_asked (s : on_shards) : UInt64 := ((List.range 6).countP fun n => turn s n matches .ask _).toUInt64

/-- Whether the answer is what `ActionCache.get` says with no limit, which `GetActionResult_is_the_models` in `spec.claims.Claims` is
about. -/
def is_usual_answer (s : on_shards) (room : UInt64) : Bool := match (call s room.toNat).1 with
  | .ok said => said == ((ActionCache.get (blob? s) (hasAll s) (ActionCache.find s.result)).run {}).1
  | .error _ => false

/-- What `GetActionResult` gives for the action, if it gives a result. Whether `Execute` answers with that once its turns are over, or has
the action run if it is none. Whether the action runs after such a turn, if that is the last. -/
def given (s : OnShards) : Option ByteArray := match (ActionCache.get (blob? s) (hasAll s) (ActionCache.find s.result)).run {} with
  | ((code, result), _) => if code = RPC_OK then some result else none
def is_answered_as_given (s : on_shards) : Bool := ActionCache.cached (turn s 5) == given s
def is_run_after (t : turn_of_a_call) : Bool := (ActionCache.cached t).isNone

/-- Whether these bytes are taken from a shard that sends them for a blob. Whether they are so many, or more. -/
def is_taken (d : Digest) (sent : sent_bytes) : Bool := match answer (Shards.most (blobKey d)) (some sent) with
  | .ok (some data) => data == sent
  | _ => false
def are (sent : sent_bytes) (n : UInt64) : Bool := sent.size == n.toNat
def are_more_than (sent : sent_bytes) (n : UInt64) : Bool := sent.size > n.toNat

/-- What each call may have without asking. -/
def FIRST_ROOM : UInt64 := 65535

end Fetched

open Fetched

/-! ## Blobs -/

-- What is taken from a shard for a blob is no longer than the blob's name says, whatever the shard sends.
--
-- Why: that is how much room a `Read` has.
bool prop_what_is_taken_for_a_blob_is_no_longer_than_its_name_says(Digest d, sent_bytes sent) {
  return !is_taken(d, sent) || !are_more_than(sent, d.size_bytes < 0 ? 0 : (uint64_t)d.size_bytes);
}

-- What has the size in the blob's name is taken, up to the largest blob that there can be.
bool prop_a_blob_of_the_size_in_its_name_is_taken(Digest d, sent_bytes sent) {
  if (d.size_bytes < 0 || d.size_bytes > MAX_CAS_BLOB_SIZE_BYTES || !are(sent, (uint64_t)d.size_bytes)) return true;
  return is_taken(d, sent);
}

/-! ## Results -/

-- A call for a result never has more bytes at once, of the result and a tree, than it has room for, or than each call has anyway.
--
-- Why: a client must not be able to take all of the server's memory, and a result is small where the trees that it refers to are not.
bool prop_a_call_for_a_result_stays_in_its_room(on_shards s, uint64_t room) {
  return holds_at_most(s, room, room > FIRST_ROOM ? room : FIRST_ROOM);
}

-- A call that gives up what it has asks for more room than it had.
bool prop_a_call_that_gives_up_asks_for_more_room(on_shards s, uint64_t room) {
  return !asks_for_room(s, room) || asks_for_more_than(s, room, room);
}

-- A call that gives up asks for as many bytes as the result has, if those are more than its room. Else for the result and its largest tree.
--
-- Why: a call that asks for more than there is, is refused for good.
bool prop_a_call_that_gives_up_asks_for_what_it_needs(on_shards s, uint64_t room) {
  if (!asks_for_room(s, room)) return true;
  if (is_result_longer_than(s, room)) return asks_for_the_result(s, room);
  return asks_for_the_result_and_a_tree(s, room);
}

-- A call never works with more bytes than it asked for just before, or than each call has anyway.
--
-- Why: otherwise a call could take memory that nobody has counted.
bool prop_a_call_works_with_no_more_than_it_asked_for(on_shards s, uint64_t n) {
  if (!works_with_more_than(s, n, FIRST_ROOM)) return true;
  return n > 0 && asks_for_what_it_works_with_next(s, n - 1);
}

-- A call that gets no room ends.
bool prop_a_call_that_gets_no_room_ends(uint64_t size) {
  return is_the_end(turn_without_room(size));
}

-- A call that needs more room ends if its client has left.
--
-- Why: it would have others wait for an answer that nobody takes.
bool prop_a_call_whose_client_has_left_ends(uint64_t size) {
  return is_the_end(turn_once_left(size));
}

-- A call is answered, and asks for room twice at most before: for the result, and for that with its largest tree.
--
-- Why: each time it waits behind all others.
bool prop_a_call_for_a_result_asks_for_room_twice_at_most(on_shards s) {
  return is_answered(s) && times_asked(s) <= 2;
}

-- A call that does not give up is answered as it would be without any limit.
bool prop_the_answer_does_not_depend_on_the_room(on_shards s, uint64_t room) {
  return asks_for_room(s, room) || is_usual_answer(s, room);
}

/-! ## `Execute` -/

-- With the room that it asks for, `Execute` answers with the cached result if `GetActionResult` would give one, and with the same one. If
-- that would give none, the action runs.
bool prop_Execute_answers_with_what_GetActionResult_gives(on_shards s) {
  return is_answered_as_given(s);
}

-- The action runs if the call gets no room to look for a cached result.
--
-- Why: our choice. The client asked for a run, and a result for which there is never enough room would fail its build for good. Buildfarm
-- does so when it cannot look (`checkCacheFutureCancellable` in
-- src/main/java/build/buildfarm/shard/instance/ServerInstance.java, at 445bfb7). Buildbarn's `Execute` never looks for a cached result
-- (`InMemoryBuildQueue.Execute` in pkg/scheduler/in_memory_build_queue.go).
--
-- `prop_Execute_uses_the_cache` forbids that an action runs whose result is cached, for a server that has no limit on memory.
bool prop_Execute_runs_an_action_without_room_for_its_result(uint64_t size) {
  return is_run_after(turn_without_room(size));
}
