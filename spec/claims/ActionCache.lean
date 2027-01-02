module

public import CStyle
public import impl.Shards
public import spec.claims.ActionCache.Model
public import spec.claims.Fetched
public import spec.claims.Inputs
public import spec.requirements.Uses

/-! What is proved of what the action cache answers: that it is what the model in `spec.model.service.ActionCache` answers, of which the
rules of REAPI, of Bazel and of our own are proved. The storage has results encoded, as they came, and blobs. `ActionCache.get` and
`ActionCache.update` in `impl.ActionCache` are given what it has, and say what to answer.

- `GetActionResult` gives the result of an action if it has one, and can find each blob that this refers to. It looks these up, which uses
  them, so that they are evicted later.
- `UpdateActionResult` stores a result, if it can be decoded and there is room.

`ActionCache.toModel` is what an encoded result is in the model, as far as the server decodes it: which blobs it refers to, and all of the
message.

Here the storage has some blobs, and that does not change while a call is answered. In the server it can: a blob may go after it was looked
up.

`ActionCache.getWithin` does what `get` does for a call that has room for some bytes and may ask for more. `Execute` looks for a cached
result with that, and `GetActionResult` if its answer needs room, or if there are shards. `spec.claims.Fetched` has what is proved of the
memory that such a call takes with shards, how often it asks for room then, and what `Execute` makes of a cached result.

Not proved:

- That `impl.Cache` gives these functions what the storage has for the action, and the blobs that it has; that it stores a result for the
  action that the request names; and that it sends back the result that it stored. It does so on threads.
  `//tests/e2e:bazel_9_cache_test` has Bazel store results, with files, trees and stdout, and get them again.
- What is answered if a lookup fails with an error, as when a shard cannot be reached. Here a lookup finds a blob, or does not.
  `//impl:shards_test` has shards that are gone.
- That `tree_of`, which the model leaves open, is what we decode. The properties about `GetActionResult` assume it.
- That a message is decoded if it is an `ActionResult` or a `Tree`, and that the blobs to which it refers are those that we decode. That has
  tests alone.

There is no example here of a result with files. Each lookup compares a digest with that of the empty blob, and Lean's kernel would have to
compute its SHA-256. The tests above have some. `//impl:shards_test` also has results that are not whole: with shards one whose file is
missing, and with shards and without them one whose tree is missing, or a file in it. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

/-- What the storage has for an action: an encoded result, or none. -/
abbrev stored_result := Option ByteArray

deriving instance DecidableEq for tree_files
deriving instance DecidableEq for ActionResult

namespace ActionCache

/-! ## What the properties ask of the Lean code -/

/-- What `GetActionResult` answers with what the storage has, and which blobs it looked up. Without shards it looks for several blobs one by
one, and with shards it asks for many at once. -/
def answer (s : stored_blobs) (result : stored_result) (with_shards : Bool) : (rpc_code × ByteArray) × List Digest :=
  let all (digests : Array Digest) := if with_shards then Shards.hasAll (found (Inputs.blob? s)) digests.toList
    else oneByOne (Inputs.blob? s) digests
  (get (recorded (Inputs.blob? s)) all (find result)).run []

/-- The status of the answer, whether it has this result, and whether a blob was looked up. -/
def status_of (s : stored_blobs) (result : stored_result) (with_shards : Bool) : rpc_code := (answer s result with_shards).1.1
def gives (s : stored_blobs) (result : stored_result) (with_shards : Bool) (expected : ActionResult) : Bool :=
  toModel (answer s result with_shards).1.2 == some expected
def is_looked_up (s : stored_blobs) (result : stored_result) (with_shards : Bool) (d : Digest) : Bool :=
  (answer s result with_shards).2.contains d

/-- What a call does that has room for so many bytes, as `answer` has it: it may say instead how many bytes it needs. A shard does not send
a result that is longer than the room, and says how long it is. -/
def answer_within (s : stored_blobs) (result : stored_result) (with_shards : Bool) (room : UInt64) :
    Except Nat (rpc_code × ByteArray) × List Digest :=
  let all (digests : Array Digest) := if with_shards then Shards.hasAll (found (Inputs.blob? s)) digests.toList
    else oneByOne (Inputs.blob? s) digests
  let result? (most : Nat) := return if with_shards then Fetched.answer most result else .ok result
  (getWithin (recorded (Inputs.blob? s)) all result? room.toNat).run []

/-- Whether such a call asks for more room than it has. Whether it answers as one without a limit, and has looked up the same blobs. -/
def asks_for_more_room (s : stored_blobs) (result : stored_result) (with_shards : Bool) (room : UInt64) : Bool :=
  match (answer_within s result with_shards room).1 with
  | .error need => need > room.toNat
  | .ok _ => false
def does_as_without_a_limit (s : stored_blobs) (result : stored_result) (with_shards : Bool) (room : UInt64) : Bool :=
  match answer_within s result with_shards room with
  | (.ok said, looked_up) => (said, looked_up) == answer s result with_shards
  | (.error _, _) => false

/-- Whether a call without shards asks for as much room as `Room.forResult` says that a result needs, with the trees that it refers to. -/
def asks_for_the_result_and_a_tree (s : stored_blobs) (result : stored_result) (room : UInt64) : Bool :=
  match (answer_within s result false room).1, find result with
  | .error need, some (data, blobs) =>
    need == Room.forResult MAX_CAS_BLOB_SIZE_BYTES.toNatClampNeg data.size (blobs.trees.toList.map (·.size_bytes.toNatClampNeg))
  | _, _ => false

/-- Some results of the model's, but for one action what the storage has: nothing, if that cannot be decoded. -/
def with_stored (others : action_map) (action : Digest) (result : stored_result) : action_map :=
  ⟨fun d => if d = action then result.bind toModel else others.find d⟩

/-- Whether the model says of every blob, as a tree, what the server decodes: `tree_of`, of which nothing else is known. And whether no blob
is too large to count its bytes, and no tree its files. -/
def are_trees_decoded_as_in_the_model (s : stored_blobs) : Bool := ((Store.emptyDigest, .empty) :: s).all fun (_, data) =>
  tree_of (toBlob data) == toTree data && data.size < 2 ^ 63 && (Messages.treeFiles data).all (·.size < 2 ^ 32)

/-- Whether a result has no more files and no more trees than a number of 32 bits can count. -/
def has_files_that_can_be_counted (result : stored_result) : Bool := (result.bind Messages.actionResultBlobs).all fun r =>
  r.files.size < 2 ^ 32 && r.trees.size < 2 ^ 32

/-- Whether a message can be decoded as a result. Which result is stored, in the model. -/
def can_be_decoded (message : encoded_message) : Bool := (toModel message).isSome
def result_stored (result : stored_result) : ActionResult := (result.bind toModel).getD default

/-- What `UpdateActionResult` answers for a message, if the storage has room for what it is given or has not. Whether it gives the storage
nothing, and whether only this message, once. -/
def status_of_update (message : encoded_message) (has_room : Bool) : rpc_code := ((update (recordedPut fun _ => has_room) message).run []).1
def stores_nothing (message : encoded_message) (has_room : Bool) : Bool := ((update (recordedPut fun _ => has_room) message).run []).2 == []
def stores_it_once (message : encoded_message) (has_room : Bool) : Bool :=
  ((update (recordedPut fun _ => has_room) message).run []).2 == [message]

/-- Whether two maps have the same for an action, which may be none, and whether two results are the same. -/
def has_same_for (a b : action_map) (action : Digest) : Bool := a.find action == b.find action
def is_same_result (a b : ActionResult) : Bool := a == b

/-- That a message is stored, and that none is. The request to store one for an action. -/
def stored (message : encoded_message) : stored_result := some message
def no_result : stored_result := none
def request_for (action : Digest) (message : encoded_message) : UpdateActionResultRequest :=
  { action_digest := action, action_result := result_stored (stored message) }

/-- For examples: no blobs, a result that says nothing, as of an action without files that ended with 0, and a message that is cut off after
its first byte. -/
def no_blobs : stored_blobs := []
def example_says_nothing : encoded_message := .empty
def example_cut_off : encoded_message := ⟨#[18]⟩

/-- Whether a digest is that of the empty blob. -/
def is_of_empty_blob (d : Digest) : Bool := d == Store.emptyDigest

end ActionCache

open ActionCache

/-! ## `GetActionResult` -/

-- The server answers with the status that the model does, and if there is a result, with the one that the model gives. `s` is the blobs
-- that are stored, `result` what is stored for the action, and `others` what is for other actions. `with_shards` is whether the server asks
-- shards for these, or has them itself.
--
-- Why: what REAPI, Bazel and we require of `GetActionResult` is proved of the model.
--
-- Not covered: blobs of 2^63 bytes, and results and trees with 2^32 files or trees. The server never has any: it stores no blob of more
-- than 1 GB, `MAX_CAS_BLOB_SIZE_BYTES`, and as each file has a hash of 64 digits, so many would take 256 GB in one message.
bool prop_GetActionResult_answers_as_the_models(stored_blobs s, stored_result result, bool with_shards, action_map others,
    GetActionResultRequest request) {
  if (!are_trees_decoded_as_in_the_model(s) || !has_files_that_can_be_counted(result)) return true;
  action_map ac = with_stored(others, request.action_digest, result);
  blob_map cas = Inputs.blobs_in_the_model(s);
  ActionResult given = {};
  rpc_code status = ActionCache.GetActionResult<&ac, &cas>(request, &given);
  if (status_of(s, result, with_shards) != status) return false;
  return status != RPC_OK || gives(s, result, with_shards, given);
}

-- If it gives a result, it has looked up each blob that the result refers to, but for the empty one, which is always there. `d` is any
-- digest.
--
-- Why: a lookup is a use, and what was used is evicted later. So Bazel can fetch what a result refers to for some time. REAPI asks for
-- that: see `spec.requirements.Uses`.
bool prop_GetActionResult_looks_up_all_that_its_result_refers_to(stored_blobs s, stored_result result, bool with_shards, Digest d) {
  if (!are_trees_decoded_as_in_the_model(s) || !has_files_that_can_be_counted(result)) return true;
  if (status_of(s, result, with_shards) != RPC_OK) return true;
  blob_map cas = Inputs.blobs_in_the_model(s);
  if (!ActionResult.refers_to<&cas>(result_stored(result), d)) return true;
  return is_of_empty_blob(d) || is_looked_up(s, result, with_shards, d);
}

-- A call that has room for so many bytes asks for more, or answers as it would without a limit, after it has looked up the same blobs.
--
-- Why: then the two properties above are about `Execute` too, and about a `GetActionResult` that waited for room.
bool prop_a_call_asks_for_more_room_or_does_as_without_a_limit(stored_blobs s, stored_result result, bool with_shards, uint64_t room) {
  return asks_for_more_room(s, result, with_shards, room) || does_as_without_a_limit(s, result, with_shards, room);
}

-- Without shards, a call that asks for more room asks for what the result and its largest tree need. So if it gets that, it does not ask
-- again. `spec.claims.Room` says how much that is.
--
-- Why: each time it waits behind all others, and a call that asks for more than there is, is refused for good.
--
-- Not covered: a call with shards, which does not know at first how long the result is. `spec.claims.Fetched` says what that asks for.
bool prop_a_call_without_shards_asks_for_what_it_needs(stored_blobs s, stored_result result, uint64_t room) {
  return !asks_for_more_room(s, result, false, room) || asks_for_the_result_and_a_tree(s, result, room);
}

/-! ## `UpdateActionResult` -/

-- A message that cannot be decoded is refused with `INVALID_ARGUMENT`, and nothing is stored.
--
-- Why: our choice. Nobody could tell which blobs such a result needs.
bool prop_a_result_that_cannot_be_decoded_is_refused(encoded_message message, bool has_room) {
  if (can_be_decoded(message)) return true;
  return status_of_update(message, has_room) == RPC_INVALID_ARGUMENT && stores_nothing(message, has_room);
}

-- A message that can be decoded is given to the storage once, as it came, whether there is room for it or not.
--
-- Why: a result has fields that the server does not look at, such as the exit code, and a client wants them back.
bool prop_a_result_that_can_be_decoded_is_stored_as_it_came(encoded_message message, bool has_room) {
  return !can_be_decoded(message) || stores_it_once(message, has_room);
}

-- If a message can be decoded, `UpdateActionResult` answers with `OK` if the storage has room for it, and with `RESOURCE_EXHAUSTED` if not.
--
-- Why: REAPI has that status for it: "There is insufficient storage space to add the entry to the cache." A client that is told `OK` may
-- count on the result.
bool prop_UpdateActionResult_is_RESOURCE_EXHAUSTED_only_without_room(encoded_message message, bool has_room) {
  if (!can_be_decoded(message)) return true;
  return status_of_update(message, has_room) == (has_room ? RPC_OK : RPC_RESOURCE_EXHAUSTED);
}

-- This is about the model alone. Once it is asked to store for an action what a message says, it has that for the action, and for all
-- others what it had, and it answers with that. `ac` is any results that were there before, and `other` any action, also this one.
--
-- Why: the server stores the message and sends it back. So the next `GetActionResult` starts from what the model has, as
-- `prop_GetActionResult_answers_as_the_models` asks.
bool prop_the_model_has_and_gives_back_what_a_message_says(action_map ac, Digest action, encoded_message message, Digest other) {
  if (!can_be_decoded(message)) return true;
  ActionResult answer = {};
  action_map after = ac;
  ActionCache.UpdateActionResult<&after>(request_for(action, message), &answer);
  if (!is_same_result(answer, result_stored(stored(message)))) return false;
  return has_same_for(after, with_stored(ac, action, stored(message)), other);
}

/-! ## Examples -/

-- They are no witnesses, as Lean's kernel does not decode messages. They are proved like the other properties.

-- The empty message can be decoded, and one that is cut off cannot.
bool prop_a_message_that_is_cut_off_cannot_be_decoded(void) {
  return can_be_decoded(example_says_nothing) && !can_be_decoded(example_cut_off);
}

-- A result that says nothing is given, with shards and without. If none is stored, or what is stored is cut off, the answer is `NOT_FOUND`.
bool prop_a_result_without_files_is_given(bool with_shards) {
  return status_of(no_blobs, stored(example_says_nothing), with_shards) == RPC_OK
      && status_of(no_blobs, stored(example_cut_off), with_shards) == RPC_NOT_FOUND
      && status_of(no_blobs, no_result, with_shards) == RPC_NOT_FOUND;
}
