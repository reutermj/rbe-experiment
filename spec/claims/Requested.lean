module

public import CStyle
public import impl.Requested
public import spec.external.bazel.Execution

/-! What is proved of how `Execute` reads the action that a client names, and the command that the action names: `impl.Requested`. A client
may store a blob as large as the server takes and name it as either, so a message that is too large is refused before it is read.

Not proved:

- That `impl.Execution` reads both with these functions, and answers with the refusal that they give: it reads from memory or from shards,
  and a worker from the server. `impl.ExecutionTest` has an action and a command with the largest size and with a byte more.
- That a blob has as many bytes as its digest says: the storage sees to that when a blob comes.

Not covered: the other messages that are read for an action.

- A cached result and its `Tree`s have room, by `spec.claims.Room`.
- The server reads the command once more, and some directories, for the key of a test's tools. `spec.claims.Affinity` has the limits.
- A `Directory` among the inputs has no limit of its own. The worker reads one after the other, and each may be as large as a blob. What is
  in them has a limit together, as `spec.claims.Inputs` says, but one counts only once it is read and decoded. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

-- The two messages.
enum message_kind { ACTION_MESSAGE, COMMAND_MESSAGE };

/-- What the storage has for a digest, if anything. -/
abbrev stored_messages := Digest → Option ByteArray

/-- What came of reading a message: the message, or the answer that refuses the action, and the digests that were looked up. -/
structure message_read where
  answer : Except Messages.Executed ByteArray
  looked_up : List Digest

namespace Requested

/-! ## What the properties ask of the Lean code -/

/-- Looks a digest up, and writes that down. -/
def look (s : stored_messages) (d : Digest) : StateM (List Digest) (Option ByteArray) := fun seen => (s d, seen ++ [d])

/-- What the server does to read a message of this kind. -/
def read (kind : message_kind) (s : stored_messages) (d : Digest) : message_read :=
  let (answer, looked_up) := Id.run <|
    (if kind == ACTION_MESSAGE then Execution.readAction (look s) d else Execution.readCommand (look s) d).run []
  { answer, looked_up }

/-- Whether a digest was looked up. -/
def was_looked_up (r : message_read) (d : Digest) : Bool := r.looked_up.contains d

/-- Whether a message is stored, and whether it was read, as it is stored. -/
def is_stored (s : stored_messages) (d : Digest) : Bool := (s d).isSome
def gives_what_is_stored (r : message_read) (s : stored_messages) (d : Digest) : Bool := r.answer.toOption.any (s d == some ·)

/-- Whether the action is refused with a status, without a result. Whether the refusal names no missing blob, or this one alone. -/
def is_refused_with (r : message_read) (status : rpc_code) : Bool := match r.answer with
  | .ok _ => false
  | .error e => e.status == status && e.result.isEmpty && !e.cached
def names_no_missing_blob (r : message_read) : Bool := match r.answer with
  | .ok _ => true
  | .error e => e.missing.isEmpty
def names_as_missing_only (r : message_read) (d : Digest) : Bool := match r.answer with
  | .ok _ => false
  | .error e => e.missing == #[d]

/-- Examples: nothing is stored, or the same few bytes for each digest. A digest that says this size. -/
def nothing_stored : stored_messages := fun _ => none
def same_for_all : stored_messages := fun _ => some (ByteArray.mk #[1, 2, 3])
def digest_of_size (size : Int64) : Digest := { (default : Digest) with size_bytes := size }

-- Whether a digest says that its message is larger than one of this kind may be: 16 KiB for an action, and 16 MiB for a command. No blob
-- has a size below 0.
bool is_too_large(enum message_kind kind, Digest d) {
  int64_t most = kind == ACTION_MESSAGE ? 16384 : 16777216;
  return d.size_bytes < 0 || d.size_bytes > most;
}

end Requested

open Requested

/-! ## What is looked up -/

-- Nothing is looked up but the message, and only if it is not too large. `any` is any digest.
--
-- Why: our choice. What is read here is not counted as memory of the call, and many calls may name the largest blob that there is.
-- Buildbarn has a limit for each message, too, which whoever runs it sets: `spec.requirements.Execution` has it. We take less for an
-- action, as all that wait are in memory, and as it has little but its platform properties, which have 10,000 bytes at most. A command
-- has the paths of all outputs, and may be large. Both limits are exact, as the README tells users who is refused.
--
-- Not covered: how often it is looked up.
bool prop_only_a_message_within_its_limit_is_looked_up(enum message_kind kind, stored_messages s, Digest d, Digest any) {
  if (!was_looked_up(Requested.read(kind, s, d), any)) return true;
  return Digest.is_same(any, d) && !is_too_large(kind, any);
}

/-! ## A message that is too large -/

-- If a message is too large, the action is refused with `INVALID_ARGUMENT`, after which Bazel does not ask again. That names no missing
-- blob, whether the message is stored or not.
--
-- Why: Buildbarn answers so. The message would be as large the next time, and a client that is told that it is missing would upload it for
-- nothing.
bool prop_a_message_that_is_too_large_is_refused_for_good(enum message_kind kind, stored_messages s, Digest d) {
  if (!is_too_large(kind, d)) return true;
  message_read r = Requested.read(kind, s, d);
  return is_refused_with(r, RPC_INVALID_ARGUMENT) && !bazel_asks_again_after(RPC_INVALID_ARGUMENT) && names_no_missing_blob(r);
}

-- An action and a command with a byte more than they may have, which are stored.
bool witness_a_byte_too_many(void) {
  return is_refused_with(Requested.read(ACTION_MESSAGE, same_for_all, digest_of_size(16385)), RPC_INVALID_ARGUMENT)
      && is_refused_with(Requested.read(COMMAND_MESSAGE, same_for_all, digest_of_size(16777217)), RPC_INVALID_ARGUMENT);
}

/-! ## A message that is not too large -/

-- If a message is not too large and is stored, it is read as it is stored.
--
-- Why: an action that could run must not be refused.
bool prop_a_message_within_its_limit_is_read_if_it_is_stored(enum message_kind kind, stored_messages s, Digest d) {
  if (is_too_large(kind, d) || !is_stored(s, d)) return true;
  return gives_what_is_stored(Requested.read(kind, s, d), s, d);
}

-- If a message is not too large and is not stored, the action is refused with `FAILED_PRECONDITION`, and the message is named as missing,
-- and nothing else.
--
-- Why: Bazel uploads it then, and asks again. REAPI, Execute: "`FAILED_PRECONDITION`: One or more errors occurred in setting up the action
-- requested, such as a missing input or command".
bool prop_a_message_within_its_limit_is_named_if_it_is_missing(enum message_kind kind, stored_messages s, Digest d) {
  if (is_too_large(kind, d) || is_stored(s, d)) return true;
  message_read r = Requested.read(kind, s, d);
  return is_refused_with(r, RPC_FAILED_PRECONDITION) && names_as_missing_only(r, d);
}

-- An action and a command of the largest size, stored and not. They are looked up.
bool witness_the_largest_messages(void) {
  Digest action = digest_of_size(16384);
  Digest command = digest_of_size(16777216);
  if (!was_looked_up(Requested.read(ACTION_MESSAGE, same_for_all, action), action)) return false;
  return gives_what_is_stored(Requested.read(ACTION_MESSAGE, same_for_all, action), same_for_all, action)
      && gives_what_is_stored(Requested.read(COMMAND_MESSAGE, same_for_all, command), same_for_all, command)
      && names_as_missing_only(Requested.read(ACTION_MESSAGE, nothing_stored, action), action)
      && names_as_missing_only(Requested.read(COMMAND_MESSAGE, nothing_stored, command), command);
}
