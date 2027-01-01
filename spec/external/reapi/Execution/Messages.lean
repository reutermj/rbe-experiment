module

public import CStyle
public import spec.external.reapi.Action
public import spec.external.reapi.ActionResult

/-! # Messages of Execute

What a client sends to have an action run, what it gets back, and what comes of the command in between. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

-- Asks for an action to be run, or for its result if that is cached already.
--
-- Left out: the instance name and the digest function, as a server here has one of each. Both policies, which a server may ignore. And
-- which outputs a client wants in the message itself, which is "A hint to the server" alone.
typedef struct {
  Digest action_digest;
  bool skip_cache_lookup; -- run it even if its result is cached
} ExecuteRequest;

-- The answer, once the action is done.
--
-- Left out: `message`, which is for people, and `server_logs`. And the `Operation` that REAPI has the answer in.
typedef lean struct {
  ActionResult result;
  bool cached_result; -- whether the result is from the cache
  rpc_code status;    -- `OK` if the command ended by itself, whatever its exit code. Otherwise why it did not
  bool has_missing;   -- whether `status` names a blob that the action needs and the server does not have
  Digest missing;     -- that blob. REAPI has it in a `PreconditionFailure`, which may name more than one
} ExecuteResponse;

-- What comes of a command if it runs. It is no message. REAPI says what goes into a command and what it leaves, but not what it does, so a
-- rule about `Execute` takes any outcome.
typedef lean struct {
  rpc_code status;     -- `OK` if the command ended by itself. Otherwise why it did not, such as `DEADLINE_EXCEEDED`
  int32_t exit_code;   -- if it ended by itself. It is also in `result.rest`, for the client, and assumed to be the same there
  ActionResult result; -- what it left
} execution_outcome;
