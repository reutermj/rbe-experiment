module

public import CStyle
public import spec.model.service.ActionCache
public import spec.model.service.Cas.History

/-! REAPI's `Execute`, as its clients see it: the action is looked up in the action cache, or else run, and its result is cached. What
running a command does is not modelled, as nothing is known of it: its outcome is an argument.

A call is answered once, when it is done. REAPI lets a server send updates before that, and Bazel needs none: `executeRemotely` in
remote/GrpcRemoteExecutor.java. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

-- A blob holding a REAPI `Action`. Not `valid` if it holds none, or one we do not support: see `spec.requirements.Execution`.
-- `timeout_seconds` is rounded up, or down if it is below 0. Left out: `salt`, which only makes digests differ.
typedef lean struct {
  bool valid;
  Digest command_digest;
  Digest input_root_digest;
  bool has_timeout;
  int64_t timeout_seconds;
  bool do_not_cache;
} action_message;

-- A blob holding a REAPI `Command`. Not `valid` if it holds none, or one we do not support: see `spec.requirements.Execution`. What it says
-- is left out, as the model does not run it.
typedef struct {
  bool valid;
} command_message;

-- A blob holding a REAPI `Directory`: the digests of its files, and of the directories in it. Left out: names, symlinks, which files are
-- executable, and other properties of files.
typedef lean struct {
  bool valid;
  Digest files[];
  uint32_t n_files;
  Digest directories[];
  uint32_t n_directories;
} directory_message;

/-- What a blob says as an encoded `Action`. As with `tree_of`, nothing is known of this function, so there is no action that a witness
could show running. -/
opaque action_of (b : blob) : action_message

/-- The same for a `Command`. -/
opaque command_of (b : blob) : command_message

/-- And for a `Directory`. -/
opaque directory_of (b : blob) : directory_message

-- The most directories an action's inputs may have, each counted as often as it is referred to. The server keeps them in memory while it
-- sets the action up.
const uint32_t MAX_INPUT_DIRECTORIES = 100000;

-- The longest an action may run, in seconds.
const int64_t MAX_TIMEOUT_SECONDS = 3600;

/-- A copy of a result, its arrays included: a value in Lean, where C would copy each. -/
@[expose] def result_copy (r : ActionResult) : ActionResult := r

enum inputs_status { INPUTS_COMPLETE, INPUTS_MISSING, INPUTS_INVALID };

-- Whether all that is below a directory can be read: each directory is read, with those in it right after it, until one cannot be, or a
-- file is missing: that is `missing` then. `count` is how many directories were found by then, read or not. If those are too many, the
-- inputs are invalid.
enum inputs_status inputs_check<const blob_map *cas>(Digest root, Digest *missing,
    uint32_t *count) {
  -- The directories to read, the next one last.
  Digest stack[] = malloc(sizeof(Digest) * MAX_INPUT_DIRECTORIES);
  stack[0] = root;
  *count = 1;
  for (uint32_t i = 0; i < *count; i += 1) {
    uint32_t left = *count - i - 1;
    Digest at = stack[left];
    blob b = {};
    if (read_whole<cas>(at, &b) != RPC_OK) {
      *missing = at;
      return INPUTS_MISSING;
    }
    directory_message directory = directory_of(b);
    if (!directory.valid) return INPUTS_INVALID;
    for (uint32_t j = 0; j < directory.n_files; j += 1) {
      if (!cas_has<cas>(directory.files[j])) {
        *missing = directory.files[j];
        return INPUTS_MISSING;
      }
    }
    if (directory.n_directories > MAX_INPUT_DIRECTORIES - *count) {
      *count = MAX_INPUT_DIRECTORIES + 1;
      return INPUTS_INVALID;
    }
    for (uint32_t j = 0; j < directory.n_directories; j += 1) {
      stack[left + j] = directory.directories[directory.n_directories - 1 - j];
    }
    *count += directory.n_directories;
  }
  return INPUTS_COMPLETE;
}

-- Left out: the instance name and the digest function, where decoding refuses all but ours; both policies, which a server may ignore, and
-- this one does; and requests to put outputs into the message, as in `GetActionResultRequest`.
typedef struct {
  Digest action_digest;
  bool skip_cache_lookup;
} ExecuteRequest;

-- `status` is why the action did not finish. `missing` is set for an action that did not run for lack of a blob, which is
-- `RPC_FAILED_PRECONDITION`. Left out: `message`, which is for people, and `server_logs`, which we do not send.
typedef lean struct {
  ActionResult result;
  bool cached_result;
  rpc_code status;
  bool has_missing;
  Digest missing;
} ExecuteResponse;

-- What came of running a command: it ended by itself, with an exit code, or did not (`status`). The exit code is also in `result.rest`, for
-- the client, and is assumed to be the same there.
typedef lean struct {
  rpc_code status;
  int32_t exit_code;
  ActionResult result;
} execution_outcome;

ExecuteResponse execute_refused(rpc_code status) {
  ExecuteResponse response = { .status = status };
  return response;
}

ExecuteResponse execute_missing(Digest missing) {
  ExecuteResponse response = { .status = RPC_FAILED_PRECONDITION };
  response.has_missing = true;
  response.missing = missing;
  return response;
}

-- What comes before running an action. If it is to `run`, there is no answer yet.
ExecuteResponse execute_start<const action_map *ac, const blob_map *cas>(ExecuteRequest request,
    bool *run) {
  *run = false;
  blob b = {};
  if (read_whole<cas>(request.action_digest, &b) != RPC_OK) {
    return execute_missing(request.action_digest);
  }
  action_message action = action_of(b);
  if (!action.valid) return execute_refused(RPC_INVALID_ARGUMENT);
  if (action.has_timeout
      && (action.timeout_seconds < 0 || action.timeout_seconds > MAX_TIMEOUT_SECONDS)) {
    return execute_refused(RPC_INVALID_ARGUMENT);
  }
  if (!request.skip_cache_lookup && !action.do_not_cache) {
    GetActionResultRequest lookup = { .action_digest = request.action_digest };
    ExecuteResponse cached = { .cached_result = true };
    if (GetActionResult<ac, cas>(lookup, &cached.result) == RPC_OK) return cached;
  }
  blob c = {};
  if (read_whole<cas>(action.command_digest, &c) != RPC_OK) {
    return execute_missing(action.command_digest);
  }
  command_message command = command_of(c);
  if (!command.valid) return execute_refused(RPC_INVALID_ARGUMENT);
  Digest missing = {};
  uint32_t count = 0;
  enum inputs_status inputs = inputs_check<cas>(action.input_root_digest, &missing, &count);
  if (inputs == INPUTS_MISSING) return execute_missing(missing);
  if (inputs != INPUTS_COMPLETE) return execute_refused(RPC_INVALID_ARGUMENT);
  *run = true;
  return execute_refused(RPC_OK);
}

-- What comes after. Only what succeeded is cached, and only if it may be.
ExecuteResponse execute_finish<action_map *ac>(ExecuteRequest request, bool do_not_cache,
    const execution_outcome outcome) {
  ExecuteResponse response = { .status = outcome.status };
  if (outcome.status == RPC_OK && outcome.exit_code == 0 && !do_not_cache) {
    UpdateActionResultRequest update = { .action_digest = request.action_digest };
    update.action_result = result_copy(outcome.result);
    UpdateActionResult<ac>(update, &response.result);
    return response;
  }
  response.result = result_copy(outcome.result);
  return response;
}

-- `outcome` is what running the action gives, if it is run. `ran` says whether it was.
export ExecuteResponse Execute<action_map *ac, const blob_map *cas>(ExecuteRequest request,
    const execution_outcome outcome, bool *ran) {
  bool run = false;
  ExecuteResponse response = execute_start<ac, cas>(request, &run);
  *ran = run;
  if (!run) return response;
  blob b = {};
  read_whole<cas>(request.action_digest, &b);
  action_message action = action_of(b);
  return execute_finish<ac>(request, action.do_not_cache, outcome);
}

-- Nobody is told of an operation before it is done, so there is none to wait for.
export rpc_code WaitExecution(void) {
  return RPC_NOT_FOUND;
}
