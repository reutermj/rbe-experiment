module

public import CStyle
public import model.storage.Server.History
public import reapi.ActionCache

/-! What the calls do to what is stored, on one server with a limit on its memory: they answer as
those of `model.service` do, on a store that evicts what `server.Eviction` allows, and nothing goes
before what a call has just used. What the helpers mean is in `server.Uses.Helpers`.

REAPI on uses:

- FindMissingBlobs: "Servers SHOULD increase the lifetimes of the referenced blobs if necessary and
  applicable."
- GetActionResult: "The lifetimes of the referenced blobs SHOULD be increased if necessary and
  applicable."
- ContentAddressableStorage: "The lifetime of entries in the CAS is implementation specific, but it
  SHOULD be long enough to allow for newly-added and recently looked-up entries to be used in
  subsequent calls (e.g. to [Execute])."

We take these as a MUST, in the one form that names no time: nothing older outlives what a call
used. Each property about uses starts a group, makes the call, and then any one event, `later`. If
that evicts `used`, which the call used, then it evicts `other` too, which the call did not use.

How often the server starts groups is open, as in `server.Eviction`. Within a group, all uses count
the same. That the calls of `impl/` do what those here do is not proved. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

-- Whether a client can still read the blob, or the result is still there. This asks the store, and
-- is no use of it.
bool server_has<const blob_map *cas, const action_map *ac>(index_key key) {
  if (key.is_result) return action_map_has(*ac, key.digest);
  blob b = {};
  return read_whole<cas>(key.digest, &b) == RPC_OK;
}

-- The empty blob is always there, and nothing stores it.
bool is_empty_blob(index_key key) {
  return !key.is_result && digest_equal(key.digest, digest_of(empty_blob()));
}

/-! ## What is there -/

-- A blob or a result is there for clients if the index has it, after any history, and not
-- otherwise.
bool prop_clients_see_what_the_index_has(uint64_t limit, const server_event events[], uint64_t n,
    index_key key) {
  storage_index ix = index_new(limit);
  blob_map cas = cas_new();
  action_map ac = ac_new();
  server_run<&ix, &cas, &ac>(events, n);
  return server_has<&cas, &ac>(key) == (index_has(ix, key) || is_empty_blob(key));
}

-- What is stored never takes more memory than the limit, whatever calls clients make.
bool prop_calls_stay_within_the_limit(uint64_t limit, const server_event events[], uint64_t n) {
  storage_index ix = index_new(limit);
  blob_map cas = cas_new();
  action_map ac = ac_new();
  server_run<&ix, &cas, &ac>(events, n);
  return index_fits(ix, limit);
}

/-! ## Answers

Each call answers what the call of `model.service` does, with the same blobs and results. So what
`reapi/` and the rest of `server/` require of those holds here too, with one exception: what can
never fit is refused. `FindMissingBlobs`,
`Read` and `GetActionResult` only get to read what is stored, by their types. -/

-- Element `i` of the lists is any.
bool prop_FindMissingBlobs_answers_as_the_service(uint64_t limit, const server_event events[],
    uint64_t n, FindMissingBlobsRequest request, uint32_t i) {
  storage_index ix = index_new(limit);
  blob_map cas = cas_new();
  action_map ac = ac_new();
  server_run<&ix, &cas, &ac>(events, n);
  FindMissingBlobsResponse expected = FindMissingBlobs<&cas>(request);
  FindMissingBlobsResponse response = server_FindMissingBlobs<&ix, &cas>(request);
  if (response.n_missing_blob_digests != expected.n_missing_blob_digests) return false;
  return i >= response.n_missing_blob_digests
      || digest_equal(response.missing_blob_digests[i], expected.missing_blob_digests[i]);
}

bool prop_Read_answers_as_the_service(uint64_t limit, const server_event events[], uint64_t n,
    ReadRequest request) {
  storage_index ix = index_new(limit);
  blob_map cas = cas_new();
  action_map ac = ac_new();
  server_run<&ix, &cas, &ac>(events, n);
  ReadResponse expected = {};
  rpc_code expected_status = Read<&cas>(request, &expected);
  ReadResponse response = {};
  rpc_code status = server_Read<&ix, &cas>(request, &response);
  return status == expected_status && blob_equal(response.data, expected.data);
}

-- Whether something of `size` bytes can be stored at all: with nothing else there. If it can, then
-- it is, whatever has to go for it.
bool can_fit(uint64_t limit, uint64_t size) {
  return limit >= ENTRY_OVERHEAD && size <= limit - ENTRY_OVERHEAD;
}

-- An upload of a blob that is there stores nothing, so that always fits.
bool prop_Write_answers_as_the_service_if_it_fits(uint64_t limit, const server_event events[],
    uint64_t n, const WriteRequest requests[], uint32_t n_requests) {
  storage_index ix = index_new(limit);
  blob_map cas = cas_new();
  action_map ac = ac_new();
  server_run<&ix, &cas, &ac>(events, n);
  Digest d = requests[0].resource;
  bool fits = server_has<&cas, &ac>(blob_key(d)) || can_fit(limit, (uint64_t)d.size_bytes);
  blob_map service = cas;
  WriteResponse expected = {};
  rpc_code expected_status = Write<&service>(requests, n_requests, &expected);

  WriteResponse response = {};
  rpc_code status = server_Write<&ix, &cas, &ac>(requests, n_requests, &response);
  if (expected_status == RPC_OK && !fits) return status == RPC_RESOURCE_EXHAUSTED;
  return status == expected_status && response.committed_size == expected.committed_size;
}

-- `i` is as in `results_agree_at`.
bool prop_GetActionResult_answers_as_the_service(uint64_t limit, const server_event events[],
    uint64_t n, GetActionResultRequest request, uint32_t i) {
  storage_index ix = index_new(limit);
  blob_map cas = cas_new();
  action_map ac = ac_new();
  server_run<&ix, &cas, &ac>(events, n);
  ActionResult expected = {};
  rpc_code expected_status = GetActionResult<&ac, &cas>(request, &expected);
  ActionResult result = {};
  rpc_code status = server_GetActionResult<&ix, &cas, &ac>(request, &result);
  return status == expected_status && results_agree_at(result, expected, i);
}

-- `size` is that of the result, and `i` as in `results_agree_at`.
bool prop_UpdateActionResult_answers_as_the_service_if_it_fits(uint64_t limit,
    const server_event events[], uint64_t n, UpdateActionResultRequest request, uint64_t size,
    uint32_t i) {
  storage_index ix = index_new(limit);
  blob_map cas = cas_new();
  action_map ac = ac_new();
  server_run<&ix, &cas, &ac>(events, n);
  action_map service = ac;
  ActionResult expected = {};
  rpc_code expected_status = UpdateActionResult<&service>(request, &expected);

  ActionResult result = {};
  rpc_code status = server_UpdateActionResult<&ix, &cas, &ac>(request, size, &result);
  if (!can_fit(limit, size)) return status == RPC_RESOURCE_EXHAUSTED;
  return status == expected_status && results_agree_at(result, expected, i);
}

/-! ## What is stored

An upload leaves what that of `model.service` does, except that others may be evicted for it. -/

-- Whether two servers have the same for a key: the same bytes, or results that `results_agree_at`.
bool same_stored<const blob_map *cas, const action_map *ac, const blob_map *cas2,
    const action_map *ac2>(index_key key, uint32_t i) {
  if (server_has<cas, ac>(key) != server_has<cas2, ac2>(key)) return false;
  if (key.is_result) {
    return results_agree_at(action_map_get(*ac, key.digest), action_map_get(*ac2, key.digest), i);
  }
  blob a = {};
  read_whole<cas>(key.digest, &a);
  blob b = {};
  read_whole<cas2>(key.digest, &b);
  return blob_equal(a, b);
}

-- `key` is any, and `i` as in `results_agree_at`. A new blob is there afterwards, and the index has
-- its size. If the upload fails, or the blob was there, then all stays as it was.
bool prop_Write_stores_as_the_service(uint64_t limit, const server_event events[], uint64_t n,
    const WriteRequest requests[], uint32_t n_requests, index_key key, uint32_t i) {
  storage_index ix = index_new(limit);
  blob_map cas = cas_new();
  action_map ac = ac_new();
  server_run<&ix, &cas, &ac>(events, n);
  index_key stored = blob_key(requests[0].resource);
  bool there = server_has<&cas, &ac>(stored);
  blob_map service = cas;
  WriteResponse expected = {};
  Write<&service>(requests, n_requests, &expected);

  blob_map cas_before = cas;
  action_map ac_before = ac;
  WriteResponse response = {};
  rpc_code status = server_Write<&ix, &cas, &ac>(requests, n_requests, &response);
  if (status != RPC_OK || there) {
    return same_stored<&cas, &ac, &cas_before, &ac_before>(key, i);
  }
  if (index_key_equal(key, stored)
      && index_size(ix, key) != (uint64_t)key.digest.size_bytes + ENTRY_OVERHEAD) return false;
  if (!server_has<&cas, &ac>(key)) return !index_key_equal(key, stored);
  return same_stored<&cas, &ac, &service, &ac_before>(key, i);
}

-- The same for results: one that is stored again replaces the one before.
bool prop_UpdateActionResult_stores_as_the_service(uint64_t limit, const server_event events[],
    uint64_t n, UpdateActionResultRequest request, uint64_t size, index_key key, uint32_t i) {
  storage_index ix = index_new(limit);
  blob_map cas = cas_new();
  action_map ac = ac_new();
  server_run<&ix, &cas, &ac>(events, n);
  index_key stored = result_key(request.action_digest);
  action_map service = ac;
  ActionResult expected = {};
  UpdateActionResult<&service>(request, &expected);

  blob_map cas_before = cas;
  action_map ac_before = ac;
  ActionResult result = {};
  rpc_code status = server_UpdateActionResult<&ix, &cas, &ac>(request, size, &result);
  if (status != RPC_OK) return same_stored<&cas, &ac, &cas_before, &ac_before>(key, i);
  if (index_key_equal(key, stored) && index_size(ix, key) != size + ENTRY_OVERHEAD) return false;
  if (!server_has<&cas, &ac>(key)) return !index_key_equal(key, stored);
  return same_stored<&cas, &ac, &cas_before, &service>(key, i);
}

-- Nothing is evicted but for an upload that does not fit next to it. What an uploaded result
-- replaces does not count. `key` is any.
bool prop_only_uploads_without_room_evict(uint64_t limit, const server_event events[], uint64_t n,
    server_event event, index_key key) {
  storage_index ix = index_new(limit);
  blob_map cas = cas_new();
  action_map ac = ac_new();
  server_run<&ix, &cas, &ac>(events, n);
  if (!server_has<&cas, &ac>(key)) return true;
  uint64_t bytes = index_bytes(ix);
  uint64_t size = 0;
  if (event.kind == SERVER_WRITE) {
    size = (uint64_t)event.writes[0].resource.size_bytes;
  } else if (event.kind == SERVER_UPDATE_RESULT) {
    bytes -= index_size(ix, result_key(event.update_result.action_digest));
    size = event.result_size;
  }
  server_apply<&ix, &cas, &ac>(event);
  if (server_has<&cas, &ac>(key)) return true;
  return (event.kind == SERVER_WRITE || event.kind == SERVER_UPDATE_RESULT)
      && !can_fit(limit - bytes, size);
}

/-! ## What counts as a use -/

-- Whether `other` goes before `used` if `later` evicts either. An upload of `other` itself stores
-- it anew, so that says nothing.
bool goes_first(storage_index ix, blob_map cas, action_map ac, index_key other, index_key used,
    server_event later) {
  if (!server_has<&cas, &ac>(used) || !server_has<&cas, &ac>(other)) return true;
  if (is_empty_blob(other)) return true;
  if (later.kind == SERVER_UPDATE_RESULT
      && index_key_equal(other, result_key(later.update_result.action_digest))) return true;
  server_apply<&ix, &cas, &ac>(later);
  return server_has<&cas, &ac>(used) || !server_has<&cas, &ac>(other);
}

-- What `FindMissingBlobs` does not list as missing, the client does not upload.
bool prop_FindMissingBlobs_uses_what_is_there(uint64_t limit, const server_event events[],
    uint64_t n, FindMissingBlobsRequest request, server_event later, Digest d, index_key other) {
  if (n == 0xffffffffffffffff) return true; -- no room for one more group
  storage_index ix = index_new(limit);
  blob_map cas = cas_new();
  action_map ac = ac_new();
  server_run<&ix, &cas, &ac>(events, n);
  index_start_group<&ix>();
  server_FindMissingBlobs<&ix, &cas>(request);
  if (!digests_contain(request.blob_digests, request.n_blob_digests, d)) return true;
  if (!other.is_result
      && digests_contain(request.blob_digests, request.n_blob_digests, other.digest)) return true;
  return goes_first(ix, cas, ac, other, blob_key(d), later);
}

-- A client may read a blob in parts, or again.
bool prop_Read_uses_the_blob(uint64_t limit, const server_event events[], uint64_t n,
    ReadRequest request, server_event later, index_key other) {
  if (n == 0xffffffffffffffff) return true; -- no room for one more group
  storage_index ix = index_new(limit);
  blob_map cas = cas_new();
  action_map ac = ac_new();
  server_run<&ix, &cas, &ac>(events, n);
  index_start_group<&ix>();
  ReadResponse response = {};
  if (server_Read<&ix, &cas>(request, &response) != RPC_OK) return true;
  if (index_key_equal(other, blob_key(request.resource))) return true;
  return goes_first(ix, cas, ac, other, blob_key(request.resource), later);
}

-- This is so whether the blob was there already or not.
bool prop_Write_uses_the_blob(uint64_t limit, const server_event events[], uint64_t n,
    const WriteRequest requests[], uint32_t n_requests, server_event later, index_key other) {
  if (n == 0xffffffffffffffff) return true; -- no room for one more group
  storage_index ix = index_new(limit);
  blob_map cas = cas_new();
  action_map ac = ac_new();
  server_run<&ix, &cas, &ac>(events, n);
  index_start_group<&ix>();
  WriteResponse response = {};
  if (server_Write<&ix, &cas, &ac>(requests, n_requests, &response) != RPC_OK) return true;
  index_key used = blob_key(requests[0].resource);
  if (index_key_equal(other, used)) return true;
  return goes_first(ix, cas, ac, other, used, later);
}

-- Whether one of `n` trees has the file `d`.
bool trees_contain<const blob_map *cas>(const Digest digests[], uint32_t n, Digest d) {
  for (uint32_t i = 0; i < n; i += 1) {
    blob b = {};
    read_whole<cas>(digests[i], &b);
    tree_files tree = tree_of(b);
    if (digests_contain(tree.files, tree.n_files, d)) return true;
  }
  return false;
}

-- Whether the result refers to the blob: as output, stdout or stderr, as the tree of an output
-- directory, or as a file in one.
bool result_refers_to<const blob_map *cas>(ActionResult result, Digest d) {
  if (result.has_stdout_digest && digest_equal(result.stdout_digest, d)) return true;
  if (result.has_stderr_digest && digest_equal(result.stderr_digest, d)) return true;
  return digests_contain(result.output_files, result.n_output_files, d)
      || digests_contain(result.output_directories, result.n_output_directories, d)
      || trees_contain<cas>(result.output_directories, result.n_output_directories, d);
}

-- Whether an entry is this result of an action, or a blob that it refers to.
bool result_needs<const blob_map *cas>(Digest action_digest, ActionResult result, index_key key) {
  if (key.is_result) return digest_equal(key.digest, action_digest);
  return result_refers_to<cas>(result, key.digest);
}

-- A result is of no use without the blobs that it refers to, so that all of them count. `used` is
-- any, or the result.
bool prop_GetActionResult_uses_the_result_and_its_blobs(uint64_t limit,
    const server_event events[], uint64_t n, GetActionResultRequest request, server_event later,
    index_key used, index_key other) {
  if (n == 0xffffffffffffffff) return true; -- no room for one more group
  storage_index ix = index_new(limit);
  blob_map cas = cas_new();
  action_map ac = ac_new();
  server_run<&ix, &cas, &ac>(events, n);
  index_start_group<&ix>();
  ActionResult result = {};
  if (server_GetActionResult<&ix, &cas, &ac>(request, &result) != RPC_OK) return true;
  if (!result_needs<&cas>(request.action_digest, result, used)) return true;
  if (result_needs<&cas>(request.action_digest, result, other)) return true;
  return goes_first(ix, cas, ac, other, used, later);
}

bool prop_UpdateActionResult_uses_the_result(uint64_t limit, const server_event events[],
    uint64_t n, UpdateActionResultRequest request, uint64_t size, server_event later,
    index_key other) {
  if (n == 0xffffffffffffffff) return true; -- no room for one more group
  storage_index ix = index_new(limit);
  blob_map cas = cas_new();
  action_map ac = ac_new();
  server_run<&ix, &cas, &ac>(events, n);
  index_start_group<&ix>();
  ActionResult result = {};
  index_key used = result_key(request.action_digest);
  if (server_UpdateActionResult<&ix, &cas, &ac>(request, size, &result) != RPC_OK) return true;
  if (index_key_equal(other, used)) return true;
  return goes_first(ix, cas, ac, other, used, later);
}

/-! ## Something is evicted -/

server_event upload_result(int64_t action) {
  server_event event = { .kind = SERVER_UPDATE_RESULT, .result_size = 44 };
  event.update_result.action_digest.size_bytes = action;
  return event;
}

-- Whether a call keeps `used`, while result 2 goes to make room for result 4. There is room for
-- three: blob 1, and results 2 and 3, of which the last refers to the blob. Its digest is not that
-- of what it holds, as computing one takes long here.
bool keeps_what_it_uses(server_event call, index_key used) {
  Digest d = { .size_bytes = 1 };
  storage_index ix = index_new(900);
  blob_map cas = blob_map_put(cas_new(), d, empty_blob());
  action_map ac = ac_new();
  index_put<&ix>(blob_key(d), 300);
  server_apply<&ix, &cas, &ac>(upload_result(2));
  server_event refers = upload_result(3);
  refers.update_result.action_result.has_stdout_digest = true;
  refers.update_result.action_result.stdout_digest = d;
  server_apply<&ix, &cas, &ac>(refers);
  Digest action = { .size_bytes = 2 };
  index_key other = result_key(action);
  if (!server_has<&cas, &ac>(used) || !server_has<&cas, &ac>(other)) return false;

  index_start_group<&ix>();
  server_apply<&ix, &cas, &ac>(call);
  server_apply<&ix, &cas, &ac>(upload_result(4));
  return server_has<&cas, &ac>(used) && !server_has<&cas, &ac>(other);
}

bool witness_FindMissingBlobs_keeps_the_blob(void) {
  server_event call = { .kind = SERVER_FIND_MISSING };
  call.find_missing.blob_digests = malloc(sizeof(Digest) * 1);
  call.find_missing.blob_digests[0].size_bytes = 1;
  call.find_missing.n_blob_digests = 1;
  Digest d = { .size_bytes = 1 };
  return keeps_what_it_uses(call, blob_key(d));
}

bool witness_Read_keeps_the_blob(void) {
  server_event call = { .kind = SERVER_READ };
  call.read.resource.size_bytes = 1;
  Digest d = { .size_bytes = 1 };
  return keeps_what_it_uses(call, blob_key(d));
}

-- The blob is there, so this uploads nothing.
bool witness_Write_keeps_the_blob(void) {
  server_event call = { .kind = SERVER_WRITE };
  call.writes = malloc(sizeof(WriteRequest) * 1);
  call.writes[0].has_resource = true;
  call.writes[0].resource.size_bytes = 1;
  call.n_writes = 1;
  Digest d = { .size_bytes = 1 };
  return keeps_what_it_uses(call, blob_key(d));
}

bool witness_GetActionResult_keeps_the_result(void) {
  server_event call = { .kind = SERVER_GET_RESULT };
  call.get_result.action_digest.size_bytes = 3;
  Digest action = { .size_bytes = 3 };
  return keeps_what_it_uses(call, result_key(action));
}

bool witness_GetActionResult_keeps_its_blobs(void) {
  server_event call = { .kind = SERVER_GET_RESULT };
  call.get_result.action_digest.size_bytes = 3;
  Digest d = { .size_bytes = 1 };
  return keeps_what_it_uses(call, blob_key(d));
}

bool witness_UpdateActionResult_keeps_the_result(void) {
  Digest action = { .size_bytes = 3 };
  return keeps_what_it_uses(upload_result(3), result_key(action));
}
