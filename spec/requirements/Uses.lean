module

public import CStyle
public import spec.model.storage.Server.History
public import spec.external.reapi.ActionCache

/-! What the calls do to what is stored, on one server with a limit on its memory: they answer as those of `spec.model.service` do, on a
store that evicts what `spec.requirements.Eviction` allows, and what was used least recently goes first. What the helpers mean is in
`spec.requirements.Uses.Helpers`.

REAPI on uses:

- FindMissingBlobs: "Servers SHOULD increase the lifetimes of the referenced blobs if necessary and applicable."
- GetActionResult: "The lifetimes of the referenced blobs SHOULD be increased if necessary and applicable."
- ContentAddressableStorage: "The lifetime of entries in the CAS is implementation specific, but it SHOULD be long enough to allow for
  newly-added and recently looked-up entries to be used in subsequent calls (e.g. to [Execute])."

We take these as a MUST, in a form that names no time. `event_uses` says which blobs and results a call uses. Then what was used least
recently goes first, after any history, and what was used since some group started stays as long as it fits.

What is open:

- How often the server starts groups, as in `spec.requirements.Eviction`, and with it how much more than necessary goes at once. The history
  says when groups start, and the properties allow a server that starts more of them, even within a call.
- What goes first of what one call used.
- Whether a call that fails uses what it names.

That the calls of `impl/` use what those here do is not proved, and `spec/claims/Claims.lean` says where they differ. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

-- Whether a client can still read the blob, or the result is still there. This asks the store, and is no use of it.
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

-- A blob or a result is there for clients if the index has it, after any history, and not otherwise.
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

-- Nothing counts twice: no key has two entries. `i` and `j` are any two.
bool prop_each_key_counts_once(uint64_t limit, const server_event events[], uint64_t n, uint64_t i,
    uint64_t j) {
  storage_index ix = index_new(limit);
  blob_map cas = cas_new();
  action_map ac = ac_new();
  server_run<&ix, &cas, &ac>(events, n);
  if (i >= j || j >= ix.n) return true;
  return !index_key_equal(ix.entries[i].key, ix.entries[j].key);
}

/-! ## Answers

Each call answers what the call of `spec.model.service` does, with the same blobs and results. So what `spec/external/reapi/` and the rest
of `spec/requirements/` require of those holds here too, with two exceptions. What can never fit is refused. And the caller passes in an
empty response here: that a call which fails leaves one that held something as it was is not said. `FindMissingBlobs`, `Read` and
`GetActionResult` only get to read what is stored, by their types. -/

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

-- Whether something of `size` bytes can be stored at all: with nothing else there. If it can, then it is, whatever has to go for it.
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

An upload leaves what that of `spec.model.service` does, except that others may be evicted for it. -/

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

-- `key` is any, and `i` as in `results_agree_at`. A new blob is there afterwards, and the index has its size. If the upload fails, or the
-- blob was there, then all stays as it was.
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

-- The memory counted for a blob is that of its data and what an entry takes besides, after any history. So the limit is one on real memory,
-- and no call changes what counts.
bool prop_blobs_count_with_their_size(uint64_t limit, const server_event events[], uint64_t n,
    Digest d) {
  storage_index ix = index_new(limit);
  blob_map cas = cas_new();
  action_map ac = ac_new();
  server_run<&ix, &cas, &ac>(events, n);
  if (!index_has(ix, blob_key(d))) return true;
  return index_size(ix, blob_key(d)) == (uint64_t)d.size_bytes + ENTRY_OVERHEAD;
}

-- The same for results, whose size is that in the upload that stored them. No other event changes it, nor does an upload that is refused.
bool prop_results_count_with_their_size(uint64_t limit, const server_event events[], uint64_t n,
    server_event event, Digest action_digest) {
  storage_index ix = index_new(limit);
  blob_map cas = cas_new();
  action_map ac = ac_new();
  server_run<&ix, &cas, &ac>(events, n);
  index_key key = result_key(action_digest);
  uint64_t before = index_size(ix, key);
  bool stores = event.kind == SERVER_UPDATE_RESULT
      && digest_equal(event.update_result.action_digest, action_digest)
      && can_fit(limit, event.result_size);
  server_apply<&ix, &cas, &ac>(event);
  if (!index_has(ix, key)) return !stores;
  return index_size(ix, key) == (stores ? event.result_size + ENTRY_OVERHEAD : before);
}

-- What an upload stores, and the size of its data. Other events store nothing.
index_key stored_key(const server_event event) {
  if (event.kind == SERVER_WRITE) return blob_key(event.writes[0].resource);
  return result_key(event.update_result.action_digest);
}

uint64_t stored_size(const server_event event) {
  if (event.kind == SERVER_WRITE) return (uint64_t)event.writes[0].resource.size_bytes;
  return event.kind == SERVER_UPDATE_RESULT ? event.result_size : 0;
}

-- Nothing is evicted but for an upload that does not fit next to it. What an uploaded result replaces does not count. `key` is any.
bool prop_only_uploads_without_room_evict(uint64_t limit, const server_event events[], uint64_t n,
    server_event event, index_key key) {
  storage_index ix = index_new(limit);
  blob_map cas = cas_new();
  action_map ac = ac_new();
  server_run<&ix, &cas, &ac>(events, n);
  if (!server_has<&cas, &ac>(key)) return true;
  uint64_t others = index_bytes(ix) - index_size(ix, stored_key(event));
  server_apply<&ix, &cas, &ac>(event);
  if (server_has<&cas, &ac>(key)) return true;
  return (event.kind == SERVER_WRITE || event.kind == SERVER_UPDATE_RESULT)
      && !can_fit(limit - others, stored_size(event));
}

/-! ## What counts as a use -/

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

-- Whether the result refers to the blob: as output, stdout or stderr, as the tree of an output directory, or as a file in one.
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

-- Whether a call uses a blob or a result, which then is there. `ix`, `cas` and `ac` are what is stored before the call. A call that fails
-- need not use anything.
bool event_uses(storage_index ix, blob_map cas, action_map ac, const server_event event,
    index_key key) {
  -- What `FindMissingBlobs` does not list as missing, the client does not upload.
  if (event.kind == SERVER_FIND_MISSING) {
    return !key.is_result && server_has<&cas, &ac>(key)
        && digests_contain(event.find_missing.blob_digests, event.find_missing.n_blob_digests,
            key.digest);
  }
  if (event.kind == SERVER_READ) {
    ReadResponse response = {};
    return Read<&cas>(event.read, &response) == RPC_OK
        && index_key_equal(key, blob_key(event.read.resource)) && server_has<&cas, &ac>(key);
  }
  -- Whether the blob was there already or not.
  if (event.kind == SERVER_WRITE) {
    WriteResponse response = {};
    rpc_code status = server_Write<&ix, &cas, &ac>(event.writes, event.n_writes,
        &response);
    return status == RPC_OK && index_key_equal(key, blob_key(event.writes[0].resource));
  }
  -- A result is of no use without the blobs that it refers to, so that all of them count.
  if (event.kind == SERVER_GET_RESULT) {
    ActionResult result = {};
    rpc_code status = server_GetActionResult<&ix, &cas, &ac>(event.get_result, &result);
    return status == RPC_OK && result_needs<&cas>(event.get_result.action_digest, result, key);
  }
  if (event.kind == SERVER_UPDATE_RESULT) {
    ActionResult result = {};
    rpc_code status = server_UpdateActionResult<&ix, &cas, &ac>(
        event.update_result, event.result_size, &result);
    return status == RPC_OK
        && index_key_equal(key, result_key(event.update_result.action_digest));
  }
  return false;
}

-- Whether a call may count as a use. One that fails may, of what it names and what a result that it names refers to, as far as that is
-- there.
bool event_may_use(storage_index ix, blob_map cas, action_map ac, const server_event event,
    index_key key) {
  if (event_uses(ix, cas, ac, event, key)) return true;
  if (!server_has<&cas, &ac>(key)) return false;
  if (event.kind == SERVER_READ) return index_key_equal(key, blob_key(event.read.resource));
  if (event.kind == SERVER_WRITE) return index_key_equal(key, blob_key(event.writes[0].resource));
  if (event.kind == SERVER_GET_RESULT) {
    ActionResult result = action_map_get(ac, event.get_result.action_digest);
    return result_needs<&cas>(event.get_result.action_digest, result, key);
  }
  if (event.kind == SERVER_UPDATE_RESULT) {
    return index_key_equal(key, result_key(event.update_result.action_digest));
  }
  return false;
}

-- Which of the first `n` events used `key` last, counted from 1, on a server that starts out empty.
-- 0 if none did. With `failed`, what a failed call may have used counts as well.
uint64_t server_last_use(uint64_t limit, const server_event events[], uint64_t n, index_key key,
    bool failed) {
  storage_index ix = index_new(limit);
  blob_map cas = cas_new();
  action_map ac = ac_new();
  uint64_t last = 0;
  for (uint64_t i = 0; i < n; i += 1) {
    bool used = failed ? event_may_use(ix, cas, ac, events[i], key)
        : event_uses(ix, cas, ac, events[i], key);
    if (used) last = i + 1;
    server_apply<&ix, &cas, &ac>(events[i]);
  }
  return last;
}

-- Oldest first: once `gone` was evicted, nothing still there, such as `kept`, was last used before it. The same call may have used both.
-- That only failed calls used `kept` since is enough.
bool prop_the_least_recently_used_go_first(uint64_t limit, const server_event events[], uint64_t n,
    index_key kept, index_key gone) {
  storage_index ix = index_new(limit);
  blob_map cas = cas_new();
  action_map ac = ac_new();
  server_run<&ix, &cas, &ac>(events, n);
  if (!server_has<&cas, &ac>(kept) || server_has<&cas, &ac>(gone)) return true;
  if (is_empty_blob(kept)) return true;
  return server_last_use(limit, events, n, gone, false)
      <= server_last_use(limit, events, n, kept, true);
}

-- The memory of the entries that one of the first `n` events after event `start` used, or may have used, without that of `key`.
uint64_t bytes_used_since(uint64_t limit, const server_event events[], uint64_t n, uint64_t start,
    const storage_index ix, index_key key) {
  uint64_t bytes = 0;
  for (uint64_t i = 0; i < ix.n; i += 1) {
    if (!index_key_equal(ix.entries[i].key, key)
        && server_last_use(limit, events, n, ix.entries[i].key, true) > start) {
      bytes += ix.entries[i].size;
    }
  }
  return bytes;
}

-- What was used last is not evicted, and no more groups go than have to. `start` is any event that started a group, counted from 1, or 0
-- for the first group. As long as everything used after it, such as `other`, fits next to an upload, that evicts none of it. What a result
-- replaces does not count. So the property is about one case, which the three lines before the `if` name: a group started at `start`,
-- `other` is there and was used after that, and all that was used after that fits next to what `event` stores.
bool prop_the_latest_used_stay_if_they_fit(uint64_t limit, const server_event events[], uint64_t n,
    uint64_t start, server_event event, index_key other) {
  storage_index ix = index_new(limit);
  blob_map cas = cas_new();
  action_map ac = ac_new();
  server_run<&ix, &cas, &ac>(events, n);
  bool group_started = start == 0 || (start <= n && events[start - 1].kind == SERVER_START_GROUP);
  bool used_since = server_has<&cas, &ac>(other) && server_last_use(limit, events, n, other, false) > start;
  bool all_fits = can_fit(limit - bytes_used_since(limit, events, n, start, ix, stored_key(event)), stored_size(event));
  if (!group_started || !used_since || !all_fits) return true;
  server_apply<&ix, &cas, &ac>(event);
  return server_has<&cas, &ac>(other);
}

-- The case of the property is there, and something goes. Results 2 and 3 are uploaded, which fill the server. A group starts with
-- event 3, and result 2 is looked up. So a group started at 3, result 2 is there and was used after that, and all that was used after
-- that fits next to result 6. Uploading that evicts result 3, which is older, and leaves result 2.
bool witness_the_latest_used_stay_if_they_fit(void) {
  server_event events[4] = {};
  events[0].kind = SERVER_UPDATE_RESULT;
  events[0].result_size = 44;
  events[0].update_result.action_digest.size_bytes = 2;
  events[1].kind = SERVER_UPDATE_RESULT;
  events[1].result_size = 44;
  events[1].update_result.action_digest.size_bytes = 3;
  events[2].kind = SERVER_START_GROUP;
  events[3].kind = SERVER_GET_RESULT;
  events[3].get_result.action_digest.size_bytes = 2;
  server_event event = { .kind = SERVER_UPDATE_RESULT, .result_size = 44 };
  event.update_result.action_digest.size_bytes = 6;
  index_key other = result_key(events[0].update_result.action_digest);
  index_key older = result_key(events[1].update_result.action_digest);
  storage_index ix = index_new(600);
  blob_map cas = cas_new();
  action_map ac = ac_new();
  server_run<&ix, &cas, &ac>(events, 4);
  bool group_started = events[2].kind == SERVER_START_GROUP;
  bool used_since = server_has<&cas, &ac>(other) && server_last_use(600, events, 4, other, false) > 3;
  bool all_fits = can_fit(600 - bytes_used_since(600, events, 4, 3, ix, stored_key(event)), stored_size(event));
  if (!group_started || !used_since || !all_fits || !server_has<&cas, &ac>(older)) return false;
  server_apply<&ix, &cas, &ac>(event);
  return server_has<&cas, &ac>(other) && !server_has<&cas, &ac>(older);
}

/-! ## Something is evicted -/

server_event upload_result(int64_t action) {
  server_event event = { .kind = SERVER_UPDATE_RESULT, .result_size = 44 };
  event.update_result.action_digest.size_bytes = action;
  return event;
}

-- Whether a call keeps `used`, while result 2 goes to make room for result 4. There is room for three: blob 1, and results 2 and 3, of
-- which the last refers to the blob. Its digest is not that of what it holds, as computing one takes long here.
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
