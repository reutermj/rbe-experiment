module

public import CStyle
public import spec.model.storage.Server.History
public import spec.external.reapi.ActionCache

/-! # Our rules for what stays on a server with a limit on its memory

The calls answer as those of `spec.model.service` do, on a store that evicts what `spec.requirements.Eviction` allows. What was used least
recently goes first. These rules are about one server, that of `spec.model.storage.Server`, as they look at what it stores.

REAPI on uses:

- FindMissingBlobs: "Servers SHOULD increase the lifetimes of the referenced blobs if necessary and applicable."
- GetActionResult: "The lifetimes of the referenced blobs SHOULD be increased if necessary and applicable."
- ContentAddressableStorage: "The lifetime of entries in the CAS is implementation specific, but it SHOULD be long enough to allow for
  newly-added and recently looked-up entries to be used in subsequent calls (e.g. to [Execute])."

We take these as a MUST, in a form that names no time. `Server.uses` says which blobs and results a call uses. Then what was used least
recently goes first, after any history, and what was used since some group started stays as long as it fits.

What is open:

- How often the server starts groups, as in `spec.requirements.Eviction`, and with it how much more than necessary goes at once. The history
  says when groups start, and the properties allow a server that starts more of them, even within a call.
- What goes first of what one call used.
- Whether a call that fails uses what it names.

In all that follows, `events` are any `n` events since the server was started, with any `limit`. `ix`, `cas` and `ac` are the server: its
index, its blobs and its results.

That the calls of `impl/` use what those here do is not proved, and `spec/claims/Claims.lean` says where they differ. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

-- Whether a client can still read the blob, or the result is still there. To ask this is no use of it.
bool Server.has<const blob_map *cas, const action_map *ac>(index_key key) {
  if (key.is_result) return action_map_has(*ac, key.digest);
  Blob b = {};
  return Cas.read_whole(cas, key.digest, &b) == RPC_OK;
}

-- The empty blob is always there, and nothing stores it.
bool Server.is_empty_blob(index_key key) {
  return !key.is_result && Digest.is_same(key.digest, Digest.of(Blob.empty()));
}

/-! ## What is there -/

-- A blob or a result is there for clients if the index has it. If the index does not have it, it is not there, unless it is the empty blob.
--
-- Why: what the index counts is then all that takes memory, and the limit is on that.
bool prop_clients_see_what_the_index_has(uint64_t limit, const server_event events[], uint64_t n,
    index_key key) {
  storage_index ix = index_new(limit);
  blob_map cas = Cas.new();
  action_map ac = ActionCache.new();
  Server.run<&ix, &cas, &ac>(events, n);
  return Server.has<&cas, &ac>(key) == (index_has(ix, key) || Server.is_empty_blob(key));
}

-- What is stored never takes more memory than the limit, whatever calls clients make.
--
-- Why: our choice. The server would otherwise be killed when the machine has no more.
bool prop_calls_stay_within_the_limit(uint64_t limit, const server_event events[], uint64_t n) {
  storage_index ix = index_new(limit);
  blob_map cas = Cas.new();
  action_map ac = ActionCache.new();
  Server.run<&ix, &cas, &ac>(events, n);
  return index_fits(ix, limit);
}

-- Nothing counts twice: no key has two entries. `i` and `j` are any two entries.
--
-- Why: what counts twice takes room that others could have.
bool prop_each_key_counts_once(uint64_t limit, const server_event events[], uint64_t n, uint64_t i,
    uint64_t j) {
  storage_index ix = index_new(limit);
  blob_map cas = Cas.new();
  action_map ac = ActionCache.new();
  Server.run<&ix, &cas, &ac>(events, n);
  if (i >= j || j >= ix.n) return true;
  return !index_key_equal(ix.entries[i].key, ix.entries[j].key);
}

/-! ## Answers

Each call answers what the call of `spec.model.service` does, with the same blobs and results. So what `spec/external/reapi/` and the rest
of `spec/requirements/` require of those holds here too, with one exception: what can never fit is refused. `FindMissingBlobs`, `Read` and
`GetActionResult` only get to read what is stored, by their types.

Not covered: that a call which fails leaves a response that held something as it was. The caller passes in an empty one here. -/

-- `FindMissingBlobs` lists the same blobs, in the same order. `i` is any place in the lists.
bool prop_FindMissingBlobs_answers_as_the_service(uint64_t limit, const server_event events[],
    uint64_t n, FindMissingBlobsRequest request, uint32_t i) {
  storage_index ix = index_new(limit);
  blob_map cas = Cas.new();
  action_map ac = ActionCache.new();
  Server.run<&ix, &cas, &ac>(events, n);
  FindMissingBlobsResponse expected = Cas.FindMissingBlobs<&cas>(request);
  FindMissingBlobsResponse response = server_FindMissingBlobs<&ix, &cas>(request);
  if (response.n_missing_blob_digests != expected.n_missing_blob_digests) return false;
  return i >= response.n_missing_blob_digests
      || Digest.is_same(response.missing_blob_digests[i], expected.missing_blob_digests[i]);
}

-- `Read` answers with the same status, and the same bytes.
bool prop_Read_answers_as_the_service(uint64_t limit, const server_event events[], uint64_t n,
    ReadRequest request) {
  storage_index ix = index_new(limit);
  blob_map cas = Cas.new();
  action_map ac = ActionCache.new();
  Server.run<&ix, &cas, &ac>(events, n);
  ReadResponse expected = {};
  rpc_code expected_status = Cas.Read<&cas>(request, &expected);
  ReadResponse response = {};
  rpc_code status = server_Read<&ix, &cas>(request, &response);
  return status == expected_status && Blob.is_same(response.data, expected.data);
}

-- Whether something of `size` bytes can be stored at all: with nothing else there. If it can, then it is, whatever has to go for it.
bool Server.can_fit(uint64_t limit, uint64_t size) {
  return limit >= ENTRY_OVERHEAD && size <= limit - ENTRY_OVERHEAD;
}

-- `Write` answers with the same status and size. If the upload is good but can never fit, it is refused with `RESOURCE_EXHAUSTED`. An
-- upload of a blob that is there stores nothing, so that always fits.
--
-- Why: our choice. REAPI, BatchUpdateBlobs: "`RESOURCE_EXHAUSTED`: There is insufficient disk quota to store the blob."
bool prop_Write_answers_as_the_service_if_it_fits(uint64_t limit, const server_event events[],
    uint64_t n, const WriteRequest requests[], uint32_t n_requests) {
  storage_index ix = index_new(limit);
  blob_map cas = Cas.new();
  action_map ac = ActionCache.new();
  Server.run<&ix, &cas, &ac>(events, n);
  Digest d = requests[0].resource;
  bool fits = Server.has<&cas, &ac>(Server.blob_key(d)) || Server.can_fit(limit, (uint64_t)d.size_bytes);
  blob_map service = cas;
  WriteResponse expected = {};
  rpc_code expected_status = Cas.Write<&service>(requests, n_requests, &expected);

  WriteResponse response = {};
  rpc_code status = server_Write<&ix, &cas, &ac>(requests, n_requests, &response);
  if (expected_status == RPC_OK && !fits) return status == RPC_RESOURCE_EXHAUSTED;
  return status == expected_status && response.committed_size == expected.committed_size;
}

-- `GetActionResult` answers with the same status, and the same result.
bool prop_GetActionResult_answers_as_the_service(uint64_t limit, const server_event events[],
    uint64_t n, GetActionResultRequest request) {
  storage_index ix = index_new(limit);
  blob_map cas = Cas.new();
  action_map ac = ActionCache.new();
  Server.run<&ix, &cas, &ac>(events, n);
  ActionResult expected = {};
  rpc_code expected_status = ActionCache.GetActionResult<&ac, &cas>(request, &expected);
  ActionResult result = {};
  rpc_code status = server_GetActionResult<&ix, &cas, &ac>(request, &result);
  return status == expected_status && ActionResult.is_same(result, expected);
}

-- `UpdateActionResult` answers with the same status and result, or `RESOURCE_EXHAUSTED` if the result can never fit. `size` is that of the
-- result.
--
-- Why: our choice. REAPI, UpdateActionResult: "`RESOURCE_EXHAUSTED`: There is insufficient storage space to add the entry to the cache."
bool prop_UpdateActionResult_answers_as_the_service_if_it_fits(uint64_t limit,
    const server_event events[], uint64_t n, UpdateActionResultRequest request, uint64_t size) {
  storage_index ix = index_new(limit);
  blob_map cas = Cas.new();
  action_map ac = ActionCache.new();
  Server.run<&ix, &cas, &ac>(events, n);
  action_map service = ac;
  ActionResult expected = {};
  rpc_code expected_status = ActionCache.UpdateActionResult<&service>(request, &expected);

  ActionResult result = {};
  rpc_code status = server_UpdateActionResult<&ix, &cas, &ac>(request, size, &result);
  if (!Server.can_fit(limit, size)) return status == RPC_RESOURCE_EXHAUSTED;
  return status == expected_status && ActionResult.is_same(result, expected);
}

/-! ## What is stored

An upload leaves what that of `spec.model.service` does, except that others may be evicted for it. -/

-- Whether two servers have the same for a key: the same bytes, or the same result.
bool Server.have_same<const blob_map *cas, const action_map *ac, const blob_map *cas2,
    const action_map *ac2>(index_key key) {
  if (Server.has<cas, ac>(key) != Server.has<cas2, ac2>(key)) return false;
  if (key.is_result) {
    return ActionResult.is_same(action_map_get(*ac, key.digest), action_map_get(*ac2, key.digest));
  }
  Blob a = {};
  Cas.read_whole(cas, key.digest, &a);
  Blob b = {};
  Cas.read_whole(cas2, key.digest, &b);
  return Blob.is_same(a, b);
}

-- What an upload of a blob leaves. `key` is any blob or result:
--
-- - If the upload fails, or the blob was there, then all stays as it was.
-- - If not, the blob is there, and the index has its size.
-- - Anything else is as it was, or was evicted.
bool prop_Write_stores_as_the_service(uint64_t limit, const server_event events[], uint64_t n,
    const WriteRequest requests[], uint32_t n_requests, index_key key) {
  storage_index ix = index_new(limit);
  blob_map cas = Cas.new();
  action_map ac = ActionCache.new();
  Server.run<&ix, &cas, &ac>(events, n);
  index_key stored = Server.blob_key(requests[0].resource);
  bool there = Server.has<&cas, &ac>(stored);
  blob_map service = cas;
  WriteResponse expected = {};
  Cas.Write<&service>(requests, n_requests, &expected);

  blob_map cas_before = cas;
  action_map ac_before = ac;
  WriteResponse response = {};
  rpc_code status = server_Write<&ix, &cas, &ac>(requests, n_requests, &response);
  if (status != RPC_OK || there) {
    return Server.have_same<&cas, &ac, &cas_before, &ac_before>(key);
  }
  if (index_key_equal(key, stored)
      && index_size(ix, key) != (uint64_t)key.digest.size_bytes + ENTRY_OVERHEAD) return false;
  if (!Server.has<&cas, &ac>(key)) return !index_key_equal(key, stored);
  return Server.have_same<&cas, &ac, &service, &ac_before>(key);
}

-- The same for an upload of a result, which replaces the one before.
bool prop_UpdateActionResult_stores_as_the_service(uint64_t limit, const server_event events[],
    uint64_t n, UpdateActionResultRequest request, uint64_t size, index_key key) {
  storage_index ix = index_new(limit);
  blob_map cas = Cas.new();
  action_map ac = ActionCache.new();
  Server.run<&ix, &cas, &ac>(events, n);
  index_key stored = Server.result_key(request.action_digest);
  action_map service = ac;
  ActionResult expected = {};
  ActionCache.UpdateActionResult<&service>(request, &expected);

  blob_map cas_before = cas;
  action_map ac_before = ac;
  ActionResult result = {};
  rpc_code status = server_UpdateActionResult<&ix, &cas, &ac>(request, size, &result);
  if (status != RPC_OK) return Server.have_same<&cas, &ac, &cas_before, &ac_before>(key);
  if (index_key_equal(key, stored) && index_size(ix, key) != size + ENTRY_OVERHEAD) return false;
  if (!Server.has<&cas, &ac>(key)) return !index_key_equal(key, stored);
  return Server.have_same<&cas, &ac, &cas_before, &service>(key);
}

-- The memory counted for a blob is that of its data and what an entry takes besides.
--
-- Why: so the limit is one on real memory, and no call changes what counts.
bool prop_blobs_count_with_their_size(uint64_t limit, const server_event events[], uint64_t n,
    Digest d) {
  storage_index ix = index_new(limit);
  blob_map cas = Cas.new();
  action_map ac = ActionCache.new();
  Server.run<&ix, &cas, &ac>(events, n);
  if (!index_has(ix, Server.blob_key(d))) return true;
  return index_size(ix, Server.blob_key(d)) == (uint64_t)d.size_bytes + ENTRY_OVERHEAD;
}

-- The same for results, whose size is that in the upload that stored them. No other event changes it, nor does an upload that is refused.
bool prop_results_count_with_their_size(uint64_t limit, const server_event events[], uint64_t n,
    server_event event, Digest action_digest) {
  storage_index ix = index_new(limit);
  blob_map cas = Cas.new();
  action_map ac = ActionCache.new();
  Server.run<&ix, &cas, &ac>(events, n);
  index_key key = Server.result_key(action_digest);
  uint64_t before = index_size(ix, key);
  bool stores = event.kind == SERVER_UPDATE_RESULT
      && Digest.is_same(event.update_result.action_digest, action_digest)
      && Server.can_fit(limit, event.result_size);
  Server.happen<&ix, &cas, &ac>(event);
  if (!index_has(ix, key)) return !stores;
  return index_size(ix, key) == (stores ? event.result_size + ENTRY_OVERHEAD : before);
}

-- What an upload stores, and the size of its data. Other events store nothing.
index_key Server.stored_key(const server_event event) {
  if (event.kind == SERVER_WRITE) return Server.blob_key(event.writes[0].resource);
  return Server.result_key(event.update_result.action_digest);
}

uint64_t Server.stored_size(const server_event event) {
  if (event.kind == SERVER_WRITE) return (uint64_t)event.writes[0].resource.size_bytes;
  return event.kind == SERVER_UPDATE_RESULT ? event.result_size : 0;
}

-- Nothing is evicted but for an upload that does not fit next to it. What an uploaded result replaces does not count. `key` is any.
bool prop_only_uploads_without_room_evict(uint64_t limit, const server_event events[], uint64_t n,
    server_event event, index_key key) {
  storage_index ix = index_new(limit);
  blob_map cas = Cas.new();
  action_map ac = ActionCache.new();
  Server.run<&ix, &cas, &ac>(events, n);
  if (!Server.has<&cas, &ac>(key)) return true;
  uint64_t others = index_bytes(ix) - index_size(ix, Server.stored_key(event));
  Server.happen<&ix, &cas, &ac>(event);
  if (Server.has<&cas, &ac>(key)) return true;
  return (event.kind == SERVER_WRITE || event.kind == SERVER_UPDATE_RESULT)
      && !Server.can_fit(limit - others, Server.stored_size(event));
}

/-! ## What counts as a use -/

-- Whether one of `n` trees has the file `d`.
bool Tree.one_contains<const blob_map *cas>(const Digest digests[], uint32_t n, Digest d) {
  for (uint32_t i = 0; i < n; i += 1) {
    Blob b = {};
    Cas.read_whole(cas, digests[i], &b);
    tree_files tree = tree_of(b);
    if (Digest.is_among(tree.files, tree.n_files, d)) return true;
  }
  return false;
}

-- Whether the result refers to the blob: as output, stdout or stderr, as the tree of an output directory, or as a file in one.
bool ActionResult.refers_to<const blob_map *cas>(ActionResult result, Digest d) {
  if (result.has_stdout_digest && Digest.is_same(result.stdout_digest, d)) return true;
  if (result.has_stderr_digest && Digest.is_same(result.stderr_digest, d)) return true;
  return Digest.is_among(result.output_files, result.n_output_files, d)
      || Digest.is_among(result.output_directories, result.n_output_directories, d)
      || Tree.one_contains<cas>(result.output_directories, result.n_output_directories, d);
}

-- Whether an entry is this result of an action, or a blob that it refers to.
bool ActionResult.needs<const blob_map *cas>(Digest action_digest, ActionResult result, index_key key) {
  if (key.is_result) return Digest.is_same(key.digest, action_digest);
  return ActionResult.refers_to<cas>(result, key.digest);
}

-- Whether a call uses a blob or a result, which then is there. `ix`, `cas` and `ac` are what is stored before the call. A call that fails
-- need not use anything.
bool Server.uses(storage_index ix, blob_map cas, action_map ac, const server_event event,
    index_key key) {
  -- What `FindMissingBlobs` does not list as missing, the client does not upload.
  if (event.kind == SERVER_FIND_MISSING) {
    return !key.is_result && Server.has<&cas, &ac>(key)
        && Digest.is_among(event.find_missing.blob_digests, event.find_missing.n_blob_digests,
            key.digest);
  }
  if (event.kind == SERVER_READ) {
    ReadResponse response = {};
    return Cas.Read<&cas>(event.read, &response) == RPC_OK
        && index_key_equal(key, Server.blob_key(event.read.resource)) && Server.has<&cas, &ac>(key);
  }
  -- Whether the blob was there already or not.
  if (event.kind == SERVER_WRITE) {
    WriteResponse response = {};
    rpc_code status = server_Write<&ix, &cas, &ac>(event.writes, event.n_writes,
        &response);
    return status == RPC_OK && index_key_equal(key, Server.blob_key(event.writes[0].resource));
  }
  -- A result is of no use without the blobs that it refers to, so that all of them count.
  if (event.kind == SERVER_GET_RESULT) {
    ActionResult result = {};
    rpc_code status = server_GetActionResult<&ix, &cas, &ac>(event.get_result, &result);
    return status == RPC_OK && ActionResult.needs<&cas>(event.get_result.action_digest, result, key);
  }
  if (event.kind == SERVER_UPDATE_RESULT) {
    ActionResult result = {};
    rpc_code status = server_UpdateActionResult<&ix, &cas, &ac>(
        event.update_result, event.result_size, &result);
    return status == RPC_OK
        && index_key_equal(key, Server.result_key(event.update_result.action_digest));
  }
  return false;
}

-- Whether a call may count as a use. One that fails may, of what it names and what a result that it names refers to, as far as that is
-- there.
bool Server.may_use(storage_index ix, blob_map cas, action_map ac, const server_event event,
    index_key key) {
  if (Server.uses(ix, cas, ac, event, key)) return true;
  if (!Server.has<&cas, &ac>(key)) return false;
  if (event.kind == SERVER_READ) return index_key_equal(key, Server.blob_key(event.read.resource));
  if (event.kind == SERVER_WRITE) return index_key_equal(key, Server.blob_key(event.writes[0].resource));
  if (event.kind == SERVER_GET_RESULT) {
    ActionResult result = action_map_get(ac, event.get_result.action_digest);
    return ActionResult.needs<&cas>(event.get_result.action_digest, result, key);
  }
  if (event.kind == SERVER_UPDATE_RESULT) {
    return index_key_equal(key, Server.result_key(event.update_result.action_digest));
  }
  return false;
}

-- Which of the first `n` events used `key` last, counted from 1, on a server that starts out empty.
-- 0 if none did. With `failed`, what a failed call may have used counts as well.
uint64_t Server.last_use(uint64_t limit, const server_event events[], uint64_t n, index_key key,
    bool failed) {
  storage_index ix = index_new(limit);
  blob_map cas = Cas.new();
  action_map ac = ActionCache.new();
  uint64_t last = 0;
  for (uint64_t i = 0; i < n; i += 1) {
    bool used = failed ? Server.may_use(ix, cas, ac, events[i], key)
        : Server.uses(ix, cas, ac, events[i], key);
    if (used) last = i + 1;
    Server.happen<&ix, &cas, &ac>(events[i]);
  }
  return last;
}

-- What was used least recently goes first: once `gone` was evicted, nothing that is still there, such as `kept`, was last used before it.
--
-- Why: "recently looked-up entries", as above. And what was not used for longest is the least likely to be asked for again.
--
-- Not covered: which goes first of two that the same call used. And `kept` may have been used since by failed calls alone.
bool prop_the_least_recently_used_go_first(uint64_t limit, const server_event events[], uint64_t n,
    index_key kept, index_key gone) {
  storage_index ix = index_new(limit);
  blob_map cas = Cas.new();
  action_map ac = ActionCache.new();
  Server.run<&ix, &cas, &ac>(events, n);
  if (!Server.has<&cas, &ac>(kept) || Server.has<&cas, &ac>(gone)) return true;
  if (Server.is_empty_blob(kept)) return true;
  return Server.last_use(limit, events, n, gone, false)
      <= Server.last_use(limit, events, n, kept, true);
}

-- The memory of the entries that one of the first `n` events after event `start` used, or may have used, without that of `key`.
uint64_t Server.bytes_used_since(uint64_t limit, const server_event events[], uint64_t n, uint64_t start,
    const storage_index ix, index_key key) {
  uint64_t bytes = 0;
  for (uint64_t i = 0; i < ix.n; i += 1) {
    if (!index_key_equal(ix.entries[i].key, key)
        && Server.last_use(limit, events, n, ix.entries[i].key, true) > start) {
      bytes += ix.entries[i].size;
    }
  }
  return bytes;
}

-- What was used since some group started is not evicted, as long as all of that fits next to an upload. So what was used last stays, and no
-- more groups go than have to. What the uploaded result replaces does not count.
--
-- `start` is any event that started a group, counted from 1, or 0 for the first group. `other` is anything that was used after it, and
-- `event` the upload. The three lines before the `if` name that case: a group started at `start`, `other` is there and was used after that,
-- and all that was used after that fits next to what `event` stores.
--
-- Why: "recently looked-up entries", as above.
bool prop_the_latest_used_stay_if_they_fit(uint64_t limit, const server_event events[], uint64_t n,
    uint64_t start, server_event event, index_key other) {
  storage_index ix = index_new(limit);
  blob_map cas = Cas.new();
  action_map ac = ActionCache.new();
  Server.run<&ix, &cas, &ac>(events, n);
  bool group_started = start == 0 || (start <= n && events[start - 1].kind == SERVER_START_GROUP);
  bool used_since = Server.has<&cas, &ac>(other) && Server.last_use(limit, events, n, other, false) > start;
  uint64_t others = Server.bytes_used_since(limit, events, n, start, ix, Server.stored_key(event));
  bool all_fits = Server.can_fit(limit - others, Server.stored_size(event));
  if (!group_started || !used_since || !all_fits) return true;
  Server.happen<&ix, &cas, &ac>(event);
  return Server.has<&cas, &ac>(other);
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
  index_key other = Server.result_key(events[0].update_result.action_digest);
  index_key older = Server.result_key(events[1].update_result.action_digest);
  storage_index ix = index_new(600);
  blob_map cas = Cas.new();
  action_map ac = ActionCache.new();
  Server.run<&ix, &cas, &ac>(events, 4);
  bool group_started = events[2].kind == SERVER_START_GROUP;
  bool used_since = Server.has<&cas, &ac>(other) && Server.last_use(600, events, 4, other, false) > 3;
  bool all_fits = Server.can_fit(600 - Server.bytes_used_since(600, events, 4, 3, ix, Server.stored_key(event)), Server.stored_size(event));
  if (!group_started || !used_since || !all_fits || !Server.has<&cas, &ac>(older)) return false;
  Server.happen<&ix, &cas, &ac>(event);
  return Server.has<&cas, &ac>(other) && !Server.has<&cas, &ac>(older);
}

/-! ## Something is evicted -/

server_event Server.upload_result(int64_t action) {
  server_event event = { .kind = SERVER_UPDATE_RESULT, .result_size = 44 };
  event.update_result.action_digest.size_bytes = action;
  return event;
}

-- Whether a call keeps `used`, while result 2 goes to make room for result 4. There is room for three: blob 1, and results 2 and 3, of
-- which the last refers to the blob. Its digest is not that of what it holds, as computing one takes long here.
bool Server.keeps_what_it_uses(server_event call, index_key used) {
  Digest d = { .size_bytes = 1 };
  storage_index ix = index_new(900);
  blob_map cas = blob_map_put(Cas.new(), d, Blob.empty());
  action_map ac = ActionCache.new();
  index_put<&ix>(Server.blob_key(d), 300);
  Server.happen<&ix, &cas, &ac>(Server.upload_result(2));
  server_event refers = Server.upload_result(3);
  refers.update_result.action_result.has_stdout_digest = true;
  refers.update_result.action_result.stdout_digest = d;
  Server.happen<&ix, &cas, &ac>(refers);
  Digest action = { .size_bytes = 2 };
  index_key other = Server.result_key(action);
  if (!Server.has<&cas, &ac>(used) || !Server.has<&cas, &ac>(other)) return false;

  index_start_group<&ix>();
  Server.happen<&ix, &cas, &ac>(call);
  Server.happen<&ix, &cas, &ac>(Server.upload_result(4));
  return Server.has<&cas, &ac>(used) && !Server.has<&cas, &ac>(other);
}

bool witness_FindMissingBlobs_keeps_the_blob(void) {
  server_event call = { .kind = SERVER_FIND_MISSING };
  call.find_missing.blob_digests = malloc(sizeof(Digest) * 1);
  call.find_missing.blob_digests[0].size_bytes = 1;
  call.find_missing.n_blob_digests = 1;
  Digest d = { .size_bytes = 1 };
  return Server.keeps_what_it_uses(call, Server.blob_key(d));
}

bool witness_Read_keeps_the_blob(void) {
  server_event call = { .kind = SERVER_READ };
  call.read.resource.size_bytes = 1;
  Digest d = { .size_bytes = 1 };
  return Server.keeps_what_it_uses(call, Server.blob_key(d));
}

-- The blob is there, so this uploads nothing.
bool witness_Write_keeps_the_blob(void) {
  server_event call = { .kind = SERVER_WRITE };
  call.writes = malloc(sizeof(WriteRequest) * 1);
  call.writes[0].has_resource = true;
  call.writes[0].resource.size_bytes = 1;
  call.n_writes = 1;
  Digest d = { .size_bytes = 1 };
  return Server.keeps_what_it_uses(call, Server.blob_key(d));
}

bool witness_GetActionResult_keeps_the_result(void) {
  server_event call = { .kind = SERVER_GET_RESULT };
  call.get_result.action_digest.size_bytes = 3;
  Digest action = { .size_bytes = 3 };
  return Server.keeps_what_it_uses(call, Server.result_key(action));
}

bool witness_GetActionResult_keeps_its_blobs(void) {
  server_event call = { .kind = SERVER_GET_RESULT };
  call.get_result.action_digest.size_bytes = 3;
  Digest d = { .size_bytes = 1 };
  return Server.keeps_what_it_uses(call, Server.blob_key(d));
}

bool witness_UpdateActionResult_keeps_the_result(void) {
  Digest action = { .size_bytes = 3 };
  return Server.keeps_what_it_uses(Server.upload_result(3), Server.result_key(action));
}
