module

public import CStyle
public import spec.requirements.Uses

/-! What the helpers mean that `spec.requirements.Uses` is written with. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

/-! ## Keys -/

bool prop_blob_key_names_a_blob(Digest d) {
  index_key key = blob_key(d);
  return !key.is_result && digest_equal(key.digest, d);
}

bool prop_result_key_names_a_result(Digest action_digest) {
  index_key key = result_key(action_digest);
  return key.is_result && digest_equal(key.digest, action_digest);
}

-- A blob is there if `FindMissingBlobs` does not list it, and a result if the map has it. That
-- `GetActionResult` finds it takes more: its blobs.
bool prop_server_has_is_what_clients_find(blob_map cas, action_map ac, index_key key) {
  Digest digests[1] = {};
  digests[0] = key.digest;
  FindMissingBlobsRequest request = { .blob_digests = digests, .n_blob_digests = 1 };
  FindMissingBlobsResponse response = FindMissingBlobs<&cas>(request);
  bool found = key.is_result ? action_map_has(ac, key.digest)
      : response.n_missing_blob_digests == 0;
  return server_has<&cas, &ac>(key) == found;
}

bool prop_is_empty_blob_is_true_of_one_key(index_key key) {
  return is_empty_blob(key) == index_key_equal(key, blob_key(digest_of(empty_blob())));
}

-- What can fit does so with what it takes besides its data, and that does not overflow.
bool prop_can_fit_counts_the_overhead(uint64_t limit, uint64_t size) {
  uint64_t bytes = size + ENTRY_OVERHEAD;
  return can_fit(limit, size) == (bytes >= size && bytes <= limit);
}

-- Neither server has anything for the key, or both have the same. `i` is as in `results_agree_at`.
bool prop_same_stored_compares_what_is_stored(blob_map cas, action_map ac, blob_map cas2,
    action_map ac2, index_key key, uint32_t i) {
  bool same = same_stored<&cas, &ac, &cas2, &ac2>(key, i);
  bool first = server_has<&cas, &ac>(key);
  bool second = server_has<&cas2, &ac2>(key);
  if (!first || !second) return same == (!first && !second);
  if (key.is_result) {
    ActionResult a = action_map_get(ac, key.digest);
    return same == results_agree_at(a, action_map_get(ac2, key.digest), i);
  }
  blob a = {};
  read_whole<&cas>(key.digest, &a);
  blob b = {};
  read_whole<&cas2>(key.digest, &b);
  return same == blob_equal(a, b);
}

-- Of an event that stores nothing, the key does not matter, and the size is 0.
bool prop_stored_key_is_that_of_the_upload(server_event event) {
  index_key blob_stored = blob_key(event.writes[0].resource);
  index_key result_stored = result_key(event.update_result.action_digest);
  return index_key_equal(stored_key(event),
      event.kind == SERVER_WRITE ? blob_stored : result_stored);
}

bool prop_stored_size_is_that_of_the_upload(server_event event) {
  uint64_t size = stored_size(event);
  if (event.kind == SERVER_WRITE) return size == (uint64_t)event.writes[0].resource.size_bytes;
  if (event.kind == SERVER_UPDATE_RESULT) return size == event.result_size;
  return size == 0;
}

/-! ## What a result needs -/

-- No trees contain anything, and `n + 1` do if the first `n` or the last do.
bool prop_trees_contain_looks_at_each(blob_map cas, const Digest digests[], uint32_t n, Digest d) {
  if (trees_contain<&cas>(digests, 0, d)) return false;
  if (n == 0xffffffff) return true; -- no room for one more
  blob b = {};
  read_whole<&cas>(digests[n], &b);
  tree_files tree = tree_of(b);
  bool last = digests_contain(tree.files, tree.n_files, d);
  return trees_contain<&cas>(digests, n + 1, d) == (trees_contain<&cas>(digests, n, d) || last);
}

-- What is set of stdout and stderr counts, and all lists do.
bool prop_result_refers_to_looks_at_every_part(blob_map cas, ActionResult result, Digest d) {
  bool out = result.has_stdout_digest && digest_equal(result.stdout_digest, d);
  bool err = result.has_stderr_digest && digest_equal(result.stderr_digest, d);
  bool files = digests_contain(result.output_files, result.n_output_files, d);
  bool trees = digests_contain(result.output_directories, result.n_output_directories, d);
  bool in_trees = trees_contain<&cas>(result.output_directories, result.n_output_directories, d);
  return result_refers_to<&cas>(result, d) == (out || err || files || trees || in_trees);
}

bool prop_result_needs_itself_and_its_blobs(blob_map cas, Digest action_digest,
    ActionResult result, index_key key) {
  bool itself = index_key_equal(key, result_key(action_digest));
  bool blob_of_it = !key.is_result && result_refers_to<&cas>(result, key.digest);
  return result_needs<&cas>(action_digest, result, key) == (itself || blob_of_it);
}

/-! ## Uses -/

-- `FindMissingBlobs` and a `Read` that succeeds use what they name and find, uploads what they
-- store or find, and `GetActionResult` what the result needs that it returns. Starting a group uses
-- nothing.
bool prop_event_uses_what_the_call_does(storage_index ix, blob_map cas, action_map ac,
    server_event event, index_key key) {
  bool uses = event_uses(ix, cas, ac, event, key);
  bool there = server_has<&cas, &ac>(key);
  if (event.kind == SERVER_FIND_MISSING) {
    FindMissingBlobsRequest request = event.find_missing;
    bool named = digests_contain(request.blob_digests, request.n_blob_digests, key.digest);
    return uses == (there && !key.is_result && named);
  }
  if (event.kind == SERVER_READ) {
    ReadResponse response = {};
    rpc_code status = server_Read<&ix, &cas>(event.read, &response);
    if (status != RPC_OK) return !uses;
    return uses == (there && index_key_equal(key, blob_key(event.read.resource)));
  }
  if (event.kind == SERVER_GET_RESULT) {
    Digest action_digest = event.get_result.action_digest;
    ActionResult result = {};
    rpc_code status = server_GetActionResult<&ix, &cas, &ac>(event.get_result, &result);
    if (status != RPC_OK) return !uses;
    return uses == result_needs<&cas>(action_digest, result, key);
  }
  if (event.kind != SERVER_WRITE && event.kind != SERVER_UPDATE_RESULT) return !uses;
  rpc_code status;
  if (event.kind == SERVER_WRITE) {
    WriteResponse response = {};
    status = server_Write<&ix, &cas, &ac>(event.writes, event.n_writes, &response);
  } else {
    ActionResult result = {};
    status = server_UpdateActionResult<&ix, &cas, &ac>(event.update_result, event.result_size,
        &result);
  }
  return uses == (status == RPC_OK && index_key_equal(key, stored_key(event)));
}

-- What a call uses, it may use. Else it may use only what is there and it names, or what a result
-- needs that it names.
bool prop_event_may_use_what_the_call_names(storage_index ix, blob_map cas, action_map ac,
    server_event event, index_key key) {
  bool may = event_may_use(ix, cas, ac, event, key);
  if (event_uses(ix, cas, ac, event, key)) return may;
  bool there = server_has<&cas, &ac>(key);
  if (event.kind == SERVER_GET_RESULT) {
    Digest action_digest = event.get_result.action_digest;
    ActionResult result = action_map_get(ac, action_digest);
    return may == (there && result_needs<&cas>(action_digest, result, key));
  }
  if (event.kind == SERVER_READ) {
    return may == (there && index_key_equal(key, blob_key(event.read.resource)));
  }
  bool upload = event.kind == SERVER_WRITE || event.kind == SERVER_UPDATE_RESULT;
  return may == (there && upload && index_key_equal(key, stored_key(event)));
}

-- No events use nothing, and event `n + 1` is the last use of `key` if it used that, or else the
-- last use stays what it was. With `failed`, it is enough that the event may use the key.
bool prop_server_last_use_is_the_last(uint64_t limit, const server_event events[], uint64_t n,
    index_key key, bool failed) {
  if (server_last_use(limit, events, 0, key, failed) != 0) return false;
  if (n == 0xffffffffffffffff) return true; -- no room for one more
  storage_index ix = index_new(limit);
  blob_map cas = cas_new();
  action_map ac = ac_new();
  server_run<&ix, &cas, &ac>(events, n);
  bool uses = event_uses(ix, cas, ac, events[n], key);
  bool may = event_may_use(ix, cas, ac, events[n], key);
  bool used = failed ? may : uses;
  uint64_t last = server_last_use(limit, events, n + 1, key, failed);
  return last == (used ? n + 1 : server_last_use(limit, events, n, key, failed));
}

-- The last entry counts if its key is another and may have been used in time, and the rest as
-- without it.
bool prop_bytes_used_since_adds_what_was_used(uint64_t limit, const server_event events[],
    uint64_t n, uint64_t start, storage_index ix, index_key key) {
  uint64_t bytes = bytes_used_since(limit, events, n, start, ix, key);
  if (ix.n == 0) return bytes == 0;
  index_entry last = ix.entries[ix.n - 1];
  bool counts = !index_key_equal(last.key, key)
      && server_last_use(limit, events, n, last.key, true) > start;
  ix.n -= 1;
  return bytes == bytes_used_since(limit, events, n, start, ix, key) + (counts ? last.size : 0);
}

/-! ## Histories -/

-- Each event is the call it is named after: no `later` events tell them apart either, such as by
-- what is evicted. `key` is any, and `i` as in `results_agree_at`.
bool prop_server_apply_makes_the_call(uint64_t limit, const server_event events[], uint64_t n,
    server_event event, const server_event later[], uint64_t m, index_key key, uint32_t i) {
  storage_index applied_ix = index_new(limit);
  blob_map applied_cas = cas_new();
  action_map applied_ac = ac_new();
  server_run<&applied_ix, &applied_cas, &applied_ac>(events, n);
  storage_index ix = index_new(limit);
  blob_map cas = cas_new();
  action_map ac = ac_new();
  server_run<&ix, &cas, &ac>(events, n);

  server_apply<&applied_ix, &applied_cas, &applied_ac>(event);
  if (event.kind == SERVER_FIND_MISSING) {
    server_FindMissingBlobs<&ix, &cas>(event.find_missing);
  } else if (event.kind == SERVER_READ) {
    ReadResponse response = {};
    server_Read<&ix, &cas>(event.read, &response);
  } else if (event.kind == SERVER_WRITE) {
    WriteResponse response = {};
    server_Write<&ix, &cas, &ac>(event.writes, event.n_writes, &response);
  } else if (event.kind == SERVER_GET_RESULT) {
    ActionResult result = {};
    server_GetActionResult<&ix, &cas, &ac>(event.get_result, &result);
  } else if (event.kind == SERVER_UPDATE_RESULT) {
    ActionResult result = {};
    server_UpdateActionResult<&ix, &cas, &ac>(event.update_result, event.result_size, &result);
  } else if (event.kind == SERVER_START_GROUP) {
    index_start_group<&ix>();
  }

  server_run<&applied_ix, &applied_cas, &applied_ac>(later, m);
  server_run<&ix, &cas, &ac>(later, m);
  return same_stored<&applied_cas, &applied_ac, &cas, &ac>(key, i)
      && index_size(applied_ix, key) == index_size(ix, key);
}

-- `n + 1` events do what `n` do, and then the last one, whatever happens `later`. `key` is any, and
-- `i` as in `results_agree_at`.
bool prop_server_histories_apply_every_event(uint64_t limit, const server_event events[],
    uint64_t n, const server_event later[], uint64_t m, index_key key, uint32_t i) {
  if (n == 0xffffffffffffffff) return true; -- no room for one more
  storage_index all_ix = index_new(limit);
  blob_map all_cas = cas_new();
  action_map all_ac = ac_new();
  server_run<&all_ix, &all_cas, &all_ac>(events, n + 1);
  storage_index ix = index_new(limit);
  blob_map cas = cas_new();
  action_map ac = ac_new();
  server_run<&ix, &cas, &ac>(events, n);
  server_apply<&ix, &cas, &ac>(events[n]);

  server_run<&all_ix, &all_cas, &all_ac>(later, m);
  server_run<&ix, &cas, &ac>(later, m);
  return same_stored<&all_cas, &all_ac, &cas, &ac>(key, i)
      && index_size(all_ix, key) == index_size(ix, key);
}
