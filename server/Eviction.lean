module

public import CStyle
public import model.storage.History

/-! What we require of eviction. REAPI lets a server evict anything at any time, and so does
`model.service`. Of what should go, it says only this:

- ContentAddressableStorage: "The lifetime of entries in the CAS is implementation specific, but it
  SHOULD be long enough to allow for newly-added and recently looked-up entries to be used in
  subsequent calls (e.g. to [Execute])."
- ActionCache: "The lifetime of entries in the action cache is implementation-specific, but the
  server SHOULD assume that more recently used entries are more likely to be used again."

So what was not used for longest goes first. What is open: how much is evicted at once, beyond what
has to be, and so how long exactly something stays after its last use. That is tuning, for
measurements to decide.

No property says that this is about the same server as `server.Cas` and `server.ActionCache`, whose
stores have no limit and evict only when told to. `impl/Claims.lean` ties the server's storage to
the model here, and single calls of the CAS to `model.service`; that both are one is not proved.

Not modelled yet: which calls count as uses. A property would need a model with both the calls and
what is evicted. These two say more, and our server does both, though no property says so:

- FindMissingBlobs: "Servers SHOULD increase the lifetimes of the referenced blobs if necessary and
  applicable."
- GetActionResult: "The lifetimes of the referenced blobs SHOULD be increased if necessary and
  applicable." -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

-- What is stored never takes more memory than the limit, whatever clients do, and `index_bytes`
-- says how much that is.
bool prop_memory_stays_within_the_limit(uint64_t limit, const index_event events[], uint64_t n) {
  storage_index ix = index_new(limit);
  index_run<&ix>(events, n);
  uint64_t bytes = 0;
  for (uint64_t i = 0; i < ix.n; i += 1) {
    if (ix.entries[i].size > limit - bytes) return false;
    bytes += ix.entries[i].size;
  }
  return index_bytes(ix) == bytes;
}

-- No key has two entries, so nothing that was replaced still takes memory. `i` and `j` are any two.
bool prop_each_key_has_one_entry(uint64_t limit, const index_event events[], uint64_t n,
    uint64_t i, uint64_t j) {
  storage_index ix = index_new(limit);
  index_run<&ix>(events, n);
  if (i >= j || j >= ix.n) return true;
  return !index_key_equal(ix.entries[i].key, ix.entries[j].key);
}

-- What is stored is there afterwards: it is the latest use, which is never evicted, and nothing is
-- refused for lack of space. Only what is larger than the whole limit is refused.
bool prop_put_succeeds_if_it_can_fit(uint64_t limit, const index_event events[], uint64_t n,
    index_key key, uint64_t size) {
  if (n == 0xffffffffffffffff) return true; -- no room for one more
  storage_index ix = index_new(limit);
  index_run<&ix>(events, n);
  bool stored = index_put<&ix>(key, size);
  if (size > limit) return !stored;
  return stored && index_has(ix, key) && index_size(ix, key) == size;
}

-- Oldest first: once `gone` was evicted, everything still there, such as `kept`, was used after it.
bool prop_eviction_is_oldest_first(uint64_t limit, const index_event events[], uint64_t n,
    index_key kept, index_key gone) {
  storage_index ix = index_new(limit);
  index_run<&ix>(events, n);
  if (!index_has(ix, kept) || index_has(ix, gone)) return true;
  return index_last_use(limit, events, n, gone) < index_last_use(limit, events, n, kept);
}

-- Something is evicted, and what was used since is not. The limit is 10 and three entries take 4
-- each: 1, 2, then 1 is used, and 3 stored, each in a group of its own. That evicts 2.
bool witness_the_least_recently_used_is_evicted(void) {
  index_event events[7] = {};
  events[0].kind = INDEX_PUT;
  events[0].key.digest.size_bytes = 1;
  events[0].size = 4;
  events[1].kind = INDEX_START_GROUP;
  events[2].kind = INDEX_PUT;
  events[2].key.digest.size_bytes = 2;
  events[2].size = 4;
  events[3].kind = INDEX_START_GROUP;
  events[4].kind = INDEX_USE;
  events[4].key.digest.size_bytes = 1;
  events[5].kind = INDEX_START_GROUP;
  events[6].kind = INDEX_PUT;
  events[6].key.digest.size_bytes = 3;
  events[6].size = 4;
  storage_index ix = index_new(10);
  index_run<&ix>(events, 7);
  return index_has(ix, events[0].key) && !index_has(ix, events[2].key)
      && index_has(ix, events[6].key)
      && index_last_use(10, events, 7, events[0].key) == 5
      && index_last_use(10, events, 7, events[2].key) == 3;
}

-- What was used last is not evicted: as long as everything used since the last group started, such
-- as `other`, fits together with something new, that evicts none of it. What the new one replaces
-- does not count.
bool prop_the_latest_used_stay(uint64_t limit, const index_event events[], uint64_t n,
    index_key key, uint64_t size, index_key other) {
  if (n == 0xffffffffffffffff) return true; -- no room for one more
  storage_index ix = index_new(limit);
  index_run<&ix>(events, n);
  uint64_t start = 0; -- the event that started the last group, counted from 1
  for (uint64_t i = 0; i < n; i += 1) {
    if (events[i].kind == INDEX_START_GROUP) start = i + 1;
  }
  uint64_t bytes = 0;
  for (uint64_t i = 0; i < ix.n; i += 1) {
    if (!index_key_equal(ix.entries[i].key, key)
        && index_last_use(limit, events, n, ix.entries[i].key) > start) {
      bytes += ix.entries[i].size;
    }
  }
  if (size > limit || bytes > limit - size) return true;
  if (!index_has(ix, other) || index_last_use(limit, events, n, other) <= start) return true;

  index_put<&ix>(key, size);
  return index_has(ix, other);
}

-- What was used since the last group started stays, though the group before it goes: 1 is used, and
-- 3 stored. The entry evicted is larger than needed.
bool witness_the_latest_used_stay(void) {
  index_event events[4] = {};
  events[0].kind = INDEX_PUT;
  events[0].key.digest.size_bytes = 1;
  events[0].size = 40;
  events[1].kind = INDEX_PUT;
  events[1].key.digest.size_bytes = 2;
  events[1].size = 50;
  events[2].kind = INDEX_START_GROUP;
  events[3].kind = INDEX_USE;
  events[3].key.digest.size_bytes = 1;
  index_key other = events[1].key;
  index_key key = {};
  key.digest.size_bytes = 3;
  storage_index ix = index_new(100);
  index_run<&ix>(events, 4);
  index_put<&ix>(key, 20);
  return index_has(ix, events[0].key) && !index_has(ix, other) && index_bytes(ix) == 60;
}

-- What is replaced does not count: 1 takes 3 and is replaced by one that takes 5, and 2 takes 4.
-- Both were used since the last group started, and fit the limit of 10. An older one goes.
bool witness_replacing_evicts_no_latest(void) {
  index_event events[4] = {};
  events[0].kind = INDEX_PUT;
  events[0].key.digest.size_bytes = 3;
  events[0].size = 3;
  events[1].kind = INDEX_START_GROUP;
  events[2].kind = INDEX_PUT;
  events[2].key.digest.size_bytes = 1;
  events[2].size = 3;
  events[3].kind = INDEX_PUT;
  events[3].key.digest.size_bytes = 2;
  events[3].size = 4;
  storage_index ix = index_new(10);
  index_run<&ix>(events, 4);
  index_put<&ix>(events[2].key, 5);
  return !index_has(ix, events[0].key) && index_has(ix, events[3].key) && index_bytes(ix) == 9;
}

-- Nothing is evicted needlessly: if something fits, in place of what its key had before, then all
-- others, such as `other`, are still there, and as they were.
bool prop_nothing_is_evicted_while_it_fits(uint64_t limit, const index_event events[], uint64_t n,
    index_key key, uint64_t size, index_key other) {
  if (n == 0xffffffffffffffff) return true; -- no room for one more
  if (index_key_equal(key, other)) return true;
  storage_index ix = index_new(limit);
  index_run<&ix>(events, n);
  uint64_t others = index_bytes(ix) - index_size(ix, key);
  if (size > limit || others > limit - size) return true;
  bool before = index_has(ix, other);
  uint64_t before_size = index_size(ix, other);

  index_put<&ix>(key, size);
  return index_has(ix, other) == before && index_size(ix, other) == before_size
      && index_bytes(ix) == others + size;
}

-- Storing something may evict others, such as `other`, but does nothing else to them.
bool prop_storing_only_evicts_others(uint64_t limit, const index_event events[], uint64_t n,
    index_key key, uint64_t size, index_key other) {
  if (n == 0xffffffffffffffff) return true; -- no room for one more
  if (index_key_equal(key, other)) return true;
  storage_index ix = index_new(limit);
  index_run<&ix>(events, n);
  bool before = index_has(ix, other);
  uint64_t before_size = index_size(ix, other);

  index_put<&ix>(key, size);
  if (!index_has(ix, other)) return true;
  return before && index_size(ix, other) == before_size;
}

-- What is refused leaves everything as it was. So do uses, which only say whether the key is there,
-- and starting a group. `other` is any key.
bool prop_only_storing_evicts(uint64_t limit, const index_event events[], uint64_t n,
    index_event event, index_key other) {
  if (event.kind == INDEX_PUT && event.size <= limit) return true;
  storage_index ix = index_new(limit);
  index_run<&ix>(events, n);
  bool had = index_has(ix, event.key);
  bool before = index_has(ix, other);
  uint64_t before_size = index_size(ix, other);
  uint64_t before_bytes = index_bytes(ix);

  bool used = index_apply<&ix>(event);
  if (used != (event.kind == INDEX_USE && had)) return false;
  return index_has(ix, other) == before && index_size(ix, other) == before_size
      && index_bytes(ix) == before_bytes;
}
