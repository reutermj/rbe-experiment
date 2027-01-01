module

public import CStyle
public import spec.model.storage.History

/-! What we require of eviction. REAPI lets a server evict anything at any time, and so does `spec.model.service`. Of what should go, it
says only this:

- ContentAddressableStorage: "The lifetime of entries in the CAS is implementation specific, but it SHOULD be long enough to allow for
  newly-added and recently looked-up entries to be used in subsequent calls (e.g. to [Execute])."
- ActionCache: "The lifetime of entries in the action cache is implementation-specific, but the server SHOULD assume that more recently used
  entries are more likely to be used again."

So what was not used for longest goes first. What is open: how often groups start, and with it how much is evicted at once, beyond what has
to be, and how long exactly something stays after its last use. That is tuning, for measurements to decide.

This is about the names and sizes that `spec.model.storage.Index` has. `spec.requirements.Uses` says what it means for the calls: that
clients see what the index has, which calls count as uses, and that nothing but an upload evicts. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

-- What is stored never takes more memory than the limit, whatever clients do.
bool prop_memory_stays_within_the_limit(uint64_t limit, const index_event events[], uint64_t n) {
  storage_index ix = index_new(limit);
  index_run<&ix>(events, n);
  return index_fits(ix, limit);
}

-- No key has two entries, so nothing that was replaced still takes memory. `i` and `j` are any two.
bool prop_each_key_has_one_entry(uint64_t limit, const index_event events[], uint64_t n,
    uint64_t i, uint64_t j) {
  storage_index ix = index_new(limit);
  index_run<&ix>(events, n);
  if (i >= j || j >= ix.n) return true;
  return !index_key_equal(ix.entries[i].key, ix.entries[j].key);
}

-- What is stored is there afterwards: it is the latest use, which is never evicted, and nothing is refused for lack of space. Only what is
-- larger than the whole limit is refused.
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

-- Something is evicted, and what was used since is not. The limit is 10 and three entries take 4 each: 1, 2, then 1 is used, and 3 stored,
-- each in a group of its own. That evicts 2, and not 1, which is not in the newest group either.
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

-- What was used last is not evicted, and no more groups go than have to. `start` is any event that started a group, counted from 1, or 0
-- for the first group. As long as everything used after it, such as `other`, fits together with something new, that evicts none of it. What
-- the new one replaces does not count. So the property is about one case, which the three lines before the `if` name: a group started at
-- `start`, `other` is there and was used after that, and all that was used after that fits together with the new entry. `bytes` is the
-- size of all that was used after that.
bool prop_the_latest_used_stay(uint64_t limit, const index_event events[], uint64_t n,
    uint64_t start, index_key key, uint64_t size, index_key other) {
  storage_index ix = index_new(limit);
  index_run<&ix>(events, n);
  uint64_t bytes = 0;
  for (uint64_t i = 0; i < ix.n; i += 1) {
    if (!index_key_equal(ix.entries[i].key, key)
        && index_last_use(limit, events, n, ix.entries[i].key) > start) {
      bytes += ix.entries[i].size;
    }
  }
  bool group_started = start == 0 || (start <= n && events[start - 1].kind == INDEX_START_GROUP);
  bool used_since = index_has(ix, other) && index_last_use(limit, events, n, other) > start;
  bool all_fits = size <= limit && bytes <= limit - size;
  if (n == 0xffffffffffffffff) return true; -- no room for one more
  if (!group_started || !used_since || !all_fits) return true;
  index_put<&ix>(key, size);
  return index_has(ix, other);
}

-- The case of the property is there. 1 and 2 are stored, a group starts with event 3, and 1 is used. So a group started at 3, 1 is there
-- and was used after that, and all that was used after that, the 40 of 1, fits together with the 20 of 3. Storing 3 leaves 1 then, though
-- the group before goes, with 2. The entry evicted is larger than needed.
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
  index_key used = events[0].key;
  index_key old = events[1].key;
  index_key key = {};
  key.digest.size_bytes = 3;
  storage_index ix = index_new(100);
  index_run<&ix>(events, 4);
  bool group_started = events[2].kind == INDEX_START_GROUP;
  bool used_since = index_has(ix, used) && index_last_use(100, events, 4, used) > 3 && index_last_use(100, events, 4, old) <= 3;
  bool all_fits = index_size(ix, used) == 40 && 40 <= 100 - 20;
  index_put<&ix>(key, 20);
  return group_started && used_since && all_fits && index_has(ix, used) && !index_has(ix, old) && index_bytes(ix) == 60;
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

-- Nothing is evicted needlessly: if something fits, in place of what its key had before, then all others, such as `other`, are still there,
-- and as they were.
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

-- What is refused leaves everything as it was. So do uses, which only say whether the key is there, and starting a group. `other` is any
-- key.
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
