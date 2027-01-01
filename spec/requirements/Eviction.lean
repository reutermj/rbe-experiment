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
--
-- Why: our choice, as whoever starts the server says how much memory it may take.
bool prop_memory_stays_within_the_limit(uint64_t limit, const index_event events[], uint64_t n) {
  storage_index ix = index_new(limit);
  index_run<&ix>(events, n);
  return index_fits(ix, limit);
}

-- No key has two entries. `i` and `j` are any two places in the index.
--
-- Why: so nothing that was replaced still takes memory.
bool prop_each_key_has_one_entry(uint64_t limit, const index_event events[], uint64_t n,
    uint64_t i, uint64_t j) {
  storage_index ix = index_new(limit);
  index_run<&ix>(events, n);
  if (i >= j || j >= ix.n) return true;
  return !index_key_equal(ix.entries[i].key, ix.entries[j].key);
}

-- What is no larger than the whole limit is stored, and is there afterwards, with its size. What is larger is refused.
--
-- Why: our choice. What is stored is the latest use, which is never evicted, and nothing is refused for lack of space.
bool prop_put_succeeds_if_it_can_fit(uint64_t limit, const index_event events[], uint64_t n,
    index_key key, uint64_t size) {
  if (n == 0xffffffffffffffff) return true; -- no room for one more
  storage_index ix = index_new(limit);
  index_run<&ix>(events, n);
  bool stored = index_put<&ix>(key, size);
  if (size > limit) return !stored;
  return stored && index_has(ix, key) && index_size(ix, key) == size;
}

-- If something was evicted, such as `gone`, all that is still there, such as `kept`, was used after it.
--
-- Why: both SHOULDs above. What was used lately is kept longest.
--
-- It also holds if `gone` was never stored: its last use is 0 then, which is before all others.
bool prop_eviction_is_oldest_first(uint64_t limit, const index_event events[], uint64_t n,
    index_key kept, index_key gone) {
  storage_index ix = index_new(limit);
  index_run<&ix>(events, n);
  if (!index_has(ix, kept) || index_has(ix, gone)) return true;
  return index_last_use(limit, events, n, gone) < index_last_use(limit, events, n, kept);
}

-- There is a history in which something is evicted, and what was used since is not. The limit is 10 and three entries take 4 each: 1, 2,
-- then 1 is used, and 3 stored, each in a group of its own. That evicts 2, and not 1, which is not in the newest group either.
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

namespace Eviction

-- Whether a group started at an event, counted from 1. At 0, the first one did.
bool is_start_of_group(const index_event events[], uint64_t n, uint64_t start) {
  return start == 0 || (start <= n && events[start - 1].kind == INDEX_START_GROUP);
}

-- The size of all that is in the index after `n` events and was used after the event `start`. What `key` has does not count.
uint64_t bytes_used_since(const storage_index ix, uint64_t limit, const index_event events[], uint64_t n, uint64_t start, index_key key) {
  uint64_t bytes = 0;
  for (uint64_t i = 0; i < ix.n; i += 1) {
    if (!index_key_equal(ix.entries[i].key, key)
        && index_last_use(limit, events, n, ix.entries[i].key) > start) {
      bytes += ix.entries[i].size;
    }
  }
  return bytes;
}

end Eviction

-- If all that was used since a group started fits together with something new, storing that evicts none of it. `start` is the event at
-- which the group started, `key` is what is stored, and `other` anything that was used since.
--
-- Why: our choice. What was used last stays, and no more groups go than have to.
--
-- For example, the limit is 100. `1` was stored with 40 bytes and `2` with 50, then a group started, and `1` was used. So `1` is all that
-- was used since. It fits together with 20 new bytes, and stays when these are stored. `2` goes.
--
-- What `key` had before does not count, as the new entry replaces it.
bool prop_the_latest_used_stay(uint64_t limit, const index_event events[], uint64_t n,
    uint64_t start, index_key key, uint64_t size, index_key other) {
  if (n == 0xffffffffffffffff) return true; -- no room for one more
  storage_index ix = index_new(limit);
  index_run<&ix>(events, n);
  if (!Eviction.is_start_of_group(events, n, start)) return true;
  if (size > limit || Eviction.bytes_used_since(ix, limit, events, n, start, key) > limit - size) return true;
  if (!index_has(ix, other) || index_last_use(limit, events, n, other) <= start) return true;
  index_put<&ix>(key, size);
  return index_has(ix, other);
}

-- The example above: 1 and 2 are stored, a group starts with event 3, and 1 is used. Storing 3, with 20 bytes, leaves 1 and evicts 2. That
-- is larger than it had to be.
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
  if (!Eviction.is_start_of_group(events, 4, 3) || Eviction.bytes_used_since(ix, 100, events, 4, 3, key) != 40) return false;
  if (!index_has(ix, used) || index_last_use(100, events, 4, used) <= 3 || index_last_use(100, events, 4, old) > 3) return false;
  index_put<&ix>(key, 20);
  return index_has(ix, used) && !index_has(ix, old) && index_bytes(ix) == 60;
}

-- What is replaced does not count. The limit is 10. 1 takes 3 and is replaced by one that takes 5, and 2 takes 4. Both were used since the
-- last group started, and fit together, so 2 stays. An older one goes.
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

-- If something fits, in place of what its key had before, all others, such as `other`, are still there, and as they were.
--
-- Why: our choice. Nothing is evicted needlessly.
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

-- If an entry, such as `other`, is there after something else was stored, it was there before, with the same size.
--
-- Why: so storing may evict others, but does nothing else to them.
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

-- An event that stores nothing leaves every entry as it was, such as `other`. It is one of these:
-- - Something is too large, and refused.
-- - A key is used. That says whether the key is there.
-- - A group starts.
--
-- Why: our choice. So reads and lookups never evict anything.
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
