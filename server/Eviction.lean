module

public import CStyle
public import model.storage.History

/-! What we require of eviction. Neither REAPI nor Bazel does: REAPI lets a server evict anything at
any time, and so does `model.service`. These are our own choices.

What is open: how much is evicted at once, beyond what has to be, and so how long exactly something
stays after its last use. That is tuning, for measurements to decide. -/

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

/-! ## What the helpers mean -/

-- An index starts out empty.
bool prop_a_new_index_is_empty(uint64_t limit, index_key key) {
  storage_index ix = index_new(limit);
  return !index_has(ix, key) && index_size(ix, key) == 0 && index_bytes(ix) == 0;
}

-- Keys are equal if they are of the same kind and have the same digest.
bool prop_index_key_equal_checks_both(index_key a, index_key b) {
  return index_key_equal(a, b) == (a.is_result == b.is_result && digest_equal(a.digest, b.digest));
}

-- An entry is there if one of the array has its key. This says so for the last one, and the rest.
bool prop_index_has_looks_at_every_entry(storage_index ix, index_key key) {
  if (ix.n == 0) return !index_has(ix, key);
  index_entry last = ix.entries[ix.n - 1];
  bool has = index_has(ix, key);
  ix.n -= 1;
  return has == (index_has(ix, key) || index_key_equal(last.key, key));
}

-- The size is that of the first entry with the key.
bool prop_index_size_looks_at_every_entry(storage_index ix, index_key key) {
  if (ix.n == 0) return index_size(ix, key) == 0;
  index_entry last = ix.entries[ix.n - 1];
  uint64_t size = index_size(ix, key);
  ix.n -= 1;
  if (index_has(ix, key)) return size == index_size(ix, key);
  return size == (index_key_equal(last.key, key) ? last.size : 0);
}

-- The memory that all take is the sum of their sizes.
bool prop_index_bytes_adds_every_entry(storage_index ix) {
  if (ix.n == 0) return index_bytes(ix) == 0;
  uint64_t last = ix.entries[ix.n - 1].size;
  uint64_t bytes = index_bytes(ix);
  ix.n -= 1;
  return bytes == index_bytes(ix) + last;
}

-- Each event is the call it is named after: no `later` events tell them apart either, such as by
-- what is evicted. `key` is any. This makes one call itself, and all others through `index_apply`,
-- whose C has to be read for the rest: that it does nothing but make them.
bool prop_index_apply_makes_the_call(uint64_t limit, const index_event events[], uint64_t n,
    index_event event, const index_event later[], uint64_t m, index_key key) {
  storage_index applied = index_new(limit);
  index_run<&applied>(events, n);
  bool applied_used = index_apply<&applied>(event);

  storage_index ix = index_new(limit);
  index_run<&ix>(events, n);
  bool used = false;
  if (event.kind == INDEX_PUT) {
    used = index_put<&ix>(event.key, event.size);
  } else if (event.kind == INDEX_USE) {
    used = index_use<&ix>(event.key);
  } else if (event.kind == INDEX_START_GROUP) {
    index_start_group<&ix>();
  }

  index_run<&applied>(later, m);
  index_run<&ix>(later, m);
  return applied_used == used && index_has(applied, key) == index_has(ix, key)
      && index_size(applied, key) == index_size(ix, key) && index_bytes(applied) == index_bytes(ix);
}

-- `n + 1` events do what `n` do, and then the last one, whatever happens `later`. `key` is any.
bool prop_index_histories_apply_every_event(uint64_t limit, const index_event events[], uint64_t n,
    const index_event later[], uint64_t m, index_key key) {
  if (n == 0xffffffffffffffff) return true; -- no room for one more
  storage_index all = index_new(limit);
  index_run<&all>(events, n + 1);
  storage_index ix = index_new(limit);
  index_run<&ix>(events, n);
  index_apply<&ix>(events[n]);

  index_run<&all>(later, m);
  index_run<&ix>(later, m);
  return index_has(all, key) == index_has(ix, key) && index_size(all, key) == index_size(ix, key)
      && index_bytes(all) == index_bytes(ix);
}

-- No events use nothing, and event `n + 1` is the last use of `key` if it used that, or else the
-- last use stays what it was.
bool prop_index_last_use_is_the_last(uint64_t limit, const index_event events[], uint64_t n,
    index_key key) {
  if (index_last_use(limit, events, 0, key) != 0) return false;
  if (n == 0xffffffffffffffff) return true; -- no room for one more
  storage_index ix = index_new(limit);
  index_run<&ix>(events, n);
  bool used = index_apply<&ix>(events[n]) && index_key_equal(events[n].key, key);
  uint64_t last = index_last_use(limit, events, n + 1, key);
  return last == (used ? n + 1 : index_last_use(limit, events, n, key));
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
