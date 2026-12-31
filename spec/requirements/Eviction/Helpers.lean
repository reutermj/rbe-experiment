module

public import CStyle
public import spec.model.storage.History

/-! What the helpers mean that `spec.requirements.Eviction` is written with. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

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

-- All fit if the last one does, and the rest in what that leaves.
bool prop_index_fits_adds_every_entry(storage_index ix, uint64_t limit) {
  if (ix.n == 0) return index_fits(ix, limit);
  uint64_t last = ix.entries[ix.n - 1].size;
  bool fits = index_fits(ix, limit);
  ix.n -= 1;
  return fits == (last <= limit && index_fits(ix, limit - last));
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
