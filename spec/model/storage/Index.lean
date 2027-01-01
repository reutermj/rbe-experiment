module

public import CStyle
public import spec.external.reapi.Digest

/-! What the server keeps in memory, and what it evicts when that gets too much. The index has the names and sizes of blobs and action
results; what they hold does not matter here.

Entries are in groups by when they were last used. A use moves an entry to the newest group, and the oldest group is evicted as a whole. So
a use of an entry that is in the newest group already changes nothing, which keeps the most common calls cheap. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

-- A blob, or the result of the action with this digest.
typedef struct {
  bool is_result;
  Digest digest;
} index_key;

-- `size` is all the memory it takes: that of the data and that of keeping it.
typedef struct {
  index_key key;
  uint64_t size;
  uint64_t group;
} index_entry;

-- `n` entries, each with a key of its own. `newest` is the group that uses move entries to.
typedef lean struct {
  index_entry entries[];
  uint64_t n;
  uint64_t newest;
  uint64_t limit;
} storage_index;

-- An index without entries.
storage_index index_new(uint64_t limit) {
  storage_index ix = { .limit = limit };
  return ix;
}

bool index_key_equal(index_key a, index_key b) {
  return a.is_result == b.is_result && Digest.is_same(a.digest, b.digest);
}

-- Whether there is an entry for `key`.
bool index_has(const storage_index ix, index_key key) {
  for (uint64_t i = 0; i < ix.n; i += 1) {
    if (index_key_equal(ix.entries[i].key, key)) return true;
  }
  return false;
}

-- The memory that all entries take.
uint64_t index_bytes(const storage_index ix) {
  uint64_t bytes = 0;
  for (uint64_t i = 0; i < ix.n; i += 1) {
    bytes += ix.entries[i].size;
  }
  return bytes;
}

-- The oldest group that has entries, or the newest if there are none.
uint64_t index_oldest(const storage_index ix) {
  uint64_t oldest = ix.newest;
  for (uint64_t i = 0; i < ix.n; i += 1) {
    if (ix.entries[i].group < oldest) oldest = ix.entries[i].group;
  }
  return oldest;
}

-- Removes the entry for `key`, if there is one.
void index_remove<storage_index *ix>(index_key key) {
  uint64_t kept = 0;
  for (uint64_t i = 0; i < ix->n; i += 1) {
    if (!index_key_equal(ix->entries[i].key, key)) {
      ix->entries[kept] = ix->entries[i];
      kept += 1;
    }
  }
  ix->n = kept;
}

-- Removes the entries of a group.
void index_remove_group<storage_index *ix>(uint64_t group) {
  uint64_t kept = 0;
  for (uint64_t i = 0; i < ix->n; i += 1) {
    if (ix->entries[i].group != group) {
      ix->entries[kept] = ix->entries[i];
      kept += 1;
    }
  }
  ix->n = kept;
}

-- Evicts the oldest groups until `size` more bytes fit. Each round removes an entry at least.
void index_make_room<storage_index *ix>(uint64_t size) {
  uint64_t rounds = ix->n;
  for (uint64_t i = 0; i < rounds; i += 1) {
    if (index_bytes(*ix) <= ix->limit - size) return;
    index_remove_group<ix>(index_oldest(*ix));
  }
}

-- Something was stored, in place of what the key had before. The oldest groups go until it fits. Whether it was: what is larger than the
-- limit can never fit, and changes nothing.
export bool index_put<storage_index *ix>(index_key key, uint64_t size) {
  if (size > ix->limit) return false;
  index_remove<ix>(key);
  index_make_room<ix>(size);
  index_entry entries[] = malloc(sizeof(index_entry) * (ix->n + 1));
  for (uint64_t i = 0; i < ix->n; i += 1) {
    entries[i] = ix->entries[i];
  }
  entries[ix->n].key = key;
  entries[ix->n].size = size;
  entries[ix->n].group = ix->newest;
  ix->entries = entries;
  ix->n += 1;
  return true;
}

-- Something was read, or a client was told that it is there, so its entry moves to the newest group. Whether it is there.
export bool index_use<storage_index *ix>(index_key key) {
  for (uint64_t i = 0; i < ix->n; i += 1) {
    if (index_key_equal(ix->entries[i].key, key)) {
      ix->entries[i].group = ix->newest;
      return true;
    }
  }
  return false;
}

-- From now on, uses move entries to a new group. The server chooses when: more groups evict less at a time, and move entries more often.
export void index_start_group<storage_index *ix>(void) {
  ix->newest += 1;
}
