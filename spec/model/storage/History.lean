module

public import CStyle
public import spec.model.storage.Index

/-! Histories of the index, one event after another. Properties take an arbitrary history, so they hold in every state the server can reach,
and however it chooses when to start a group. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

-- What can happen to an index: something is stored, something is used, and a group starts.
enum index_event_kind { INDEX_PUT, INDEX_USE, INDEX_START_GROUP };

typedef struct {
  enum index_event_kind kind;
  index_key key;
  uint64_t size; -- for `INDEX_PUT`
} index_event;

-- Applies one event. Whether that used its key: something was stored under it, or it was there.
bool index_apply<storage_index *ix>(index_event event) {
  if (event.kind == INDEX_PUT) return index_put<ix>(event.key, event.size);
  if (event.kind == INDEX_USE) return index_use<ix>(event.key);
  if (event.kind == INDEX_START_GROUP) index_start_group<ix>();
  return false;
}

-- Applies `n` events, in order.
void index_run<storage_index *ix>(const index_event events[], uint64_t n) {
  for (uint64_t i = 0; i < n; i += 1) {
    index_apply<ix>(events[i]);
  }
}

-- Which of the first `n` events used `key` last, counted from 1, in an index that starts out empty. 0 if none did.
uint64_t index_last_use(uint64_t limit, const index_event events[], uint64_t n, index_key key) {
  storage_index ix = index_new(limit);
  uint64_t last = 0;
  for (uint64_t i = 0; i < n; i += 1) {
    bool used = index_apply<&ix>(events[i]);
    if (used && index_key_equal(events[i].key, key)) last = i + 1;
  }
  return last;
}

-- The memory that the entry for `key` takes, or 0 if there is none.
uint64_t index_size(const storage_index ix, index_key key) {
  for (uint64_t i = 0; i < ix.n; i += 1) {
    if (index_key_equal(ix.entries[i].key, key)) return ix.entries[i].size;
  }
  return 0;
}

-- Whether all entries together take at most `limit` bytes.
bool index_fits(const storage_index ix, uint64_t limit) {
  uint64_t bytes = 0;
  for (uint64_t i = 0; i < ix.n; i += 1) {
    if (ix.entries[i].size > limit - bytes) return false;
    bytes += ix.entries[i].size;
  }
  return true;
}
