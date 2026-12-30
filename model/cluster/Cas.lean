module

public import CStyle
public import model.service.Cas.History

/-! The CAS spread over several storage hosts. Each host, a shard, is a small store of its own that
behaves as `model.service.Cas` says, and a blob's digest chooses the shard that holds it.

A call here reaches its shard and comes back at once: messages, crashes and calls that overlap are
not modelled yet. -/

open CStyle.Ext.Api

public section

const uint32_t NUM_SHARDS = 4;

-- The bits of a hash are as good as random, so the shards fill evenly.
uint32_t shard_of(digest d) {
  return d.hash.words[0] % NUM_SHARDS;
}

rpc_code cluster_update(blob_map shards[], digest d, blob b) {
  return cas_update<&shards[shard_of(d)]>(d, b);
}

rpc_code cluster_read(const blob_map shards[], digest d, blob *out) {
  return cas_read<&shards[shard_of(d)]>(d, out);
}

bool cluster_is_missing(const blob_map shards[], digest d) {
  return cas_is_missing<&shards[shard_of(d)]>(d);
}

void cluster_evict(blob_map shards[], digest d) {
  cas_evict<&shards[shard_of(d)]>(d);
}

-- Applies `n` events to the shards, in order, as `cas_run` does to one store.
void cluster_run(blob_map shards[], const cas_event events[], uint32_t n) {
  for (uint32_t i = 0; i < n; i += 1) {
    if (events[i].kind == CAS_UPDATE) {
      cluster_update(shards, events[i].d, events[i].b);
    } else {
      cluster_evict(shards, events[i].d);
    }
  }
}

