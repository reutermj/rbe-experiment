module

public import CStyle
public import model.cluster.Cas

/-! Clients cannot tell the shards from the one store of `model.service.Cas`, so whatever REAPI
requires of the one store, proved in `reapi.Cas`, holds of what clients see of the shards. -/

open CStyle.Ext.Api

public section

-- After any history, whatever a client calls next, the shards answer what the one store does. As the
-- history is arbitrary, that is every answer a client ever gets.
bool prop_cluster_looks_like_one_store(const cas_event events[], uint32_t n, digest d, blob b) {
  blob_map one = cas_new();
  blob_map shards[NUM_SHARDS] = {};
  cas_run<&one>(events, n);
  cluster_run(shards, events, n);

  if (cluster_is_missing(shards, d) != cas_is_missing<&one>(d)) return false;

  blob got = {};
  blob want = {};
  if (cluster_read(shards, d, &got) != cas_read<&one>(d, &want)) return false;
  if (!blob_equal(got, want)) return false;

  return cluster_update(shards, d, b) == cas_update<&one>(d, b);
}
