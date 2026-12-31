module

public import CStyle
public import spec.model.cluster.Cas

/-! Clients cannot tell the shards from the one store of `model.service`, so whatever REAPI requires of the one store, proved in
`spec.external.reapi.Cas`, holds of what clients see of the shards.

After any history, whatever a client calls next, the shards answer what the one store does. As the history is arbitrary, that is every
answer a client ever gets. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

bool prop_cluster_Read_looks_like_one_store(const cas_event events[], uint32_t n,
    ReadRequest request) {
  blob_map one = cas_new();
  blob_map shards[NUM_SHARDS] = {};
  cas_run<&one>(events, n);
  cluster_run(shards, events, n);

  ReadResponse got = {};
  ReadResponse want = {};
  if (cluster_Read(shards, request, &got) != Read<&one>(request, &want)) return false;
  return blob_equal(got.data, want.data);
}

bool prop_cluster_Write_looks_like_one_store(const cas_event events[], uint32_t n,
    const WriteRequest requests[], uint32_t n_requests) {
  blob_map one = cas_new();
  blob_map shards[NUM_SHARDS] = {};
  cas_run<&one>(events, n);
  cluster_run(shards, events, n);

  WriteResponse got = {};
  WriteResponse want = {};
  if (cluster_Write(shards, requests, n_requests, &got)
      != Write<&one>(requests, n_requests, &want)) {
    return false;
  }
  return got.committed_size == want.committed_size;
}

-- The answers list the same blobs: `d` is any of them.
bool prop_cluster_FindMissingBlobs_looks_like_one_store(const cas_event events[], uint32_t n,
    FindMissingBlobsRequest request, Digest d) {
  blob_map one = cas_new();
  blob_map shards[NUM_SHARDS] = {};
  cas_run<&one>(events, n);
  cluster_run(shards, events, n);

  FindMissingBlobsResponse got = cluster_FindMissingBlobs(shards, request);
  FindMissingBlobsResponse want = FindMissingBlobs<&one>(request);
  return digests_contain(got.missing_blob_digests, got.n_missing_blob_digests, d)
    == digests_contain(want.missing_blob_digests, want.n_missing_blob_digests, d);
}

-- Without this, a `cluster_run` that ignored events, or did them some other way, would leave the properties above saying little. `n + 1`
-- events do what `n` do and then the last one, to any `d`.
bool prop_cluster_histories_apply_every_event(const cas_event events[], uint32_t n, Digest d) {
  if (n == 0xffffffff) return true; -- no room for one more
  blob_map all[NUM_SHARDS] = {};
  cluster_run(all, events, n + 1);

  blob_map shards[NUM_SHARDS] = {};
  cluster_run(shards, events, n);
  if (events[n].kind == CAS_WRITE) {
    WriteResponse response = {};
    cluster_Write(shards, events[n].requests, events[n].n_requests, &response);
  } else if (events[n].kind == CAS_EVICT) {
    cluster_evict(shards, events[n].evicted);
  }

  ReadRequest request = { .resource = d };
  ReadResponse got = {};
  ReadResponse want = {};
  if (cluster_Read(all, request, &got) != cluster_Read(shards, request, &want)) return false;
  return blob_equal(got.data, want.data);
}
