module

public import CStyle
public import spec.model.cluster.Cas

/-! Clients cannot tell the shards from the one store of `spec.model.service`. That is more than that both follow the same rules, as rules
leave some answers open.

After any history, whatever a client calls next, the shards answer what the one store does. As the history is arbitrary, that is every
answer a client ever gets. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

-- The shards answer `Read` with the status and the data that the one store does.
bool prop_cluster_Read_looks_like_one_store(const cas_event events[], uint32_t n,
    ReadRequest request) {
  blob_map one = Cas.new();
  cluster_store shards = Cluster.new();
  Cas.run(&one, events, n);
  Cas.run(&shards, events, n);

  ReadResponse got = {};
  ReadResponse want = {};
  if (Cluster.Read(shards, request, &got) != Cas.Read<&one>(request, &want)) return false;
  return Blob.is_same(got.data, want.data);
}

-- The shards answer `Write` with the status and the size that the one store does.
--
-- What the upload stores is the same too: it is one more event of the history, after which the other two properties hold.
bool prop_cluster_Write_looks_like_one_store(const cas_event events[], uint32_t n,
    const WriteRequest requests[], uint32_t n_requests) {
  blob_map one = Cas.new();
  cluster_store shards = Cluster.new();
  Cas.run(&one, events, n);
  Cas.run(&shards, events, n);

  WriteResponse got = {};
  WriteResponse want = {};
  if (Cluster.Write(shards, requests, n_requests, &got)
      != Cas.Write<&one>(requests, n_requests, &want)) {
    return false;
  }
  return got.committed_size == want.committed_size;
}

-- The shards say that the same blobs are missing as the one store does. `d` is any blob.
--
-- Not covered: in which order, and how often, they are listed.
bool prop_cluster_FindMissingBlobs_looks_like_one_store(const cas_event events[], uint32_t n,
    FindMissingBlobsRequest request, Digest d) {
  blob_map one = Cas.new();
  cluster_store shards = Cluster.new();
  Cas.run(&one, events, n);
  Cas.run(&shards, events, n);

  FindMissingBlobsResponse got = Cluster.FindMissingBlobs(shards, request);
  FindMissingBlobsResponse want = Cas.FindMissingBlobs<&one>(request);
  return Digest.is_among(got.missing_blob_digests, got.n_missing_blob_digests, d)
    == Digest.is_among(want.missing_blob_digests, want.n_missing_blob_digests, d);
}
