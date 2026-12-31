module

public import CStyle
public import spec.model.service.Cas.History

/-! The CAS spread over several storage hosts. Each host, a shard, is a small store of its own that
behaves as `model.service` says, and a blob's digest chooses the shard that holds it.

A call here reaches its shard and comes back at once: messages, crashes and calls that overlap are
not modelled yet. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

const uint32_t NUM_SHARDS = 4;

-- The bits of a hash are as good as random, so the shards fill evenly.
uint32_t shard_of(Digest d) {
  return d.hash.bytes[0] % NUM_SHARDS;
}

rpc_code cluster_Read(const blob_map shards[], ReadRequest request, ReadResponse *response) {
  return Read<&shards[shard_of(request.resource)]>(request, response);
}

-- The first message names the blob, so the shard is known when the upload begins.
rpc_code cluster_Write(blob_map shards[], const WriteRequest requests[], uint32_t n,
    WriteResponse *response) {
  if (!write_names_blob(requests, n)) return RPC_INVALID_ARGUMENT;
  return Write<&shards[shard_of(requests[0].resource)]>(requests, n, response);
}

-- Asks the shard of each blob. One request per shard would do, which is not modelled yet.
FindMissingBlobsResponse cluster_FindMissingBlobs(const blob_map shards[],
    FindMissingBlobsRequest request) {
  FindMissingBlobsResponse response = {};
  response.missing_blob_digests = malloc(sizeof(Digest) * request.n_blob_digests);
  for (uint32_t i = 0; i < request.n_blob_digests; i += 1) {
    if (!cas_has<&shards[shard_of(request.blob_digests[i])]>(request.blob_digests[i])) {
      response.missing_blob_digests[response.n_missing_blob_digests] = request.blob_digests[i];
      response.n_missing_blob_digests += 1;
    }
  }
  return response;
}

void cluster_evict(blob_map shards[], Digest d) {
  cas_evict<&shards[shard_of(d)]>(d);
}

-- Applies `n` events to the shards, in order, as `cas_run` does to one store.
void cluster_run(blob_map shards[], const cas_event events[], uint32_t n) {
  for (uint32_t i = 0; i < n; i += 1) {
    if (events[i].kind == CAS_WRITE) {
      WriteResponse response = {};
      cluster_Write(shards, events[i].requests, events[i].n_requests, &response);
    } else if (events[i].kind == CAS_EVICT) {
      cluster_evict(shards, events[i].evicted);
    }
  }
}
