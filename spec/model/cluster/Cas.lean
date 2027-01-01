module

public import CStyle
public import spec.model.service.Cas.Server

/-! The CAS spread over several storage hosts. Each host, a shard, is a small store of its own that behaves as `spec.model.service` says,
and a blob's digest chooses the shard that holds it.

Together they are a CAS server too. It follows every rule that the one store does: see `#check_api` in `tests/checks/Checks.lean`.

A call here reaches its shard and comes back at once: messages, crashes and calls that overlap are not modelled yet. -/

open CStyle.Ext.Api CStyle.Ext.Lean

@[expose] public section

const uint32_t NUM_SHARDS = 4;

-- The number of the shard that has a blob: what remains of the first byte of its hash.
--
-- Why: our choice. The bits of a hash are as good as random, so the shards fill evenly.
uint32_t shard_of(Digest d) {
  return d.hash.bytes[0] % NUM_SHARDS;
}

namespace Cluster

-- Asks the shard of the blob.
rpc_code Read(const blob_map shards[], ReadRequest request, ReadResponse *response) {
  return Cas.Read<&shards[shard_of(request.resource)]>(request, response);
}

-- Stores the blob in its shard. The first message names the blob, so the shard is known when the upload begins.
rpc_code Write(blob_map shards[], const WriteRequest requests[], uint32_t n,
    WriteResponse *response) {
  if (!Upload.names_blob(requests, n)) return RPC_INVALID_ARGUMENT;
  return Cas.Write<&shards[shard_of(requests[0].resource)]>(requests, n, response);
}

-- Asks the shard of each blob. One request per shard would do, which is not modelled yet.
FindMissingBlobsResponse FindMissingBlobs(const blob_map shards[],
    FindMissingBlobsRequest request) {
  FindMissingBlobsResponse response = {};
  response.missing_blob_digests = malloc(sizeof(Digest) * request.n_blob_digests);
  for (uint32_t i = 0; i < request.n_blob_digests; i += 1) {
    if (!Cas.has<&shards[shard_of(request.blob_digests[i])]>(request.blob_digests[i])) {
      response.missing_blob_digests[response.n_missing_blob_digests] = request.blob_digests[i];
      response.n_missing_blob_digests += 1;
    }
  }
  return response;
}

-- The shard of the blob drops it.
void evict(blob_map shards[], Digest d) {
  Cas.evict<&shards[shard_of(d)]>(d);
}

end Cluster

/-! ## The shards are a server -/

/-- All the shards: an array with `NUM_SHARDS` stores. It is Lean because no C function returns an array. -/
abbrev cluster_store := Vector blob_map NUM_SHARDS.toNat

/-- C can use such an array as any other. -/
instance : CArray cluster_store blob_map where
  get a i := a.toArray[i]!
  modify a i f := ⟨a.toArray.modify i f, by simp⟩
  getU a i := a.toArray[i.toNat]!
  modifyU a i f := ⟨a.toArray.modify i.toNat f, by simp⟩
  toArray a := a.toArray
  size _ := NUM_SHARDS.toNat

/-- Shards that no blob was uploaded to. -/
def Cluster.new : cluster_store := Vector.replicate _ Cas.new

#provide cas_server with cluster_store {
  .Read = Cluster.Read,
  .Write = Cluster.Write,
  .FindMissingBlobs = Cluster.FindMissingBlobs,
  .new_server = Cluster.new,
  .evict_blob = Cluster.evict,
}
