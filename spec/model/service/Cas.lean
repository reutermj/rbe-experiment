module

public import CStyle
public import spec.model.service.BlobMap
public import spec.external.reapi.Cas.Messages

/-! The content-addressable storage (CAS) as its clients see it, one logical store, and the call of REAPI's `ContentAddressableStorage` that
Bazel makes. Blobs come and go over `spec.model.service.ByteStream`. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

namespace Cas

-- A store no blob was uploaded to.
blob_map new(void) {
  return blob_map_empty();
}

-- Whether the blob can be read. The empty one always can.
bool has<const blob_map *cas>(Digest d) {
  return Digest.is_of(d, Blob.empty()) || blob_map_has(*cas, d);
}

-- The blob that a digest names, for one that `Cas.has` finds.
Blob get<const blob_map *cas>(Digest d) {
  return Digest.is_of(d, Blob.empty()) ? Blob.empty() : blob_map_get(*cas, d);
}

-- Not a call a client can make. REAPI leaves open how long a blob is kept, so the server may do this to any blob at any time.
export void evict<blob_map *cas>(Digest d) {
  *cas = blob_map_remove(*cas, d);
}

end Cas

export FindMissingBlobsResponse FindMissingBlobs<const blob_map *cas>(
    FindMissingBlobsRequest request) {
  FindMissingBlobsResponse response = {};
  response.missing_blob_digests = malloc(sizeof(Digest) * request.n_blob_digests);
  for (uint32_t i = 0; i < request.n_blob_digests; i += 1) {
    if (!Cas.has<cas>(request.blob_digests[i])) {
      response.missing_blob_digests[response.n_missing_blob_digests] = request.blob_digests[i];
      response.n_missing_blob_digests += 1;
    }
  }
  return response;
}
