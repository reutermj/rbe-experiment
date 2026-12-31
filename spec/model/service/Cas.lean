module

public import CStyle
public import spec.model.service.BlobMap
public import spec.model.service.Digest

/-! The content-addressable storage (CAS) as its clients see it, one logical store, and the call of
REAPI's `ContentAddressableStorage` that Bazel makes. Blobs come and go over
`spec.model.service.ByteStream`. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

blob empty_blob(void) {
  blob b = { .size = 0 };
  return b;
}

-- A store no blob was uploaded to.
blob_map cas_new(void) {
  return blob_map_empty();
}

-- Whether the blob can be read. The empty one always can.
bool cas_has<const blob_map *cas>(Digest d) {
  return digest_matches(d, empty_blob()) || blob_map_has(*cas, d);
}

-- Not a call a client can make. REAPI leaves open how long a blob is kept, so the server may do
-- this to any blob at any time.
export void cas_evict<blob_map *cas>(Digest d) {
  *cas = blob_map_remove(*cas, d);
}

typedef lean struct {
  Digest blob_digests[];
  uint32_t n_blob_digests;
} FindMissingBlobsRequest;

typedef lean struct {
  Digest missing_blob_digests[];
  uint32_t n_missing_blob_digests;
} FindMissingBlobsResponse;

export FindMissingBlobsResponse FindMissingBlobs<const blob_map *cas>(
    FindMissingBlobsRequest request) {
  FindMissingBlobsResponse response = {};
  response.missing_blob_digests = malloc(sizeof(Digest) * request.n_blob_digests);
  for (uint32_t i = 0; i < request.n_blob_digests; i += 1) {
    if (!cas_has<cas>(request.blob_digests[i])) {
      response.missing_blob_digests[response.n_missing_blob_digests] = request.blob_digests[i];
      response.n_missing_blob_digests += 1;
    }
  }
  return response;
}
