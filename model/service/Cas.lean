module

public import CStyle
public import model.service.BlobMap
public import model.service.Digest

/-! The content-addressable storage (CAS) as its clients see it: one logical store. Each function is
one call for one blob; REAPI's batch calls are the same call for several blobs, each of which
succeeds or fails by itself. -/

open CStyle.Ext.Api

public section

-- The gRPC status codes the CAS answers with.
typedef int32_t rpc_code;

const rpc_code RPC_OK = 0;
const rpc_code RPC_INVALID_ARGUMENT = 3;
const rpc_code RPC_NOT_FOUND = 5;

blob empty_blob(void) {
  blob b = { .size = 0 };
  return b;
}

-- A store no blob was uploaded to.
blob_map cas_new(void) {
  return blob_map_empty();
}

-- One blob of `BatchUpdateBlobs`.
export rpc_code cas_update<blob_map *cas>(digest d, blob b) {
  if (!digest_matches(d, b)) return RPC_INVALID_ARGUMENT;
  *cas = blob_map_put(*cas, d, b);
  return RPC_OK;
}

-- One blob of `BatchReadBlobs`.
export rpc_code cas_read<const blob_map *cas>(digest d, blob *out) {
  if (digest_matches(d, empty_blob())) {
    *out = empty_blob();
    return RPC_OK;
  }
  if (!blob_map_has(*cas, d)) return RPC_NOT_FOUND;
  *out = blob_map_get(*cas, d);
  return RPC_OK;
}

-- One blob of `FindMissingBlobs`.
export bool cas_is_missing<const blob_map *cas>(digest d) {
  if (digest_matches(d, empty_blob())) return false;
  return !blob_map_has(*cas, d);
}

-- Not a call a client can make. REAPI leaves open how long a blob is kept, so the server may do
-- this to any blob at any time.
export void cas_evict<blob_map *cas>(digest d) {
  *cas = blob_map_remove(*cas, d);
}
