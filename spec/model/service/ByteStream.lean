module

public import CStyle
public import spec.external.reapi.Cas.Messages
public import spec.requirements.Upload
public import spec.model.service.Capabilities
public import spec.model.service.Cas

/-! The `ByteStream` calls, which carry blobs to and from the store.

Uploads cannot be resumed: `QueryWriteStatus` is unimplemented, which has Bazel start an upload again. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

/-! ## Read -/

-- Whether a read of a blob can start at an offset: at any byte of it, or right after the last one, where nothing is left to return.
bool Blob.can_start_at(Blob b, int64_t offset) {
  return offset >= 0 && (uint64_t)offset <= b.size;
}

namespace Cas

-- Returns a blob from an offset on, up to its end. It checks, in this order:
-- 1. There is no limit, which we do not support.
-- 2. The blob is there.
-- 3. The read can start at the offset.
export rpc_code Read<const blob_map *cas>(ReadRequest request, ReadResponse *response) {
  if (request.read_limit != 0) return RPC_UNIMPLEMENTED;
  if (!Cas.has<cas>(request.resource)) return RPC_NOT_FOUND;

  Blob b = Cas.get<cas>(request.resource);
  if (!Blob.can_start_at(b, request.read_offset)) return RPC_OUT_OF_RANGE;

  response->data = Blob.rest(b, (uint64_t)request.read_offset);
  return RPC_OK;
}

end Cas

/-! ## Write -/

namespace Cas

-- Stores the blob of an upload, which the client sent as `n` pieces. `spec.requirements.Upload` says what a good upload is.
--
-- 1. An upload that does not name a blob is refused.
-- 2. If the blob is there already, there is nothing to store, and the rest of the upload does not matter.
-- 3. If it is not, a good upload is stored, and any other is refused.
--
-- The answer to an upload that is not refused has the size of the blob.
export rpc_code Write<blob_map *cas>(const WriteRequest requests[], uint32_t n,
    WriteResponse *response) {
  if (!Upload.names_blob(requests, n)) return RPC_INVALID_ARGUMENT;
  Digest d = requests[0].resource;

  if (!Cas.has<cas>(d)) {
    if (!Upload.is_good(requests, n, MAX_CAS_BLOB_SIZE_BYTES)) return RPC_INVALID_ARGUMENT;
    *cas = blob_map_put(*cas, d, Upload.data(requests, n));
  }

  response->committed_size = d.size_bytes;
  return RPC_OK;
}

end Cas
