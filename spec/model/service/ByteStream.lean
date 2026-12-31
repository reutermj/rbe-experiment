module

public import CStyle
public import spec.model.service.Capabilities
public import spec.model.service.Cas
public import spec.model.service.Rpc

/-! The `ByteStream` calls, which carry blobs to and from the store.

A `resource_name` is a string that spells a digest, such as `blobs/{hash}/{size}`; the model has the
digest itself until it covers parsing. Uploads cannot be resumed: `QueryWriteStatus` is
unimplemented, which has Bazel start an upload again. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

typedef struct {
  Digest resource;
  int64_t read_offset;
  int64_t read_limit;
} ReadRequest;

typedef lean struct {
  blob data;
} ReadResponse;

-- Bazel names the blob in the first message alone.
typedef lean struct {
  bool has_resource; -- whether `resource_name` is set
  Digest resource;
  int64_t write_offset;
  bool finish_write;
  blob data;
} WriteRequest;

typedef struct {
  int64_t committed_size;
} WriteResponse;

-- The server streams the data in pieces of its choice. `response` is all of them put together.
export rpc_code Read<const blob_map *cas>(ReadRequest request, ReadResponse *response) {
  Digest d = request.resource;
  if (request.read_limit != 0) return RPC_UNIMPLEMENTED; -- Bazel never sets it
  if (!cas_has<cas>(d)) return RPC_NOT_FOUND;
  blob b = digest_matches(d, empty_blob()) ? empty_blob() : blob_map_get(*cas, d);
  if (request.read_offset < 0) return RPC_OUT_OF_RANGE;
  if ((uint64_t)request.read_offset > b.size) return RPC_OUT_OF_RANGE;
  response->data = blob_drop(b, (uint64_t)request.read_offset);
  return RPC_OK;
}

-- Whether the first message names a blob. Without a name there is nothing to write to.
bool write_names_blob(const WriteRequest requests[], uint32_t n) {
  return n > 0 && requests[0].has_resource;
}

-- Whether the messages are one whole upload: of one blob, each piece right after the one before,
-- and finished by the last message alone.
bool write_is_whole(const WriteRequest requests[], uint32_t n) {
  if (!write_names_blob(requests, n)) return false;
  uint64_t offset = 0;
  for (uint32_t i = 0; i < n; i += 1) {
    if (requests[i].has_resource && !digest_equal(requests[i].resource, requests[0].resource)) {
      return false;
    }
    if ((uint64_t)requests[i].write_offset != offset) return false;
    if (requests[i].finish_write != (i == n - 1)) return false;
    offset += requests[i].data.size;
  }
  return true;
}

-- The pieces put together.
blob write_data(const WriteRequest requests[], uint32_t n) {
  blob b = {};
  for (uint32_t i = 0; i < n; i += 1) {
    b = blob_append(b, requests[i].data);
  }
  return b;
}

-- `requests` are the `n` messages the client streamed.
export rpc_code Write<blob_map *cas>(const WriteRequest requests[], uint32_t n,
    WriteResponse *response) {
  if (!write_names_blob(requests, n)) return RPC_INVALID_ARGUMENT;
  Digest d = requests[0].resource;
  if (cas_has<cas>(d)) {
    response->committed_size = d.size_bytes;
    return RPC_OK;
  }
  if (d.size_bytes > MAX_CAS_BLOB_SIZE_BYTES) return RPC_INVALID_ARGUMENT;
  if (!write_is_whole(requests, n)) return RPC_INVALID_ARGUMENT;
  blob b = write_data(requests, n);
  if (!digest_matches(d, b)) return RPC_INVALID_ARGUMENT;
  *cas = blob_map_put(*cas, d, b);
  response->committed_size = d.size_bytes;
  return RPC_OK;
}
