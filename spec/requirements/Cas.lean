module

public import CStyle
public import spec.model.service.Cas.History

/-! What we require of the CAS beyond REAPI, and where we do less than it allows. That memory is
limited, and what goes then, is in `spec.requirements.Eviction`: there is no limit here. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

/-! ## Write -/

-- BatchUpdateBlobs, which does what `Write` does: "`RESOURCE_EXHAUSTED`: There is insufficient disk
-- quota to store the blob." So REAPI lets a server refuse a good upload, and we do not: a whole one
-- with the right digest, within the limit of `GetCapabilities`, succeeds. That is for calls that
-- come one after another. When they overlap, which is not modelled, others may keep taking the room
-- that one makes, and our server then answers `RESOURCE_EXHAUSTED` too.
bool prop_Write_succeeds(bool execution, blob_map cas, const WriteRequest requests[],
    uint32_t n) {
  if (!write_is_whole(requests, n)) return true;
  Digest d = requests[0].resource;
  if (!digest_matches(d, write_data(requests, n))) return true;
  int64_t limit = GetCapabilities(execution).cache_capabilities.max_cas_blob_size_bytes;
  if (limit != 0 && d.size_bytes > limit) return true;

  WriteResponse response = {};
  return Write<&cas>(requests, n, &response) == RPC_OK;
}

-- CacheCapabilities, `max_cas_blob_size_bytes`: "Servers SHOULD reject blob uploads over the
-- `max_cas_blob_size_bytes` limit with response code `INVALID_ARGUMENT`"
-- We take that as a MUST, for the limit that `GetCapabilities` gives, where 0 is none. Unless the
-- blob is there already: see `prop_Write_of_a_present_blob_succeeds`.
bool prop_Write_rejects_blobs_over_the_limit(bool execution, blob_map cas,
    const WriteRequest requests[], uint32_t n) {
  if (!write_names_blob(requests, n)) return true;
  Digest d = requests[0].resource;
  int64_t limit = GetCapabilities(execution).cache_capabilities.max_cas_blob_size_bytes;
  if (limit == 0 || d.size_bytes <= limit) return true;
  blob b = {};
  if (read_whole<&cas>(d, &b) == RPC_OK) return true;

  WriteResponse response = {};
  return Write<&cas>(requests, n, &response) == RPC_INVALID_ARGUMENT;
}

-- An upload can be over the limit.
bool witness_blobs_can_be_over_the_limit(void) {
  WriteRequest requests[1] = {};
  requests[0].has_resource = true;
  requests[0].resource.size_bytes = 1099511627776;
  int64_t limit = GetCapabilities(false).cache_capabilities.max_cas_blob_size_bytes;
  return write_names_blob(requests, 1) && limit != 0 && requests[0].resource.size_bytes > limit;
}

-- An upload that is not whole is answered with `INVALID_ARGUMENT`. REAPI leaves the code open, but
-- Bazel does not take every one for a failure: ByteStreamUploader.java counts `ALREADY_EXISTS` as
-- uploaded.
bool prop_Write_answers_INVALID_ARGUMENT_if_not_whole(blob_map cas, const WriteRequest requests[],
    uint32_t n) {
  if (write_is_whole(requests, n)) return true;
  blob b = {};
  if (write_names_blob(requests, n)
      && read_whole<&cas>(requests[0].resource, &b) == RPC_OK) return true;

  WriteResponse response = {};
  return Write<&cas>(requests, n, &response) == RPC_INVALID_ARGUMENT;
}

-- A failed upload has no effect on any blob `x`. REAPI would let a server evict something by then.
bool prop_failed_Write_changes_nothing(blob_map cas, const WriteRequest requests[], uint32_t n,
    Digest x) {
  blob before = {};
  rpc_code status_before = read_whole<&cas>(x, &before);

  WriteResponse response = {};
  if (Write<&cas>(requests, n, &response) == RPC_OK) return true;

  blob after = {};
  return read_whole<&cas>(x, &after) == status_before && blob_equal(before, after);
}

/-! ## Read -/

-- A blob that can be read stays that way, whatever is uploaded, until it is evicted: `Write` evicts
-- nothing by itself here. When the server does is in `spec.requirements.Eviction`.
bool prop_blobs_are_kept(blob_map cas, Digest d, const cas_event later[], uint32_t n) {
  blob before = {};
  if (read_whole<&cas>(d, &before) != RPC_OK) return true;
  if (cas_events_evict(later, n, d)) return true;
  cas_run<&cas>(later, n);
  blob after = {};
  return read_whole<&cas>(d, &after) == RPC_OK && blob_equal(before, after);
}

-- Reading a blob that is not there is `NOT_FOUND`, from any offset, and there is no other way for a
-- read of a whole blob to fail. REAPI names no code for `Read`. Bazel takes this one, and no other,
-- for a blob that was evicted: `requestRead` in remote/GrpcCacheClient.java.
bool prop_Read_of_a_missing_blob_is_NOT_FOUND(blob_map cas, Digest d, int64_t offset) {
  blob b = {};
  if (read_whole<&cas>(d, &b) == RPC_OK) return true;

  ReadRequest request = { .resource = d, .read_offset = offset };
  ReadResponse response = {};
  return Read<&cas>(request, &response) == RPC_NOT_FOUND;
}

-- Reading a blob that is there succeeds from any offset in it. Bazel resumes a download that broke
-- off this way: `requestRead` in remote/GrpcCacheClient.java.
bool prop_Read_succeeds_from_any_offset(blob_map cas, Digest d, int64_t offset) {
  blob whole = {};
  if (read_whole<&cas>(d, &whole) != RPC_OK) return true;
  if (offset < 0 || (uint64_t)offset > whole.size) return true;

  ReadRequest request = { .resource = d, .read_offset = offset };
  ReadResponse response = {};
  return Read<&cas>(request, &response) == RPC_OK;
}

-- A read that fails returns no data: `response` stays what it was. `i` is any byte of it. Bazel
-- would not notice the error once it has as many bytes as the digest says: `requestRead` in
-- remote/GrpcCacheClient.java.
bool prop_failed_Read_returns_nothing(blob_map cas, ReadRequest request, ReadResponse response,
    uint64_t i) {
  uint64_t size = response.data.size;
  uint8_t byte = response.data.data[i];
  if (Read<&cas>(request, &response) == RPC_OK) return true;
  return response.data.size == size && response.data.data[i] == byte;
}

/-! ## What we do not support

REAPI and ByteStream have this, Bazel never asks for it, and we say so rather than do something
else. -/

-- ReadRequest: "The maximum number of `data` bytes the server is allowed to return in the sum of
-- all `ReadResponse` messages."
-- Bazel sets none: `requestRead` in remote/GrpcCacheClient.java. We answer `UNIMPLEMENTED`.
bool prop_Read_does_not_support_a_limit(blob_map cas, ReadRequest request) {
  if (request.read_limit <= 0) return true;
  ReadResponse response = {};
  return Read<&cas>(request, &response) == RPC_UNIMPLEMENTED;
}
