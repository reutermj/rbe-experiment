module

public import CStyle
public import spec.external.reapi.Cas
public import spec.external.reapi.Cas.History
public import spec.requirements.Upload
public import spec.model.service.Capabilities

/-! # Our rules for the CAS

What we require of a CAS server beyond REAPI, and where we do less than it allows. As in `spec.external.reapi.Cas`, the rules are about any
server. That memory is limited, and what goes then, is in `spec.requirements.Eviction`: there is no limit here. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

open cas_server

-- In each rule, `server` is any server, at any moment.
variable {Server : Type} [cas_server Server]

/-! ## Write

`spec.requirements.Upload` says what a good upload is. -/

namespace Cas

-- Whether an upload names a blob, and that blob can be read already.
bool names_present_blob<const Server *server>(const WriteRequest requests[], uint32_t n) {
  return Upload.names_blob(requests, n) && can_be_read<server>(requests[0].resource);
}

end Cas

-- The size limit that the server tells its clients.
int64_t size_limit_of_server(bool execution) {
  return GetCapabilities(execution).cache_capabilities.max_cas_blob_size_bytes;
}

-- A good upload always succeeds.
--
-- Why: our choice. REAPI lets a server refuse an upload for lack of space. It says so of `BatchUpdateBlobs`, its other call for uploads:
-- "`RESOURCE_EXHAUSTED`: There is insufficient disk quota to store the blob."
--
-- Not covered: uploads that overlap, which the model does not have. Others may then take the space that one upload has freed, and our
-- server can answer `RESOURCE_EXHAUSTED`.
bool prop_a_good_upload_succeeds(bool execution, Server server, const WriteRequest requests[],
    uint32_t n) {
  if (!Upload.is_good(requests, n, size_limit_of_server(execution))) return true;
  return Cas.status_of_Write(server, requests, n) == RPC_OK;
}

-- Any other upload is refused with `INVALID_ARGUMENT`, unless the blob is there already: then it succeeds, as
-- `prop_Write_of_a_present_blob_succeeds` says.
--
-- Why: for a blob over the limit, REAPI asks for it, and we always do it. CacheCapabilities: "Servers SHOULD reject blob uploads over the
-- `max_cas_blob_size_bytes` limit with response code `INVALID_ARGUMENT`" So it does for data that does not match: see
-- `prop_Write_rejects_wrong_data`. For an upload that is not complete, or begins after the first byte, it is our choice, as REAPI names no
-- code. It has to be one that Bazel takes for a failure, and `ALREADY_EXISTS` is not: Bazel then counts the blob as uploaded
-- (ByteStreamUploader.java).
bool prop_an_upload_that_is_not_good_is_refused(bool execution, Server server, const WriteRequest requests[],
    uint32_t n) {
  if (Upload.is_good(requests, n, size_limit_of_server(execution))) return true;
  if (Cas.names_present_blob<&server>(requests, n)) return true;
  return Cas.status_of_Write(server, requests, n) == RPC_INVALID_ARGUMENT;
}

-- After an upload that succeeded, the blob can be read. `prop_Write_stores_what_was_sent` says what is read then.
--
-- Why: our choice. REAPI lets a server evict a blob at any time, so also right away.
bool prop_Write_can_be_read(Server server, const WriteRequest requests[], uint32_t n) {
  WriteResponse response = {};
  if (Write<&server>(requests, n, &response) != RPC_OK) return true;
  return Cas.can_be_read<&server>(requests[0].resource);
}

-- Example: there is a limit, and a blob can be over it.
bool witness_blobs_can_be_over_the_limit(void) {
  Digest d = { .size_bytes = 1099511627776 };
  return !Upload.is_within_limit(d, size_limit_of_server(false));
}

-- An upload that fails changes nothing: every blob can be read, or not, just as before. `x` is any blob.
--
-- Why: our choice. REAPI lets a server drop blobs at any time, so also during an upload that fails.
bool prop_failed_Write_changes_nothing(Server server, const WriteRequest requests[], uint32_t n,
    Digest x) {
  Blob before = {};
  rpc_code status_before = Cas.read_whole<&server>(x, &before);

  WriteResponse response = {};
  if (Write<&server>(requests, n, &response) == RPC_OK) return true;

  Blob after = {};
  return Cas.read_whole<&server>(x, &after) == status_before && Blob.is_same(before, after);
}

/-! ## Read -/

-- A blob is kept until the server evicts it. Once it can be read, it can be read later, with the same bytes. `later` is anything that
-- happens in between, other than that the server evicts this blob. So an upload never pushes out another blob by itself.
--
-- Why: our choice. REAPI leaves open how long a blob is kept.
--
-- Not covered: when the server evicts a blob. See `spec.requirements.Eviction`.
bool prop_blobs_are_kept(Server server, Digest d, const cas_event later[], uint32_t n) {
  Blob before = {};
  if (Cas.read_whole<&server>(d, &before) != RPC_OK) return true;
  if (Cas.events_evict(later, n, d)) return true;
  Cas.run<&server>(later, n);
  Blob after = {};
  return Cas.read_whole<&server>(d, &after) == RPC_OK && Blob.is_same(before, after);
}

-- Example: an upload of a blob, and the eviction of another one, do not count as its eviction. So the property above still holds then.
bool witness_other_events_do_not_evict(void) {
  Digest d = { .size_bytes = 1 };
  cas_event later[2] = {};
  later[0].kind = CAS_WRITE;
  later[0].evicted = d;
  later[1].kind = CAS_EVICT;
  later[1].evicted.size_bytes = 1;
  later[1].evicted.hash.bytes[31] = 1;
  return !Cas.events_evict(later, 2, d);
}

-- A blob that the server evicted is missing, other than the empty one. So with `prop_FindMissingBlobs_lists_every_missing_blob`, a client
-- is told to upload it again.
--
-- Why: it is what we mean by "evict". Without it, `prop_blobs_are_kept` would also leave out events that lose nothing.
bool prop_evicted_blobs_are_gone(Server server, Digest d) {
  if (Digest.is_of(d, Blob.empty())) return true;
  evict<&server>(d);
  return Cas.is_missing<&server>(d);
}

-- If a blob cannot be read whole, reading it from any offset answers `NOT_FOUND`. So a blob that is missing is the only reason for which
-- a read of a whole blob fails.
--
-- Why: Bazel needs it, as REAPI names no code for `Read`. `NOT_FOUND` is the only one that Bazel takes to mean that the blob was evicted
-- (`requestRead` in remote/GrpcCacheClient.java).
bool prop_Read_of_a_missing_blob_is_NOT_FOUND(Server server, Digest d, int64_t offset) {
  if (Cas.can_be_read<&server>(d)) return true;
  ReadRequest request = { .resource = d, .read_offset = offset };
  return Cas.status_of_Read<&server>(request) == RPC_NOT_FOUND;
}

-- A blob that can be read can be read from any offset in it.
--
-- Why: Bazel needs it, to go on with a download that broke off (`requestRead` in remote/GrpcCacheClient.java).
bool prop_Read_succeeds_from_any_offset(Server server, Digest d, int64_t offset) {
  Blob whole = {};
  if (Cas.read_whole<&server>(d, &whole) != RPC_OK) return true;
  if (offset < 0 || (uint64_t)offset > whole.size) return true;

  ReadRequest request = { .resource = d, .read_offset = offset };
  return Cas.status_of_Read<&server>(request) == RPC_OK;
}

-- A read that fails returns no data: the response stays as it was before the call. `i` is any byte of it.
--
-- Why: Bazel needs it. Once it has as many bytes as the digest says, it does not notice that the read failed (`requestRead` in
-- remote/GrpcCacheClient.java).
bool prop_failed_Read_returns_nothing(Server server, ReadRequest request, ReadResponse response,
    uint64_t i) {
  uint64_t size = response.data.size;
  uint8_t byte = response.data.data[i];
  if (Read<&server>(request, &response) == RPC_OK) return true;
  return response.data.size == size && response.data.data[i] == byte;
}

/-! ## What we do not support

REAPI and ByteStream have this, Bazel never asks for it, and we say so rather than do something else. -/

-- A read with a limit on how much to return answers `UNIMPLEMENTED`.
--
-- Why: our choice, as Bazel never sets a limit (`requestRead` in remote/GrpcCacheClient.java). ByteStream, ReadRequest, `read_limit`:
-- "The maximum number of `data` bytes the server is allowed to return in the sum of all `ReadResponse` messages."
bool prop_Read_does_not_support_a_limit(Server server, ReadRequest request) {
  if (request.read_limit <= 0) return true;
  return Cas.status_of_Read<&server>(request) == RPC_UNIMPLEMENTED;
}
