module

public import CStyle
public import spec.model.service.Cas.History

open CStyle.Ext.Api CStyle.Ext.Lean

public section

/-! What REAPI requires of the CAS. What the helpers mean is in `spec.external.reapi.Cas.Helpers`.

Left out: "Servers MUST be able to provide data for all recently advertised blobs in each of the
compression formats that the server supports, as well as in uncompressed form." We support no
compression, and `prop_FindMissingBlobs_lists_the_missing` says that what is advertised can be read
at that time. For how long after, REAPI does not say. -/

/-! ## FindMissingBlobs -/

-- FindMissingBlobsResponse: "A list of the blobs requested *not* present in the storage."
-- A blob is present when `Read` finds it, and not when that is `NOT_FOUND`: if it fails for another
-- reason, nobody can tell. The order, and how often a blob is listed, are open.
--
-- Left out: "Servers SHOULD increase the lifetimes of the referenced blobs if necessary and
-- applicable." See `spec.requirements.Eviction`.
bool prop_FindMissingBlobs_lists_the_missing(blob_map cas, FindMissingBlobsRequest request,
    Digest d) {
  FindMissingBlobsResponse response = FindMissingBlobs<&cas>(request);
  bool requested = digests_contain(request.blob_digests, request.n_blob_digests, d);
  bool listed = digests_contain(response.missing_blob_digests, response.n_missing_blob_digests, d);

  if (listed && !requested) return false;

  blob b = {};
  rpc_code read = read_whole<&cas>(d, &b);
  if (read == RPC_OK) return !listed;
  return read != RPC_NOT_FOUND || listed == requested;
}

/-! ## Write -/

-- ContentAddressableStorage: "If the client completes the upload but the Digest does not match, an
-- `INVALID_ARGUMENT` error will be returned."
-- Unless the blob is there already: see `prop_Write_of_a_present_blob_succeeds`.
bool prop_Write_rejects_wrong_data(blob_map cas, const WriteRequest requests[], uint32_t n) {
  if (!write_is_whole(requests, n)) return true;
  Digest d = requests[0].resource;
  if (digest_matches(d, write_data(requests, n))) return true;
  blob b = {};
  if (read_whole<&cas>(d, &b) == RPC_OK) return true;

  WriteResponse response = {};
  return Write<&cas>(requests, n, &response) == RPC_INVALID_ARGUMENT;
}

-- WriteRequest: "This **must** be set on the first `WriteRequest` of each `Write()` action. If it
-- is set on subsequent calls, it **must** match the value of the first request."
-- And of `write_offset`: "this value **must** be set and **must** be equal to the sum of the first
-- `write_offset` and the sizes of all `data` bundles sent previously on this stream."
-- And of `finish_write`: "Sending any `WriteRequest`s subsequent to one in which `finish_write` is
-- `true` will cause an error."
-- `i` is any message of an upload the server takes for whole. The first `write_offset` is 0, as
-- uploads cannot be resumed.
bool prop_whole_uploads_follow_the_rules(const WriteRequest requests[], uint32_t n, uint32_t i) {
  if (!write_is_whole(requests, n) || i >= n) return true;
  if (!requests[0].has_resource) return false;
  if (requests[i].has_resource && !digest_equal(requests[i].resource, requests[0].resource)) {
    return false;
  }
  blob sent = write_data(requests, i);
  if ((uint64_t)requests[i].write_offset != sent.size) return false;
  return requests[i].finish_write == (i == n - 1);
}

-- The pieces "a", "b" and "c" make one whole upload of "abc". As Bazel does, only the first is
-- named.
bool witness_uploads_in_pieces(void) {
  WriteRequest requests[3] = {};
  requests[0].has_resource = true;
  requests[0].resource.size_bytes = 3;
  requests[0].data.data = malloc(sizeof(uint8_t) * 1);
  requests[0].data.data[0] = 97;
  requests[0].data.size = 1;
  requests[1].write_offset = 1;
  requests[1].data.data = malloc(sizeof(uint8_t) * 1);
  requests[1].data.data[0] = 98;
  requests[1].data.size = 1;
  requests[2].write_offset = 2;
  requests[2].data.data = malloc(sizeof(uint8_t) * 1);
  requests[2].data.data[0] = 99;
  requests[2].data.size = 1;
  requests[2].finish_write = true;
  if (!write_is_whole(requests, 3)) return false;
  blob abc = write_data(requests, 3);
  return abc.size == 3 && abc.data[0] == 97 && abc.data[1] == 98 && abc.data[2] == 99;
}

-- ByteStream.Write: "The service will not view the resource as `complete` until the client has sent
-- a `WriteRequest` with `finish_write` set to `true`."
-- So an upload that breaks the rules above, or stops early, fails, unless the blob is there
-- already. With which error is open.
bool prop_Write_rejects_uploads_that_are_not_whole(blob_map cas, const WriteRequest requests[],
    uint32_t n) {
  if (write_is_whole(requests, n)) return true;
  blob b = {};
  if (write_names_blob(requests, n)
      && read_whole<&cas>(requests[0].resource, &b) == RPC_OK) return true;

  WriteResponse response = {};
  return Write<&cas>(requests, n, &response) != RPC_OK;
}

-- WriteResponse: "The number of bytes that have been processed for the given resource."
-- If a whole upload succeeds, in however many pieces, all of it was processed, and it can be read
-- back. That it does succeed is up to the server, which may be out of space.
bool prop_Write_can_be_read(blob_map cas, const WriteRequest requests[], uint32_t n) {
  if (!write_is_whole(requests, n)) return true;
  Digest d = requests[0].resource;
  blob data = write_data(requests, n);
  blob b = {};
  if (read_whole<&cas>(d, &b) == RPC_OK) return true;

  WriteResponse response = {};
  if (Write<&cas>(requests, n, &response) != RPC_OK) return true;
  if (response.committed_size != (int64_t)data.size) return false;
  return read_whole<&cas>(d, &b) == RPC_OK && blob_equal(b, data);
}

-- ContentAddressableStorage: "When attempting an upload, if another client has already completed
-- the upload [...], the request will terminate immediately without error, and with a response whose
-- `committed_size` is [...] the full size of the uploaded file if this is an uncompressed upload
-- (regardless of how much data was transmitted by the client)."
bool prop_Write_of_a_present_blob_succeeds(blob_map cas, const WriteRequest requests[],
    uint32_t n) {
  if (!write_names_blob(requests, n)) return true;
  Digest d = requests[0].resource;
  blob b = {};
  if (read_whole<&cas>(d, &b) != RPC_OK) return true;

  WriteResponse response = {};
  if (Write<&cas>(requests, n, &response) != RPC_OK) return false;
  return response.committed_size == d.size_bytes;
}

/-! ## Read -/

-- RegisterChunkMapping: "the server MUST only add blobs to the CAS after verifying their digests."
-- So whatever was uploaded and evicted before, a read never returns data its digest does not match.
bool prop_Read_data_matches_the_digest(const cas_event events[], uint32_t n, Digest d) {
  blob_map cas = cas_new();
  cas_run<&cas>(events, n);
  blob b = {};
  if (read_whole<&cas>(d, &b) != RPC_OK) return true;
  return digest_matches(d, b);
}

-- No text says so, but REAPI names blobs by their digests, so there is nothing else to return.
-- A blob that can be read stays the same, whatever is uploaded: as long as it is not evicted,
-- reading it gives the same bytes, or fails. `spec.requirements.Cas` says that ours does not fail.
bool prop_blobs_stay_the_same(blob_map cas, Digest d, const cas_event later[], uint32_t n) {
  blob before = {};
  if (read_whole<&cas>(d, &before) != RPC_OK) return true;
  if (cas_events_evict(later, n, d)) return true;
  cas_run<&cas>(later, n);
  blob after = {};
  return read_whole<&cas>(d, &after) != RPC_OK || blob_equal(before, after);
}

-- Only evictions of the blob itself end the promise of `prop_blobs_stay_the_same`.
bool witness_other_events_do_not_evict(void) {
  Digest d = { .size_bytes = 1 };
  cas_event later[2] = {};
  later[0].kind = CAS_WRITE;
  later[0].evicted = d;
  later[1].kind = CAS_EVICT;
  later[1].evicted.size_bytes = 1;
  later[1].evicted.hash.bytes[31] = 1;
  return !cas_events_evict(later, 2, d);
}

-- This too is only implied: there are no bytes to return.
-- A blob that is not there cannot be read in part either, whatever else the request says. A
-- download that is resumed may find it evicted.
bool prop_Read_of_a_missing_blob_fails(blob_map cas, ReadRequest request) {
  blob b = {};
  if (read_whole<&cas>(request.resource, &b) != RPC_NOT_FOUND) return true;
  ReadResponse response = {};
  return Read<&cas>(request, &response) != RPC_OK;
}

-- ReadRequest: "The offset for the first byte to return in the read, relative to the start of the
-- resource. A `read_offset` that is negative or greater than the size of the resource will cause an
-- `OUT_OF_RANGE` error."
-- If the read succeeds, it returns the rest of the blob: without a `read_limit`, all of it. `i` is
-- any byte of that.
bool prop_Read_starts_at_the_offset(blob_map cas, Digest d, int64_t offset, uint64_t i) {
  blob whole = {};
  if (read_whole<&cas>(d, &whole) != RPC_OK) return true;

  ReadRequest request = { .resource = d, .read_offset = offset };
  ReadResponse response = {};
  rpc_code status = Read<&cas>(request, &response);
  if (offset < 0 || (uint64_t)offset > whole.size) return status == RPC_OUT_OF_RANGE;
  if (status != RPC_OK) return true;
  if (response.data.size != whole.size - (uint64_t)offset) return false;
  return i >= response.data.size || response.data.data[i] == whole.data[(uint64_t)offset + i];
}

-- ReadRequest: "a negative `read_limit` will cause an error."
-- With which code is open. Our server refuses positive limits too: see `spec.requirements.Cas`.
bool prop_Read_rejects_a_negative_limit(blob_map cas, ReadRequest request) {
  if (request.read_limit >= 0) return true;
  ReadResponse response = {};
  return Read<&cas>(request, &response) != RPC_OK;
}

-- ContentAddressableStorage: "Servers MUST behave as though empty blobs are always available, even
-- if they have not been uploaded."
bool prop_empty_blob_is_always_available(blob_map cas) {
  blob b = {};
  return read_whole<&cas>(digest_of(empty_blob()), &b) == RPC_OK && b.size == 0;
}
