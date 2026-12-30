module

public import CStyle
public import model.service.Cas.History

open CStyle.Ext.Api CStyle.Ext.Lean

public section

/-! ## FindMissingBlobs -/

-- FindMissingBlobsResponse: "A list of the blobs requested *not* present in the storage."
-- A blob is present when `Read` finds it. The order, and how often a blob is listed, are open.
bool prop_FindMissingBlobs_lists_the_missing(blob_map cas, FindMissingBlobsRequest request, Digest d) {
  FindMissingBlobsResponse response = FindMissingBlobs<&cas>(request);
  bool requested = digests_contain(request.blob_digests, request.n_blob_digests, d);
  bool listed = digests_contain(response.missing_blob_digests, response.n_missing_blob_digests, d);

  blob b = {};
  rpc_code read = read_whole<&cas>(d, &b);
  if (read == RPC_OK) return !listed;
  return read == RPC_NOT_FOUND && listed == requested;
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

-- RegisterChunkMapping: "In order to ensure data consistency of the CAS, the server MUST only add
-- blobs to the CAS after verifying their digests."
-- So a failed upload has no effect on any blob `x`.
bool prop_failed_Write_changes_nothing(blob_map cas, const WriteRequest requests[], uint32_t n, Digest x) {
  blob before = {};
  rpc_code status_before = read_whole<&cas>(x, &before);

  WriteResponse response = {};
  if (Write<&cas>(requests, n, &response) == RPC_OK) return true;

  blob after = {};
  return read_whole<&cas>(x, &after) == status_before && blob_equal(before, after);
}

-- WriteResponse: "The number of bytes that have been processed for the given resource."
-- A whole upload with the right digest succeeds, in however many pieces, and can be read back. REAPI
-- also lets a server refuse one when it is out of space; this model never is.
bool prop_Write_can_be_read(blob_map cas, const WriteRequest requests[], uint32_t n) {
  if (!write_is_whole(requests, n)) return true;
  Digest d = requests[0].resource;
  blob data = write_data(requests, n);
  if (!digest_matches(d, data)) return true;
  blob b = {};
  if (read_whole<&cas>(d, &b) == RPC_OK) return true;

  WriteResponse response = {};
  if (Write<&cas>(requests, n, &response) != RPC_OK) return false;
  if (response.committed_size != (int64_t)data.size) return false;
  return read_whole<&cas>(d, &b) == RPC_OK && blob_equal(b, data);
}

-- ContentAddressableStorage: "When attempting an upload, if another client has already completed the
-- upload [...], the request will terminate immediately without error, and with a response whose
-- `committed_size` is [...] the full size of the uploaded file if this is an uncompressed upload
-- (regardless of how much data was transmitted by the client)."
bool prop_Write_of_a_present_blob_succeeds(blob_map cas, const WriteRequest requests[], uint32_t n) {
  if (n == 0) return true;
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

-- A blob that can be read stays the same, whatever is uploaded, until it is evicted. REAPI leaves to
-- the server when that is.
bool prop_blobs_are_kept(blob_map cas, Digest d, const cas_event later[], uint32_t n) {
  blob before = {};
  if (read_whole<&cas>(d, &before) != RPC_OK) return true;
  if (cas_events_evict(later, n, d)) return true;
  cas_run<&cas>(later, n);
  blob after = {};
  return read_whole<&cas>(d, &after) == RPC_OK && blob_equal(before, after);
}

-- ReadRequest: "The offset for the first byte to return in the read, relative to the start of the
-- resource. A `read_offset` that is negative or greater than the size of the resource will cause an
-- `OUT_OF_RANGE` error."
-- Bazel resumes a download this way. `i` is any byte of the answer.
bool prop_Read_starts_at_the_offset(blob_map cas, Digest d, int64_t offset, uint64_t i) {
  blob whole = {};
  if (read_whole<&cas>(d, &whole) != RPC_OK) return true;

  ReadRequest request = { .resource = d, .read_offset = offset };
  ReadResponse response = {};
  rpc_code status = Read<&cas>(request, &response);
  if (offset < 0 || (uint64_t)offset > whole.size) return status == RPC_OUT_OF_RANGE;
  if (status != RPC_OK) return false;
  if (response.data.size != whole.size - (uint64_t)offset) return false;
  return i >= response.data.size || response.data.data[i] == whole.data[(uint64_t)offset + i];
}

-- ContentAddressableStorage: "Servers MUST behave as though empty blobs are always available, even
-- if they have not been uploaded."
bool prop_empty_blob_is_always_available(blob_map cas) {
  blob b = {};
  return read_whole<&cas>(digest_of(empty_blob()), &b) == RPC_OK && b.size == 0;
}

/-! ## The properties are not empty promises

An early `return true`, or a helper that always answers the same, could leave a property saying
nothing. These rule that out. -/

-- An evicted blob is gone. With `prop_FindMissingBlobs_lists_the_missing`, it is reported missing.
bool prop_evicted_blobs_are_gone(blob_map cas, Digest d) {
  if (digest_equal(d, digest_of(empty_blob()))) return true;
  cas_evict<&cas>(d);
  blob b = {};
  return read_whole<&cas>(d, &b) == RPC_NOT_FOUND;
}

-- Digests of the same size differ when one byte of the hash does, and blobs when one byte does.
bool witness_one_byte_makes_a_difference(void) {
  Digest d = { .size_bytes = 1 };
  Digest e = { .size_bytes = 1 };
  e.hash.bytes[31] = 1;
  blob a = { .size = 2 };
  a.data = malloc(sizeof(uint8_t) * 2);
  blob b = { .size = 2 };
  b.data = malloc(sizeof(uint8_t) * 2);
  b.data[1] = 1;
  return !digest_equal(d, e) && !blob_equal(a, b);
}

-- Two pieces, "a" and "b", make one whole upload of "ab"; out of place, or unfinished, they do not.
bool witness_uploads_in_pieces(void) {
  WriteRequest requests[2] = {};
  requests[0].data.data = malloc(sizeof(uint8_t) * 1);
  requests[0].data.data[0] = 97;
  requests[0].data.size = 1;
  requests[1].data.data = malloc(sizeof(uint8_t) * 1);
  requests[1].data.data[0] = 98;
  requests[1].data.size = 1;
  requests[1].write_offset = 1;
  requests[1].finish_write = true;
  if (!write_is_whole(requests, 2)) return false;
  if (write_is_whole(requests, 1)) return false;
  blob ab = write_data(requests, 2);
  if (ab.size != 2 || ab.data[0] != 97 || ab.data[1] != 98) return false;
  requests[1].write_offset = 0;
  return !write_is_whole(requests, 2);
}

-- Only evictions of the blob itself end the promise of `prop_blobs_are_kept`.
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

-- A history changes the store: one that uploads a blob makes it readable.
bool prop_histories_change_the_store(blob_map cas, blob b) {
  Digest d = digest_of(b);
  cas_event events[1] = {};
  events[0].kind = CAS_WRITE;
  events[0].requests = malloc(sizeof(WriteRequest) * 1);
  events[0].n_requests = 1;
  events[0].requests[0].resource = d;
  events[0].requests[0].finish_write = true;
  events[0].requests[0].data = b;
  cas_run<&cas>(events, 1);
  blob got = {};
  return read_whole<&cas>(d, &got) == RPC_OK;
}
