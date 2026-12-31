module

public import CStyle
public import model.service.Cas.History

open CStyle.Ext.Api CStyle.Ext.Lean

public section

/-! ## FindMissingBlobs -/

-- FindMissingBlobsResponse: "A list of the blobs requested *not* present in the storage."
-- A blob is present when `Read` finds it. The order, and how often a blob is listed, are open.
bool prop_FindMissingBlobs_lists_the_missing(blob_map cas, FindMissingBlobsRequest request,
    Digest d) {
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

-- ByteStream.Write: "The service will not view the resource as `complete` until the client has sent
-- a `WriteRequest` with `finish_write` set to `true`."
-- So an upload that breaks the rules above, or stops early, fails, unless the blob is there
-- already.
bool prop_Write_rejects_uploads_that_are_not_whole(blob_map cas, const WriteRequest requests[],
    uint32_t n) {
  if (write_is_whole(requests, n)) return true;
  blob b = {};
  if (write_names_blob(requests, n)
      && read_whole<&cas>(requests[0].resource, &b) == RPC_OK) return true;

  WriteResponse response = {};
  return Write<&cas>(requests, n, &response) == RPC_INVALID_ARGUMENT;
}

-- RegisterChunkMapping: "In order to ensure data consistency of the CAS, the server MUST only add
-- blobs to the CAS after verifying their digests."
-- So a failed upload has no effect on any blob `x`.
bool prop_failed_Write_changes_nothing(blob_map cas, const WriteRequest requests[], uint32_t n,
    Digest x) {
  blob before = {};
  rpc_code status_before = read_whole<&cas>(x, &before);

  WriteResponse response = {};
  if (Write<&cas>(requests, n, &response) == RPC_OK) return true;

  blob after = {};
  return read_whole<&cas>(x, &after) == status_before && blob_equal(before, after);
}

-- CacheCapabilities, `max_cas_blob_size_bytes`: "Servers SHOULD reject blob uploads over the
-- `max_cas_blob_size_bytes` limit with response code `INVALID_ARGUMENT`"
-- We take that as a MUST, for the limit that `GetCapabilities` gives, where 0 is none. Unless the
-- blob is there already: see `prop_Write_of_a_present_blob_succeeds`.
bool prop_Write_rejects_blobs_over_the_limit(blob_map cas, const WriteRequest requests[],
    uint32_t n) {
  if (!write_names_blob(requests, n)) return true;
  Digest d = requests[0].resource;
  int64_t limit = GetCapabilities().cache_capabilities.max_cas_blob_size_bytes;
  if (limit == 0 || d.size_bytes <= limit) return true;
  blob b = {};
  if (read_whole<&cas>(d, &b) == RPC_OK) return true;

  WriteResponse response = {};
  return Write<&cas>(requests, n, &response) == RPC_INVALID_ARGUMENT;
}

-- WriteResponse: "The number of bytes that have been processed for the given resource."
-- A whole upload with the right digest, within the limit of `GetCapabilities`, succeeds, in however
-- many pieces, and can be read back. REAPI also lets a server refuse one when it is out of space;
-- this model never is.
bool prop_Write_can_be_read(blob_map cas, const WriteRequest requests[], uint32_t n) {
  if (!write_is_whole(requests, n)) return true;
  Digest d = requests[0].resource;
  blob data = write_data(requests, n);
  if (!digest_matches(d, data)) return true;
  int64_t limit = GetCapabilities().cache_capabilities.max_cas_blob_size_bytes;
  if (limit != 0 && d.size_bytes > limit) return true;
  blob b = {};
  if (read_whole<&cas>(d, &b) == RPC_OK) return true;

  WriteResponse response = {};
  if (Write<&cas>(requests, n, &response) != RPC_OK) return false;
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

-- A blob that can be read stays the same, whatever is uploaded, until it is evicted. REAPI leaves
-- to the server when that is.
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

-- ReadRequest: "a negative `read_limit` will cause an error."
-- A positive limit is allowed, but Bazel never sets one: this model refuses it instead of returning
-- less than was asked for.
bool prop_Read_refuses_a_limit(blob_map cas, ReadRequest request) {
  if (request.read_limit == 0) return true;
  ReadResponse response = {};
  return Read<&cas>(request, &response) != RPC_OK;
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

-- Blobs are equal if they have the same size and bytes. `i` is any byte.
bool prop_blob_equal_compares_every_byte(blob a, blob b, uint64_t i) {
  if (!blob_equal(a, a)) return false;
  if (!blob_equal(a, b)) return true;
  return a.size == b.size && (i >= a.size || a.data[i] == b.data[i]);
}

-- An upload can be over the limit.
bool witness_blobs_can_be_over_the_limit(void) {
  WriteRequest requests[1] = {};
  requests[0].has_resource = true;
  requests[0].resource.size_bytes = 1099511627776;
  int64_t limit = GetCapabilities().cache_capabilities.max_cas_blob_size_bytes;
  return write_names_blob(requests, 1) && limit != 0 && requests[0].resource.size_bytes > limit;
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

-- `digest_matches` compares every byte of the hash (`i` is any of them) and the size.
bool prop_digest_matches_checks_hash_and_size(Digest d, blob b, uint32_t i) {
  if (!digest_matches(digest_of(b), b)) return false;
  if (!digest_matches(d, b) || i >= 32) return true;
  sha256_hash hash = sha256(b);
  return d.hash.bytes[i] == hash.bytes[i] && d.size_bytes == (int64_t)b.size;
}

-- `digests_contain` finds each digest of the list.
bool prop_digests_contain_each_digest(const Digest digests[], uint32_t n, uint32_t i) {
  return i >= n || digests_contain(digests, n, digests[i]);
}

-- A history does all its events: `n + 1` of them do what `n` do and then the last one, to any `d`.
bool prop_histories_apply_every_event(blob_map cas, const cas_event events[], uint32_t n,
    Digest d) {
  if (n == 0xffffffff) return true; -- no room for one more
  blob_map all = cas;
  cas_run<&all>(events, n + 1);

  cas_run<&cas>(events, n);
  if (events[n].kind == CAS_WRITE) {
    WriteResponse response = {};
    Write<&cas>(events[n].requests, events[n].n_requests, &response);
  } else if (events[n].kind == CAS_EVICT) {
    cas_evict<&cas>(events[n].evicted);
  }

  blob got = {};
  blob want = {};
  return read_whole<&all>(d, &got) == read_whole<&cas>(d, &want) && blob_equal(got, want);
}

-- `write_is_whole` accepts every upload that follows the rules, and no other. One message is whole
-- if it is named, starts at 0 and finishes.
bool prop_one_message_can_be_whole(cas_event upload) {
  WriteRequest first = upload.requests[0];
  bool whole = first.has_resource && first.write_offset == 0 && first.finish_write;
  return write_is_whole(upload.requests, 1) == whole;
}

-- No messages are no upload.
bool prop_no_messages_are_not_whole(cas_event upload) {
  return !write_is_whole(upload.requests, 0);
}

-- And `n + 1` messages are if message `n` comes right after the ones before and finishes, and those
-- would be whole had their last one, which did not finish, done so.
bool prop_one_more_message_can_be_whole(cas_event upload, uint32_t n) {
  if (n == 0 || n == 0xffffffff || n >= upload.n_requests) return true;
  bool whole = write_is_whole(upload.requests, n + 1);

  bool fits = upload.requests[n].finish_write && !upload.requests[n - 1].finish_write;
  blob sent = write_data(upload.requests, n);
  if ((uint64_t)upload.requests[n].write_offset != sent.size) fits = false;
  if (upload.requests[n].has_resource
      && !digest_equal(upload.requests[n].resource, upload.requests[0].resource)) fits = false;
  upload.requests[n - 1].finish_write = true;
  return whole == (fits && write_is_whole(upload.requests, n));
}

-- `blob_append` has the bytes of `a` and then those of `b`. `i` is any byte.
bool prop_blob_append_joins(blob a, blob b, uint64_t i) {
  blob joined = blob_append(a, b);
  if (joined.size != a.size + b.size) return false;
  if (i >= joined.size) return true;
  return joined.data[i] == (i < a.size ? a.data[i] : b.data[i - a.size]);
}

-- `write_data` joins the data of all messages: none have no data, and one more adds its own.
bool prop_write_data_joins_the_pieces(const WriteRequest requests[], uint32_t n) {
  blob none = write_data(requests, 0);
  if (none.size != 0) return false;
  if (n == 0xffffffff) return true; -- no room for one more
  blob sent = write_data(requests, n);
  return blob_equal(write_data(requests, n + 1), blob_append(sent, requests[n].data));
}

-- No events change nothing, for any `d`.
bool prop_an_empty_history_changes_nothing(blob_map cas, const cas_event events[], Digest d) {
  blob before = {};
  rpc_code status = read_whole<&cas>(d, &before);
  cas_run<&cas>(events, 0);
  blob after = {};
  return read_whole<&cas>(d, &after) == status && blob_equal(before, after);
}
