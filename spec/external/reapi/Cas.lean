module

public import CStyle
public import spec.external.reapi.Cas.History

open CStyle.Ext.Api CStyle.Ext.Lean

public section

/-! # REAPI's rules for the CAS

What REAPI requires of every CAS server. What a server is, is in `Cas/Server.lean`, and what may happen to one in `Cas/History.lean`. The
other words that the rules use are here, each before the first rule that needs it. In all that follows, `server` is any server, at any
moment.

Left out: "Servers MUST be able to provide data for all recently advertised blobs in each of the compression formats that the server
supports, as well as in uncompressed form." We support no compression, and `prop_FindMissingBlobs_lists_every_missing_blob` says that
what is advertised can be read at that time. For how long after, REAPI does not say. -/

/-! ## Which blobs a server has

A client finds out by reading them. -/

namespace Cas

-- `Read` of the whole blob.
rpc_code read_whole(const cas_server *server, Digest d, Blob *data) {
  ReadRequest request = { .resource = d };
  ReadResponse response = {};
  rpc_code status = Read(server, request, &response);
  *data = response.data;
  return status;
}

-- Whether a blob can be read.
bool can_be_read(const cas_server *server, Digest d) {
  Blob b = {};
  return read_whole(server, d, &b) == RPC_OK;
}

-- Whether the server says that a blob is not there. If a read fails with another error, a blob can neither be read, nor is it known to be
-- missing.
bool is_missing(const cas_server *server, Digest d) {
  Blob b = {};
  return read_whole(server, d, &b) == RPC_NOT_FOUND;
}

end Cas

/-! ## FindMissingBlobs

A client asks which of some blobs the server does not have, so that it uploads only those. REAPI, FindMissingBlobsResponse: "A list of the
blobs requested *not* present in the storage." The three properties here are what that says. `d` is any blob in each.

Not covered:
- A blob for which `Read` fails with an error other than `NOT_FOUND`. Nobody can tell whether it is there.
- The order of the list, and how often it has the same blob. Both are open.
- "Servers SHOULD increase the lifetimes of the referenced blobs if necessary and applicable." See `spec.requirements.Eviction`. -/

namespace Cas

-- Whether a client asks about a blob in a request.
bool asks_about(FindMissingBlobsRequest request, Digest d) {
  return Digest.is_among(request.blob_digests, request.n_blob_digests, d);
}

-- Whether the answer to a request lists a blob as missing.
bool lists_as_missing(const cas_server *server, FindMissingBlobsRequest request, Digest d) {
  FindMissingBlobsResponse response = FindMissingBlobs(server, request);
  return Digest.is_among(response.missing_blob_digests, response.n_missing_blob_digests, d);
}

end Cas

-- The answer lists only blobs that the client asked about.
bool prop_FindMissingBlobs_lists_only_what_was_asked_about(cas_server server, FindMissingBlobsRequest request, Digest d) {
  if (!Cas.lists_as_missing(&server, request, d)) return true;
  return Cas.asks_about(request, d);
}

-- It does not list a blob that can be read. Otherwise a client uploads what is there already.
bool prop_FindMissingBlobs_lists_no_blob_that_can_be_read(cas_server server, FindMissingBlobsRequest request, Digest d) {
  if (!Cas.can_be_read(&server, d)) return true;
  return !Cas.lists_as_missing(&server, request, d);
}

-- It lists every missing blob that the client asked about. Otherwise a client does not upload a blob that is needed, and a build fails.
bool prop_FindMissingBlobs_lists_every_missing_blob(cas_server server, FindMissingBlobsRequest request, Digest d) {
  if (!Cas.is_missing(&server, d) || !Cas.asks_about(request, d)) return true;
  return Cas.lists_as_missing(&server, request, d);
}

/-! ## Write

`spec.external.reapi.Upload` says what a complete upload is. In the first five rules, the server says that the blob is missing. If it has
the blob already, it looks at nothing else: see `prop_Write_of_a_present_blob_succeeds`. Not covered: a server whose reads fail with
another error than `NOT_FOUND`, as nobody can tell then whether the blob is there.

Any upload may fail, for lack of space for one, and a server may evict any blob at any time, also while it answers a call. So no rule here
says that a new blob is taken, nor that it is still there after the call. For our server, `spec.requirements.Cas` says both. -/

namespace Cas

-- Whether an upload names a blob, and the server says that this is not there.
bool names_missing_blob(const cas_server *server, const WriteRequest requests[], uint32_t n) {
  return Upload.names_blob(requests, n) && is_missing(server, requests[0].resource);
}

-- What `Write` answers to an upload.
rpc_code status_of_Write(cas_server server, const WriteRequest requests[], uint32_t n) {
  WriteResponse response = {};
  return Write(&server, requests, n, &response);
}

end Cas

-- An upload of a whole blob whose data does not match its digest fails.
--
-- REAPI, ContentAddressableStorage: "If the client completes the upload but the [Digest] does not match, an `INVALID_ARGUMENT` error will
-- be returned."
--
-- Not covered: that the error is `INVALID_ARGUMENT`. A server without space for the blob may say so before it has seen all of the data.
-- Ours always looks: see `prop_an_upload_that_is_not_good_is_refused`.
bool prop_Write_rejects_wrong_data(cas_server server, const WriteRequest requests[], uint32_t n) {
  if (!Cas.names_missing_blob(&server, requests, n) || !Upload.is_whole(requests, n)) return true;
  if (Digest.is_of(requests[0].resource, Upload.data(requests, n))) return true;
  return Cas.status_of_Write(server, requests, n) != RPC_OK;
}

-- An upload fails if one of its pieces, `i`, does not start where the others ended, or if it begins before the blob does.
--
-- ByteStream, `write_offset`: "An incorrect value will cause an error."
--
-- Not covered: whether an upload may begin after 0, and what happens if a later piece names another blob. ByteStream says that it must not,
-- but not what the server does.
bool prop_Write_rejects_a_wrong_offset(cas_server server, const WriteRequest requests[], uint32_t n, uint32_t i) {
  if (!Cas.names_missing_blob(&server, requests, n) || i >= n) return true;
  if (requests[0].write_offset >= 0 && Upload.starts_where_others_ended(requests, i)) return true;
  return Cas.status_of_Write(server, requests, n) != RPC_OK;
}

-- An upload fails if there are more pieces after one, `i`, that says it is the last.
--
-- ByteStream, `finish_write`: "Sending any `WriteRequest`s subsequent to one in which `finish_write` is `true` will cause an error."
bool prop_Write_rejects_pieces_after_the_last(cas_server server, const WriteRequest requests[], uint32_t n, uint32_t i) {
  if (!Cas.names_missing_blob(&server, requests, n) || n < 2 || i >= n - 1) return true;
  if (!requests[i].finish_write) return true;
  return Cas.status_of_Write(server, requests, n) != RPC_OK;
}

-- An upload that is not finished does not make the blob readable, even if all of its data was sent.
--
-- ByteStream, Write: "The service will not view the resource as `complete` until the client has sent a `WriteRequest` with `finish_write`
-- set to `true`."
--
-- Not covered: what the server answers. It may keep what it got, and say how much that is.
bool prop_Write_without_an_end_stores_no_blob(cas_server server, const WriteRequest requests[], uint32_t n) {
  if (!Cas.names_missing_blob(&server, requests, n) || Upload.is_finished(requests, n)) return true;
  WriteResponse response = {};
  Write(&server, requests, n, &response);
  return !Cas.can_be_read(&server, requests[0].resource);
}

-- If an upload of a whole blob succeeds, the answer says that all of its bytes were taken, and if the blob can be read then, that gives
-- those bytes.
--
-- ByteStream, WriteResponse: "The number of bytes that have been processed for the given resource."
--
-- Not covered: that it can be read. For our server it can: see `prop_Write_can_be_read`.
bool prop_Write_stores_what_was_sent(cas_server server, const WriteRequest requests[], uint32_t n) {
  if (!Cas.names_missing_blob(&server, requests, n) || !Upload.is_whole(requests, n)) return true;
  WriteResponse response = {};
  if (Write(&server, requests, n, &response) != RPC_OK) return true;
  Blob sent = Upload.data(requests, n);
  if (response.committed_size != (int64_t)sent.size) return false;

  Blob stored = {};
  return Cas.read_whole(&server, requests[0].resource, &stored) != RPC_OK || Blob.is_same(stored, sent);
}

-- If an upload names a blob that is there already, it succeeds, whatever else its pieces say, and the answer has the size of the whole
-- blob.
--
-- REAPI, ContentAddressableStorage: "When attempting an upload, if another client has already completed the upload [...], the request will
-- terminate immediately without error, and with a response whose `committed_size` is [...] the full size of the uploaded file if this is an
-- uncompressed upload (regardless of how much data was transmitted by the client)."
--
-- Not covered: a blob that cannot be read after the call. The server may have evicted it before it looked. Ours does not: see
-- `prop_blobs_are_kept`.
bool prop_Write_of_a_present_blob_succeeds(cas_server server, const WriteRequest requests[], uint32_t n) {
  if (!Upload.names_blob(requests, n) || !Cas.can_be_read(&server, requests[0].resource)) return true;
  WriteResponse response = {};
  rpc_code status = Write(&server, requests, n, &response);
  if (!Cas.can_be_read(&server, requests[0].resource)) return true;
  return status == RPC_OK && response.committed_size == requests[0].resource.size_bytes;
}

/-! ## Read -/

namespace Cas

-- What `Read` answers to a request.
rpc_code status_of_Read(const cas_server *server, ReadRequest request) {
  ReadResponse response = {};
  return Read(server, request, &response);
}

end Cas

-- Data that is read always matches the digest that was asked for. `events` is anything that happened since the server
-- was started.
--
-- REAPI, RegisterChunkMapping: "the server MUST only add blobs to the CAS after verifying their digests."
--
-- So a blob does not change, unless there are two with the same digest. Our server would keep the first: see `prop_blobs_are_kept`.
bool prop_Read_data_matches_the_digest(const cas_event events[], uint32_t n, Digest d) {
  cas_server server = new_server();
  Cas.run(&server, events, n);
  Blob b = {};
  if (Cas.read_whole(&server, d, &b) != RPC_OK) return true;
  return Digest.is_of(d, b);
}

-- If a blob is not there, no part of it can be read either, whatever offset the request has. This happens when a client resumes a
-- download and the blob was evicted meanwhile.
--
-- REAPI does not say so in words, but there are no bytes to return.
bool prop_Read_of_a_missing_blob_fails(cas_server server, ReadRequest request) {
  if (!Cas.is_missing(&server, request.resource)) return true;
  return Cas.status_of_Read(&server, request) != RPC_OK;
}

-- A read that succeeds returns the blob from the offset on, up to its end. For example, from offset 3, "hello" gives "lo". `i` is any byte
-- of what is returned.
--
-- ByteStream, ReadRequest: "The offset for the first byte to return in the read, relative to the start of the resource."
--
-- Not covered: whether it succeeds. For our server it does: see `prop_Read_succeeds_from_any_offset`.
bool prop_Read_starts_at_the_offset(cas_server server, Digest d, int64_t offset, uint64_t i) {
  Blob whole = {};
  if (Cas.read_whole(&server, d, &whole) != RPC_OK) return true;

  ReadRequest request = { .resource = d, .read_offset = offset };
  ReadResponse response = {};
  if (Read(&server, request, &response) != RPC_OK) return true;

  if (response.data.size != whole.size - (uint64_t)offset) return false;
  return i >= response.data.size || response.data.data[i] == whole.data[(uint64_t)offset + i];
}

-- For a blob that can be read, an offset that is negative, or past the end of the blob, answers `OUT_OF_RANGE`.
--
-- ByteStream, ReadRequest: "A `read_offset` that is negative or greater than the size of the resource will cause an `OUT_OF_RANGE` error."
bool prop_Read_rejects_an_offset_outside_the_blob(cas_server server, Digest d, int64_t offset) {
  Blob whole = {};
  if (Cas.read_whole(&server, d, &whole) != RPC_OK) return true;
  if (offset >= 0 && (uint64_t)offset <= whole.size) return true;

  ReadRequest request = { .resource = d, .read_offset = offset };
  return Cas.status_of_Read(&server, request) == RPC_OUT_OF_RANGE;
}

-- A read with a negative limit fails. With which error is open.
--
-- ByteStream, ReadRequest: "a negative `read_limit` will cause an error."
--
-- Not covered: a positive limit. Our server refuses that too: see `prop_Read_does_not_support_a_limit`.
bool prop_Read_rejects_a_negative_limit(cas_server server, ReadRequest request) {
  if (request.read_limit >= 0) return true;
  return Cas.status_of_Read(&server, request) != RPC_OK;
}

-- The empty blob can always be read, also if nobody uploaded it.
--
-- REAPI, ContentAddressableStorage: "Servers MUST behave as though empty blobs are always available, even if they have not been uploaded."
bool prop_empty_blob_is_always_available(cas_server server) {
  Blob b = {};
  return Cas.read_whole(&server, Digest.of(Blob.empty()), &b) == RPC_OK && b.size == 0;
}
