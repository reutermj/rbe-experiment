module

public import CStyle
public import spec.model.service.Cas.History

/-! What the helpers mean that `spec.external.reapi.Cas` and other properties are written with. A
wrong one could leave a property saying nothing. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

/-! ## Digests and blobs -/

-- Digest: "The size is considered to be an integral part of the digest and cannot be separated.
-- That is, even if the `hash` field is correctly specified but `size_bytes` is not, the server MUST
-- reject the request."
-- So digests are equal if they have the same hash and size. `i` is any byte of the hash.
bool prop_digest_equal_compares_hash_and_size(Digest a, Digest b, uint32_t i) {
  if (!digest_equal(a, a)) return false;
  if (!digest_equal(a, b)) return true;
  return a.size_bytes == b.size_bytes && (i >= 32 || a.hash.bytes[i] == b.hash.bytes[i]);
}

-- `digest_matches` compares every byte of the hash (`i` is any of them) and the size.
bool prop_digest_matches_checks_hash_and_size(Digest d, blob b, uint32_t i) {
  if (!digest_matches(digest_of(b), b)) return false;
  if (!digest_matches(d, b) || i >= 32) return true;
  sha256_hash hash = sha256(b);
  return d.hash.bytes[i] == hash.bytes[i] && d.size_bytes == (int64_t)b.size;
}

-- Blobs are equal if they have the same size and bytes. This says so for the last byte, and the
-- rest.
bool prop_blob_equal_compares_every_byte(blob a, blob b) {
  if (a.size != b.size) return !blob_equal(a, b);
  if (a.size == 0) return blob_equal(a, b);
  bool last = a.data[a.size - 1] == b.data[b.size - 1];
  bool equal = blob_equal(a, b);
  a.size -= 1;
  b.size -= 1;
  return equal == (blob_equal(a, b) && last);
}

-- `d` is not among no digests, and it is among `n + 1` if it is among the first `n` or is the last.
bool prop_digests_contain_looks_at_each(const Digest digests[], uint32_t n, Digest d) {
  if (digests_contain(digests, 0, d)) return false;
  if (n == 0xffffffff) return true; -- no room for one more
  bool last = digest_equal(digests[n], d);
  return digests_contain(digests, n + 1, d) == (digests_contain(digests, n, d) || last);
}

/-! ## Uploads -/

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

-- `write_is_whole` accepts every upload that follows the rules, and no other: these three say so by
-- the number of messages. No messages are no upload.
bool prop_no_messages_are_not_whole(cas_event upload) {
  return !write_is_whole(upload.requests, 0);
}

-- One message is whole if it is named, starts at 0 and finishes.
bool prop_one_message_can_be_whole(cas_event upload) {
  WriteRequest first = upload.requests[0];
  bool whole = first.has_resource && first.write_offset == 0 && first.finish_write;
  return write_is_whole(upload.requests, 1) == whole;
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

/-! ## Histories -/

-- An evicted blob is gone. With `prop_FindMissingBlobs_lists_the_missing`, it is reported missing.
bool prop_evicted_blobs_are_gone(blob_map cas, Digest d) {
  if (digest_equal(d, digest_of(empty_blob()))) return true;
  cas_evict<&cas>(d);
  blob b = {};
  return read_whole<&cas>(d, &b) == RPC_NOT_FOUND;
}

-- No events change nothing, for any `d`.
bool prop_an_empty_history_changes_nothing(blob_map cas, const cas_event events[], Digest d) {
  blob before = {};
  rpc_code status = read_whole<&cas>(d, &before);
  cas_run<&cas>(events, 0);
  blob after = {};
  return read_whole<&cas>(d, &after) == status && blob_equal(before, after);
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

-- No events evict nothing, and `n + 1` evict `d` if the first `n` do or the last is its eviction.
bool prop_cas_events_evict_looks_at_each(const cas_event events[], uint32_t n, Digest d) {
  if (cas_events_evict(events, 0, d)) return false;
  if (n == 0xffffffff) return true; -- no room for one more
  bool last = events[n].kind == CAS_EVICT && digest_equal(events[n].evicted, d);
  return cas_events_evict(events, n + 1, d) == (cas_events_evict(events, n, d) || last);
}
