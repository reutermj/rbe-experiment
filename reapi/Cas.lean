module

public import CStyle
public import model.service.Cas.History

open CStyle.Ext.Api CStyle.Ext.Lean

public section

/-! ## Properties -/

-- BatchUpdateBlobs: "`INVALID_ARGUMENT`: The Digest does not match the provided data."
-- SpliceBlob: "servers MUST NOT trust digests provided by the client."
bool prop_wrong_digest_is_rejected(blob_map cas, digest d, blob b) {
  if (digest_matches(d, b)) return true;
  return cas_update<&cas>(d, b) == RPC_INVALID_ARGUMENT;
}

-- SpliceBlob: "In order to ensure data consistency of the CAS, the server MUST only add blobs to
-- the CAS after verifying their digests."
-- So whatever was uploaded and evicted before, a read never returns data its digest does not match.
bool prop_reads_match_their_digest(const cas_event events[], uint32_t n, digest d) {
  blob_map cas = cas_new();
  cas_run<&cas>(events, n);
  blob b = {};
  if (cas_read<&cas>(d, &b) != RPC_OK) return true;
  return digest_matches(d, b);
}

-- FindMissingBlobs: "Clients can use this API before uploading blobs to determine which ones are
-- already present in the CAS and do not need to be uploaded again."
-- An uploaded blob can be read back, whatever happens to other blobs, until it is evicted.
bool prop_uploads_are_kept(blob_map cas, digest d, blob b, const cas_event later[], uint32_t n) {
  if (cas_update<&cas>(d, b) != RPC_OK) return true;
  if (cas_events_touch(later, n, d)) return true;
  cas_run<&cas>(later, n);
  blob got = {};
  if (cas_read<&cas>(d, &got) != RPC_OK) return false;
  return blob_equal(got, b);
}

-- FindMissingBlobs: "Determine if blobs are present in the CAS."
-- It reports a blob missing exactly when a read would not find it.
bool prop_missing_means_unreadable(blob_map cas, digest d) {
  blob b = {};
  return cas_is_missing<&cas>(d) == (cas_read<&cas>(d, &b) == RPC_NOT_FOUND);
}

-- ContentAddressableStorage: "Servers MUST behave as though empty blobs are always available, even
-- if they have not been uploaded."
bool prop_empty_blob_is_always_available(blob_map cas) {
  digest d = digest_of(empty_blob());
  blob b = {};
  if (cas_is_missing<&cas>(d)) return false;
  if (cas_read<&cas>(d, &b) != RPC_OK) return false;
  return b.size == 0;
}

/-! ## The properties are not empty promises

A property with an early `return true` would also hold of a store that rejects every upload, say.
These show that the early returns leave something to prove. -/

-- Uploads with the right digest succeed, and the blob can be read back. REAPI also lets a server
-- refuse one when it is out of space; this model never is.
bool prop_uploads_can_be_read(blob_map cas, blob b) {
  digest d = digest_of(b);
  if (cas_update<&cas>(d, b) != RPC_OK) return false;
  blob got = {};
  if (cas_read<&cas>(d, &got) != RPC_OK) return false;
  return blob_equal(got, b);
}

-- Some digests are wrong: a concrete case, which the build runs.
bool witness_wrong_digest(void) {
  blob_map cas = cas_new();
  blob b = { .size = 1 };
  return cas_update<&cas>(digest_of(empty_blob()), b) == RPC_INVALID_ARGUMENT;
}

-- Events of other blobs do not count as touching this one, in `prop_uploads_are_kept`.
bool witness_other_events_do_not_touch(void) {
  digest d = { .size_bytes = 1 };
  cas_event later[2] = {};
  later[0].kind = CAS_UPDATE;
  later[0].d.size_bytes = 2;
  later[1].kind = CAS_EVICT;
  later[1].d.size_bytes = 3;
  return !cas_events_touch(later, 2, d);
}
