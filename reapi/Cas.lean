module

public import CStyle
public import model.service.Cas.History
import model.service.Cas.Proofs

/-! What REAPI requires of the CAS. Each property is a C function that quotes the REAPI text it
comes from and returns `true` when the requirement holds; `#property` proves that it returns `true`
for every argument. An early `return true` is a case the requirement says nothing about. Each
`witness_` function is a concrete case, run by the build, which shows that a property's early
returns leave something to prove.

The quotes are from `build/bazel/remote/execution/v2/remote_execution.proto`. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

/-! ## Properties -/

-- BatchUpdateBlobs: "`INVALID_ARGUMENT`: The Digest does not match the provided data."
-- SpliceBlob: "servers MUST NOT trust digests provided by the client."
bool prop_wrong_digest_is_rejected(blob_map cas, digest d, blob b) {
  if (digest_matches(d, b)) return true;
  return cas_update<&cas>(d, b) == RPC_INVALID_ARGUMENT;
}

#property prop_wrong_digest_is_rejected by
  intro cas d b
  by_cases h : d = digest_of b <;>
    simp [prop_wrong_digest_is_rejected, digest_matches_eq, cas_update_eq, h]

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

#property prop_reads_match_their_digest by
  intro S _ events n d
  have hm := cas_run_new_matches events n
  simp only [prop_reads_match_their_digest, digest_matches_eq, cas_read_eq]
  generalize (cas_run cas_new events n).2 = cas at hm
  by_cases h : d = digest_of empty_blob
  · simp [h]
  · cases hf : cas.find d with
    | none => simp [h, RPC_OK, RPC_NOT_FOUND]
    | some b => simpa [h] using hm d b hf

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

#property prop_uploads_are_kept by
  intro cas d b S _ later n
  simp only [prop_uploads_are_kept, cas_update_eq, cas_read_eq]
  by_cases hd : d = digest_of b
  · by_cases ht : cas_events_touch later n d = true
    · simp [ht]
    · have hf : (cas_run (blob_map_put cas d b) later n).2.find d = some b := by
        rw [cas_run_find _ later n d (by simpa using ht)]
        simp [blob_map_put]
      by_cases he : d = digest_of empty_blob
      · have := blob_equal_empty b (hd ▸ he)
        simp [← hd, ← he, ht, this]
      · simp [← hd, he, ht, hf, blob_equal_self]
  · simp [hd, RPC_OK, RPC_INVALID_ARGUMENT]

-- FindMissingBlobs: "Determine if blobs are present in the CAS."
-- It reports a blob missing exactly when a read would not find it.
bool prop_missing_means_unreadable(blob_map cas, digest d) {
  blob b = {};
  return cas_is_missing<&cas>(d) == (cas_read<&cas>(d, &b) == RPC_NOT_FOUND);
}

#property prop_missing_means_unreadable by
  intro cas d
  simp only [prop_missing_means_unreadable, cas_is_missing_eq, cas_read_eq]
  by_cases h : d = digest_of empty_blob
  · simp [h, RPC_OK, RPC_NOT_FOUND]
  · cases cas.find d <;> simp [h, RPC_OK, RPC_NOT_FOUND]

-- ContentAddressableStorage: "Servers MUST behave as though empty blobs are always available, even
-- if they have not been uploaded."
bool prop_empty_blob_is_always_available(blob_map cas) {
  digest d = digest_of(empty_blob());
  blob b = {};
  if (cas_is_missing<&cas>(d)) return false;
  if (cas_read<&cas>(d, &b) != RPC_OK) return false;
  return b.size == 0;
}

#property prop_empty_blob_is_always_available by
  intro cas
  simp [prop_empty_blob_is_always_available, cas_is_missing_eq, cas_read_eq, empty_blob_size]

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

#property prop_uploads_can_be_read by
  intro cas b
  simp only [prop_uploads_can_be_read, cas_update_eq, cas_read_eq]
  by_cases he : digest_of b = digest_of empty_blob
  · simp [he, blob_equal_empty b he]
  · simp [he, blob_map_put, blob_equal_self]

-- Some digests are wrong: a concrete case, which the build runs.
bool witness_wrong_digest(void) {
  blob_map cas = cas_new();
  blob b = { .size = 1 };
  return cas_update<&cas>(digest_of(empty_blob()), b) == RPC_INVALID_ARGUMENT;
}

set_option maxRecDepth 100000 in
#witness witness_wrong_digest
