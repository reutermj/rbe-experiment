module

public import CStyle
public import reapi.Cas
import model.service.Cas.Proofs

/-! Proves the properties of `reapi.Cas`. The build checks these proofs: review the properties. -/

open CStyle.Ext.Api

public section

#property prop_wrong_digest_is_rejected by
  intro cas d b
  by_cases h : d = digest_of b <;>
    simp [prop_wrong_digest_is_rejected, digest_matches_eq, cas_update_eq, h]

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

#property prop_missing_means_unreadable by
  intro cas d
  simp only [prop_missing_means_unreadable, cas_is_missing_eq, cas_read_eq]
  by_cases h : d = digest_of empty_blob
  · simp [h, RPC_OK, RPC_NOT_FOUND]
  · cases cas.find d <;> simp [h, RPC_OK, RPC_NOT_FOUND]

#property prop_empty_blob_is_always_available by
  intro cas
  simp [prop_empty_blob_is_always_available, cas_is_missing_eq, cas_read_eq, empty_blob_size]

#property prop_uploads_can_be_read by
  intro cas b
  simp only [prop_uploads_can_be_read, cas_update_eq, cas_read_eq]
  by_cases he : digest_of b = digest_of empty_blob
  · simp [he, blob_equal_empty b he]
  · simp [he, blob_map_put, blob_equal_self]

set_option maxRecDepth 100000 in
#witness witness_wrong_digest

#witness witness_other_events_do_not_touch
