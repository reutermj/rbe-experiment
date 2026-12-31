module

public import CStyle
public import spec.external.reapi.Cas
import impl.proofs.spec.model.service.Cas

/-! Proves the properties of `spec.external.reapi.Cas`. The build checks these proofs: review the properties. -/

open CStyle.Ext.Api

public section

#property prop_FindMissingBlobs_lists_the_missing by
  intro cas request d
  simp only [prop_FindMissingBlobs_lists_the_missing, FindMissingBlobs_contain, read_whole_eq,
    cas_has_eq]
  cases stored cas d <;> simp [RPC_OK, RPC_NOT_FOUND]

#property prop_Write_rejects_wrong_data by
  intro cas S _ requests n
  cases hs : stored cas (CArray.get requests 0).resource <;>
    by_cases hw : write_is_whole requests n = true <;>
    by_cases hd : (CArray.get requests 0).resource = digest_of (write_data requests n) <;>
    by_cases hn : write_names_blob requests n = true <;>
    simp [prop_Write_rejects_wrong_data, Write_eq, read_whole_eq, digest_matches_eq, hs, hw, hd, hn,
      RPC_OK, RPC_NOT_FOUND]

#property prop_Write_can_be_read by
  intro cas S _ requests n
  cases hs : stored cas (CArray.get requests 0).resource with
  | some b => simp [prop_Write_can_be_read, read_whole_eq, hs]
  | none =>
    by_cases hw : write_is_whole requests n = true
    · have hn := (write_is_whole_ok requests n hw).1
      by_cases hz : MAX_CAS_BLOB_SIZE_BYTES < (CArray.get requests 0).resource.size_bytes
      · simp [prop_Write_can_be_read, Write_eq, hs, hw, hn, hz, RPC_OK, RPC_INVALID_ARGUMENT]
      by_cases hd : (CArray.get requests 0).resource = digest_of (write_data requests n)
      · have hp := stored_put cas _ (CArray.get requests 0).resource (write_data requests n) hs
        have hc : (CArray.get requests 0).resource.size_bytes =
          (write_data requests n).size.toInt64 := by rw [hd]; rfl
        simp only [prop_Write_can_be_read, Write_eq, eq_false hz]
        simp [read_whole_eq, hs, hw, ← hd, hn, hp, hc, blob_equal_drop, RPC_OK, RPC_NOT_FOUND,
          CStyle.CCast.cast]
      · simp [prop_Write_can_be_read, Write_eq, hs, hw, hn, hz, hd, RPC_OK, RPC_INVALID_ARGUMENT]
    · simp [prop_Write_can_be_read, hw]

#property prop_Write_of_a_present_blob_succeeds by
  intro cas S _ requests n
  cases hs : stored cas (CArray.get requests 0).resource <;> by_cases hn : write_names_blob requests n = true <;>
    simp [prop_Write_of_a_present_blob_succeeds, Write_eq, read_whole_eq, hs, hn, RPC_OK,
      RPC_NOT_FOUND]

#property prop_Read_data_matches_the_digest by
  intro S _ events n d
  have hm := cas_run_new_matches events n
  simp only [prop_Read_data_matches_the_digest, digest_matches_eq, read_whole_eq]
  generalize (cas_run cas_new events n).2 = cas at hm
  cases hs : stored cas d with
  | none => simp [RPC_OK, RPC_NOT_FOUND]
  | some b =>
    have : d = digest_of b := by
      unfold stored at hs
      split at hs
      · rename_i h
        rw [h, ← Option.some.inj hs]
      · exact hm d b hs
    simp [digest_of_drop, ← this]

#property prop_blobs_stay_the_same by
  intro cas d S _ later n
  simp only [prop_blobs_stay_the_same, read_whole_eq]
  cases hs : stored cas d with
  | none => simp [RPC_OK, RPC_NOT_FOUND]
  | some b =>
    by_cases he : cas_events_evict later n d = true
    · simp [he]
    · have := cas_run_stored cas later n d b (by simpa using he) hs
      simp [he, this, blob_equal_self]

#property prop_Read_of_a_missing_blob_fails by
  intro cas request
  have hu : (RPC_UNIMPLEMENTED != RPC_OK) = true := by decide
  have hn : (RPC_NOT_FOUND != RPC_OK) = true := by decide
  have ho : (RPC_OK == RPC_NOT_FOUND) = false := by decide
  by_cases hl : request.read_limit = 0 <;> cases hs : stored cas request.resource <;>
    simp_all [prop_Read_of_a_missing_blob_fails, read_whole_eq, Read_eq]

#property prop_Read_starts_at_the_offset by
  intro cas d offset i
  cases hs : stored cas d with
  | none => simp [prop_Read_starts_at_the_offset, read_whole_eq, hs, RPC_OK, RPC_NOT_FOUND]
  | some b =>
    have hl : (default : ReadRequest).read_limit = 0 := by decide
    obtain ⟨hz, hzd⟩ := blob_drop_zero b
    obtain ⟨hr, hrd⟩ := blob_drop_spec b offset.toUInt64
    by_cases h1 : offset < 0
    · simp [prop_Read_starts_at_the_offset, read_whole_eq, Read_eq, hs, hl, h1, int64_zero]
    · by_cases h2 : b.size < offset.toUInt64
      · simp [prop_Read_starts_at_the_offset, read_whole_eq, Read_eq, hs, hl, h1, h2, int64_zero,
          hz, CStyle.CCast.cast]
      · by_cases h3 : i < b.size - offset.toUInt64
        · simp [prop_Read_starts_at_the_offset, read_whole_eq, Read_eq, hs, hl, h1, h2, int64_zero,
            hz, hr, CStyle.CCast.cast, hrd i h3]
          have hlt : offset.toUInt64 + i < b.size := by
            have h2' := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp h2)
            have h3' := UInt64.lt_iff_toNat_lt.mp h3
            rw [UInt64.toNat_sub_of_le _ _ (UInt64.not_lt.mp h2)] at h3'
            have := UInt64.toNat_lt b.size
            rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add]
            omega
          exact .inr (by simpa [UInt64.toNat_add] using (hzd _ hlt).symm)
        · simp [prop_Read_starts_at_the_offset, read_whole_eq, Read_eq, hs, hl, h1, h2, int64_zero,
            hz, hr, CStyle.CCast.cast, UInt64.not_lt.mp h3]

#property prop_empty_blob_is_always_available by
  intro cas
  have := (blob_drop_zero empty_blob).1
  simp [prop_empty_blob_is_always_available, read_whole_eq, stored, this, empty_blob_size]

#property prop_whole_uploads_follow_the_rules by
  intro S _ requests n i
  by_cases hw : write_is_whole requests n = true
  · by_cases hi : i < n
    · obtain ⟨hn, hall⟩ := write_is_whole_ok requests n hw
      obtain ⟨h1, h2, h3⟩ := hall i hi
      have h0 : (CArray.get requests 0).has_resource = true := by
        simp [write_names_blob] at hn
        exact hn.2
      simp only [prop_whole_uploads_follow_the_rules, write_data_eq]
      simp [hw, h0, UInt32.not_le.mpr hi, h2, h3, digest_equal_eq, CStyle.CCast.cast]
      split <;> simp_all
    · simp [prop_whole_uploads_follow_the_rules, UInt32.not_lt.mp hi]
  · simp [prop_whole_uploads_follow_the_rules, hw]

#property prop_Write_rejects_uploads_that_are_not_whole by
  intro cas S _ requests n
  cases hs : stored cas (CArray.get requests 0).resource <;>
    by_cases hw : write_is_whole requests n = true <;>
    by_cases hn : write_names_blob requests n = true <;>
    simp [prop_Write_rejects_uploads_that_are_not_whole, Write_eq, read_whole_eq, hs, hw, hn,
      RPC_OK, RPC_NOT_FOUND, RPC_INVALID_ARGUMENT]

#witness witness_uploads_in_pieces

-- Comparing 32 bytes, one after another, goes deeper than Lean allows by itself.
set_option maxRecDepth 100000 in
#witness witness_other_events_do_not_evict

#property prop_Read_rejects_a_negative_limit by
  intro cas request
  have hu : (RPC_UNIMPLEMENTED != RPC_OK) = true := by decide
  by_cases h : request.read_limit = 0 <;>
    simp [prop_Read_rejects_a_negative_limit, Read_eq, h, int64_zero, hu]
