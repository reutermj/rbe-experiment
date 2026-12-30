module

public import CStyle
public import reapi.Cas
import model.service.Cas.Proofs

/-! Proves the properties of `reapi.Cas`. The build checks these proofs: review the properties. -/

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
    by_cases hn : n = 0 <;>
    simp [prop_Write_rejects_wrong_data, Write_eq, read_whole_eq, digest_matches_eq, hs, hw, hd, hn,
      RPC_OK, RPC_NOT_FOUND]

#property prop_failed_Write_changes_nothing by
  intro cas S _ requests n x
  simp only [prop_failed_Write_changes_nothing, Write_eq]
  repeat' split
  all_goals first
    | (simp [blob_equal_self]; done)
    | (rename_i h; exact absurd rfl h)

#property prop_Write_can_be_read by
  intro cas S _ requests n
  cases hs : stored cas (CArray.get requests 0).resource with
  | some b =>
    simp [prop_Write_can_be_read, read_whole_eq, hs]
  | none =>
    by_cases hw : write_is_whole requests n = true
    · by_cases hd : (CArray.get requests 0).resource = digest_of (write_data requests n)
      · have hn : n ≠ 0 := write_is_whole_pos hw
        have hp := stored_put cas _ (CArray.get requests 0).resource (write_data requests n) hs
        have hc : (CArray.get requests 0).resource.size_bytes =
          (write_data requests n).size.toInt64 := by rw [hd]; rfl
        simp [prop_Write_can_be_read, Write_eq, read_whole_eq, digest_matches_eq, hs, hw, ← hd, hn,
          hp, hc, blob_equal_drop, RPC_OK, RPC_NOT_FOUND, CStyle.CCast.cast]
      · simp [prop_Write_can_be_read, digest_matches_eq, hw, hd]
    · simp [prop_Write_can_be_read, hw]

#property prop_Write_of_a_present_blob_succeeds by
  intro cas S _ requests n
  cases hs : stored cas (CArray.get requests 0).resource <;> by_cases hn : n = 0 <;>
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

#property prop_blobs_are_kept by
  intro cas d S _ later n
  simp only [prop_blobs_are_kept, read_whole_eq]
  cases hs : stored cas d with
  | none => simp [RPC_OK, RPC_NOT_FOUND]
  | some b =>
    by_cases he : cas_events_evict later n d = true
    · simp [he]
    · have := cas_run_stored cas later n d b (by simpa using he) hs
      simp [he, this, blob_equal_self]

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

#property prop_evicted_blobs_are_gone by
  intro cas d
  simp only [prop_evicted_blobs_are_gone, digest_equal_eq, read_whole_eq]
  by_cases h : d = digest_of empty_blob <;> simp [h, stored, cas_evict, blob_map_remove]

#property prop_histories_change_the_store by
  intro cas b
  let r : WriteRequest := { (default : WriteRequest) with
    resource := digest_of b, finish_write := true, data := b }
  let e : cas_event := { (default : cas_event) with
    kind := CAS_WRITE, requests := #[r], n_requests := 1 }
  have h : (stored (cas_run cas #[e] 1).2 (digest_of b)).isSome = true := by
    rw [cas_run_eq]
    show (stored (Write cas #[r] 1 default).2.1 (digest_of b)).isSome = true
    exact Write_one_stored cas r rfl rfl rfl
  have h' : prop_histories_change_the_store cas b =
      ((read_whole (cas_run cas #[e] 1).2 (digest_of b) default).1 == RPC_OK) := rfl
  rw [h', read_whole_eq]
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp h
  simp [hx]

set_option maxRecDepth 100000 in
#witness witness_one_byte_makes_a_difference

set_option maxRecDepth 100000 in
#witness witness_uploads_in_pieces

set_option maxRecDepth 100000 in
#witness witness_other_events_do_not_evict
