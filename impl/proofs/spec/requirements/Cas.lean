module

public import CStyle
public import spec.requirements.Cas
import impl.proofs.spec.model.service.Cas

/-! Proves the properties of `spec.requirements.Cas`. The build checks these proofs: review the properties. -/

open CStyle.Ext.Api

public section

/-- The limit that `GetCapabilities` gives. -/
theorem limit_eq (e : Bool) :
    (GetCapabilities e).cache_capabilities.max_cas_blob_size_bytes = MAX_CAS_BLOB_SIZE_BYTES := by
  cases e <;> rfl

theorem limit_ne : ¬ MAX_CAS_BLOB_SIZE_BYTES = ⟨0⟩ := by decide

#property prop_Write_succeeds by
  intro e cas S _ requests n
  by_cases hw : write_is_whole requests n = true
  · have hn := (write_is_whole_ok requests n hw).1
    cases hs : stored cas (CArray.get requests 0).resource <;>
      by_cases hd : (CArray.get requests 0).resource = digest_of (write_data requests n) <;>
      by_cases hz : MAX_CAS_BLOB_SIZE_BYTES < (CArray.get requests 0).resource.size_bytes <;>
      simp only [prop_Write_succeeds, Write_eq, digest_matches_eq, limit_eq, hw, hn, hs] <;>
      first
      | simp [← hd, hz, limit_ne]
      | simp [hd]
  · simp [prop_Write_succeeds, hw]

#property prop_Write_rejects_blobs_over_the_limit by
  intro e cas S _ requests n
  cases hs : stored cas (CArray.get requests 0).resource <;>
    by_cases hn : write_names_blob requests n = true <;>
    by_cases hz : (CArray.get requests 0).resource.size_bytes ≤ MAX_CAS_BLOB_SIZE_BYTES <;>
    simp [prop_Write_rejects_blobs_over_the_limit, Write_eq, read_whole_eq, limit_eq, limit_ne, hs,
      hn, hz, Int64.not_le.mp, RPC_OK, RPC_NOT_FOUND]

#witness witness_blobs_can_be_over_the_limit

#property prop_failed_Write_changes_nothing by
  intro cas S _ requests n x
  simp only [prop_failed_Write_changes_nothing, Write_eq]
  repeat' split
  all_goals first
    | (simp [blob_equal_self]; done)
    | (rename_i h; exact absurd rfl h)

#property prop_Read_succeeds_from_any_offset by
  intro cas d offset
  cases hs : stored cas d with
  | none => simp [prop_Read_succeeds_from_any_offset, read_whole_eq, hs, RPC_OK, RPC_NOT_FOUND]
  | some b =>
    have hl : (default : ReadRequest).read_limit = 0 := by decide
    have hz := (blob_drop_zero b).1
    by_cases h1 : offset < 0
    · simp [prop_Read_succeeds_from_any_offset, read_whole_eq, hs, h1, int64_zero]
    · by_cases h2 : b.size < offset.toUInt64
      · simp [prop_Read_succeeds_from_any_offset, read_whole_eq, hs, h2, hz, CStyle.CCast.cast]
      · simp [prop_Read_succeeds_from_any_offset, read_whole_eq, Read_eq, hs, hl, h1, h2,
          int64_zero, hz, CStyle.CCast.cast]

#property prop_Read_does_not_support_a_limit by
  intro cas request
  by_cases h : request.read_limit = 0 <;>
    simp [prop_Read_does_not_support_a_limit, Read_eq, h, int64_zero]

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

#property prop_Read_of_a_missing_blob_is_NOT_FOUND by
  intro cas d offset
  have hl : (default : ReadRequest).read_limit = 0 := by decide
  cases hs : stored cas d <;>
    simp [prop_Read_of_a_missing_blob_is_NOT_FOUND, read_whole_eq, Read_eq, hs, hl, RPC_OK,
      RPC_NOT_FOUND]

#property prop_Write_answers_INVALID_ARGUMENT_if_not_whole by
  intro cas S _ requests n
  cases hs : stored cas (CArray.get requests 0).resource <;>
    by_cases hw : write_is_whole requests n = true <;>
    by_cases hn : write_names_blob requests n = true <;>
    simp [prop_Write_answers_INVALID_ARGUMENT_if_not_whole, Write_eq, read_whole_eq, hs, hw, hn]

#property prop_failed_Read_returns_nothing by
  intro cas request response i
  simp only [prop_failed_Read_returns_nothing, Read_eq]
  by_cases hl : request.read_limit = 0 <;> cases hs : stored cas request.resource <;>
    simp [hl]; split <;> simp
