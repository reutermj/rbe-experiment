module

public import CStyle
public import spec.requirements.Cas
import impl.proofs.spec.model.service.Cas

/-! Proves the properties of `spec.requirements.Cas`. The build checks these proofs: review the properties. -/

open CStyle.Ext.Api

public section

attribute [local simp] names_present_blob_eq can_be_read_eq is_missing_eq Cas.status_of_Write Cas.status_of_Read

/-- The limit that `GetCapabilities` gives. -/
theorem limit_eq (e : Bool) :
    (Capabilities.GetCapabilities e).cache_capabilities.max_cas_blob_size_bytes = MAX_CAS_BLOB_SIZE_BYTES := by
  cases e <;> rfl

theorem limit_ne : ¬ MAX_CAS_BLOB_SIZE_BYTES = ⟨0⟩ := by decide

theorem size_limit_of_server_eq (e : Bool) : size_limit_of_server e = MAX_CAS_BLOB_SIZE_BYTES := by
  simp [size_limit_of_server, limit_eq]

theorem is_good_upload_eq {S : Type} [CArray S WriteRequest] (e : Bool) (rs : S) (n : uint32_t) :
    Upload.is_good rs n (size_limit_of_server e) = (Upload.is_whole rs n &&
      decide ((CArray.get rs 0).resource = Digest.of (Upload.data rs n)) &&
      decide ((CArray.get rs 0).resource.size_bytes ≤ MAX_CAS_BLOB_SIZE_BYTES)) := by
  have hl : (MAX_CAS_BLOB_SIZE_BYTES == (⟨0⟩ : Int64)) = false := by decide
  by_cases hw : Upload.is_whole rs n = true <;>
    by_cases hd : (CArray.get rs 0).resource = Digest.of (Upload.data rs n) <;>
    simp [Upload.is_good, Upload.is_within_limit, is_digest_of_eq, size_limit_of_server_eq, hl, hw, hd]

#property prop_a_good_upload_succeeds of blob_map by
  intro e cas S _ requests n
  simp only [prop_a_good_upload_succeeds, is_good_upload_eq, Cas.status_of_Write, blob_map.provides.cas_server.Write, Write_eq]
  by_cases hw : Upload.is_whole requests n = true
  · have hn := (is_whole_upload_ok requests n hw).1
    by_cases hd : (CArray.get requests 0).resource = Digest.of (Upload.data requests n) <;>
      by_cases hz : (CArray.get requests 0).resource.size_bytes ≤ MAX_CAS_BLOB_SIZE_BYTES <;>
      cases hs : stored cas (CArray.get requests 0).resource <;>
      simp_all [Int64.not_lt.mpr]
  · simp [hw]

#property prop_an_upload_that_is_not_good_is_refused of blob_map by
  intro e cas S _ requests n
  simp only [prop_an_upload_that_is_not_good_is_refused, is_good_upload_eq,
    names_present_blob_eq, Cas.status_of_Write, blob_map.provides.cas_server.Write, Write_eq]
  by_cases hn : Upload.names_blob requests n = true <;>
    by_cases hw : Upload.is_whole requests n = true <;>
    by_cases hd : (CArray.get requests 0).resource = Digest.of (Upload.data requests n) <;>
    by_cases hz : (CArray.get requests 0).resource.size_bytes ≤ MAX_CAS_BLOB_SIZE_BYTES <;>
    cases hs : stored cas (CArray.get requests 0).resource <;>
    simp_all [Int64.not_lt.mpr, Int64.not_le.mp, RPC_OK, RPC_NOT_FOUND]

#property prop_Write_can_be_read of blob_map by
  intro cas S _ requests n
  simp only [prop_Write_can_be_read, blob_map.provides.cas_server.Write, Write_eq, can_be_read_eq]
  by_cases hn : Upload.names_blob requests n = true
  · cases hs : stored cas (CArray.get requests 0).resource with
    | some b => simp [hn, hs]
    | none =>
      have hp := stored_put cas _ (CArray.get requests 0).resource (Upload.data requests n) hs
      by_cases h : Upload.is_whole requests n = true ∧ (CArray.get requests 0).resource = Digest.of (Upload.data requests n)
      · by_cases hz : MAX_CAS_BLOB_SIZE_BYTES < (CArray.get requests 0).resource.size_bytes <;>
          simp [hn, hs, hz, h.1, ← h.2, hp, RPC_OK, RPC_INVALID_ARGUMENT]
      · simp [hn, hs, h, RPC_OK, RPC_INVALID_ARGUMENT]
  · simp [hn, RPC_OK, RPC_INVALID_ARGUMENT]

-- Comparing 32 bytes, one after another, goes deeper than Lean allows by itself.
set_option maxRecDepth 100000 in
#witness witness_other_events_do_not_evict

#witness witness_blobs_can_be_over_the_limit

#property prop_failed_Write_changes_nothing of blob_map by
  intro cas S _ requests n x
  simp only [prop_failed_Write_changes_nothing, blob_map.provides.cas_server.Write, Write_eq]
  repeat' split
  all_goals first
    | (simp [is_same_blob_self]; done)
    | (rename_i h; exact absurd rfl h)

#property prop_Read_succeeds_from_any_offset of blob_map by
  intro cas d offset
  cases hs : stored cas d with
  | none => simp [prop_Read_succeeds_from_any_offset, read_whole_eq, hs, RPC_OK, RPC_NOT_FOUND]
  | some b =>
    have hl : (default : ReadRequest).read_limit = 0 := by decide
    have hz := (rest_of_blob_zero b).1
    by_cases h1 : offset < 0
    · simp [prop_Read_succeeds_from_any_offset, read_whole_eq, hs, h1, int64_zero]
    · by_cases h2 : b.size < offset.toUInt64
      · simp [prop_Read_succeeds_from_any_offset, read_whole_eq, hs, h2, hz, CStyle.CCast.cast]
      · simp [prop_Read_succeeds_from_any_offset, read_whole_eq, Read_eq, hs, hl, h1, h2,
          int64_zero, hz, CStyle.CCast.cast]

#property prop_Read_does_not_support_a_limit of blob_map by
  intro cas request
  by_cases h : request.read_limit = 0 <;>
    simp [prop_Read_does_not_support_a_limit, Read_eq, h, int64_zero]

#property prop_blobs_are_kept of blob_map by
  intro cas d S _ later n
  simp only [prop_blobs_are_kept, read_whole_eq]
  cases hs : stored cas d with
  | none => simp [RPC_OK, RPC_NOT_FOUND]
  | some b =>
    by_cases he : Cas.events_evict later n d = true
    · simp [he]
    · have := cas_run_stored cas later n d b (by simpa using he) hs
      simp [he, this, is_same_blob_self]

#property prop_evicted_blobs_are_gone of blob_map by
  intro cas d
  by_cases h : d = Digest.of Blob.empty <;>
    simp [prop_evicted_blobs_are_gone, is_digest_of_eq, h, stored, Cas.evict, blob_map_remove]

#property prop_Read_of_a_missing_blob_is_NOT_FOUND of blob_map by
  intro cas d offset
  have hl : (default : ReadRequest).read_limit = 0 := by decide
  cases hs : stored cas d <;>
    simp [prop_Read_of_a_missing_blob_is_NOT_FOUND, read_whole_eq, Read_eq, hs, hl, RPC_OK,
      RPC_NOT_FOUND]

#property prop_failed_Read_returns_nothing of blob_map by
  intro cas request response i
  simp only [prop_failed_Read_returns_nothing, blob_map.provides.cas_server.Read, Read_eq]
  by_cases hl : request.read_limit = 0 <;> cases hs : stored cas request.resource <;>
    simp [hl]; split <;> simp
