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
    by_cases hn : write_names_blob requests n = true <;>
    simp [prop_Write_rejects_wrong_data, Write_eq, read_whole_eq, digest_matches_eq, hs, hw, hd, hn,
      RPC_OK, RPC_NOT_FOUND]

#property prop_failed_Write_changes_nothing by
  intro cas S _ requests n x
  simp only [prop_failed_Write_changes_nothing, Write_eq]
  repeat' split
  all_goals first
    | (simp [blob_equal_self]; done)
    | (rename_i h; exact absurd rfl h)

/-- The limit that `GetCapabilities` gives. -/
theorem limit_eq :
    GetCapabilities.cache_capabilities.max_cas_blob_size_bytes = MAX_CAS_BLOB_SIZE_BYTES := rfl

theorem limit_ne : ¬ MAX_CAS_BLOB_SIZE_BYTES = ⟨0⟩ := by decide

#property prop_Write_rejects_blobs_over_the_limit by
  intro cas S _ requests n
  cases hs : stored cas (CArray.get requests 0).resource <;>
    by_cases hn : write_names_blob requests n = true <;>
    by_cases hz : (CArray.get requests 0).resource.size_bytes ≤ MAX_CAS_BLOB_SIZE_BYTES <;>
    simp [prop_Write_rejects_blobs_over_the_limit, Write_eq, read_whole_eq, limit_eq, limit_ne, hs,
      hn, hz, Int64.not_le.mp, RPC_OK, RPC_NOT_FOUND]

#property prop_Write_can_be_read by
  intro cas S _ requests n
  cases hs : stored cas (CArray.get requests 0).resource with
  | some b =>
    simp [prop_Write_can_be_read, read_whole_eq, hs]
  | none =>
    by_cases hw : write_is_whole requests n = true
    · by_cases hd : (CArray.get requests 0).resource = digest_of (write_data requests n)
      · have hn := (write_is_whole_ok requests n hw).1
        have hp := stored_put cas _ (CArray.get requests 0).resource (write_data requests n) hs
        have hc : (CArray.get requests 0).resource.size_bytes =
          (write_data requests n).size.toInt64 := by rw [hd]; rfl
        by_cases hz : MAX_CAS_BLOB_SIZE_BYTES < (write_data requests n).size.toInt64
        · simp [prop_Write_can_be_read, digest_matches_eq, hw, ← hd, hc, limit_eq, limit_ne, hz]
        simp only [prop_Write_can_be_read, Write_eq, hc, eq_false hz, limit_eq, limit_ne]
        simp [hz, read_whole_eq, digest_matches_eq, hs, hw, ← hd, hn,
          hp, hc, blob_equal_drop, RPC_OK, RPC_NOT_FOUND, CStyle.CCast.cast]
      · simp [prop_Write_can_be_read, digest_matches_eq, hw, hd]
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

#property prop_histories_apply_every_event by
  intro cas S _ events n d
  by_cases hn : n = 4294967295
  · simp [prop_histories_apply_every_event, hn]
  · simp only [prop_histories_apply_every_event, cas_run_succ _ _ _ hn]
    generalize (cas_run cas events n).2 = c
    by_cases h1 : ((CArray.getU events (UInt32.toUSize n)).kind == CAS_WRITE) = true
    · simp only [cas_step, h1]
      simp [hn, blob_equal_self]
    · by_cases h2 : ((CArray.getU events (UInt32.toUSize n)).kind == CAS_EVICT) = true <;>
        simp only [cas_step, h1, h2] <;> simp [hn, blob_equal_self]

#property prop_digest_matches_checks_hash_and_size by
  intro d b i
  simp only [prop_digest_matches_checks_hash_and_size, digest_matches_eq]
  by_cases h : d = digest_of b
  · simp [h, digest_of, CStyle.CCast.cast]
  · simp [h]

#property prop_digests_contain_each_digest by
  intro S _ digests n i
  simp only [prop_digests_contain_each_digest]
  by_cases h : i < n
  · have := (digests_contain_iff digests n (CArray.getU digests (UInt32.toUSize i))).mpr ⟨i, h, rfl⟩
    simp [this, h]
  · simp [UInt32.not_lt.mp h]

#property prop_Read_refuses_a_limit by
  intro cas request
  by_cases h : request.read_limit = 0 <;>
    simp [prop_Read_refuses_a_limit, Read_eq, h, int64_zero, RPC_OK, RPC_UNIMPLEMENTED]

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
    simp [prop_Write_rejects_uploads_that_are_not_whole, Write_eq, read_whole_eq, hs, hw, hn]

#property prop_no_messages_are_not_whole by
  intro upload
  simp [prop_no_messages_are_not_whole, write_is_whole, write_names_blob]

#property prop_one_message_can_be_whole by
  intro upload
  simp [prop_one_message_can_be_whole, write_is_whole_one, int64_zero]

#property prop_one_more_message_can_be_whole by
  intro upload n
  by_cases h0 : n = 0
  · simp [prop_one_more_message_can_be_whole, h0]
  by_cases hm : n = 4294967295
  · simp [prop_one_more_message_can_be_whole, hm]
  have hc (x : UInt32) : CStyle.CIndex.toNat x = x.toNat := rfl
  have hcast (x : Int64) : (CStyle.CCast.cast x : UInt64) = x.toUInt64 := rfl
  simp only [prop_one_more_message_can_be_whole, write_data_eq, digest_equal_eq, hc, hcast]
  by_cases hf : upload.requests[n.toNat]!.finish_write = true
  · have hsize : n.toNat < upload.requests.size := Decidable.byContradiction fun h => by
      rw [getElem!_neg upload.requests n.toNat h] at hf
      exact absurd hf (by decide)
    have hw := write_is_whole_more upload.requests n h0 hm hsize
    generalize write_is_whole upload.requests (n + 1) = w at hw
    have hr (f) : (upload.modify_requests f).requests = f upload.requests := rfl
    simp only [hr]
    generalize write_is_whole (upload.requests.modify _ _) n = w' at hw
    by_cases h1 : upload.n_requests ≤ n
    · simp [h1]
    by_cases h2 : upload.requests[(n - 1).toNat]!.finish_write = true <;>
      by_cases h3 : upload.requests[n.toNat]!.write_offset.toUInt64 =
        (data_after upload.requests n.toNat).size <;>
      by_cases h4 : upload.requests[n.toNat]!.has_resource = true <;>
      by_cases h5 : upload.requests[n.toNat]!.resource = upload.requests[0]!.resource <;>
      cases w <;> cases w' <;> simp_all
  · have hf : upload.requests[n.toNat]!.finish_write = false := by simpa using hf
    simp [write_is_whole_ends _ _ hm hf, hf]

#property prop_blob_append_joins by
  intro a b i
  obtain ⟨h1, h2⟩ := blob_append_spec a b
  by_cases h : i < a.size + b.size
  · have h2 := h2 i h
    by_cases ha : i < a.size <;> simp [prop_blob_append_joins, h1, h, ha] at h2 ⊢ <;> simp [h2]
  · simp [prop_blob_append_joins, h1, UInt64.not_lt.mp h]

#property prop_write_data_joins_the_pieces by
  intro S _ requests n
  have h0 : (write_data requests 0).size = 0 := by rw [write_data_eq]; rfl
  by_cases hn : n = 4294967295
  · simp [prop_write_data_joins_the_pieces, h0, hn]
  · have hs : (n + 1).toNat = n.toNat + 1 := by
      have h1 := UInt32.toNat_lt n
      have h2 : n.toNat ≠ 4294967295 := fun h => hn (UInt32.toNat_inj.mp h)
      rw [UInt32.toNat_add]
      simp
      omega
    simp only [prop_write_data_joins_the_pieces, write_data_eq, hs, data_after]
    have h0 : (data_after requests 0).size = 0 := rfl
    simp [h0, hn, blob_equal_self]

#property prop_an_empty_history_changes_nothing by
  intro cas S _ events d
  simp [prop_an_empty_history_changes_nothing, cas_run_eq, cas_after, blob_equal_self]

set_option maxRecDepth 100000 in
#witness witness_one_byte_makes_a_difference

set_option maxRecDepth 100000 in
#property prop_blob_equal_compares_every_byte by
  intro a b i
  by_cases h : blob_equal a b = true
  · obtain ⟨hs, hd⟩ := blob_equal_spec a b h
    by_cases hi : i < a.size
    · have hd := hd i hi
      simp [prop_blob_equal_compares_every_byte, blob_equal_self, h, ← hs, UInt64.not_le.mpr hi, hd]
    · simp [prop_blob_equal_compares_every_byte, blob_equal_self, h, ← hs, UInt64.not_lt.mp hi]
  · simp [prop_blob_equal_compares_every_byte, blob_equal_self, h]

#witness witness_blobs_can_be_over_the_limit

#witness witness_uploads_in_pieces

set_option maxRecDepth 100000 in
#witness witness_other_events_do_not_evict

/-! That the properties say enough: no other function satisfies them. -/

#pins write_is_whole from prop_no_messages_are_not_whole, prop_one_message_can_be_whole, prop_one_more_message_can_be_whole by
  intro g h0' h1 h2 rs n
  suffices h : ∀ k : Nat, k < 2 ^ 32 → ∀ rs, g rs (UInt32.ofNat k) = write_is_whole rs (UInt32.ofNat k) by
    simpa using h n.toNat (UInt32.toNat_lt n) rs
  intro k
  induction k with
  | zero =>
    intro _ rs
    have h := h0' { (default : cas_event) with requests := rs }
    have h' := prop_no_messages_are_not_whole.holds { (default : cas_event) with requests := rs }
    simp [prop_no_messages_are_not_whole] at h h'
    exact h.trans h'.symm
  | succ k ih =>
    intro hk rs
    by_cases h0 : k = 0
    · subst h0
      have h1 := h1 { (default : cas_event) with requests := rs }
      have h1' := prop_one_message_can_be_whole.holds { (default : cas_event) with requests := rs }
      simp [prop_one_message_can_be_whole] at h1 h1'
      exact h1.trans h1'.symm
    · have hkn : (UInt32.ofNat k).toNat = k := UInt32.toNat_ofNat_of_lt' (by
        have : UInt32.size = 4294967296 := rfl; omega)
      have hs : UInt32.ofNat (k + 1) = UInt32.ofNat k + 1 := by
        apply UInt32.toNat_inj.mp
        rw [UInt32.toNat_add, hkn, UInt32.toNat_ofNat_of_lt' (by
          have : UInt32.size = 4294967296 := rfl; omega)]
        simp
        omega
      have ih := ih (by omega)
      have n0 : UInt32.ofNat k ≠ 0 := fun h => h0 (by simpa [hkn] using congrArg UInt32.toNat h)
      have nm : UInt32.ofNat k ≠ 4294967295 := fun h => by
        have h := congrArg UInt32.toNat h
        rw [hkn] at h
        have h : k = 4294967295 := h
        omega
      have nl : ¬(4294967295 : UInt32) ≤ UInt32.ofNat k := fun h => nm (UInt32.toNat_inj.mp (by
        have := UInt32.le_iff_toNat_le.mp h
        rw [hkn] at this ⊢
        have : 4294967295 ≤ k := this
        show k = 4294967295
        omega))
      have h2 := h2 { (default : cas_event) with requests := rs, n_requests := 4294967295 } (.ofNat k)
      have h2' := prop_one_more_message_can_be_whole.holds
        { (default : cas_event) with requests := rs, n_requests := 4294967295 } (.ofNat k)
      simp only [prop_one_more_message_can_be_whole] at h2'
      rw [hs]
      have hg : ¬(UInt32.ofNat k == 0 || UInt32.ofNat k == 4294967295 ||
        decide (UInt32.ofNat k ≥ 4294967295)) = true := by simp [n0, nm, nl]
      rw [dite_eq_right hg] at h2 h2'
      simp only [ih] at h2
      generalize g rs (UInt32.ofNat k + 1) = b at h2 ⊢
      generalize write_is_whole rs (UInt32.ofNat k + 1) = a at h2' ⊢
      have leaf (c : Bool) : (pure (a == c) : Id Bool).run = true →
          (pure (b == c) : Id Bool).run = true → b = a := by
        cases a <;> cases b <;> cases c <;> simp
      revert h2 h2'
      repeat' split
      all_goals exact fun h h' => leaf _ h' h

#pins blob_append upto blob_equal from prop_blob_append_joins by
  intro g h a b
  obtain ⟨f1, f2⟩ := blob_append_spec a b
  have h1 : (g a b).size = a.size + b.size := Decidable.byContradiction fun c => by
    have h := h a b 0
    simp [c] at h
  refine blob_equal_of _ _ (h1.trans f1.symm) fun i hi => ?_
  rw [h1] at hi
  have h := h a b i
  rw [f2 i hi]
  by_cases ha : i < a.size <;> simp [h1, UInt64.not_le.mpr hi, ha] at h ⊢ <;>
    exact byte_cast_inj h
