module

public import CStyle
public import reapi.Cas.Helpers
import model.service.Cas.Proofs

/-! Proves the properties of `reapi.Cas.Helpers`. The build checks these proofs: review the properties. -/

open CStyle.Ext.Api

public section

#property prop_digest_matches_checks_hash_and_size by
  intro d b i
  simp only [prop_digest_matches_checks_hash_and_size, digest_matches_eq]
  by_cases h : d = digest_of b
  · simp [h, digest_of, CStyle.CCast.cast]
  · simp [h]

#property prop_digest_equal_compares_hash_and_size by
  intro a b i
  by_cases h : a = b <;> simp [prop_digest_equal_compares_hash_and_size, digest_equal_eq, h]

#property prop_blob_equal_compares_every_byte by
  intro a b
  by_cases hs : a.size = b.size
  · by_cases h0 : a.size = 0
    · have h0' : b.size = 0 := hs ▸ h0
      have : blob_equal a b = true :=
        blob_equal_of a b hs fun i hi => absurd hi (by simp [h0])
      simp [prop_blob_equal_compares_every_byte, h0, h0', this]
    · have h := blob_equal_last a b hs h0
      simp only [prop_blob_equal_compares_every_byte, h]
      simp [hs, hs ▸ h0]
  · have : blob_equal a b = false := by
      cases h : blob_equal a b
      · rfl
      · exact absurd (blob_equal_spec a b h).1 hs
    simp [prop_blob_equal_compares_every_byte, hs, this]

#property prop_digests_contain_looks_at_each by
  intro S _ digests n d
  by_cases hn : n = 4294967295
  · simp [prop_digests_contain_looks_at_each, digests_contain_zero, hn]
  · simp only [prop_digests_contain_looks_at_each, digests_contain_zero,
      digests_contain_succ digests d n hn, digest_equal_eq]
    simp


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

#property prop_evicted_blobs_are_gone by
  intro cas d
  simp only [prop_evicted_blobs_are_gone, digest_equal_eq, read_whole_eq]
  by_cases h : d = digest_of empty_blob <;> simp [h, stored, cas_evict, blob_map_remove]

#property prop_an_empty_history_changes_nothing by
  intro cas S _ events d
  simp [prop_an_empty_history_changes_nothing, cas_run_eq, cas_after, blob_equal_self]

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

#property prop_cas_events_evict_looks_at_each by
  intro S _ events n d
  by_cases hn : n = 4294967295
  · simp [prop_cas_events_evict_looks_at_each, cas_events_evict_zero, hn]
  · simp only [prop_cas_events_evict_looks_at_each, cas_events_evict_zero,
      cas_events_evict_succ events d n hn, digest_equal_eq]
    by_cases h : (CArray.getU events (UInt32.toUSize n)).kind = CAS_EVICT
    · simp [h]
    · simp [h, beq_eq_false_iff_ne.mpr h]


/-! That the properties say enough: no other function satisfies them. -/

#pins digest_equal from prop_digest_equal_compares_hash_and_size by
  intro g h a b
  rw [digest_equal_eq]
  by_cases he : a = b
  · have h := h a a 0
    cases hg : g a a <;> simp [prop_digest_equal_compares_hash_and_size, hg] at h
    simp [← he, hg]
  · have hr : g a a = true := by
      have h := h a a 0
      cases hg : g a a <;> simp [prop_digest_equal_compares_hash_and_size, hg] at h ⊢
    cases hg : g a b
    · simp [he]
    · have h i := h a b i
      simp only [prop_digest_equal_compares_hash_and_size, hr, hg] at h
      refine absurd (digest_ext ?_ fun i hi => ?_) he
      · have h := h 0; simp at h; exact h.1
      · have h := h i; simp [UInt32.not_le.mpr hi] at h; exact h.2

#pins digest_matches from prop_digest_matches_checks_hash_and_size by
  intro g h d b
  rw [digest_matches_eq]
  have hr : g (digest_of b) b = true := by
    have h := h (digest_of b) b 0
    cases hg : g (digest_of b) b <;>
      simp [prop_digest_matches_checks_hash_and_size, hg] at h ⊢
  by_cases he : d = digest_of b
  · simp [he, hr]
  · cases hg : g d b
    · simp [he]
    · have h i := h d b i
      simp only [prop_digest_matches_checks_hash_and_size, hr, hg] at h
      refine absurd (digest_ext ?_ fun i hi => ?_) he
      · have h := h 0; simp at h; exact h.2
      · have h := h i; simp [UInt32.not_le.mpr hi] at h; exact h.1

#pins blob_equal from prop_blob_equal_compares_every_byte by
  intro g h a b
  generalize hk : a.size.toNat = k
  induction k generalizing a b with
  | zero =>
    have h0 : a.size = 0 := UInt64.toNat_inj.mp hk
    have h1 := h a b
    have h2 := prop_blob_equal_compares_every_byte.holds a b
    by_cases hs : a.size = b.size
    · simp [prop_blob_equal_compares_every_byte, ← hs, h0] at h1 h2; rw [h1, h2]
    · simp [prop_blob_equal_compares_every_byte, hs] at h1 h2; rw [h1, h2]
  | succ k ih =>
    have h0 : a.size ≠ 0 := fun h => by simp [h] at hk
    have h1 := h a b
    have h2 := prop_blob_equal_compares_every_byte.holds a b
    by_cases hs : a.size = b.size
    · have ih := ih (a.modify_size (· - 1)) (b.modify_size (· - 1)) (by
        show (a.size - 1).toNat = k
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]
        simp; omega)
      simp only [prop_blob_equal_compares_every_byte, ih] at h1 h2
      simp [hs, hs ▸ h0] at h1 h2
      rw [h1, h2]
    · simp [prop_blob_equal_compares_every_byte, hs] at h1 h2; rw [h1, h2]

#pins digests_contain from prop_digests_contain_looks_at_each by
  intro g h ds n d
  have h0 : g ds 0 d = false := by
    have h := h ds 4294967295 d
    cases h0 : g ds 0 d <;> simp [prop_digests_contain_looks_at_each, h0] at h ⊢
  refine same_searches (f := (digests_contain ds · d)) (g := (g ds · d))
    (digests_contain_zero ds d) h0 (digests_contain_succ ds d) (fun n hn => ?_) n
  have h := h ds n d
  simpa [prop_digests_contain_looks_at_each, h0, hn, digest_equal_eq] using h

#pins cas_events_evict from prop_cas_events_evict_looks_at_each by
  intro g h es n d
  have h0 : g es 0 d = false := by
    have h := h es 4294967295 d
    cases h0 : g es 0 d <;> simp [prop_cas_events_evict_looks_at_each, h0] at h ⊢
  refine same_searches (f := (cas_events_evict es · d)) (g := (g es · d))
    (cas_events_evict_zero es d) h0 (cas_events_evict_succ es d) (fun n hn => ?_) n
  have h := h es n d
  simp only [prop_cas_events_evict_looks_at_each, h0, digest_equal_eq] at h
  by_cases hk : es[n.toNat]!.kind = CAS_EVICT
  · simpa [hn, hk] using h
  · simpa [hn, hk, beq_eq_false_iff_ne.mpr hk] using h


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

#pins write_data upto blob_equal from prop_write_data_joins_the_pieces by
  intro g h rs n
  have h0 : (g rs 0).size = 0 := Decidable.byContradiction fun c => by
    have h := h rs 0
    simp [prop_write_data_joins_the_pieces, c] at h
  have hw0 : (write_data rs 0).size = 0 := by rw [write_data_eq]; rfl
  suffices hk : ∀ k : Nat, k < 2 ^ 32 →
      blob_equal (g rs (UInt32.ofNat k)) (write_data rs (UInt32.ofNat k)) = true by
    simpa using hk n.toNat (UInt32.toNat_lt n)
  intro k
  induction k with
  | zero =>
    intro _
    exact blob_equal_of _ _ (h0.trans hw0.symm) fun i hi => absurd hi (by
      show ¬ i < (g rs 0).size
      simp [h0])
  | succ k ih =>
    intro hk
    have ih := ih (by omega)
    have hkn : (UInt32.ofNat k).toNat = k := UInt32.toNat_ofNat_of_lt' (by
      have : UInt32.size = 4294967296 := rfl; omega)
    have hn : UInt32.ofNat k ≠ 4294967295 := fun e => by
      have e := congrArg UInt32.toNat e
      rw [hkn] at e
      simp at e
      omega
    have hs : UInt32.ofNat (k + 1) = UInt32.ofNat k + 1 := by simp [UInt32.ofNat_add]
    rw [hs]
    have h1 := h rs (UInt32.ofNat k)
    have h2 := prop_write_data_joins_the_pieces.holds rs (UInt32.ofNat k)
    simp only [prop_write_data_joins_the_pieces] at h1 h2
    simp [h0, hw0, hn] at h1 h2
    exact blob_equal_trans h1 (blob_equal_trans (blob_equal_append _ ih) (blob_equal_symm h2))
