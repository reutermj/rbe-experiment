module

public import CStyle
public import server.Eviction.Helpers
public import server.Eviction.Proofs

/-! Proves the properties of `server.Eviction.Helpers`. The build checks these proofs: review the properties. -/

open CStyle.Ext.Api

public section

#property prop_a_new_index_is_empty by
  intro limit key
  have h := Held.start limit
  have he : (index_new limit).ents = [] := rfl
  have h1 : index_has (index_new limit) key = false :=
    Bool.eq_false_iff.mpr fun h' => by simpa [he] using (index_has_iff _ _ h.wf).mp h'
  simp [prop_a_new_index_is_empty, h1, index_size_eq _ _ h.wf h.keys, index_bytes_eq _ h.wf, he, look, sizes]

theorem less_one {n : uint64_t} (h : n ≠ 0) : n.toNat = (n - 1).toNat + 1 := by
  have h1 : n.toNat ≠ 0 := fun e => h (UInt64.toNat_inj.mp e)
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))]
  simp; omega

#property prop_index_has_looks_at_every_entry by
  intro ix key
  by_cases h : ix.n = 0
  · simp [prop_index_has_looks_at_every_entry, h, index_has_to, hasTo]
  · have h1 : index_has ix key = (index_has (ix.modify_n (· - 1)) key || decide (ix.entries[(ix.n - 1).toNat]!.key = key)) := by
      rw [index_has_to, index_has_to, less_one h]; rfl
    simp only [prop_index_has_looks_at_every_entry, h1, index_key_equal_eq]
    cases index_has (ix.modify_n (· - 1)) key <;> simp [h]

/-- To show something of every index, it is enough to show it of an empty one, and of one with a last
entry if it holds without that. -/
theorem by_entries {P : storage_index → Prop} (h0 : ∀ ix, ix.n = 0 → P ix)
    (hs : ∀ ix, ix.n ≠ 0 → P (ix.modify_n (· - 1)) → P ix) (ix : storage_index) : P ix := by
  generalize hk : ix.n.toNat = k
  induction k generalizing ix with
  | zero => exact h0 ix (UInt64.toNat_inj.mp hk)
  | succ k ih =>
    have hn : ix.n ≠ 0 := fun h => by rw [h] at hk; simp at hk
    refine hs ix hn (ih _ ?_)
    have := less_one hn
    show (ix.n - 1).toNat = k
    omega

#pins index_has from prop_index_has_looks_at_every_entry by
  intro g h ix key
  revert ix
  refine by_entries (fun ix hn => ?_) fun ix hn ih => ?_
  · have h1 := h ix key
    have h2 := prop_index_has_looks_at_every_entry.holds ix key
    simp only [prop_index_has_looks_at_every_entry, hn] at h1 h2
    simp_all
  · have h1 := h ix key
    have h2 := prop_index_has_looks_at_every_entry.holds ix key
    simp only [prop_index_has_looks_at_every_entry, hn, ih] at h1 h2
    cases h3 : index_has (ix.modify_n (· - 1)) key <;> simp [h3, hn] at h1 h2 <;> rw [h1, h2]

#property prop_index_size_looks_at_every_entry by
  intro ix key
  by_cases h : ix.n = 0
  · simp [prop_index_size_looks_at_every_entry, h, index_size_to, sizeTo]
  · have h1 : index_size ix key = if index_has (ix.modify_n (· - 1)) key then index_size (ix.modify_n (· - 1)) key
        else if ix.entries[(ix.n - 1).toNat]!.key = key then ix.entries[(ix.n - 1).toNat]!.size else 0 := by
      rw [index_size_to, index_size_to, index_has_to, less_one h]; rfl
    simp only [prop_index_size_looks_at_every_entry, h, h1, index_key_equal_eq]
    split <;> simp_all

#pins index_size from prop_index_size_looks_at_every_entry by
  intro g h ix key
  revert ix
  refine by_entries (fun ix hn => ?_) fun ix hn ih => ?_
  · have h1 := h ix key
    have h2 := prop_index_size_looks_at_every_entry.holds ix key
    simp only [prop_index_size_looks_at_every_entry, hn] at h1 h2
    simp_all
  · have h1 := h ix key
    have h2 := prop_index_size_looks_at_every_entry.holds ix key
    simp only [prop_index_size_looks_at_every_entry, hn, ih] at h1 h2
    cases h3 : index_has (ix.modify_n (· - 1)) key <;> simp_all

#property prop_index_bytes_adds_every_entry by
  intro ix
  by_cases h : ix.n = 0
  · simp [prop_index_bytes_adds_every_entry, h, index_bytes_to, bytesTo]
  · have h1 : index_bytes ix = index_bytes (ix.modify_n (· - 1)) + ix.entries[(ix.n - 1).toNat]!.size := by
      rw [index_bytes_to, index_bytes_to, less_one h]; rfl
    simp [prop_index_bytes_adds_every_entry, h, h1]

#pins index_bytes from prop_index_bytes_adds_every_entry by
  intro g h
  refine by_entries (fun ix hn => ?_) fun ix hn ih => ?_
  · have h1 := h ix
    have h2 := prop_index_bytes_adds_every_entry.holds ix
    simp only [prop_index_bytes_adds_every_entry, hn] at h1 h2
    simp_all
  · have h1 := h ix
    have h2 := prop_index_bytes_adds_every_entry.holds ix
    simp only [prop_index_bytes_adds_every_entry, hn, ih] at h1 h2
    simp_all

theorem index_fits_last (ix : storage_index) (limit : uint64_t) (h : ix.n ≠ 0) : index_fits ix limit =
    (decide (ix.entries[(ix.n - 1).toNat]!.size ≤ limit) &&
      index_fits (ix.modify_n (· - 1)) (limit - ix.entries[(ix.n - 1).toNat]!.size)) := by
  rw [Bool.eq_iff_iff, Bool.and_eq_true, index_fits_to, index_fits_to, less_one h, totalTo]
  simp only [decide_eq_true_eq, UInt64.le_iff_toNat_le]
  show _ ↔ _ ∧ totalTo ix.entries (ix.n - 1).toNat ≤ _
  constructor
  · intro h1
    have h2 : ix.entries[(ix.n - 1).toNat]!.size.toNat ≤ limit.toNat := by omega
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h2)]
    omega
  · rintro ⟨h2, h1⟩
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h2)] at h1
    omega

#property prop_index_fits_adds_every_entry by
  intro ix limit
  by_cases h : ix.n = 0
  · simp [prop_index_fits_adds_every_entry, h, index_fits_to, totalTo]
  · simp only [prop_index_fits_adds_every_entry, h, index_fits_last ix limit h]
    by_cases h1 : ix.entries[(ix.n - 1).toNat]!.size ≤ limit <;> simp [h, h1]

#pins index_fits from prop_index_fits_adds_every_entry by
  intro g h ix
  refine by_entries (P := fun ix => ∀ limit, g ix limit = index_fits ix limit) (fun ix hn limit => ?_)
    (fun ix hn ih limit => ?_) ix
  · have h1 := h ix limit
    simp only [prop_index_fits_adds_every_entry, hn] at h1
    simpa [index_fits_to, hn, totalTo] using h1
  · have h1 := h ix limit
    rw [index_fits_last ix limit hn]
    simp only [prop_index_fits_adds_every_entry, hn, ih] at h1
    by_cases h2 : ix.entries[(ix.n - 1).toNat]!.size ≤ limit <;> simpa [hn, h2] using h1

#property prop_index_apply_makes_the_call by
  intro limit S _ events n event T _ later m key
  simp only [prop_index_apply_makes_the_call]
  generalize (index_run (index_new limit) events n).2 = ix
  rw [index_apply_eq]
  by_cases h1 : event.kind = INDEX_PUT
  · simp [h1]
  by_cases h2 : event.kind = INDEX_USE
  · simp [h1, h2]
  by_cases h3 : event.kind = INDEX_START_GROUP
  · simp [h1, h2, h3]
  · simp [h1, h2, h3]

#property prop_index_histories_apply_every_event by
  intro limit S _ events n T _ later m key
  by_cases hn : n = 0xffffffffffffffff
  · simp [prop_index_histories_apply_every_event, hn]
  · simp [prop_index_histories_apply_every_event, hn, run_next _ events hn]

#property prop_index_last_use_is_the_last by
  intro limit S _ events n key
  have h0 : index_last_use limit events 0 key = 0 :=
    UInt64.toNat_inj.mp (by rw [index_last_use_eq]; rfl)
  by_cases hn : n = 0xffffffffffffffff
  · simp [prop_index_last_use_is_the_last, h0, hn]
  · have h1 : index_last_use limit events (n + 1) key =
        if (index_apply (index_run (index_new limit) events n).2 (CArray.get events n.toNat)).1 = true ∧
          (CArray.get events n.toNat).key = key then n + 1 else index_last_use limit events n key := by
      apply UInt64.toNat_inj.mp
      rw [index_last_use_eq, next_toNat hn, used_after, ← index_run_eq, event_at_toNat]
      split
      · exact (next_toNat hn).symm
      · exact (index_last_use_eq _ _ _ _).symm
    simp only [prop_index_last_use_is_the_last, h0, h1, index_key_equal_eq]
    generalize index_apply _ _ = r
    by_cases hr : r.1 = true <;>
      by_cases hk : (CArray.get events n.toNat).key = key <;> simp [hn, hr, hk]

-- Comparing 32 bytes, one after another, goes deeper than Lean allows by itself.

#property prop_index_key_equal_checks_both by
  intro a b
  by_cases h : a.is_result = b.is_result <;> simp [prop_index_key_equal_checks_both, index_key_equal, h]

#pins index_key_equal from prop_index_key_equal_checks_both by
  intro g h a b
  have h := h a b
  by_cases hr : a.is_result = b.is_result <;>
    simpa [prop_index_key_equal_checks_both, index_key_equal, hr] using h
