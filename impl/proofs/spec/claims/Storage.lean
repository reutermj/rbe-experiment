module

public import spec.claims.Storage
public import impl.proofs.Storage.Groups
import all spec.claims.Storage

/-! Proves the properties of `spec.claims.Storage`. The build checks these proofs: review the properties. -/

open CStyle.Ext.Api Storage

namespace Storage

theorem counted_iff {calls : storage_calls} :
    can_be_counted calls = true ↔ 2 * calls.length + 2 < 2 ^ 64 ∧ ∀ c ∈ calls, c.small = true := by
  simp [can_be_counted]

theorem fits_iff {data : stored_data} {limit : UInt64} : can_fit data limit = true ↔ memoryOf data ≤ limit.toNat := decide_eq_true_iff

/-- Between calls, the storage is as `impl.proofs.Storage.Model` says. -/
theorem state_ok {division : Division} {limit : UInt64} {calls : storage_calls} (h : can_be_counted calls = true) :
    let s := after_calls division limit calls
    Same division.part_of limit.toNat s.world
      (index_run (index_new limit) (events_of division limit calls) (number_of (events_of division limit calls))).2 := by
  obtain ⟨h1, h2⟩ := counted_iff.mp h
  obtain ⟨h3, h4⟩ := runs_the_model division.part_of limit calls h2 h1
  dsimp only
  rw [number_of, run_all _ _ (by have : (events_of division limit calls).size ≤ 2 * calls.length := h3; omega)]
  exact h4

theorem ix_wf {division : Division} {limit : UInt64} {calls : storage_calls} (h : can_be_counted calls = true) :
    (index_run (index_new limit) (events_of division limit calls) (number_of (events_of division limit calls))).2.Wf := by
  obtain ⟨h1, h2⟩ := counted_iff.mp h
  have h3 : (events_of division limit calls).size ≤ 2 * calls.length := (runs_the_model division.part_of limit calls h2 h1).1
  rw [number_of, run_all _ _ (by omega)]
  exact (inv_after limit (events_of division limit calls) _ (by omega)).wf

theorem stores_nothing {division : Division} {limit : UInt64} {calls : storage_calls} {key : index_key} {data : stored_data}
    (h : can_fit data limit = false) :
    stores (after_calls division limit calls) key data = (false, (after_calls division limit calls).world) := by
  have hn : ¬ memoryOf data ≤ limit.toNat := fun hle => by rw [fits_iff.mpr hle] at h; cases h
  show (putP division.part_of limit.toNat key data).run _ = _
  simp only [putP, put]
  rw [if_pos (by omega)]; rfl

theorem isNone_eq {a : found_data} {b : Bool} (h : a.isSome = b) : is_nothing a = !b := by
  subst h; cases a <;> rfl

theorem le_foldl_max (l : List Nat) (a : Nat) : a ≤ l.foldl max a ∧ ∀ x ∈ l, x ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih =>
    have h := ih (max a b)
    refine ⟨by rw [List.foldl_cons]; omega, fun x hx => ?_⟩
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · exact h.2 x hx

theorem evicted_mem {before after : State} {key : index_key} {x : Item} :
    x ∈ evicted before after key ↔ x ∈ before.world.items ∧ x.1 ≠ key ∧ has_for after x.1 = none := by
  simp only [evicted, List.mem_filter, Bool.and_eq_true, bne_iff_ne, Option.isNone_iff_eq_none]

end Storage

public section

#property prop_memory_stays_within_the_limit_whatever_threads_do by
  intro division limit events
  exact decide_eq_true (memory_within_the_limit (reachable_after division.part_of limit.toNat events))

#property prop_an_entry_counts_as_much_as_in_the_model by
  intro data
  exact (beq_iff_eq (a := memoryOf data) (b := data.size + ENTRY_OVERHEAD.toNat)).mpr rfl

#property prop_the_storage_has_the_entries_of_the_models by
  intro division limit calls
  cases h : can_be_counted calls
  · simp [prop_the_storage_has_the_entries_of_the_models, CStyle.CCond.isTrue, h]
  · have : has_entries_of (after_calls division limit calls)
        (index_run (index_new limit) (events_of division limit calls) (number_of (events_of division limit calls))).2 = true :=
      List.isPerm_iff.mpr (state_ok h).items
    simp [prop_the_storage_has_the_entries_of_the_models, CStyle.CCond.isTrue, h, this]

#property prop_there_is_data_for_a_key_if_the_model_has_it by
  intro division limit calls key
  cases h : can_be_counted calls
  · simp [prop_there_is_data_for_a_key_if_the_model_has_it, CStyle.CCond.isTrue, h]
  · have h1 := (state_ok (division := division) (limit := limit) h).find (ix_wf h) key
    have h2 : (has_for (after_calls division limit calls) key).isSome = _ := (Option.isSome_map ..).trans h1
    simp [prop_there_is_data_for_a_key_if_the_model_has_it, CStyle.CCond.isTrue, h, isNone_eq h2]

#property prop_eviction_leaves_half_but_for_one_entry by
  intro division limit calls key data
  cases h : can_be_counted calls
  · simp [prop_eviction_leaves_half_but_for_one_entry, CStyle.CCond.isTrue, h]
  cases hf : can_fit data limit
  · simp [prop_eviction_leaves_half_but_for_one_entry, CStyle.CCond.isTrue, h, hf]
  suffices he : evicts_any (after_calls division limit calls) (after_storing (after_calls division limit calls) key data) key = true →
      has_half_with_the_largest_evicted (after_calls division limit calls)
        (after_storing (after_calls division limit calls) key data) key = true by
    cases hb : evicts_any (after_calls division limit calls) (after_storing (after_calls division limit calls) key data) key
    · simp [prop_eviction_leaves_half_but_for_one_entry, CStyle.CCond.isTrue, h, hf, hb]
    · simp [prop_eviction_leaves_half_but_for_one_entry, CStyle.CCond.isTrue, h, hf, he hb]
  intro hev
  have ok := state_ok (division := division) (limit := limit) h
  obtain ⟨h1, h2⟩ := counted_iff.mp h
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (by simpa [evicts_any] using hev)
  obtain ⟨hx1, hx2, hx3⟩ := evicted_mem.mp hx
  have hd := (data_iff ok.home x.1 x.2.data).mpr ⟨x.2, hx1, rfl⟩
  obtain ⟨other, d, o1, o2, o3, o4⟩ := put_leaves (place := division.part_of) (key := key) (fits_iff.mp hf) ok.home ok.ledger ok.within
    (even_after division.part_of limit calls h2 h1) ⟨x.1, hx2, by rw [hd]; simp, hx3⟩
  obtain ⟨e, he, rfl⟩ := (data_iff ok.home other d).mp o2
  have hl := (le_foldl_max ((evicted (after_calls division limit calls) (after_storing (after_calls division limit calls) key data) key).map
    fun x => memoryOf x.2.data) 0).2 (memoryOf e.data) (List.mem_map.mpr ⟨(other, e), evicted_mem.mpr ⟨he, o1, o3⟩, rfl⟩)
  refine decide_eq_true ?_
  show limit.toNat < ((putP division.part_of limit.toNat key data).run (after_calls division limit calls).world).2.bytes +
    largest_evicted _ _ _ + limit.toNat / 2
  have hl : memoryOf e.data ≤ largest_evicted (after_calls division limit calls)
    (after_storing (after_calls division limit calls) key data) key := hl
  omega

#property prop_a_lookup_finds_what_is_stored by
  intro division limit calls key
  cases h : can_be_counted calls
  · simp [prop_a_lookup_finds_what_is_stored, CStyle.CCond.isTrue, h]
  · have ok := state_ok (division := division) (limit := limit) h
    have : found_by_lookup (after_calls division limit calls) key = has_for (after_calls division limit calls) key :=
      (use_data limit.toNat key key _ ok.home ok.ledger).1
    simp [prop_a_lookup_finds_what_is_stored, CStyle.CCond.isTrue, h, this, is_same_data]

#property prop_a_lookup_changes_no_data by
  intro division limit calls key other
  cases h : can_be_counted calls
  · simp [prop_a_lookup_changes_no_data, CStyle.CCond.isTrue, h]
  · have ok := state_ok (division := division) (limit := limit) h
    have : has_for (after_lookup (after_calls division limit calls) key) other = has_for (after_calls division limit calls) other :=
      (use_data limit.toNat key other _ ok.home ok.ledger).2
    simp [prop_a_lookup_changes_no_data, CStyle.CCond.isTrue, h, this, is_same_data]

#property prop_a_lookup_gives_the_newest_group by
  intro division limit calls key
  cases h : can_be_counted calls
  · simp [prop_a_lookup_gives_the_newest_group, CStyle.CCond.isTrue, h]
  · have ok := state_ok (division := division) (limit := limit) h
    have : lookup_gives_newest_group (after_calls division limit calls) key = true :=
      beq_iff_eq.mpr (use_run limit.toNat key _ ok.home ok.ledger).group
    simp [prop_a_lookup_gives_the_newest_group, CStyle.CCond.isTrue, h, this]

#property prop_what_can_fit_is_not_refused by
  intro division limit calls key data
  cases h : can_be_counted calls
  · simp [prop_what_can_fit_is_not_refused, CStyle.CCond.isTrue, h]
  cases hf : can_fit data limit
  · simp [prop_what_can_fit_is_not_refused, CStyle.CCond.isTrue, h, hf]
  have ok := state_ok (division := division) (limit := limit) h
  have : says_stored (after_calls division limit calls) key data = true :=
    (put_run _ key data (fits_iff.mp hf) _ ok.home ok.ledger ok.within).ok
  simp [prop_what_can_fit_is_not_refused, CStyle.CCond.isTrue, h, hf, this]

#property prop_what_can_fit_is_there_once_stored by
  intro division limit calls key data
  cases h : can_be_counted calls
  · simp [prop_what_can_fit_is_there_once_stored, CStyle.CCond.isTrue, h]
  cases hf : can_fit data limit
  · simp [prop_what_can_fit_is_there_once_stored, CStyle.CCond.isTrue, h, hf]
  have ok := state_ok (division := division) (limit := limit) h
  have : has_for (after_storing (after_calls division limit calls) key data) key = some data :=
    (put_data _ key key data (fits_iff.mp hf) _ ok.home ok.ledger ok.within).1
  simp [prop_what_can_fit_is_there_once_stored, CStyle.CCond.isTrue, h, hf, this, is_data]

#property prop_storing_leaves_or_evicts_others by
  intro division limit calls key data other
  cases h : can_be_counted calls
  · simp [prop_storing_leaves_or_evicts_others, CStyle.CCond.isTrue, h]
  cases hf : can_fit data limit
  · simp [prop_storing_leaves_or_evicts_others, CStyle.CCond.isTrue, h, hf]
  cases hk : index_key_equal key other
  · have ok := state_ok (division := division) (limit := limit) h
    have hne : other ≠ key := fun he => by
      subst he
      simp [index_key_equal_eq] at hk
    have : has_for (after_storing (after_calls division limit calls) key data) other = has_for (after_calls division limit calls) other ∨
        has_for (after_storing (after_calls division limit calls) key data) other = none :=
      (put_data _ key other data (fits_iff.mp hf) _ ok.home ok.ledger ok.within).2 hne
    rcases this with this | this <;>
      simp [prop_storing_leaves_or_evicts_others, CStyle.CCond.isTrue, h, hf, hk, this, is_nothing, is_same_data]
  · simp [prop_storing_leaves_or_evicts_others, CStyle.CCond.isTrue, h, hf, hk]

#property prop_what_cannot_fit_is_refused by
  intro division limit calls key data
  cases hf : can_fit data limit
  · simp [prop_what_cannot_fit_is_refused, CStyle.CCond.isTrue, hf, says_stored, stores_nothing hf]
  · simp [prop_what_cannot_fit_is_refused, CStyle.CCond.isTrue, hf]

#property prop_what_cannot_fit_changes_no_data by
  intro division limit calls key data other
  cases hf : can_fit data limit
  · have : after_storing (after_calls division limit calls) key data = after_calls division limit calls := by
      rw [after_storing, stores_nothing hf]
    simp [prop_what_cannot_fit_changes_no_data, CStyle.CCond.isTrue, hf, this, is_same_data]
  · simp [prop_what_cannot_fit_changes_no_data, CStyle.CCond.isTrue, hf]

#property prop_the_list_has_the_entries_that_are_found by
  intro entries key e
  suffices is_listed entries key e = is_found entries key e by simp [prop_the_list_has_the_entries_that_are_found, this]
  rw [Bool.eq_iff_iff]
  have same (x : Entry) : (x.data == e.data && x.group == e.group) = true ↔ x = e := by
    obtain ⟨d, g⟩ := x; obtain ⟨d', g'⟩ := e; simp
  have h := Entries.mem_toList_iff_getElem?_eq_some (es := entries) (k := key) (v := e)
  constructor
  · intro hl
    obtain ⟨x, hx, hp⟩ := List.any_eq_true.mp hl
    rw [Bool.and_assoc, Bool.and_eq_true, same, beq_iff_eq] at hp
    obtain ⟨k, v⟩ := x
    obtain ⟨rfl, rfl⟩ : k = key ∧ v = e := hp
    rw [is_found, h.mp hx, Option.any_some, same]
  · intro hf
    cases hc : entries[key]? with
    | none => simp [is_found, hc] at hf
    | some v =>
      rw [is_found, hc, Option.any_some, same] at hf
      refine List.any_eq_true.mpr ⟨(key, e), h.mpr (hc.trans (congrArg some hf)), by simp⟩

#property prop_the_list_has_each_key_once by
  intro entries i j
  by_cases hij : i = j
  · simp [prop_the_list_has_each_key_once, CStyle.CCond.isTrue, hij]
  suffices have_same_key entries i j = false by simp [prop_the_list_has_each_key_once, CStyle.CCond.isTrue, this]
  rw [have_same_key]
  split
  · next a b ha hb =>
    obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp ha
    obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hb
    have h := List.pairwise_iff_getElem.mp (Entries.distinct_keys_toList (es := entries))
    rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
    · exact h i j hi hj hlt
    · rw [Bool.beq_comm]; exact h j i hj hi hlt
  · rfl
