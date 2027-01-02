module

public import spec.claims.Shared
public import impl.proofs.Shared
import all spec.claims.Shared

/-! Proves the properties of `spec.claims.Shared`. The build checks these proofs: review the properties. -/

open CStyle.Ext.Api Shared

public section

theorem is_kept_iff {made : changes} {file : kept_file} : is_kept made file = true ↔ (after made).Keeps file := by
  simp [is_kept, files_kept, State.Keeps]

theorem after_and_then (made : changes) (next : change) : after (and_then made next) = (next.run (after made)).2 := by
  simp [after, and_then]

theorem gives_iff {made : changes} {digest : Digest} {executable : Bool} {file : kept_file} :
    gives made digest executable file = true ↔ ((after made).use digest executable).1.1 = some file := by
  simp [gives]

theorem total_eq (g : Generation) : (g.all.map (·.size)).sum = g.total := by
  simp [Generation.all, Generation.total, sizes, Function.comp_def]

#property prop_kept_files_take_at_most_8_gib by
  intro made
  have h := (within_the_limits made).1
  have : take_at_most made 8589934592 = true := by
    simp only [take_at_most, files_kept, List.map_append, List.sum_append, total_eq, decide_eq_true_eq]
    exact h
  simpa [prop_kept_files_take_at_most_8_gib, CStyle.CCond.isTrue] using this

#property prop_at_most_200000_files_are_kept by
  intro made
  have h := (within_the_limits made).2
  have : are_at_most made 200000 = true := by
    simp only [are_at_most, files_kept, List.length_append, Generation.all, List.length_map, Std.TreeMap.length_toList, decide_eq_true_eq]
    exact h
  simpa [prop_at_most_200000_files_are_kept, CStyle.CCond.isTrue] using this

#property prop_a_file_that_is_not_kept_any_more_is_to_be_removed by
  intro made next file
  simp only [prop_a_file_that_is_not_kept_any_more_is_to_be_removed]
  by_cases hk : (after made).Keeps file ∨ adds next file = true
  · have hk' : next = .add file ∨ (after made).Keeps file := by
      rcases hk with hk | hk
      · exact .inr hk
      · cases next <;> simp_all [adds]
    have h := loses_none (after made) next file hk'
    rw [← after_and_then] at h
    have h : is_kept (and_then made next) file = true ∨ says_to_remove made next file = true :=
      h.imp is_kept_iff.mpr (by simp [says_to_remove])
    rcases h with h | h <;> simp [CStyle.CCond.isTrue, h]
  · rw [not_or, ← is_kept_iff] at hk
    simp [CStyle.CCond.isTrue, hk.1, hk.2]

#property prop_a_file_that_an_action_gets_was_kept by
  intro made digest executable file
  by_cases h : gives made digest executable file = true
  · simp [prop_a_file_that_an_action_gets_was_kept, CStyle.CCond.isTrue, is_kept_iff.mpr (use_gives_kept (gives_iff.mp h))]
  · simp [prop_a_file_that_an_action_gets_was_kept, CStyle.CCond.isTrue, h]

#property prop_a_file_that_an_action_gets_has_its_digest by
  intro made digest executable file
  by_cases h : gives made digest executable file = true
  · simp [prop_a_file_that_an_action_gets_has_its_digest, CStyle.CCond.isTrue, has_digest, (use_gives (gives_iff.mp h)).1]
  · simp [prop_a_file_that_an_action_gets_has_its_digest, CStyle.CCond.isTrue, h]

#property prop_a_file_that_an_action_gets_can_be_executed_if_asked_for by
  intro made digest executable file
  by_cases h : gives made digest executable file = true
  · simp [prop_a_file_that_an_action_gets_can_be_executed_if_asked_for, CStyle.CCond.isTrue, can_be_executed,
      (use_gives (gives_iff.mp h)).2]
  · simp [prop_a_file_that_an_action_gets_can_be_executed_if_asked_for, CStyle.CCond.isTrue, h]

#property prop_kept_files_that_are_not_too_much_take_no_more_than_is_free by
  intro young old free
  have key (h : are_too_much young old free = false) : take_no_more_than_is_free young old free = true := by
    simp only [are_too_much, isTooMuch, Bool.or_eq_false_iff, decide_eq_false_iff_not] at h
    simp only [take_no_more_than_is_free, decide_eq_true_eq]
    omega
  cases h : are_too_much young old free <;> simp_all [prop_kept_files_that_are_not_too_much_take_no_more_than_is_free]

#property prop_kept_files_are_too_much_only_if_they_take_more_than_a_quarter by
  intro young old free
  have key (h : are_too_much young old free = true) : take_more_than_a_quarter young old free = true := by
    simp only [are_too_much, isTooMuch, Bool.or_eq_true, decide_eq_true_eq] at h
    simp only [take_more_than_a_quarter, decide_eq_true_eq]
    omega
  cases h : are_too_much young old free <;> simp_all [prop_kept_files_are_too_much_only_if_they_take_more_than_a_quarter]

#witness witness_files_are_kept
