module

public import spec.claims.Devices
public import impl.proofs.Placement.Model
import all spec.claims.Devices

/-! Proves the properties of `spec.claims.Devices`. The build checks these proofs: review the properties. -/

open CStyle.Ext.Api Devices

public section

theorem are_found_iff {answer : devices_found} {given : devices_for_parts} : are_found answer given = true ↔ answer = some given := by
  simp [are_found]

#property prop_devices_that_are_found_do by
  intro shape free request given
  by_cases h : are_found (found shape free request) given = true
  · simp [prop_devices_that_are_found_do, CStyle.CCond.isTrue, Placement.place_gives _ _ _ _ (are_found_iff.mp h)]
  · simp [prop_devices_that_are_found_do, CStyle.CCond.isTrue, h]

#property prop_devices_that_are_found_are_of_the_worker by
  intro shape free request given
  by_cases h : are_found (found shape free request) given = true
  · simp [prop_devices_that_are_found_are_of_the_worker, CStyle.CCond.isTrue, has_one_for_each_device,
      Placement.place_size (are_found_iff.mp h)]
  · simp [prop_devices_that_are_found_are_of_the_worker, CStyle.CCond.isTrue, h]

#property prop_devices_are_found_if_any_do by
  intro shape free request given
  simp only [prop_devices_are_found_if_any_do]
  by_cases hs : shape_valid shape = true <;> by_cases hr : request_valid request = true <;>
    cases h : found shape free request <;> simp [CStyle.CCond.isTrue, finds_some, hs, hr]
  exact Placement.place_none hs hr h given

#property prop_one_part_breaks_up_no_group_if_it_can_do_without by
  intro shape free request given other
  simp only [prop_one_part_breaks_up_no_group_if_it_can_do_without]
  by_cases hs : shape_valid shape = true <;> by_cases hr : request_valid request = true <;> by_cases h1 : request.n_parts = 1 <;>
    by_cases h : are_found (found shape free request) given = true <;>
    by_cases ho : Placement.is_good shape free request other = true <;>
    by_cases hw : Placement.breaks_no_group shape free other = true <;> simp [CStyle.CCond.isTrue, hs, hr, h1, h, ho, hw]
  exact Placement.place_breaks_none hs hr h1 (are_found_iff.mp h) ho hw

#witness witness_two_pairs_are_not_every_other_gpu
#witness witness_a_pair_and_two_single_gpus_are_not_in_one_pair
#witness witness_two_halves_are_no_pair
#witness witness_a_pair_is_two_gpus
#witness witness_a_gpu_of_a_broken_pair_breaks_up_no_group
#witness witness_a_gpu_of_a_whole_pair_breaks_up_its_groups
#witness witness_a_core_and_a_gpu_are_one_of_each
#witness witness_a_gpu_and_a_gpu_are_two
#witness witness_a_part_asks_for_something
