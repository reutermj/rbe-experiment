module

public import spec.claims.Machines
public import impl.proofs.Nodes
import all spec.claims.Machines
import all spec.claims.Platform
import all spec.claims.Affinity
import all spec.claims.Waiting
import all impl.Nodes
import all spec.claims.Nodes.History
import impl.proofs.Placement.Model

/-! Proves the properties of `spec.claims.Machines`. The build checks these proofs: review the properties. -/

open CStyle.Ext.Api Nodes Machines

public section

/-! ## Places -/

/-- Characters that do not end in a digit are all there once the digits at their end are dropped. -/
theorem digits_dropped_same (l : List Char) (h : l.getLast?.any Char.isDigit = false) :
    (l.reverse.dropWhile Char.isDigit).reverse = l := by
  rw [← List.head?_reverse] at h
  cases hr : l.reverse with
  | nil => simpa using hr.symm
  | cons a t =>
    rw [hr] at h
    have ha : a.isDigit = false := by simpa using h
    rw [List.dropWhile_cons, ha, ← hr]
    simp

#property prop_the_type_of_a_place_is_its_name_without_the_digits_at_its_end by
  intro name c
  have h1 : Platform.ends_in_digit name = false → type_of_name name = name := by
    intro h
    simp only [type_of_name, typeOf]
    rw [digits_dropped_same _ h, String.ofList_toList]
  have h2 : c.isDigit = true → type_of_name (with_at_its_end name c) = type_of_name name := by
    intro h
    simp [type_of_name, typeOf, with_at_its_end, String.toList_push, h]
  simp only [prop_the_type_of_a_place_is_its_name_without_the_digits_at_its_end, Affinity.is_same_text, is_digit]
  cases he : Platform.ends_in_digit name <;> by_cases hc : c.isDigit = true <;> simp_all [CStyle.CCond.isTrue]

#witness witness_an_ultra2_is_an_ultra

theorem group_of_a_place_iff (said : List (List String)) (g : UInt32) :
    is_group_of_place said g = true ↔ ∃ k, g.toNat = k + 1 ∧ k < (places said).length := by
  simp only [is_group_of_place, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun h => ⟨g.toNat - 1, by omega, by omega⟩, fun ⟨k, h1, h2⟩ => by omega⟩

theorem place_with_number_eq {said : List (List String)} {g : UInt32} {k : Nat} (hg : g.toNat = k + 1) (hk : k < (places said).length) :
    place_with_number said g = (places said)[k] := by
  simp [place_with_number, hg, hk]

#property prop_the_places_are_those_that_machines_say by
  intro said p
  have h1 : is_among_places said p = is_said_by_machine said p := by
    rw [Bool.eq_iff_iff]
    simp only [is_among_places, is_said_by_machine, says_place, List.contains_iff_mem, mem_places_iff_prefix, Bool.and_eq_true,
      Bool.not_eq_true', List.isEmpty_eq_false_iff, List.any_eq_true, List.isPrefixOf_iff_prefix, ne_eq]
  simp [prop_the_places_are_those_that_machines_say, h1]

#property prop_each_place_has_one_group by
  intro said g h
  have h2 : is_group_of_place said g = true → is_group_of_place said h = true → g ≠ h →
      is_same_place (place_with_number said g) (place_with_number said h) = false := by
    intro hg hh hne
    obtain ⟨k, gk, hk⟩ := (group_of_a_place_iff said g).mp hg
    obtain ⟨j, hj, hj'⟩ := (group_of_a_place_iff said h).mp hh
    rw [place_with_number_eq gk hk, place_with_number_eq hj hj']
    simp only [is_same_place, beq_eq_false_iff_ne, ne_eq]
    have hn := List.pairwise_iff_getElem.mp (places_nodup said)
    have hkj : k ≠ j := fun e => hne (UInt32.toNat_inj.mp (by omega))
    rcases Nat.lt_or_gt_of_ne hkj with lt | gt
    · exact hn k j hk hj' lt
    · exact fun e => hn j k hj' hk gt e.symm
  simp only [prop_each_place_has_one_group]
  by_cases hg : is_group_of_place said g = true <;> by_cases hh : is_group_of_place said h = true <;> by_cases hne : g = h <;>
    simp_all [CStyle.CCond.isTrue]

/-! ## The machines as devices -/

theorem machines_counted_iff (said : List (List String)) :
    can_be_counted said = true ↔ said.length + (said.map (·.length)).sum + 1 < 4294967296 := by
  simp [can_be_counted, UInt32.size]

/-- The group of a place is one of the shape, and the other way round, if they can be counted. -/
theorem machines_group_lt {said : List (List String)} (hb : can_be_counted said = true) (g : UInt32) :
    g < (machines_shape said).n_groups ↔ g.toNat < (places said).length + 1 := by
  have hb := (machines_counted_iff said).mp hb
  have hP := places_length said
  rw [UInt32.lt_iff_toNat_lt, machines_shape, shape_groups]
  simp only [Nat.toUInt32, UInt32.toNat_ofNat']
  rw [Nat.mod_eq_of_lt (by omega)]

theorem machines_device_lt {said : List (List String)} (hb : can_be_counted said = true) (d : UInt32) :
    d < (machines_shape said).n_devices ↔ d.toNat < said.length := by
  have hb := (machines_counted_iff said).mp hb
  rw [UInt32.lt_iff_toNat_lt, machines_shape, shape_devices said (by simp only [UInt32.size]; omega)]

#property prop_machines_are_a_valid_shape by
  intro said
  simp only [prop_machines_are_a_valid_shape]
  by_cases hb : can_be_counted said = false
  · simp [CStyle.CCond.isTrue, hb]
  replace hb : can_be_counted said = true := by simpa using hb
  have hc := (machines_counted_iff said).mp hb
  have hs : UInt32.size = 4294967296 := rfl
  have f0 : shape_valid (machines_shape said) = true := shape_valid_nodes said (by omega) (by omega)
  have f1 : (machines_shape said).n_groups = 1 + Platform.as_number (places_there said) := by
    simp [machines_shape, shape_groups, Platform.as_number, places_there, Nat.toUInt32, UInt32.ofNat_add, UInt32.add_comm]
  have f2 : (machines_shape said).n_devices = Platform.as_number (machines_said said) := by
    simp [machines_shape, shapeOf, Platform.as_number, machines_said]
  simp [CStyle.CCond.isTrue, hb, f0, f1, f2]

#property prop_a_machine_is_in_the_groups_of_the_places_that_it_says by
  intro said g d
  simp only [prop_a_machine_is_in_the_groups_of_the_places_that_it_says]
  by_cases hb : can_be_counted said = false
  · simp [CStyle.CCond.isTrue, hb]
  replace hb : can_be_counted said = true := by simpa using hb
  have hc := (machines_counted_iff said).mp hb
  have hs : UInt32.size = 4294967296 := rfl
  by_cases hd : d ≥ (machines_shape said).n_devices
  · simp [CStyle.CCond.isTrue, hb, hd]
  have hd' : d.toNat < said.length := (machines_device_lt hb d).mp (by simpa using hd)
  obtain ⟨all, each⟩ := in_place_iff said (by omega) (by omega) hd'
  have ed : d.toNat.toUInt32 = d := by simp [Nat.toUInt32]
  have all : in_group (machines_shape said) d 0 = true := ed ▸ all
  by_cases hg : is_group_of_place said g = false
  · simp [CStyle.CCond.isTrue, hb, hd, all, hg]
  replace hg : is_group_of_place said g = true := by simpa using hg
  obtain ⟨k, gk, hk⟩ := (group_of_a_place_iff said g).mp hg
  have eg : (k + 1).toUInt32 = g := by rw [← gk]; simp [Nat.toUInt32]
  have f3 : in_group (machines_shape said) d g = says_place (location_of_machine said d) (place_with_number said g) := by
    rw [Bool.eq_iff_iff, place_with_number_eq gk hk, ← eg, ← ed]
    simp only [machines_shape, each k hk, says_place, location_of_machine, List.isPrefixOf_iff_prefix]
    simp [Nat.toUInt32, hd']
  simp [CStyle.CCond.isTrue, hb, hd, hg, f3, all]

/-- The number of the type of the group of a place. -/
theorem type_of_place_group {said : List (List String)} {g : UInt32} (hg : is_group_of_place said g = true) :
    (machines_shape said).types[g.toNat]! = numberOf (types (places said)) (type_of_place (place_with_number said g)) ∧
      type_of_place (place_with_number said g) ∈ types (places said) := by
  obtain ⟨k, gk, hk⟩ := (group_of_a_place_iff said g).mp hg
  rw [gk, machines_shape, shape_type hk, place_with_number_eq gk hk]
  exact ⟨rfl, type_mem (List.getElem_mem hk) (mem_places_iff_prefix.mp (List.getElem_mem hk)).1⟩

/-- The types are not too many for a number, if the machines can be counted. -/
theorem machines_types_fit {said : List (List String)} (hb : can_be_counted said = true) :
    (types (places said)).length + 1 < UInt32.size := by
  have hb := (machines_counted_iff said).mp hb
  have hP := places_length said
  have hT := types_length (places said)
  simp only [UInt32.size]
  omega

#property prop_places_have_one_number_if_they_are_of_one_type by
  intro said g h
  simp only [prop_places_have_one_number_if_they_are_of_one_type]
  by_cases hb : can_be_counted said = false
  · simp [CStyle.CCond.isTrue, hb]
  replace hb : can_be_counted said = true := by simpa using hb
  by_cases hg : is_group_of_place said g = false
  · simp [CStyle.CCond.isTrue, hb, hg]
  replace hg : is_group_of_place said g = true := by simpa using hg
  by_cases hh : is_group_of_place said h = false
  · simp [CStyle.CCond.isTrue, hb, hg, hh]
  replace hh : is_group_of_place said h = true := by simpa using hh
  obtain ⟨tg, mg⟩ := type_of_place_group hg
  obtain ⟨th, -⟩ := type_of_place_group hh
  have f1 : (machines_shape said).types[g.toNat]! ≠ WHOLE_WORKER := tg ▸ numberOf_ne_whole _ _ (machines_types_fit hb)
  have f2 : ((machines_shape said).types[g.toNat]! = (machines_shape said).types[h.toNat]!) ↔
      type_of_place (place_with_number said g) = type_of_place (place_with_number said h) := by
    rw [tg, th]
    exact numberOf_inj mg (machines_types_fit hb)
  have f3 : ((machines_shape said).types[g.toNat]! == (machines_shape said).types[h.toNat]!) =
      decide (type_of_place (place_with_number said g) = type_of_place (place_with_number said h)) := by
    rw [Bool.eq_iff_iff]; simp [f2]
  simp [CStyle.CCond.isTrue, CStyle.CIndex.toNat, hb, hg, hh, f1, f3, Affinity.is_same_text]

/-! ## What an action asks of them -/

#property prop_a_request_for_machines_asks_for_as_many_as_told by
  intro said count within d
  simp only [prop_a_request_for_machines_asks_for_as_many_as_told]
  by_cases hb : can_be_counted said = false
  · simp [CStyle.CCond.isTrue, hb]
  replace hb : can_be_counted said = true := by simpa using hb
  have r1 : (machines_request said count within).within = WHOLE_WORKER ∧ (machines_request said count within).n_parts = 1 := by
    simp [machines_request, requestOf]
  have r2 : (machines_request said count within).parts[0]!.n_demands = 1 ∧
      (machines_request said count within).parts[0]!.demands[0]!.count = count ∧
      (machines_request said count within).parts[0]!.demands[0]!.kind = 1 := by
    simp [machines_request, requestOf, Nat.toUInt32]
  have r3 : d < (machines_shape said).n_devices → (machines_shape said).kinds[d.toNat]! = 1 := fun dn =>
    shape_kind ((machines_device_lt hb d).mp dn)
  simp only [CStyle.CCond.isTrue, CStyle.CIndex.toNat]
  have kind : (machines_shape said).kinds[d.toNat]! = 1 ∨ ¬d < (machines_shape said).n_devices := by
    by_cases hd : d < (machines_shape said).n_devices
    · exact .inl (r3 hd)
    · exact .inr hd
  rcases kind with kind | kind <;> simp_all

#property prop_a_request_for_machines_asks_for_a_place_of_the_type_told by
  intro said count within g
  simp only [prop_a_request_for_machines_asks_for_a_place_of_the_type_told]
  by_cases hb : can_be_counted said = false
  · simp [CStyle.CCond.isTrue, hb]
  replace hb : can_be_counted said = true := by simpa using hb
  have r4 : within = none → (machines_request said count within).parts[0]!.type = WHOLE_WORKER := by
    rintro rfl; simp [machines_request, requestOf]
  have r5 : ∀ t, within = some t → (machines_request said count within).parts[0]!.type = numberOf (types (places said)) t := by
    rintro t rfl; simp [machines_request, requestOf]
  simp only [CStyle.CCond.isTrue, CStyle.CIndex.toNat]
  cases within with
  | none => simp [hb, r4 rfl, says_no_type]
  | some t =>
    have ht := r5 t rfl
    have n0 := numberOf_ne_whole (types (places said)) t (machines_types_fit hb)
    by_cases hg : is_group_of_place said g = false
    · simp [hb, ht, n0, says_no_type, hg]
    replace hg : is_group_of_place said g = true := by simpa using hg
    obtain ⟨tg, mg⟩ := type_of_place_group hg
    have e : (numberOf (types (places said)) t == (machines_shape said).types[g.toNat]!) =
        says_type (some t) (type_of_place (place_with_number said g)) := by
      rw [Bool.eq_iff_iff, tg]
      simp only [says_type, beq_iff_eq, Option.some.injEq]
      exact eq_comm.trans ((numberOf_inj mg (machines_types_fit hb)).trans eq_comm)
    simp [hb, ht, n0, says_no_type, hg, e]

/-! ## After any history -/

#property prop_machines_can_be_counted_after_any_history by
  intro h
  have few := (after_sound h).few
  have shallow := after_shallow h
  have h400 : maxNodes = 400 := rfl
  have h8 : maxDepth = 8 := rfl
  have sum : ∀ l : List Node, (∀ n ∈ l, n.location.length ≤ 8) → ((l.map (·.location)).map (·.length)).sum ≤ l.length * 8 := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons a l ih =>
      intro hl
      have h1 := hl a (.head _)
      have h2 := ih fun n hn => hl n (.tail _ hn)
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      omega
  have deep := sum ((Nodes.after h).nodes ++ (Nodes.after h).gone.map (·.1)) fun n hn => by
    rcases List.mem_append.mp hn with hn | hn
    · exact h8 ▸ shallow.nodes n hn
    · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hn
      exact h8 ▸ shallow.gone m hm
  have gone := shallow.fewGone
  have counted : can_be_counted (locations_after h) = true := by
    rw [machines_counted_iff]
    simp only [locations_after, List.length_map, List.length_append] at deep ⊢
    omega
  simp [prop_machines_can_be_counted_after_any_history, CStyle.CCond.isTrue, counted]

/-! ## Example -/

#witness witness_the_example_of_machines_is_in_its_places
