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
import impl.proofs.spec.claims.Waiting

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

/-- A machine that some action has is still that action's after an event that neither ends the action nor takes the machine away. -/
theorem has_still {s : machines_state} (hs : Sound s) {n : Node} {id : Nat} (hn : n ∈ s.nodes) (his : n.gang = some id)
    (e : machines_event) (undone : is_done_in [e] (some id) = false) (stays : Waiting.goes_in [e] n.name = false) :
    n ∈ (s.then e).nodes := by
  cases e with
  | join name location gang =>
    rcases join_cases s name location gang with e | e <;> rw [e]
    · exact hn
    · exact List.mem_append_left _ hn
  | lose name now =>
    have ne : name ≠ n.name := by simpa [Waiting.goes_in] using stays
    simp only [State.then, State.lose]
    split
    · exact hn
    · exact List.mem_filter.mpr ⟨hn, by simpa using ne.symm⟩
  | remove name =>
    have ne : name ≠ n.name := by simpa [Waiting.goes_in] using stays
    rw [State.then, (remove_same s name).2.2.1]
    exact List.mem_filter.mpr ⟨hn, by simpa using ne.symm⟩
  | expire now grace => exact hn
  | arrive count within => rw [State.then, arrive_nodes]; exact hn
  | grant =>
    have g := grant_right s hs.few hs.unlike
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hn
    have hl : i < s.grant.2.nodes.length := by
      have := (List.getElem?_eq_some_iff.mp hi).1
      have e := congrArg List.length g.names
      simp only [List.length_map] at e; omega
    have := g.kept i n _ hi (List.getElem?_eq_getElem hl) (by simp [his])
    exact this ▸ List.getElem_mem hl
  | release other =>
    have ne : other ≠ id := by simpa [is_done_in] using undone
    exact List.mem_map.mpr ⟨n, hn, by simp [his, ne.symm]⟩
  | fresh => exact hn

#property prop_an_action_has_its_machine_until_it_is_done_after_any_history by
  intro h name location whose later
  have key (s : machines_state) (hs : Sound s) (his : Waiting.is_there_as s name location whose = true) (some_ : is_somebodys whose = true)
      (undone : is_done_in later whose = false) (stays : Waiting.goes_in later name = false) :
      Waiting.is_there_as (Waiting.after_events s later) name location whose = true := by
    obtain ⟨id, rfl⟩ := Option.isSome_iff_exists.mp some_
    induction later generalizing s with
    | nil => exact his
    | cons e later ih =>
      have u : is_done_in [e] (some id) = false ∧ is_done_in later (some id) = false := by
        simpa only [is_done_in, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff] using undone
      have g : Waiting.goes_in [e] name = false ∧ Waiting.goes_in later name = false := by
        simpa only [Waiting.goes_in, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff] using stays
      refine ih (s.then e) (hs.then e) g.2 ?_ u.2
      obtain ⟨n, hn, e1⟩ := List.any_eq_true.mp his
      have e2 : (n.name = name ∧ n.location = location) ∧ n.gang = some id := by simpa using e1
      exact List.any_eq_true.mpr ⟨n, has_still hs hn e2.2 e u.1 (e2.1.1 ▸ g.1), e1⟩
  simp only [prop_an_action_has_its_machine_until_it_is_done_after_any_history]
  have key := key (Waiting.after_history h) (after_sound h)
  cases h1 : Waiting.is_there_as (Waiting.after_history h) name location whose <;> cases h2 : is_somebodys whose <;>
    cases h3 : is_done_in later whose <;> cases h4 : Waiting.goes_in later name <;> simp_all [CStyle.CCond.isTrue]

/-- The places that an action asks for, in the words of the property. -/
theorem asked_for_iff (s : machines_state) (within : place_type) (p : place_said) :
    p ∈ places_asked_for s within ↔ Asked (s.nodes.map (·.location)) within p := by
  cases within with
  | none => simp [places_asked_for, Asked]
  | some t =>
    simp only [places_asked_for, Asked, List.mem_flatMap, List.mem_filter, List.mem_map, List.mem_range, mem_places_iff_prefix,
      type_of_place, type_of_name, beq_iff_eq]
    constructor
    · rintro ⟨n, hn, ⟨i, hi, rfl⟩, ht⟩
      refine ⟨⟨fun e => ?_, _, ⟨n, hn, rfl⟩, List.take_prefix _ _⟩, ht⟩
      have := congrArg List.length e
      simp only [List.length_take, List.length_nil] at this; omega
    · rintro ⟨⟨ne, _, ⟨n, hn, rfl⟩, pre⟩, ht⟩
      have h1 := pre.length_le
      have h2 := List.length_pos_iff.mpr ne
      exact ⟨n, hn, ⟨p.length - 1, by omega, by rw [Nat.sub_add_cancel h2]; exact (List.prefix_iff_eq_take.mp pre).symm⟩, ht⟩

theorem free_in_iff (s : machines_state) (p : place_said) (name : machine_name) :
    name ∈ free_machines_in s p ↔ ∃ n ∈ s.nodes, n.name = name ∧ n.gang.isNone = true ∧ p <+: n.location := by
  simp only [free_machines_in, says_place, List.mem_map, List.mem_filter, Bool.and_eq_true, List.isPrefixOf_iff_prefix]
  exact ⟨fun ⟨n, ⟨a, b⟩, c⟩ => ⟨n, a, c, b⟩, fun ⟨n, a, c, b⟩ => ⟨n, ⟨a, b⟩, c⟩⟩

/-- An action that comes when nobody waits is given what is found for it among the machines that are nobody's. -/
theorem given_is_found (h : machines_history) (count : UInt32) (within : place_type) (alone : (Nodes.after h).waiting = []) :
    given_to_next (Nodes.after h) count within = ((find (Nodes.after h).nodes (·.gang.isNone)
      { id := (Nodes.after h).next, count := count.toNat, within }).getD []) := by
  cases hf : find (Nodes.after h).nodes (·.gang.isNone) { id := (Nodes.after h).next, count := count.toNat, within } with
  | some names =>
    have may : (Nodes.after h).mayWait count.toNat within = true := by
      rw [State.mayWait, State.couldSoon, Bool.and_eq_true, alone]
      exact ⟨found_with_gone h _ _ (List.Sublist.refl _) (by rw [hf]; rfl), by decide⟩
    simp [given_to_next, State.arrive, may, State.grant, alone, grantAll, hf]
  | none =>
    by_cases may : (Nodes.after h).mayWait count.toNat within = true
    · simp only [given_to_next, State.arrive, may, if_true, State.grant, alone, List.nil_append, grantAll, hf]
      split <;> rfl
    · simp [given_to_next, State.arrive, may, State.grant, alone, grantAll]

#property prop_an_action_is_given_machines_if_enough_are_free_after_any_history by
  intro h count within
  have few := (after_sound h).few
  have unlike := (after_sound h).unlike
  have shallow := (after_shallow h).nodes
  have key (alone : (Nodes.after h).waiting = []) :
      if has_enough_free (Nodes.after h) count within = true then is_given_what_it_asks_for (Nodes.after h) count within = true
      else is_given_none (Nodes.after h) count within = true := by
    simp only [is_given_what_it_asks_for, is_given_none, given_is_found h count within alone]
    cases hf : find (Nodes.after h).nodes (·.gang.isNone) { id := (Nodes.after h).next, count := count.toNat, within } with
    | none =>
      by_cases enough : has_enough_free (Nodes.after h) count within = true
      · obtain ⟨p, hp, he⟩ := List.any_eq_true.mp enough
        by_cases h0 : count.toNat = 0
        · rw [if_pos enough]
          simp only [Option.getD_none, Bool.and_eq_true]
          exact ⟨⟨by simp [h0], by simp⟩, List.any_eq_true.mpr ⟨p, hp, rfl⟩⟩
        · have := find_if_enough few shallow (g := { id := (Nodes.after h).next, count := count.toNat, within })
            (free := (·.gang.isNone)) h0 ((asked_for_iff _ _ _).mp hp)
            (by simpa [free_machines_in, says_place, List.countP_eq_length_filter] using he)
          rw [hf] at this; cases this
      · rw [if_neg enough]; rfl
    | some names =>
      obtain ⟨p, hp, all⟩ := find_in_place few shallow hf
      have hp := (asked_for_iff _ _ _).mpr hp
      have sub : ∀ name ∈ names, name ∈ free_machines_in (Nodes.after h) p := fun name hn => (free_in_iff _ _ _).mpr (all name hn)
      have once := find_nodup unlike hf
      have many := find_count (Nat.lt_of_le_of_lt few few_enough) hf
      have enough : has_enough_free (Nodes.after h) count within = true :=
        List.any_eq_true.mpr ⟨p, hp, decide_eq_true (Nat.le_trans (Nat.le_of_eq many.symm) (once.length_le_of_subset sub))⟩
      rw [if_pos enough]
      simp only [Option.getD_some, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      exact ⟨⟨many, once⟩, List.any_eq_true.mpr ⟨p, hp, List.all_eq_true.mpr fun name hn => List.contains_iff_mem.mpr (sub name hn)⟩⟩
  simp only [prop_an_action_is_given_machines_if_enough_are_free_after_any_history, Waiting.after_history, Waiting.has_nobody_waiting]
  by_cases alone : (Nodes.after h).waiting = []
  · have key := key alone
    split at key <;> next e => simp [CStyle.CCond.isTrue, alone, e, key]
  · simp [CStyle.CCond.isTrue, alone]

/-! ## Example -/

#witness witness_the_example_of_machines_is_in_its_places
