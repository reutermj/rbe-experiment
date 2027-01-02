module

public import spec.claims.Platform
public import impl.proofs.Platform
import all spec.claims.Platform
import all spec.claims.Affinity
import all spec.claims.Platform.Layout
import all impl.Platform
import all impl.proofs.Platform
import impl.proofs.Placement.Model
import impl.proofs.spec.claims.Affinity

/-! Proves the properties of `spec.claims.Platform`. The build checks these proofs: review the properties. -/

open CStyle.Ext.Api Platform
open Affinity (most_properties most_property_bytes)

public section

#property prop_names_and_texts_have_limits by decide

/-! ## Words -/

theorem words_of_eq (t : text) (most : UInt64) :
    words_of t most = if t.utf8ByteSize > most.toNat then none else scanned [] t.toList := tokens_eq _ _

theorem of_a_name_eq : is_name_character = isWordChar := by rfl
theorem sign_eq : is_sign = isSign := by rfl

theorem with_between_toList (a : text) (c : Char) (b : text) : (with_between a c b).toList = a.toList ++ c :: b.toList := by
  simp [with_between, String.toList_append]

theorem with_between_bytes (a : text) (c : Char) (b : text) :
    a.utf8ByteSize ≤ (with_between a c b).utf8ByteSize ∧ b.utf8ByteSize ≤ (with_between a c b).utf8ByteSize := by
  simp only [with_between, String.utf8ByteSize_append]
  omega

#property prop_a_text_that_is_too_long_is_refused by
  intro t most
  by_cases h : t.utf8ByteSize > most.toNat <;>
    simp [prop_a_text_that_is_too_long_is_refused, CStyle.CCond.isTrue, has_more_bytes_than, are_refused, words_of_eq, h]

#property prop_a_name_is_one_word by
  intro t most
  simp only [prop_a_name_is_one_word]
  by_cases h1 : t.utf8ByteSize > most.toNat
  · simp [CStyle.CCond.isTrue, has_more_bytes_than, h1]
  by_cases h2 : ¬ is_name t = true
  · simp [CStyle.CCond.isTrue, h2]
  have h2 := Classical.not_not.mp h2
  have hn := scanned_name t.toList [] (by simpa [is_name, of_a_name_eq] using h2)
  have hw : words_of t most = if t.length > maxName then none else some (wordOf t.toList.reverse) := by
    rw [words_of_eq, if_neg h1, hn]; simp [String.length_toList]
  by_cases h3 : t.length = 0
  · have : t.toList = [] := List.length_eq_zero_iff.mp (by simpa using h3)
    simp [CStyle.CCond.isTrue, has_more_bytes_than, h1, h2, has_no_character, h3, hw, maxName, this, wordOf, are_same_words, no_words]
  by_cases h4 : t.length > maxName
  · have : t.length > 100 := h4
    simp [CStyle.CCond.isTrue, has_more_bytes_than, h1, h2, has_no_character, h3, hw, h4, has_more_characters_than, most_of_name,
      are_refused, maxName, this]
  · have h5 : ¬ t.length > 100 := h4
    have h6 : t.toList ≠ [] := fun e => h3 (by simpa using congrArg List.length e)
    simp [CStyle.CCond.isTrue, has_more_bytes_than, h1, h2, has_no_character, h3, hw, h4, has_more_characters_than, most_of_name,
      maxName, h5, wordOf, h6, are_same_words, one_word, String.ofList_toList]

#property prop_signs_and_blanks_are_not_of_names by
  intro c
  simp only [prop_signs_and_blanks_are_not_of_names]
  by_cases hs : is_sign c = true
  · simp [CStyle.CCond.isTrue, hs, of_a_name_eq, sign_not_word (sign_eq ▸ hs)]
  · by_cases hb : is_blank c = true
    · simp [CStyle.CCond.isTrue, hs, hb, of_a_name_eq, blank_not_word hb]
    · simp [CStyle.CCond.isTrue, hs, hb]

#property prop_blanks_and_signs_are_between_words by
  intro a c b most
  simp only [prop_blanks_and_signs_are_between_words]
  by_cases h1 : (with_between a c b).utf8ByteSize > most.toNat
  · simp [CStyle.CCond.isTrue, has_more_bytes_than, h1]
  by_cases hc : ¬ (is_sign c = true ∨ is_blank c = true)
  · have := not_or.mp hc
    simp [CStyle.CCond.isTrue, this.1, this.2]
  have hc := Classical.not_not.mp hc
  have hb := with_between_bytes a c b
  have hw : isWordChar c = false := hc.elim (fun h => sign_not_word (sign_eq ▸ h)) blank_not_word
  have hs := scanned_split hw (hc.imp (fun h => sign_eq ▸ h) id) b.toList a.toList []
  have e : are_same_words (words_of (with_between a c b) most) (words_around (words_of a most) c (words_of b most)) = true := by
    rw [words_of_eq, words_of_eq, words_of_eq, if_neg h1, if_neg (by omega), if_neg (by omega), with_between_toList, hs]
    simp only [are_same_words, words_around, sign_eq]
    cases scanned [] a.toList <;> cases scanned [] b.toList <;> simp
  rcases hc with hc | hc <;> simp [CStyle.CCond.isTrue, has_more_bytes_than, h1, hc, e]

#property prop_a_text_with_another_character_is_refused by
  intro a c b most
  simp only [prop_a_text_with_another_character_is_refused]
  by_cases h : is_name_character c = true ∨ is_blank c = true ∨ is_sign c = true
  · rcases h with h | h | h <;> simp [CStyle.CCond.isTrue, h]
  · obtain ⟨h1, h2, h3⟩ : is_name_character c = false ∧ is_blank c = false ∧ is_sign c = false := by simpa using h
    have e : are_refused (words_of (with_between a c b) most) = true := by
      rw [words_of_eq, with_between_toList, scanned_other (of_a_name_eq ▸ h1) (sign_eq ▸ h3) h2]
      simp [are_refused]
    simp [CStyle.CCond.isTrue, h1, h2, h3, e]

/-! ## Numbers, and how many there are -/

#property prop_a_number_is_what_lean_takes_for_one by
  intro word
  simp [prop_a_number_is_what_lean_takes_for_one, is_same_number, number_of, number_for_lean, number_eq]


/-! ## The names of devices -/

theorem kinds_get (items : items_said) (d : Nat) : (laid items).kinds[d]? = ((laid items).devices[d]?).map (·.1) := by
  simp [Layout.kinds]

#property prop_a_device_is_named_by_its_kind_and_its_place by
  intro items d
  simp only [prop_a_device_is_named_by_its_kind_and_its_place]
  have h1 : is_same_count (names_given items) (devices_laid items) = true := by
    simp [is_same_count, names_given, devices_laid, deviceNames, namesOf_length, Layout.kinds]
  by_cases hd : d.toNat < (laid items).devices.length
  · obtain ⟨x, hx⟩ : ∃ x, (laid items).devices[d.toNat]? = some x := ⟨_, List.getElem?_eq_getElem hd⟩
    have h2 : name_of_device items d = numbered (kind_of_device items d) (devices_of_its_kind_before items d) := by
      simp [name_of_device, deviceNames, namesOf_get, kinds_get, hx, kind_of_device, numbered, devices_of_its_kind_before, nameOf_eq]
    simp [CStyle.CCond.isTrue, h1, is_device, hd, h2, Affinity.is_same_text]
  · simp [CStyle.CCond.isTrue, h1, is_device, hd]

/-- A text that does not end in a digit, and digits after it, are told apart. -/
theorem digits_apart {l1 l2 d1 d2 : List Char} (h : l1 ++ d1 = l2 ++ d2) (h1 : ∀ c ∈ d1, c.isDigit = true)
    (h2 : ∀ c ∈ d2, c.isDigit = true) (e1 : l1.getLast?.any Char.isDigit = false) (e2 : l2.getLast?.any Char.isDigit = false) :
    l1 = l2 ∧ d1 = d2 := by
  have tw : ∀ (l d : List Char), (∀ c ∈ d, c.isDigit = true) → l.getLast?.any Char.isDigit = false →
      (d.reverse ++ l.reverse).takeWhile Char.isDigit = d.reverse := by
    intro l d hd hl
    rw [List.takeWhile_append_of_pos (fun c hc => hd c (List.mem_reverse.mp hc))]
    have : l.reverse.takeWhile Char.isDigit = [] := by
      cases hr : l.reverse with
      | nil => rfl
      | cons a r =>
        have ha : l.getLast? = some a := by rw [← List.head?_reverse, hr]; rfl
        rw [ha] at hl
        have hl : a.isDigit = false := by simpa using hl
        simp [List.takeWhile, hl]
    rw [this, List.append_nil]
  have hr := congrArg (List.takeWhile Char.isDigit) (congrArg List.reverse h)
  rw [List.reverse_append, List.reverse_append, tw l1 d1 h1 e1, tw l2 d2 h2 e2] at hr
  obtain rfl := List.reverse_inj.mp hr
  exact ⟨List.append_cancel_right h, rfl⟩

/-- There are more of a kind before a later place than before the place of one of that kind. -/
theorem count_before {l : List String} {d e : Nat} {k : String} (hde : d < e) (hk : l[d]? = some k) :
    (l.take d).count k < (l.take e).count k := by
  obtain ⟨j, rfl⟩ : ∃ j, e = d + (j + 1) := ⟨e - d - 1, by omega⟩
  obtain ⟨hd, he⟩ := List.getElem?_eq_some_iff.mp hk
  have : k ∈ (l.drop d).take (j + 1) := by
    rw [List.drop_eq_getElem_cons hd, List.take_succ_cons, he]
    exact .head _
  have := List.count_pos_iff.mpr this
  rw [List.take_add, List.count_append]
  omega

theorem name_of_device_eq {items : items_said} {d : UInt32} {x : String × Nat} (hx : (laid items).devices[d.toNat]? = some x) :
    name_of_device items d = x.1 ++ toString (((laid items).kinds.take d.toNat).count x.1) := by
  simp [name_of_device, deviceNames, namesOf_get, kinds_get, hx, nameOf_eq]

#property prop_no_two_devices_have_one_name by
  intro items d e
  simp only [prop_no_two_devices_have_one_name]
  by_cases hk : ¬ has_no_kind_ending_in_digit items = true
  · simp [CStyle.CCond.isTrue, hk]
  have hk := Classical.not_not.mp hk
  by_cases hd : ¬ is_device items d = true
  · simp [CStyle.CCond.isTrue, hd]
  have hd := Classical.not_not.mp hd
  by_cases he : ¬ is_device items e = true
  · simp [CStyle.CCond.isTrue, he]
  have he := Classical.not_not.mp he
  by_cases hne : d = e
  · simp [CStyle.CCond.isTrue, hne]
  have hd' : d.toNat < (laid items).devices.length := by simpa [is_device] using hd
  have he' : e.toNat < (laid items).devices.length := by simpa [is_device] using he
  obtain ⟨x, hx⟩ : ∃ x, (laid items).devices[d.toNat]? = some x := ⟨_, List.getElem?_eq_getElem hd'⟩
  obtain ⟨y, hy⟩ : ∃ y, (laid items).devices[e.toNat]? = some y := ⟨_, List.getElem?_eq_getElem he'⟩
  have kx : (laid items).kinds[d.toNat]? = some x.1 := by rw [kinds_get, hx]; rfl
  have ky : (laid items).kinds[e.toNat]? = some y.1 := by rw [kinds_get, hy]; rfl
  have plain (k : String) (hm : k ∈ (laid items).kinds) : k.toList.getLast?.any Char.isDigit = false := by
    have := List.all_eq_true.mp hk k hm
    simpa [ends_in_digit] using this
  have digit (n : Nat) : ∀ c ∈ (toString n).toList, c.isDigit = true := by
    intro c hc
    rw [Nat.toString_eq_repr, Nat.toList_repr] at hc
    exact Nat.isDigit_of_mem_toDigits (by decide) (by decide) hc
  have differ : name_of_device items d ≠ name_of_device items e := by
    rw [name_of_device_eq hx, name_of_device_eq hy]
    intro h
    have h' := congrArg String.toList h
    rw [String.toList_append, String.toList_append] at h'
    obtain ⟨e1, e2⟩ := digits_apart h' (digit _) (digit _) (plain _ (List.mem_of_getElem? kx)) (plain _ (List.mem_of_getElem? ky))
    have e1 : x.1 = y.1 := String.toList_inj.mp e1
    have e2 := Nat.repr_injective (String.toList_inj.mp e2)
    rw [← e1] at e2 ky
    have hne' : d.toNat ≠ e.toNat := fun h => hne (UInt32.toNat_inj.mp h)
    rcases Nat.lt_or_gt_of_ne hne' with hlt | hlt
    · have := count_before hlt kx; omega
    · have := count_before hlt ky; omega
  simp [CStyle.CCond.isTrue, hk, hd, he, hne, Affinity.is_same_text, differ]

/-! ## A whole machine -/

theorem kinds_nil (items : items_said) : (laid items).kinds = [] ↔ (laid items).devices.length = 0 := by
  simp [Layout.kinds]

#property prop_a_whole_machine_can_be_asked_for_with_few_kinds by
  intro has
  have e : (MAX_REQUEST_PARTS * MAX_PART_DEMANDS).toNat = 128 := by decide
  simp [prop_a_whole_machine_can_be_asked_for_with_few_kinds, can_be_asked, whole_machine, all_isSome, has_device,
    has_kinds_within, kinds_said, e, kinds_nil]

theorem asked_sum (l : List (String × Nat)) (kind : String) :
    (((l.map fun x => (x.2, x.1)).filter (·.2 == kind)).map (·.1)).sum = ((l.filter (·.1 == kind)).map (·.2)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.filter_cons]
    split <;> simp [ih]

#property prop_a_whole_machine_is_all_of_its_devices by
  intro has kind
  simp only [prop_a_whole_machine_is_all_of_its_devices]
  cases h : whole_machine has with
  | none => simp [can_be_asked, CStyle.CCond.isTrue]
  | some asked =>
    obtain ⟨h1, h2, h3⟩ := all_parts h
    obtain ⟨s1, s2, s3⟩ := split_spec 8 (totals has) h3
    have f1 : is_same_count (asked_of_kind (some asked) kind) (devices_of_kind has kind) = true := by
      simp [is_same_count, asked_of_kind, devices_of_kind, h2, s1, asked_sum, totals_sum]
    have f2 : is_anywhere (some asked) = true := by
      simp only [is_anywhere, h1, Option.isNone_none, Bool.true_and, List.all_eq_true, h2]
      intro p hp
      simp [(s3 p hp).1]
    have f3 : has_parts_within (some asked) MAX_REQUEST_PARTS MAX_PART_DEMANDS = true := by
      have e8 : MAX_REQUEST_PARTS.toNat = 8 := rfl
      have e16 : MAX_PART_DEMANDS.toNat = 16 := rfl
      simp only [has_parts_within, h2, e8, e16, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.any_eq_true, ne_eq]
      refine ⟨s2, fun p hp => ?_⟩
      obtain ⟨-, n0, n16, hd⟩ := s3 p hp
      obtain ⟨d, hm⟩ := List.exists_mem_of_ne_nil p.demands (fun e => n0 (by rw [e]; rfl))
      obtain ⟨x, hx, rfl⟩ := hd d hm
      exact ⟨n16, _, hm, totals_pos has x hx⟩
    simp [can_be_asked, CStyle.CCond.isTrue, f1, f2, f3]

/-! ## The numbers of the queue -/

/-- A name that has a number has the one that is looked up for it. -/
theorem at_number {names : known_names} {name : String} (h : ∃ x, names.numbers[name]? = some x) :
    is_number_of names name (names.at name) = true := by
  obtain ⟨x, hx⟩ := h
  simp [is_number_of, Names.at, hx]

theorem shape_made_eq {items : items_said} {names after : known_names} {shape : worker_shape}
    (h : shapeOf items names = .ok (shape, after)) :
    shape = shapeWith ((laid items).placed.map fun p => (p, after.at p.name)) ∧
      ∀ s ∈ (laid items).names, ∃ x, after.numbers[s]? = some x :=
  ((reads_shape items) _ _ _ h).2 after fun _ _ h => h

/-- The shape of a layout whose names have numbers. -/
theorem shapeWith_eq (g : String → UInt32) (l : Layout) :
    shapeWith (l.placed.map fun p => (p, g p.name)) =
      { n_groups := (l.groups.length + 1).toUInt32
        types := (WHOLE_WORKER :: l.groups.map fun x => g x.1).toArray
        parents := (0 :: l.groups.map fun x => x.2.toUInt32).toArray
        n_devices := l.devices.length.toUInt32
        kinds := (l.devices.map fun x => g x.1).toArray
        homes := (l.devices.map fun x => x.2.toUInt32).toArray } := by
  have hg : ∀ all : List Placed, ((all.map fun p => (p, g p.name)).filterMap fun p => p.1.asGroup.map fun x => (p.2, x.2.toUInt32)) =
      (all.filterMap (·.asGroup)).map fun x => (g x.1, x.2.toUInt32) := by
    intro all
    induction all with
    | nil => rfl
    | cons p all ih => rw [List.map_cons, List.filterMap_cons, List.filterMap_cons, ih]; cases p <;> rfl
  have hd : ∀ all : List Placed, ((all.map fun p => (p, g p.name)).filterMap fun p => p.1.asDevice.map fun x => (p.2, x.2.toUInt32)) =
      (all.filterMap (·.asDevice)).map fun x => (g x.1, x.2.toUInt32) := by
    intro all
    induction all with
    | nil => rfl
    | cons p all ih => rw [List.map_cons, List.filterMap_cons, List.filterMap_cons, ih]; cases p <;> rfl
  simp only [shapeWith, hg, hd, Layout.groups, Layout.devices, List.length_map, List.map_map]
  rfl

theorem group_named {items : items_said} {x : String × Nat} (h : x ∈ (laid items).groups) : x.1 ∈ (laid items).names := by
  obtain ⟨p, hp, e⟩ := List.mem_filterMap.mp h
  cases p with
  | group type parent => cases e; exact List.mem_map.mpr ⟨_, hp, rfl⟩
  | device kind home => cases e

theorem device_named {items : items_said} {x : String × Nat} (h : x ∈ (laid items).devices) : x.1 ∈ (laid items).names := by
  obtain ⟨p, hp, e⟩ := List.mem_filterMap.mp h
  cases p with
  | group type parent => cases e
  | device kind home => cases e; exact List.mem_map.mpr ⟨_, hp, rfl⟩

/-- The shape that is made has the groups and devices of the layout, with numbers for their names. -/
theorem shape_has {items : items_said} {names after : known_names} {shape : worker_shape}
    (hm : shape_with items names = .ok (shape, after)) :
    shape.n_groups = 1 + as_number (groups_laid items) ∧ shape.n_devices = as_number (devices_laid items) ∧
      shape.types[0]! = WHOLE_WORKER ∧ shape.parents[0]! = 0 ∧
      (∀ g : UInt32, g ≥ 1 → g < shape.n_groups → is_number_of after (type_of_group items g) shape.types[g.toNat]! = true ∧
        shape.parents[g.toNat]! = as_number (place_of_group items g)) ∧
      (∀ d : UInt32, d < shape.n_devices → is_number_of after (kind_of_device items d) shape.kinds[d.toNat]! = true ∧
        shape.homes[d.toNat]! = as_number (place_of_device items d)) := by
  obtain ⟨hs, hu⟩ := shape_made_eq hm
  rw [shapeWith_eq] at hs
  have f1 : shape.n_groups = 1 + as_number (groups_laid items) := by
    rw [hs]; simp [as_number, groups_laid, Nat.toUInt32, UInt32.ofNat_add, UInt32.add_comm]
  have f2 : shape.n_devices = as_number (devices_laid items) := by rw [hs]; rfl
  have f3 : shape.types[0]! = WHOLE_WORKER := by rw [hs]; rfl
  have f4 : shape.parents[0]! = 0 := by rw [hs]; rfl
  have f5 : ∀ g : UInt32, g ≥ 1 → g < shape.n_groups →
      is_number_of after (type_of_group items g) shape.types[g.toNat]! = true ∧
        shape.parents[g.toNat]! = as_number (place_of_group items g) := by
    intro g g1 gn
    have g1 : 1 ≤ g.toNat := UInt32.le_iff_toNat_le.mp g1
    have gn : g.toNat < (laid items).groups.length + 1 := by
      have := UInt32.lt_iff_toNat_lt.mp gn
      rw [hs] at this
      exact Nat.lt_of_lt_of_le this (Nat.mod_le _ _)
    obtain ⟨k, hk⟩ : ∃ k, g.toNat = k + 1 := ⟨g.toNat - 1, by omega⟩
    obtain ⟨x, hx⟩ : ∃ x, (laid items).groups[k]? = some x := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have := at_number (hu _ (group_named (List.mem_of_getElem? hx)))
    rw [hs]
    simp [hk, hx, type_of_group, place_of_group, as_number, this]
  have f6 : ∀ d : UInt32, d < shape.n_devices →
      is_number_of after (kind_of_device items d) shape.kinds[d.toNat]! = true ∧
        shape.homes[d.toNat]! = as_number (place_of_device items d) := by
    intro d dn
    have dn : d.toNat < (laid items).devices.length := by
      have := UInt32.lt_iff_toNat_lt.mp dn
      rw [hs] at this
      exact Nat.lt_of_lt_of_le this (Nat.mod_le _ _)
    obtain ⟨x, hx⟩ : ∃ x, (laid items).devices[d.toNat]? = some x := ⟨_, List.getElem?_eq_getElem dn⟩
    have := at_number (hu _ (device_named (List.mem_of_getElem? hx)))
    rw [hs]
    simp [hx, kind_of_device, place_of_device, as_number, this]
  exact ⟨f1, f2, f3, f4, f5, f6⟩

#property prop_a_shape_has_as_many_groups_and_devices_as_said by
  intro items names
  simp only [prop_a_shape_has_as_many_groups_and_devices_as_said]
  cases hm : shape_with items names with
  | error e => simp [is_no_shape, Except.toOption, CStyle.CCond.isTrue]
  | ok r =>
    obtain ⟨shape, after⟩ := r
    obtain ⟨f1, f2, f3, f4, f5, f6⟩ := shape_has hm
    simp only [is_no_shape, shape_in, names_with_shape, Except.toOption, CStyle.CCond.isTrue, CStyle.CIndex.toNat]
    simp [f1, f2, f3, f4]

#property prop_a_shape_has_the_groups_said by
  intro items names g
  simp only [prop_a_shape_has_the_groups_said]
  cases hm : shape_with items names with
  | error e => simp [is_no_shape, Except.toOption, CStyle.CCond.isTrue]
  | ok r =>
    obtain ⟨shape, after⟩ := r
    obtain ⟨f1, f2, f3, f4, f5, f6⟩ := shape_has hm
    simp only [is_no_shape, shape_in, names_with_shape, Except.toOption, CStyle.CCond.isTrue, CStyle.CIndex.toNat]
    by_cases h1 : g < 1
    · simp [h1]
    by_cases h2 : g ≥ shape.n_groups
    · simp [h2]
    obtain ⟨a, b⟩ := f5 g (UInt32.not_lt.mp h1) (UInt32.not_le.mp h2)
    simp [a, b]

#property prop_a_shape_has_the_devices_said by
  intro items names d
  simp only [prop_a_shape_has_the_devices_said]
  cases hm : shape_with items names with
  | error e => simp [is_no_shape, Except.toOption, CStyle.CCond.isTrue]
  | ok r =>
    obtain ⟨shape, after⟩ := r
    obtain ⟨f1, f2, f3, f4, f5, f6⟩ := shape_has hm
    simp only [is_no_shape, shape_in, names_with_shape, Except.toOption, CStyle.CCond.isTrue, CStyle.CIndex.toNat]
    by_cases h : d ≥ shape.n_devices
    · simp [h]
    obtain ⟨a, b⟩ := f6 d (UInt32.not_le.mp h)
    simp [a, b]

theorem request_made_eq {asked : all_asked} {names after : known_names} {request : device_request}
    (h : asked.request names = .ok (request, after)) :
    request = requestWith after.at asked ∧ ∀ s ∈ asked.names, ∃ x, after.numbers[s]? = some x :=
  ((reads_request asked) _ _ _ h).2 after fun _ _ h => h

/-- The request that is made has the parts that were asked for, with numbers for their names. -/
theorem request_has {asked : all_asked} {names after : known_names} {request : device_request}
    (hm : request_with asked names = .ok (request, after)) (hc : counts_are_numbers asked = true) :
    request.n_parts = parts_said asked ∧ is_number_of_type after (within_said asked) request.within = true ∧
      ∀ p : UInt32, p < parts_said asked →
        is_number_of_type after (type_said asked p) request.parts[p.toNat]!.type = true ∧
        request.parts[p.toNat]!.n_demands = kinds_asked asked p ∧
        (∀ i : UInt32, i < kinds_asked asked p →
          is_number_of after (kind_asked asked p i) request.parts[p.toNat]!.demands[i.toNat]!.kind = true ∧
          is_so_many request.parts[p.toNat]!.demands[i.toNat]!.count (count_asked asked p i) = true) := by
  obtain ⟨hr, hu⟩ := request_made_eq hm
  have r1 : request.n_parts = parts_said asked := by rw [hr]; simp [requestWith, parts_said]
  have r2 : is_number_of_type after (within_said asked) request.within = true := by
    rw [hr]
    simp only [requestWith, within_said, is_number_of_type]
    cases hw : asked.within with
    | none => simp
    | some t => exact at_number (hu t (by simp [Asked.names, hw]))
  have rp : ∀ p : UInt32, p < parts_said asked →
      is_number_of_type after (type_said asked p) request.parts[p.toNat]!.type = true ∧
      request.parts[p.toNat]!.n_demands = kinds_asked asked p ∧
      (∀ i : UInt32, i < kinds_asked asked p →
        is_number_of after (kind_asked asked p i) request.parts[p.toNat]!.demands[i.toNat]!.kind = true ∧
        is_so_many request.parts[p.toNat]!.demands[i.toNat]!.count (count_asked asked p i) = true) := by
    intro p hp
    have hp : p.toNat < asked.parts.length := Nat.lt_of_lt_of_le (UInt32.lt_iff_toNat_lt.mp hp) (Nat.mod_le _ _)
    obtain ⟨part, hP⟩ : ∃ part, asked.parts[p.toNat]? = some part := ⟨_, List.getElem?_eq_getElem hp⟩
    have hmem : part ∈ asked.parts := List.mem_of_getElem? hP
    have ha : asked_of asked p = part.demands.filter (·.1 != 0) := by simp [asked_of, hP]
    have named (s : String) (hs : s ∈ (part.demands.filter (·.1 != 0)).map (·.2) ++ part.type.toList) :
        ∃ x, after.numbers[s]? = some x :=
      hu s (List.mem_append_left _ (List.mem_flatMap.mpr ⟨part, hmem, hs⟩))
    rw [hr]
    simp only [requestWith, List.getElem!_toArray, List.getElem!_eq_getElem?_getD, List.getElem?_map, hP, Option.map_some,
      Option.getD_some]
    refine ⟨?_, by simp [kinds_asked, ha], fun i hi => ?_⟩
    · simp only [type_said, hP, Option.bind_some, is_number_of_type]
      cases ht : part.type with
      | none => simp
      | some t => exact at_number (named t (by simp [ht]))
    · have hi : i.toNat < (part.demands.filter (·.1 != 0)).length := by
        rw [kinds_asked, ha] at hi
        exact Nat.lt_of_lt_of_le (UInt32.lt_iff_toNat_lt.mp hi) (Nat.mod_le _ _)
      obtain ⟨d, hD⟩ : ∃ d, (part.demands.filter (·.1 != 0))[i.toNat]? = some d := ⟨_, List.getElem?_eq_getElem hi⟩
      have hd : d ∈ part.demands := (List.mem_filter.mp (List.mem_of_getElem? hD)).1
      have hn : d.1 ≤ 1000000 := by
        have := List.all_eq_true.mp (List.all_eq_true.mp hc part hmem) d hd
        exact of_decide_eq_true this
      have hk := at_number (named d.2 (List.mem_append_left _ (List.mem_map.mpr ⟨d, List.mem_of_getElem? hD, rfl⟩)))
      simp only [hD, Option.map_some, Option.getD_some, kind_asked, count_asked, ha, is_so_many]
      have : d.1.toUInt32.toNat = d.1 := by simp [Nat.toUInt32]; omega
      exact ⟨by simpa using hk, by simpa using this⟩
  exact ⟨r1, r2, rp⟩

#property prop_a_request_has_as_many_parts_as_asked by
  intro asked names
  simp only [prop_a_request_has_as_many_parts_as_asked]
  cases hm : request_with asked names with
  | error e => simp [is_no_request, Except.toOption, CStyle.CCond.isTrue]
  | ok r =>
    obtain ⟨request, after⟩ := r
    by_cases hc : ¬ counts_are_numbers asked = true
    · simp [CStyle.CCond.isTrue, hc]
    have hc := Classical.not_not.mp hc
    obtain ⟨r1, r2, rp⟩ := request_has hm hc
    simp only [is_no_request, request_in, names_with_request, Except.toOption, CStyle.CCond.isTrue, CStyle.CIndex.toNat]
    simp [hc, r1, r2]

#property prop_a_request_has_the_parts_asked by
  intro asked names p
  simp only [prop_a_request_has_the_parts_asked]
  cases hm : request_with asked names with
  | error e => simp [is_no_request, Except.toOption, CStyle.CCond.isTrue]
  | ok r =>
    obtain ⟨request, after⟩ := r
    by_cases hc : ¬ counts_are_numbers asked = true
    · simp [CStyle.CCond.isTrue, hc]
    have hc := Classical.not_not.mp hc
    obtain ⟨r1, r2, rp⟩ := request_has hm hc
    simp only [is_no_request, request_in, names_with_request, Except.toOption, CStyle.CCond.isTrue, CStyle.CIndex.toNat]
    by_cases hp : parts_said asked ≤ p
    · simp [hc, r1, hp]
    · obtain ⟨p1, p2, -⟩ := rp p (UInt32.not_le.mp hp)
      simp [hc, p1, p2]

#property prop_a_request_has_the_kinds_asked by
  intro asked names p i
  simp only [prop_a_request_has_the_kinds_asked]
  cases hm : request_with asked names with
  | error e => simp [is_no_request, Except.toOption, CStyle.CCond.isTrue]
  | ok r =>
    obtain ⟨request, after⟩ := r
    by_cases hc : ¬ counts_are_numbers asked = true
    · simp [CStyle.CCond.isTrue, hc]
    have hc := Classical.not_not.mp hc
    obtain ⟨r1, r2, rp⟩ := request_has hm hc
    simp only [is_no_request, request_in, names_with_request, Except.toOption, CStyle.CCond.isTrue, CStyle.CIndex.toNat]
    by_cases hp : parts_said asked ≤ p
    · simp [hc, r1, hp]
    · obtain ⟨-, p2, p3⟩ := rp p (UInt32.not_le.mp hp)
      by_cases hi : kinds_asked asked p ≤ i
      · simp [hc, p2, hi]
      · obtain ⟨p4, p5⟩ := p3 i (UInt32.not_le.mp hi)
        simp [hc, p4, p5]

/-! ## What the words say -/

theorem past_eq (w : String) (ts : List Token) : past w ts = past_word w ts := by cases ts <;> rfl

theorem past_word_iff {w : String} {ws r : List String} : past_word w ws = some r ↔ ws = w :: r := by
  cases ws with
  | nil => simp [past_word]
  | cons a ws =>
    simp only [past_word]
    split
    · rename_i h; simp [h]
    · rename_i h; simp [h]

theorem is_a_name_eq (t : String) : is_name t = isWord t := by rfl
theorem ends_in_digit_eq (t : String) : ends_in_digit t = endsInDigit t := by rfl

/-- A number is a word. -/
theorem number_word {w : String} {n : Nat} (h : number w = some n) : isWord w = true := by
  unfold number at h
  split at h
  · rename_i hn
    simp only [isNumber, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at hn
    refine List.all_eq_true.mpr fun c hc => ?_
    rcases hn.1.1.1.2 c hc with hd | rfl
    · simp [isWordChar, Char.isAlphanum, hd]
    · decide
  · cases h

/-- `counted` reads a count and a name exactly where `past_counted` goes past them. -/
theorem counted_iff (ts : List Token) (count : Nat) (name : String) (rest : List Token) :
    counted ts = .ok ((count, name), rest) ↔ past_counted count name ts = some rest := by
  cases ts with
  | nil => simp [counted, word, past_counted]
  | cons t r =>
    simp only [counted, word, past_counted, number_of, is_a_name_eq, most_of_count]
    cases hn : number t with
    | none =>
      by_cases hw : isWord t = true
      · simp only [hn, hw, Bool.not_true, Bool.false_eq_true, if_false]
        constructor
        · intro h; cases h; simp [hw]
        · intro h
          split at h
          · rename_i hc; cases h; obtain ⟨rfl, rfl, -⟩ := hc; rfl
          · cases h
      · simp only [hn, hw, Bool.not_false, if_true]
        constructor
        · intro h; cases h
        · intro h
          split at h
          · rename_i hc; obtain ⟨-, rfl, hc⟩ := hc; exact absurd hc hw
          · cases h
    | some n =>
      simp only [hn, number_word hn, Bool.not_true, Bool.false_eq_true, if_false]
      by_cases hm : n > maxCount
      · simp only [hm, if_true]
        cases r with
        | nil => simp
        | cons t2 r2 => simp; omega
      · simp only [hm, if_false]
        cases r with
        | nil => simp
        | cons t2 r2 =>
          by_cases hw : isWord t2 = true
          · simp only [hw, Bool.not_true, Bool.false_eq_true, if_false]
            constructor
            · intro h; cases h; simp [hw]; omega
            · intro h
              split at h
              · rename_i hc; cases h; obtain ⟨rfl, -, rfl, -⟩ := hc; rfl
              · cases h
          · simp only [hw, Bool.not_false, if_true]
            constructor
            · intro h; cases h
            · intro h
              split at h
              · rename_i hc; obtain ⟨-, -, rfl, hc⟩ := hc; exact absurd hc hw
              · cases h

theorem counted_shorter {count : Nat} {name : String} {ts r : List String} (h : past_counted count name ts = some r) :
    r.length < ts.length := by
  unfold past_counted at h
  split at h
  · cases h
  · split at h
    · split at h
      · cases h; simp
      · cases h
    · split at h
      · cases h
      · split at h
        · cases h; simp; omega
        · cases h

/-- What `item` reads, the words say, if that is so of what reads the items of a group. -/
theorem item_says {inside : List Token → Read (List Item)}
    (hin : ∀ ts l r, inside ts = .ok (l, r) → past_items l ts = some r) {ts r : List Token} {i : Item}
    (h : item inside ts = .ok (i, r)) : past_item i ts = some r := by
  unfold item at h
  split at h
  · cases h
  · rename_i count name ts1 hc
    have hc := (counted_iff _ _ _ _).mp hc
    split at h
    · rename_i ts2 hp
      rw [past_eq] at hp
      split at h
      · cases h
      · rename_i inner ts3 hi
        split at h
        · rename_i ts4 hq
          rw [past_eq] at hq
          cases h
          simp [past_item, hc, hp, hin _ _ _ hi, hq]
        · cases h
    · split at h
      · cases h
      · rename_i he
        cases h
        simp [past_item, hc, ends_in_digit_eq, he]

/-- What `items` reads, the words say, and it is one item at least. -/
theorem items_says : ∀ (calls : Nat) (ts : List Token) (l : List Item) (r : List Token),
    items calls ts = .ok (l, r) → past_items l ts = some r ∧ l ≠ [] := by
  intro calls
  induction calls with
  | zero => intro ts l r h; cases h
  | succ calls ih =>
    intro ts l r h
    rw [items] at h
    split at h
    · cases h
    · rename_i first ts1 hf
      have hf := item_says (fun ts l r h => (ih ts l r h).1) hf
      split at h
      · rename_i ts2 hp
        rw [past_eq] at hp
        split at h
        · cases h
        · rename_i rest ts3 hr
          cases h
          obtain ⟨h1, h2⟩ := ih _ _ _ hr
          obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil h2
          exact ⟨by rw [past_items]; simp only [hf, hp, h1, Option.bind_some], by simp⟩
      · cases h
        exact ⟨by rw [past_items]; exact hf, by simp⟩

mutual

/-- What the words say of an item, `item` reads, if no parenthesis comes after it and there are calls enough. -/
theorem item_is_read : ∀ (i : Item) (ts r : List Token), past_item i ts = some r → r.length < ts.length ∧
    ∀ calls, r.head? ≠ some "(" → ts.length ≤ calls + 1 + r.length → item (items calls) ts = .ok (i, r)
  | .devices count kind, ts, r, h => by
    simp only [past_item] at h
    split at h
    · cases h
    · rename_i he
      refine ⟨counted_shorter h, fun calls hr _ => ?_⟩
      have hp : past "(" r = none := by
        cases r with
        | nil => rfl
        | cons a r => simp only [past]; exact if_neg fun e => hr (by simp [e])
      rw [item, (counted_iff _ _ _ _).mpr h]
      simp [hp, ← ends_in_digit_eq, he]
  | .groups count type inner, ts, r, h => by
    simp only [past_item, Option.bind_eq_some_iff] at h
    obtain ⟨t3, ⟨t2, ⟨t1, hc, h1⟩, hi⟩, h3⟩ := h
    obtain rfl := past_word_iff.mp h1
    obtain rfl := past_word_iff.mp h3
    obtain ⟨len, reads⟩ := items_are_read inner t2 _ hi
    have := counted_shorter hc
    simp only [List.length_cons] at this len
    refine ⟨by omega, fun calls _ hl => ?_⟩
    rw [item, (counted_iff _ _ _ _).mpr hc]
    simp only [past, if_true]
    rw [reads calls (by simp) (by simp) (by simp only [List.length_cons] at hl ⊢; omega)]
    simp [past]

/-- The same of items, if no comma comes after them either. -/
theorem items_are_read : ∀ (l : List Item) (ts r : List Token), past_items l ts = some r → r.length < ts.length ∧
    ∀ calls, r.head? ≠ some "(" → r.head? ≠ some "," → ts.length ≤ calls + r.length → items calls ts = .ok (l, r)
  | [], ts, r, h => by simp [past_items] at h
  | first :: more, ts, r, h => by
    rcases hm : more with _ | ⟨x, xs⟩
    · rw [hm, past_items] at h
      obtain ⟨len, reads⟩ := item_is_read first ts r h
      refine ⟨len, fun calls h1 h2 hl => ?_⟩
      obtain ⟨calls, rfl⟩ : ∃ c, calls = c + 1 := ⟨calls - 1, by omega⟩
      have hp : past "," r = none := by
        cases r with
        | nil => rfl
        | cons a r => simp only [past]; exact if_neg fun e => h2 (by simp [e])
      rw [items, reads calls h1 (by omega)]
      simp [hp]
    · rw [hm, past_items] at h
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨t2, ⟨t1, hf, h1⟩, hr⟩ := h
      obtain rfl := past_word_iff.mp h1
      obtain ⟨len1, reads1⟩ := item_is_read first ts _ hf
      obtain ⟨len2, reads2⟩ := items_are_read more t2 r (hm ▸ hr)
      simp only [List.length_cons] at len1
      refine ⟨by omega, fun calls h1 h2 hl => ?_⟩
      obtain ⟨calls, rfl⟩ : ∃ c, calls = c + 1 := ⟨calls - 1, by omega⟩
      rw [items, reads1 calls (by simp) (by simp only [List.length_cons]; omega)]
      simp only [past, if_true]
      rw [reads2 calls h1 h2 (by omega), hm]

end

/-- What `read` gives: what is read of the words of the text, if none is left. -/
theorem read_ok {α : Type} (r : Nat → List Token → Read α) (most : Nat) (s : String) (a : α) :
    Platform.read r most s = .ok a ↔ ∃ ts, (tokens s most).toOption = some ts ∧ r (ts.length + 1) ts = .ok (a, []) := by
  unfold Platform.read
  cases tokens s most with
  | error e => simp [Except.toOption]
  | ok ts =>
    simp only [Except.toOption, Option.some.injEq, exists_eq_left']
    cases h : r (ts.length + 1) ts with
    | error e => simp
    | ok x =>
      obtain ⟨b, rest⟩ := x
      cases rest <;> simp

theorem worker_most : most_for_worker.toNat = maxItems := by decide
theorem action_most : most_for_action.toNat = maxAsked := by decide

#property prop_what_a_worker_has_is_read_as_it_is_said by
  intro said items
  have key : are_items (items_of said) items =
      (say_items (words_of said most_for_worker) items && is_at_most (laid_out items) most_groups_and_devices) := by
    have h1 : are_items (items_of said) items = true ↔ readItems said = .ok items := by
      simp only [are_items, items_of]
      cases readItems said with
      | error e => simp
      | ok got => simp [sameAll_iff]
    have h2 : readItems said = .ok items ↔ Platform.read Platform.items maxItems said = .ok items ∧ Item.sizeAll items ≤ maxSize := by
      unfold readItems
      cases Platform.read Platform.items maxItems said with
      | error e => simp
      | ok all =>
        by_cases hs : Item.sizeAll all > maxSize
        · simp only [hs, if_true]
          constructor
          · intro h; cases h
          · rintro ⟨h, hl⟩; cases h; omega
        · simp only [hs, if_false]
          constructor
          · intro h; cases h; exact ⟨rfl, by omega⟩
          · rintro ⟨h, -⟩; exact h
    have h3 : is_at_most (laid_out items) most_groups_and_devices = true ↔ Item.sizeAll items ≤ maxSize := by
      rw [sizeAll_eq]; exact decide_eq_true_iff
    rw [Bool.eq_iff_iff, h1, h2, read_ok, Bool.and_eq_true, h3]
    simp only [say_items, words_of, worker_most, beq_iff_eq]
    refine and_congr_left fun _ => ?_
    constructor
    · rintro ⟨ts, ht, hi⟩
      simp [ht, (items_says _ _ _ _ hi).1]
    · intro h
      obtain ⟨ts, ht, hp⟩ := Option.bind_eq_some_iff.mp h
      exact ⟨ts, ht, (items_are_read items ts [] hp).2 _ (by simp) (by simp) (by simp)⟩
  simp [prop_what_a_worker_has_is_read_as_it_is_said, key]

theorem word_iff {ts r : List Token} {t : String} : word ts = .ok (t, r) ↔ ts = t :: r ∧ isWord t = true := by
  cases ts with
  | nil => simp [word]
  | cons a ts =>
    simp only [word]
    by_cases h : isWord a = true
    · simp only [h, Bool.not_true, Bool.false_eq_true, if_false]
      constructor
      · intro e; cases e; exact ⟨rfl, h⟩
      · rintro ⟨e, -⟩; cases e; rfl
    · simp only [h, Bool.not_false, if_true]
      constructor
      · intro e; cases e
      · rintro ⟨e, hw⟩; cases e; exact absurd hw h

theorem demands_says : ∀ (calls : Nat) (ts : List Token) (ds : List (Nat × String)) (r : List Token),
    demands calls ts = .ok (ds, r) → past_demands ds ts = some r ∧ ds ≠ [] := by
  intro calls
  induction calls with
  | zero => intro ts ds r h; cases h
  | succ calls ih =>
    intro ts ds r h
    rw [demands] at h
    split at h
    · cases h
    · rename_i d ts1 hc
      have hc := (counted_iff _ d.1 d.2 _).mp hc
      split at h
      · rename_i ts2 hp
        rw [past_eq] at hp
        split at h
        · cases h
        · rename_i rest ts3 hr
          cases h
          obtain ⟨h1, h2⟩ := ih _ _ _ hr
          obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil h2
          exact ⟨by rw [past_demands]; simp only [hc, hp, h1, Option.bind_some], by simp⟩
      · cases h
        exact ⟨by rw [past_demands]; exact hc, by simp⟩

theorem demands_are_read : ∀ (ds : List (Nat × String)) (ts r : List Token), past_demands ds ts = some r → r.length < ts.length ∧
    ∀ calls, r.head? ≠ some "+" → ts.length ≤ calls + r.length → demands calls ts = .ok (ds, r)
  | [], ts, r, h => by simp [past_demands] at h
  | d :: more, ts, r, h => by
    rcases hm : more with _ | ⟨x, xs⟩
    · rw [hm, past_demands] at h
      have len := counted_shorter h
      refine ⟨len, fun calls h1 hl => ?_⟩
      obtain ⟨calls, rfl⟩ : ∃ c, calls = c + 1 := ⟨calls - 1, by omega⟩
      have hp : past "+" r = none := by
        cases r with
        | nil => rfl
        | cons a r => simp only [past]; exact if_neg fun e => h1 (by simp [e])
      rw [demands, (counted_iff _ _ _ _).mpr h]
      simp [hp]
    · rw [hm, past_demands] at h
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨t2, ⟨t1, hf, h1⟩, hr⟩ := h
      obtain rfl := past_word_iff.mp h1
      have len1 := counted_shorter hf
      obtain ⟨len2, reads2⟩ := demands_are_read more t2 r (hm ▸ hr)
      simp only [List.length_cons] at len1
      refine ⟨by omega, fun calls h1 hl => ?_⟩
      obtain ⟨calls, rfl⟩ : ∃ c, calls = c + 1 := ⟨calls - 1, by omega⟩
      rw [demands, (counted_iff _ _ _ _).mpr hf]
      simp only [past, if_true]
      rw [reads2 calls h1 (by omega), hm]

theorem part_says {calls : Nat} {ts r : List Token} {p : Part} (h : part calls ts = .ok (p, r)) : past_part p ts = some r := by
  unfold part at h
  split at h
  · cases h
  · rename_i ds ts1 hd
    have hd := (demands_says _ _ _ _ hd).1
    split at h
    · rename_i ts2 hp
      rw [past_eq] at hp
      split at h
      · cases h
      · rename_i type ts3 hw
        obtain ⟨rfl, hname⟩ := word_iff.mp hw
        cases h
        simp only [past_part, hd, Option.bind_some, hp, is_a_name_eq, hname, if_true]
        simp [past_word]
    · cases h
      simp [past_part, hd]

theorem part_is_read (p : Part) (ts r : List Token) (h : past_part p ts = some r) : r.length < ts.length ∧
    ∀ calls, (p.type = none → r.head? ≠ some "+" ∧ r.head? ≠ some "in") → ts.length ≤ calls + r.length →
      part calls ts = .ok (p, r) := by
  obtain ⟨ds, type⟩ := p
  simp only [past_part, Option.bind_eq_some_iff] at h
  obtain ⟨t1, hd, h⟩ := h
  obtain ⟨len, reads⟩ := demands_are_read ds ts t1 hd
  cases type with
  | none =>
    cases h
    refine ⟨len, fun calls hn hl => ?_⟩
    obtain ⟨h1, h2⟩ := hn rfl
    have hp : past "in" r = none := by
      cases r with
      | nil => rfl
      | cons a r => simp only [past]; exact if_neg fun e => h2 (by simp [e])
    rw [part, reads calls h1 hl]
    simp [hp]
  | some type =>
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨t2, h1, h2⟩ := h
    obtain rfl := past_word_iff.mp h1
    split at h2
    · rename_i hw
      obtain rfl := past_word_iff.mp h2
      simp only [List.length_cons] at len
      refine ⟨by omega, fun calls _ hl => ?_⟩
      rw [part, reads calls (by simp) (by simp only [List.length_cons]; omega)]
      simp only [past, if_true]
      rw [word_iff.mpr ⟨rfl, (is_a_name_eq type) ▸ hw⟩]
    · cases h2

theorem parts_says : ∀ (calls : Nat) (ts : List Token) (l : List Part) (r : List Token),
    parts calls ts = .ok (l, r) → past_parts l ts = some r ∧ l ≠ [] := by
  intro calls
  induction calls with
  | zero => intro ts l r h; cases h
  | succ calls ih =>
    intro ts l r h
    rw [parts] at h
    split at h
    · cases h
    · rename_i first ts1 hf
      have hf := part_says hf
      split at h
      · rename_i ts2 hp
        rw [past_eq] at hp
        split at h
        · cases h
        · rename_i rest ts3 hr
          cases h
          obtain ⟨h1, h2⟩ := ih _ _ _ hr
          obtain ⟨x, xs, rfl⟩ := List.exists_cons_of_ne_nil h2
          exact ⟨by rw [past_parts]; simp only [hf, hp, h1, Option.bind_some], by simp⟩
      · cases h
        exact ⟨by rw [past_parts]; exact hf, by simp⟩

theorem parts_are_read : ∀ (l : List Part) (ts r : List Token), past_parts l ts = some r → r.length < ts.length ∧
    ∀ calls, r.head? ≠ some "+" → r.head? ≠ some "in" → r.head? ≠ some "," → ts.length ≤ calls + r.length →
      parts calls ts = .ok (l, r)
  | [], ts, r, h => by simp [past_parts] at h
  | first :: more, ts, r, h => by
    rcases hm : more with _ | ⟨x, xs⟩
    · rw [hm, past_parts] at h
      obtain ⟨len, reads⟩ := part_is_read first ts r h
      refine ⟨len, fun calls h1 h2 h3 hl => ?_⟩
      obtain ⟨calls, rfl⟩ : ∃ c, calls = c + 1 := ⟨calls - 1, by omega⟩
      have hp : past "," r = none := by
        cases r with
        | nil => rfl
        | cons a r => simp only [past]; exact if_neg fun e => h3 (by simp [e])
      rw [parts, reads (calls + 1) (fun _ => ⟨h1, h2⟩) hl]
      simp [hp]
    · rw [hm, past_parts] at h
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨t2, ⟨t1, hf, h1⟩, hr⟩ := h
      obtain rfl := past_word_iff.mp h1
      obtain ⟨len1, reads1⟩ := part_is_read first ts _ hf
      obtain ⟨len2, reads2⟩ := parts_are_read more t2 r (hm ▸ hr)
      simp only [List.length_cons] at len1
      refine ⟨by omega, fun calls h1 h2 h3 hl => ?_⟩
      obtain ⟨calls, rfl⟩ : ∃ c, calls = c + 1 := ⟨calls - 1, by omega⟩
      rw [parts, reads1 (calls + 1) (fun _ => ⟨by simp, by simp⟩) (by simp only [List.length_cons]; omega)]
      simp only [past, if_true]
      rw [reads2 calls h1 h2 h3 (by omega), hm]

#property prop_what_an_action_asks_for_is_read_as_it_is_said by
  intro said parts
  have key : are_parts (parts_of said) parts = say_parts (words_of said most_for_action) parts := by
    have h1 : are_parts (parts_of said) parts = true ↔ readParts said = .ok parts := by
      simp only [are_parts, parts_of]
      cases readParts said with
      | error e => simp
      | ok got => simp
    rw [Bool.eq_iff_iff, h1, readParts, read_ok]
    simp only [say_parts, words_of, action_most, beq_iff_eq]
    constructor
    · rintro ⟨ts, ht, hi⟩
      simp [ht, (parts_says _ _ _ _ hi).1]
    · intro h
      obtain ⟨ts, ht, hp⟩ := Option.bind_eq_some_iff.mp h
      exact ⟨ts, ht, (parts_are_read parts ts [] hp).2 _ (by simp) (by simp) (by simp) (by simp)⟩
  simp [prop_what_an_action_asks_for_is_read_as_it_is_said, key]

#property prop_a_type_is_one_name by
  intro said type
  have key : is_type (type_of said) type =
      (are_same_words (words_of said most_for_action) (one_word type) && is_name type) := by
    have h1 : is_type (type_of said) type = true ↔ readType said = .ok type := by
      simp only [is_type, type_of]
      cases readType said with
      | error e => simp
      | ok got => simp
    rw [Bool.eq_iff_iff, h1, readType, read_ok, Bool.and_eq_true]
    simp only [are_same_words, words_of, action_most, one_word, beq_iff_eq, is_a_name_eq]
    constructor
    · rintro ⟨ts, ht, hw⟩
      obtain ⟨rfl, hname⟩ := word_iff.mp hw
      exact ⟨ht, hname⟩
    · rintro ⟨ht, hw⟩
      exact ⟨_, ht, word_iff.mpr ⟨rfl, hw⟩⟩
  simp [prop_a_type_is_one_name, key]

/-! ## What is laid out -/

/-- What is so of a layout: each group is in one before it, and each device in one that there is. -/
structure Platform.Layout.Ok (l : Layout) : Prop where
  groups : ∀ (k : Nat) (x : String × Nat), l.groups[k]? = some x → x.2 ≤ k
  devices : ∀ x ∈ l.devices, x.2 ≤ l.groups.length

theorem groups_push (l : Layout) (type : String) (parent : Nat) :
    ({ placed := l.placed ++ [.group type parent] } : Layout).groups = l.groups ++ [(type, parent)] ∧
    ({ placed := l.placed ++ [.group type parent] } : Layout).devices = l.devices := by
  simp [Layout.groups, Layout.devices, List.filterMap_append, Placed.asGroup, Placed.asDevice]

theorem devices_push (l : Layout) (n : Nat) (kind : String) (parent : Nat) :
    ({ l with placed := l.placed ++ List.replicate n (.device kind parent) } : Layout).groups = l.groups ∧
    ({ l with placed := l.placed ++ List.replicate n (.device kind parent) } : Layout).devices =
      l.devices ++ List.replicate n (kind, parent) := by
  have h1 : (List.replicate n (Placed.device kind parent)).filterMap (·.asGroup) = [] := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, Placed.asGroup, ih]
  have h2 : (List.replicate n (Placed.device kind parent)).filterMap (·.asDevice) = List.replicate n (kind, parent) := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, Placed.asDevice, ih]
  simp [Layout.groups, Layout.devices, List.filterMap_append, h1, h2]

mutual

/-- One more item in a group that there is leaves a layout as it should be, and takes no group away. -/
theorem lay_ok : ∀ (item : Item) (parent : Nat) (l : Layout), l.Ok → parent ≤ l.groups.length →
    (item.lay parent l).Ok ∧ l.groups.length ≤ (item.lay parent l).groups.length
  | .devices n kind, parent, l, h, hp => by
    obtain ⟨e1, e2⟩ := devices_push l n kind parent
    simp only [Item.lay]
    refine ⟨⟨by rw [e1]; exact h.groups, fun x hx => ?_⟩, by rw [e1]; exact Nat.le_refl _⟩
    rw [e1]
    rw [e2] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact h.devices x hx
    · obtain rfl := (List.mem_replicate.mp hx).2
      exact hp
  | .groups n type items, parent, l, h, hp => by
    simp only [Item.lay]
    induction n with
    | zero => exact ⟨h, Nat.le_refl _⟩
    | succ n ih =>
      obtain ⟨ok, le⟩ := ih
      rw [times]
      generalize times _ n l = m at ok le ⊢
      obtain ⟨e1, e2⟩ := groups_push m type parent
      have pushed : ({ placed := m.placed ++ [.group type parent] } : Layout).Ok := by
        refine ⟨fun k x hx => ?_, fun x hx => ?_⟩
        · rw [e1] at hx
          by_cases hk : k < m.groups.length
          · rw [List.getElem?_append_left hk] at hx
            exact ok.groups k x hx
          · rw [List.getElem?_append_right (by omega)] at hx
            obtain ⟨j, hj⟩ : ∃ j, k - m.groups.length = j := ⟨_, rfl⟩
            rw [hj] at hx
            cases j with
            | zero => cases hx; show parent ≤ k; omega
            | succ j => cases hx
        · rw [e1, List.length_append]
          rw [e2] at hx
          exact Nat.le_succ_of_le (ok.devices x hx)
      obtain ⟨ok', le'⟩ := layAll_ok items m.next _ pushed (by rw [e1, List.length_append]; exact Nat.le_refl _)
      refine ⟨ok', Nat.le_trans le (Nat.le_trans ?_ le')⟩
      rw [e1, List.length_append]
      exact Nat.le_succ _

theorem layAll_ok : ∀ (items : List Item) (parent : Nat) (l : Layout), l.Ok → parent ≤ l.groups.length →
    (Item.layAll parent l items).Ok ∧ l.groups.length ≤ (Item.layAll parent l items).groups.length
  | [], _, l, h, _ => ⟨h, Nat.le_refl _⟩
  | item :: rest, parent, l, h, hp => by
    obtain ⟨ok, le⟩ := lay_ok item parent l h hp
    obtain ⟨ok', le'⟩ := layAll_ok rest parent _ ok (Nat.le_trans hp le)
    rw [Item.layAll]
    exact ⟨ok', Nat.le_trans le le'⟩

end

theorem laid_ok (items : List Item) : (laid items).Ok :=
  (layAll_ok items 0 {} ⟨fun k x h => (by simp [Layout.groups] at h), fun x h => (by simp [Layout.devices] at h)⟩
    (Nat.zero_le _)).1

#property prop_what_is_laid_out_is_in_groups_before_it by
  intro items g d
  have ok := laid_ok items
  have hg : is_group items g = true → is_less (place_of_group items g) (so_many g) = true := by
    intro h
    have h : 1 ≤ g.toNat ∧ g.toNat ≤ (laid items).groups.length := by
      simpa only [is_group, Bool.and_eq_true, decide_eq_true_eq] using h
    obtain ⟨x, hx⟩ : ∃ x, (laid items).groups[g.toNat - 1]? = some x := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have := ok.groups _ x hx
    have less : x.2 < g.toNat := by omega
    simpa [is_less, place_of_group, hx, so_many] using less
  have hd : is_device items d = true → is_at_most (place_of_device items d) (groups_laid items) = true := by
    intro h
    simp only [is_device, decide_eq_true_eq] at h
    obtain ⟨x, hx⟩ : ∃ x, (laid items).devices[d.toNat]? = some x := ⟨_, List.getElem?_eq_getElem h⟩
    have := ok.devices x (List.mem_of_getElem? hx)
    simpa [is_at_most, place_of_device, hx, groups_laid] using this
  simp only [prop_what_is_laid_out_is_in_groups_before_it]
  cases h1 : is_group items g <;> cases h2 : is_device items d <;>
    simp [CStyle.CCond.isTrue, h1, h2, hg, hd]

/-! ## Examples -/

#witness witness_numbers_are_digits_with_single_underscores

#witness witness_the_words_of_the_example_say_it
#witness witness_the_example_of_a_worker_is_read
#witness witness_a_kind_that_ends_in_a_digit_is_refused
#witness witness_the_example_of_an_action_is_read
#witness witness_a_type_is_read
#witness witness_the_last_gpu_of_the_example_is_gpu7

/-! ## What an action says -/

/-- The value of a property is none exactly if the name is not there, and is the value that the name is there with. -/
theorem valueOf_ok {properties : names_and_values} {name : String} {value : Option String}
    (h : valueOf properties name = .ok value) :
    (value = none ↔ Affinity.is_named properties name = false) ∧ ∀ v, Affinity.is_named_with properties name v = true → value = some v := by
  have hm : ∀ x, x ∈ (properties.filter (·.1 == name)).toList ↔ x ∈ properties.toList ∧ x.1 = name := by
    intro x; simp
  have named : Affinity.is_named properties name = false ↔ (properties.filter (·.1 == name)).toList = [] := by
    simp only [Affinity.is_named, List.any_eq_false, decide_eq_true_eq, List.eq_nil_iff_forall_not_mem, hm, not_and]
  have with_ (v : String) : Affinity.is_named_with properties name v = true ↔ (name, v) ∈ (properties.filter (·.1 == name)).toList := by
    simp [Affinity.is_named_with, hm]
  unfold valueOf at h
  rw [named]
  simp only [with_]
  generalize (properties.filter (·.1 == name)).toList = l at h
  match l, h with
  | [], h => cases h; exact ⟨by simp, fun v hv => by cases hv⟩
  | [p], h =>
    cases h
    refine ⟨by simp, fun v hv => ?_⟩
    obtain rfl := List.mem_singleton.mp hv
    rfl

/-- What is read of a property that may be there, whatever its name is put before when it is refused. -/
theorem mapM_inProperty {α : Type} {f : String → Except String α} {name : String} {value : Option String} {read : Option α}
    (h : value.mapM (fun s => inProperty name (f s)) = .ok read) : value.mapM f = .ok read := by
  cases value with
  | none => exact h
  | some v =>
    simp only [Option.mapM] at h ⊢
    cases hf : f v with
    | error e => rw [hf] at h; cases h
    | ok a => rw [hf] at h; exact h

/-- What is made of the properties that an action is placed by: the parts that `devices` is read as, and the type that `within` is. -/
theorem wantedOf_asked {properties : names_and_values} {key : String} {w : Wanted} (h : wantedOf properties key = .ok w) :
    ∃ (devices within : Option String) (parts : Option (List Part)) (type : Option String),
      valueOf properties "devices" = .ok devices ∧ devices.mapM readParts = .ok parts ∧
      valueOf properties "within" = .ok within ∧ within.mapM readType = .ok type ∧
      w.asked = { parts := parts.getD Asked.default.parts, within := type } ∧ w.says = (parts.isSome || type.isSome) := by
  unfold wantedOf at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h
  · cases h
  · rename_i devices hd
    split at h
    · cases h
    · rename_i parts hp
      split at h
      · cases h
      · rename_i within hw
        split at h
        · cases h
        · rename_i type ht
          refine ⟨devices, within, parts, type, hd, mapM_inProperty hp, hw, mapM_inProperty ht, ?_⟩
          repeat' split at h
          all_goals first | (cases h; exact ⟨rfl, rfl⟩) | cases h

theorem placing_kept (properties : names_and_values) (name : String) (hn : name ∈ placing) :
    valueOf (forPlacing properties) name = valueOf properties name := by
  unfold valueOf forPlacing
  have : (properties.filter fun p => placing.contains p.1).filter (·.1 == name) = properties.filter (·.1 == name) := by
    apply Array.ext'
    simp only [Array.toList_filter, List.filter_filter]
    apply List.filter_congr
    intro x _
    by_cases e : x.1 = name
    · simp [e, hn]
    · simp [e]
  rw [this]

/-- What an accepted action asks for, by the values of `devices` and `within`. -/
theorem wanted_asked {properties : names_and_values} {w : Wanted} (h : Affinity.platform_of properties = .ok w) :
    ∃ (devices within : Option String) (parts : Option (List Part)) (type : Option String),
      valueOf properties "devices" = .ok devices ∧ devices.mapM readParts = .ok parts ∧
      valueOf properties "within" = .ok within ∧ within.mapM readType = .ok type ∧
      w.asked = { parts := parts.getD Asked.default.parts, within := type } ∧ w.says = (parts.isSome || type.isSome) := by
  unfold Affinity.platform_of wanted at h
  split at h
  · cases h
  · have := wantedOf_asked h
    rwa [placing_kept _ _ (by decide), placing_kept _ _ (by decide)] at this

#property prop_an_action_asks_for_what_devices_says by
  intro properties said
  simp only [prop_an_action_asks_for_what_devices_says]
  cases hw : Affinity.platform_of properties with
  | error e => simp [Affinity.is_accepted, CStyle.CCond.isTrue]
  | ok w =>
    obtain ⟨devices, within, parts, type, hd, hp, -, -, ha, -⟩ := wanted_asked hw
    obtain ⟨h1, h2⟩ := valueOf_ok hd
    by_cases hn : Affinity.is_named properties DEVICES_PROPERTY = true
    · by_cases hs : Affinity.is_named_with properties DEVICES_PROPERTY said = true
      · obtain rfl := h2 said hs
        have : are_parts (parts_of said) w.asked.parts = true := by
          cases hr : readParts said with
          | error e => simp only [Option.mapM, hr] at hp; cases hp
          | ok got =>
            simp only [Option.mapM, hr] at hp
            cases hp
            simp [are_parts, parts_of, hr, ha]
        simp [Affinity.is_accepted, CStyle.CCond.isTrue, hn, hs, parts_wanted, this]
      · simp [Affinity.is_accepted, CStyle.CCond.isTrue, hn, hs]
    · have hn : Affinity.is_named properties DEVICES_PROPERTY = false := by simpa using hn
      obtain rfl := h1.mpr hn
      cases hp
      simp [Affinity.is_accepted, CStyle.CCond.isTrue, hn, parts_wanted, ha, are_same_parts, one_cpu_anywhere, Asked.default]

#property prop_an_action_names_the_type_that_within_says by
  intro properties said
  simp only [prop_an_action_names_the_type_that_within_says]
  cases hw : Affinity.platform_of properties with
  | error e => simp [Affinity.is_accepted, CStyle.CCond.isTrue]
  | ok w =>
    obtain ⟨devices, within, parts, type, -, -, hd, hp, ha, -⟩ := wanted_asked hw
    obtain ⟨h1, h2⟩ := valueOf_ok hd
    by_cases hn : Affinity.is_named properties WITHIN_PROPERTY = true
    · by_cases hs : Affinity.is_named_with properties WITHIN_PROPERTY said = true
      · obtain rfl := h2 said hs
        have : is_said_type (type_of said) w.asked.within = true := by
          cases hr : readType said with
          | error e => simp only [Option.mapM, hr] at hp; cases hp
          | ok got =>
            simp only [Option.mapM, hr] at hp
            cases hp
            simp [is_said_type, type_of, hr, ha]
        simp [Affinity.is_accepted, CStyle.CCond.isTrue, hn, hs, within_wanted, this]
      · simp [Affinity.is_accepted, CStyle.CCond.isTrue, hn, hs]
    · have hn : Affinity.is_named properties WITHIN_PROPERTY = false := by simpa using hn
      obtain rfl := h1.mpr hn
      cases hp
      simp [Affinity.is_accepted, CStyle.CCond.isTrue, hn, within_wanted, ha, names_no_type]

/-- What is read of a property that may be there is there exactly if the property is. -/
theorem mapM_isSome {α : Type} {f : String → Except String α} {value : Option String} {read : Option α}
    (h : value.mapM f = .ok read) : read.isSome = value.isSome := by
  cases value with
  | none => cases h; rfl
  | some v =>
    simp only [Option.mapM] at h
    cases hf : f v with
    | error e => rw [hf] at h; cases h
    | ok a => rw [hf] at h; cases h; rfl

#property prop_an_action_is_told_its_devices_if_it_says_which by
  intro properties
  simp only [prop_an_action_is_told_its_devices_if_it_says_which]
  cases hw : Affinity.platform_of properties with
  | error e => simp [Affinity.is_accepted, CStyle.CCond.isTrue]
  | ok w =>
    obtain ⟨devices, within, parts, type, hd, hp, hv, ht, -, hs⟩ := wanted_asked hw
    have named {name : String} {value : Option String} (h : valueOf properties name = .ok value) :
        value.isSome = Affinity.is_named properties name := by
      have := (valueOf_ok h).1
      cases value with
      | none => simp [this.mp rfl]
      | some v =>
        cases hn : Affinity.is_named properties name with
        | false => cases this.mpr hn
        | true => rfl
    simp [Affinity.is_accepted, CStyle.CCond.isTrue, wants_to_know, hs, mapM_isSome hp, mapM_isSome ht, named hd,
        named hv,
      DEVICES_PROPERTY, WITHIN_PROPERTY]

/-! ## No kind that is read ends in a digit -/

mutual

/-- Whether no kind of the devices of an item ends in a digit, and the same of items. -/
def Platform.Item.plain : Item → Prop
  | .devices _ kind => endsInDigit kind = false
  | .groups _ _ items => Platform.Item.plainAll items

def Platform.Item.plainAll : List Item → Prop
  | [] => True
  | item :: rest => item.plain ∧ Platform.Item.plainAll rest

end

mutual

theorem item_plain : ∀ (i : Item) (ts r : List Token), past_item i ts = some r → i.plain
  | .devices count kind, ts, r, h => by
    simp only [past_item] at h
    split at h
    · cases h
    · rename_i he
      rw [Item.plain, ← ends_in_digit_eq]
      simpa using he
  | .groups count type inner, ts, r, h => by
    simp only [past_item, Option.bind_eq_some_iff] at h
    obtain ⟨t3, ⟨t2, ⟨t1, hc, h1⟩, hi⟩, h3⟩ := h
    rw [Item.plain]
    exact items_plain inner t2 t3 hi

theorem items_plain : ∀ (l : List Item) (ts r : List Token), past_items l ts = some r → Item.plainAll l
  | [], ts, r, h => by simp [past_items] at h
  | first :: more, ts, r, h => by
    rw [Item.plainAll]
    rcases hm : more with _ | ⟨x, xs⟩
    · rw [hm, past_items] at h
      exact ⟨item_plain first ts r h, by rw [Item.plainAll]; trivial⟩
    · rw [hm, past_items] at h
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨t2, ⟨t1, hf, h1⟩, hr⟩ := h
      exact ⟨item_plain first ts t1 hf, hm ▸ items_plain more t2 r (hm ▸ hr)⟩

end

mutual

/-- One more item with such kinds leaves a layout with such kinds. -/
theorem lay_plain : ∀ (item : Item) (parent : Nat) (l : Layout), item.plain → (∀ x ∈ l.devices, endsInDigit x.1 = false) →
    ∀ x ∈ (item.lay parent l).devices, endsInDigit x.1 = false
  | .devices n kind, parent, l, hp, h => by
    rw [Item.plain] at hp
    simp only [Item.lay]
    rw [(devices_push l n kind parent).2]
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact h x hx
    · rw [(List.mem_replicate.mp hx).2]; exact hp
  | .groups n type items, parent, l, hp, h => by
    rw [Item.plain] at hp
    simp only [Item.lay]
    induction n with
    | zero => exact h
    | succ n ih =>
      rw [times]
      generalize times _ n l = m at ih ⊢
      exact layAll_plain items m.next _ hp (by rw [(groups_push m type parent).2]; exact ih)

theorem layAll_plain : ∀ (items : List Item) (parent : Nat) (l : Layout), Item.plainAll items →
    (∀ x ∈ l.devices, endsInDigit x.1 = false) → ∀ x ∈ (Item.layAll parent l items).devices, endsInDigit x.1 = false
  | [], _, l, _, h => h
  | item :: rest, parent, l, hp, h => by
    rw [Item.plainAll] at hp
    rw [Item.layAll]
    exact layAll_plain rest parent _ hp.2 (lay_plain item parent l hp.1 h)

end

#property prop_no_kind_that_is_read_ends_in_a_digit by
  intro said items
  simp only [prop_no_kind_that_is_read_ends_in_a_digit]
  by_cases ha : ¬ are_items (items_of said) items = true
  · simp [CStyle.CCond.isTrue, ha]
  have ha := Classical.not_not.mp ha
  have hr : Platform.read Platform.items maxItems said = .ok items := by
    simp only [are_items, items_of, readItems] at ha
    cases hread : Platform.read Platform.items maxItems said with
    | error e => simp [hread] at ha
    | ok all =>
      rw [hread] at ha
      by_cases hs : Item.sizeAll all > maxSize
      · simp [hs] at ha
      · simp only [hs, if_false] at ha
        rw [(sameAll_iff _ _).mp ha]
  obtain ⟨ts, -, hi⟩ := (read_ok _ _ _ _).mp hr
  have plain := layAll_plain items 0 {} (items_plain _ _ _ (items_says _ _ _ _ hi).1) (fun x hx => by simp [Layout.devices] at hx)
  have : has_no_kind_ending_in_digit items = true := by
    simp only [has_no_kind_ending_in_digit, List.all_eq_true, Layout.kinds, List.mem_map, Bool.not_eq_true', ends_in_digit_eq]
    rintro k ⟨x, hx, rfl⟩
    exact plain x hx
  simp [CStyle.CCond.isTrue, ha, this]

#witness witness_groups_in_groups_in_groups_are_laid_out

/-! ## Machines -/

/-- `nodes` is read as a number exactly if Lean takes it for that one, and it is from 1 to 64. -/
theorem nodesOf_ok (said : String) (k : Nat) :
    nodesOf said = .ok k ↔ said.trimAscii.toString.toNat? = some k ∧ 1 ≤ k ∧ k ≤ 64 := by
  unfold nodesOf
  cases said.trimAscii.toString.toNat? with
  | none => simp
  | some m =>
    dsimp only
    split
    · rename_i hc
      simp [maxNodes] at hc
      constructor
      · intro h; cases h
      · rintro ⟨h, h1, h2⟩; cases h; omega
    · rename_i hc
      simp [maxNodes] at hc
      constructor
      · intro h; cases h; exact ⟨rfl, by omega, by omega⟩
      · rintro ⟨h, _, _⟩; cases h; rfl

#property prop_nodes_is_a_number_from_1_to_64 by
  intro said n
  have key : is_nodes (nodes_of said) n =
      (is_same_number (number_without_blanks_for_lean said) (number_as_read n) && decide (n ≥ 1) && decide (n ≤ most_nodes)) := by
    have h64 : most_nodes.toNat = 64 := by decide
    have h1 : (1 : UInt32).toNat = 1 := rfl
    have hr : is_nodes (nodes_of said) n = true ↔ nodesOf said = .ok n.toNat := by
      simp only [is_nodes, nodes_of]
      cases nodesOf said <;> simp
    rw [Bool.eq_iff_iff, hr, nodesOf_ok]
    simp only [is_same_number, number_without_blanks_for_lean, number_as_read, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq,
      UInt32.le_iff_toNat_le, ge_iff_le, h64, h1, and_assoc]
  simp [prop_nodes_is_a_number_from_1_to_64, key]

/-- What is made of `nodes` and `nodes-within`, and that they go with nothing else. -/
theorem wantedOf_nodes {properties : names_and_values} {key : String} {w : Wanted} (h : wantedOf properties key = .ok w) :
    ∃ (nodes within : Option String), valueOf properties "nodes" = .ok nodes ∧ nodes.mapM nodesOf = .ok w.nodes ∧
      valueOf properties "nodes-within" = .ok within ∧ within.mapM readType = .ok w.nodesWithin ∧
      (w.nodes.isNone && w.nodesWithin.isSome) = false ∧ (w.nodes.isSome && w.says) = false := by
  unfold wantedOf at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  rename_i nodes hn
  split at h
  · cases h
  rename_i count hc
  split at h
  · cases h
  rename_i within hw
  split at h
  · cases h
  rename_i type ht
  split at h
  · cases h
  rename_i c1
  split at h
  · cases h
  rename_i c2
  split at h
  · cases h
  split at h
  · cases h
  cases h
  exact ⟨nodes, within, hn, hc, hw, mapM_inProperty ht, by simpa using c1, by simpa using c2⟩

theorem wanted_nodes {properties : names_and_values} {w : Wanted} (h : Affinity.platform_of properties = .ok w) :
    ∃ (nodes within : Option String), valueOf properties "nodes" = .ok nodes ∧ nodes.mapM nodesOf = .ok w.nodes ∧
      valueOf properties "nodes-within" = .ok within ∧ within.mapM readType = .ok w.nodesWithin ∧
      (w.nodes.isNone && w.nodesWithin.isSome) = false ∧ (w.nodes.isSome && w.says) = false := by
  unfold Affinity.platform_of wanted at h
  split at h
  · cases h
  · have := wantedOf_nodes h
    rwa [placing_kept _ _ (by decide), placing_kept _ _ (by decide)] at this

/-- Whether a property has a value is whether it is named. -/
theorem value_named {properties : names_and_values} {name : String} {value : Option String}
    (h : valueOf properties name = .ok value) : value.isSome = Affinity.is_named properties name := by
  have := (valueOf_ok h).1
  cases value with
  | none => simp [this.mp rfl]
  | some v =>
    cases hn : Affinity.is_named properties name with
    | false => cases this.mpr hn
    | true => rfl

#property prop_an_action_has_as_many_machines_as_nodes_says by
  intro properties said
  simp only [prop_an_action_has_as_many_machines_as_nodes_says]
  cases hw : Affinity.platform_of properties with
  | error e => simp [Affinity.is_accepted, CStyle.CCond.isTrue]
  | ok w =>
    obtain ⟨vn, -, hn, hc, -, -, -, -⟩ := wanted_nodes hw
    have a : Affinity.is_named properties NODES_PROPERTY = false → says_no_nodes w.nodes = true := by
      intro h
      have := mapM_isSome hc
      rw [value_named hn, show Affinity.is_named properties "nodes" = false from h] at this
      simpa [says_no_nodes] using this
    have c : Affinity.is_named_with properties NODES_PROPERTY said = true → is_said_nodes (nodes_of said) w.nodes = true := by
      intro h
      obtain rfl := (valueOf_ok hn).2 said h
      simp only [Option.mapM] at hc
      cases hr : nodesOf said with
      | error e => rw [hr] at hc; cases hc
      | ok got =>
        rw [hr] at hc
        have e : some got = w.nodes := Except.ok.inj hc
        simp [is_said_nodes, nodes_of, hr, ← e]
    cases h1 : Affinity.is_named properties NODES_PROPERTY <;> cases h2 : Affinity.is_named_with properties NODES_PROPERTY said <;>
      simp [Affinity.is_accepted, CStyle.CCond.isTrue, nodes_wanted, h1, h2, a, c]

#property prop_an_action_has_its_machines_where_nodes_within_says by
  intro properties said
  simp only [prop_an_action_has_its_machines_where_nodes_within_says]
  cases hw : Affinity.platform_of properties with
  | error e => simp [Affinity.is_accepted, CStyle.CCond.isTrue]
  | ok w =>
    obtain ⟨-, vw, -, -, hv, ht, -, -⟩ := wanted_nodes hw
    have b : Affinity.is_named properties NODES_WITHIN_PROPERTY = false → names_no_type w.nodesWithin = true := by
      intro h
      have := mapM_isSome ht
      rw [value_named hv, show Affinity.is_named properties "nodes-within" = false from h] at this
      simpa [names_no_type] using this
    have d : Affinity.is_named_with properties NODES_WITHIN_PROPERTY said = true → is_said_type (type_of said) w.nodesWithin = true := by
      intro h
      obtain rfl := (valueOf_ok hv).2 said h
      simp only [Option.mapM] at ht
      cases hr : readType said with
      | error e => rw [hr] at ht; cases ht
      | ok got =>
        rw [hr] at ht
        have e : some got = w.nodesWithin := Except.ok.inj ht
        simp [is_said_type, type_of, hr, ← e]
    cases h1 : Affinity.is_named properties NODES_WITHIN_PROPERTY <;>
      cases h2 : Affinity.is_named_with properties NODES_WITHIN_PROPERTY said <;>
      simp [Affinity.is_accepted, CStyle.CCond.isTrue, nodes_within_wanted, h1, h2, b, d]

/-! ## When an action is accepted -/

/-- A text has no more characters than bytes. -/
theorem length_le_bytes : ∀ (cs : List Char), cs.length ≤ (String.ofList cs).utf8ByteSize
  | [] => Nat.zero_le _
  | c :: cs => by
    have := length_le_bytes cs
    have hc := Char.utf8Size_pos c
    rw [show String.ofList (c :: cs) = String.ofList ([c] ++ cs) from rfl, String.ofList_append, String.utf8ByteSize_append,
      ← String.singleton_eq_ofList, String.utf8ByteSize_singleton]
    simp only [List.length_cons]
    omega

/-- There are no more words than characters, with the word that has begun. -/
theorem scanned_few : ∀ (cs letters : List Char) (ts : List Token), scanned letters cs = some ts →
    ts.length ≤ cs.length + (wordOf letters).length := by
  intro cs
  induction cs with
  | nil =>
    intro letters ts h
    simp only [scanned] at h
    split at h
    · cases h
    · cases h; simp
  | cons c rest ih =>
    intro letters ts h
    simp only [scanned] at h
    split at h
    · have := ih _ _ h
      have one : (wordOf (c :: letters)).length = 1 := by simp [wordOf]
      simp only [List.length_cons]
      omega
    · split at h
      · cases h
      · split at h
        · cases h
        · obtain ⟨more, hm, rfl⟩ := Option.map_eq_some_iff.mp h
          have := ih _ _ hm
          have none : (wordOf ([] : List Char)).length = 0 := by simp [wordOf]
          simp only [List.length_append, List.length_cons]
          split <;> simp <;> omega

/-- A text has no more words than it may have bytes. -/
theorem tokens_few {s : String} {most : Nat} {ts : List Token} (h : (tokens s most).toOption = some ts) : ts.length ≤ most := by
  rw [tokens_eq] at h
  split at h
  · cases h
  · have h1 := scanned_few _ _ _ h
    have h2 := length_le_bytes s.toList
    rw [String.ofList_toList] at h2
    simp only [wordOf, List.isEmpty_nil, ite_true, List.length_nil] at h1
    omega

/-- How many names parts have at most: the kinds that they ask for, and the types that they name. -/
def namesIn (ps : List Part) : Nat := (ps.map fun p => p.demands.length + p.type.toList.length).sum

/-- A count is a million at most, and takes a word. -/
theorem counted_room {count : Nat} {name : String} {ts r : List String} (h : past_counted count name ts = some r) :
    count ≤ 1000000 ∧ r.length + 1 ≤ ts.length := by
  unfold past_counted at h
  split at h
  · cases h
  · split at h
    · split at h
      · rename_i hc; cases h; exact ⟨by have h1 : count = 1 := hc.1; omega, by simp⟩
      · cases h
    · split at h
      · cases h
      · split at h
        · rename_i hc; cases h; exact ⟨hc.1 ▸ hc.2.1, by simp⟩
        · cases h

/-- Each kind that a part asks for takes a word, and there is a word between two. -/
theorem demands_room : ∀ (ds : List (Nat × String)) (ts r : List Token), past_demands ds ts = some r →
    (∀ d ∈ ds, d.1 ≤ 1000000) ∧ r.length + 2 * ds.length ≤ ts.length + 1
  | [], ts, r, h => by simp [past_demands] at h
  | d :: more, ts, r, h => by
    rcases hm : more with _ | ⟨x, xs⟩
    · rw [hm, past_demands] at h
      obtain ⟨c, l⟩ := counted_room h
      exact ⟨by simpa using c, by simp only [List.length_cons, List.length_nil]; omega⟩
    · rw [hm, past_demands] at h
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨t2, ⟨t1, hf, h1⟩, hr⟩ := h
      obtain rfl := past_word_iff.mp h1
      obtain ⟨c, l⟩ := counted_room hf
      obtain ⟨cs, ls⟩ := demands_room more t2 r (hm ▸ hr)
      rw [hm] at cs ls
      simp only [List.length_cons] at l ls ⊢
      refine ⟨fun e he => ?_, by omega⟩
      rcases List.mem_cons.mp he with rfl | he
      · exact c
      · exact cs e he

theorem part_room (p : Part) (ts r : List Token) (h : past_part p ts = some r) :
    p.demands ≠ [] ∧ (∀ d ∈ p.demands, d.1 ≤ 1000000) ∧ r.length + 2 * (p.demands.length + p.type.toList.length) ≤ ts.length + 1 := by
  obtain ⟨ds, type⟩ := p
  simp only [past_part, Option.bind_eq_some_iff] at h
  obtain ⟨t1, hd, h⟩ := h
  obtain ⟨c, l⟩ := demands_room ds ts t1 hd
  have ne : ds ≠ [] := by rintro rfl; simp [past_demands] at hd
  cases type with
  | none => cases h; exact ⟨ne, c, by simpa using l⟩
  | some t =>
    simp only [Option.bind_eq_some_iff] at h
    obtain ⟨t2, h1, h2⟩ := h
    obtain rfl := past_word_iff.mp h1
    split at h2
    · obtain rfl := past_word_iff.mp h2
      exact ⟨ne, c, by simp only [List.length_cons, Option.toList_some, List.length_nil] at l ⊢; omega⟩
    · cases h2

/-- So the parts that words say have at most half as many names as there are words, and one: each asks for something, and for no more
of a kind than a million. -/
theorem parts_room : ∀ (l : List Part) (ts r : List Token), past_parts l ts = some r →
    (∀ p ∈ l, p.demands ≠ [] ∧ ∀ d ∈ p.demands, d.1 ≤ 1000000) ∧ r.length + 2 * namesIn l ≤ ts.length + 1
  | [], ts, r, h => by simp [past_parts] at h
  | first :: more, ts, r, h => by
    rcases hm : more with _ | ⟨x, xs⟩
    · rw [hm, past_parts] at h
      obtain ⟨ne, c, len⟩ := part_room first ts r h
      exact ⟨fun p hp => by obtain rfl := List.mem_singleton.mp hp; exact ⟨ne, c⟩, by simpa [namesIn] using len⟩
    · rw [hm, past_parts] at h
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨t2, ⟨t1, hf, h1⟩, hr⟩ := h
      obtain rfl := past_word_iff.mp h1
      obtain ⟨ne, c, len⟩ := part_room first ts _ hf
      obtain ⟨cs, lens⟩ := parts_room more t2 r (hm ▸ hr)
      rw [hm] at cs lens
      refine ⟨fun p hp => ?_, ?_⟩
      · rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨ne, c⟩
        · exact cs p hp
      · simp only [namesIn, List.map_cons, List.sum_cons, List.length_cons] at len lens ⊢
        omega

/-- There are no more parts, and no more kinds in one, than names, if each part asks for something. -/
theorem namesIn_most : ∀ (ps : List Part), (∀ p ∈ ps, p.demands ≠ []) → ps.length ≤ namesIn ps ∧ ∀ p ∈ ps, p.demands.length ≤ namesIn ps
  | [], _ => by simp [namesIn]
  | p :: ps, h => by
    obtain ⟨h1, h2⟩ := namesIn_most ps fun q hq => h q (.tail _ hq)
    have := List.length_pos_iff.mpr (h p (.head _))
    simp only [namesIn, List.map_cons, List.sum_cons, List.length_cons] at h1 h2 ⊢
    refine ⟨by omega, fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · omega
    · have := h2 q hq; omega

/-- What an action asks for has no more names than what the parts have at most, and one for the type that it names for all. -/
theorem names_few (a : Asked) : a.names.length ≤ namesIn a.parts + 1 := by
  have h : ∀ ps : List Part,
      (ps.flatMap fun p => (p.demands.filter (·.1 != 0)).map (·.2) ++ p.type.toList).length ≤ namesIn ps := by
    intro ps
    induction ps with
    | nil => simp [namesIn]
    | cons p ps ih =>
      have := List.length_filter_le (fun d : Nat × String => d.1 != 0) p.demands
      simp only [List.flatMap_cons, List.length_append, List.length_map, namesIn, List.map_cons, List.sum_cons] at ih ⊢
      omega
  have := h a.parts
  cases hw : a.within <;> simp only [Asked.names, hw, List.length_append, Option.toList_none, Option.toList_some, List.length_nil,
    List.length_cons] <;> omega

/-- What an action asks for with `devices` that is read, or without `devices`: few names, parts and kinds, and no number that is
too large for the queue's. -/
structure Platform.Asked.Small (a : Asked) : Prop where
  names : a.names.length ≤ 1000
  parts : a.parts.length < UInt32.size
  demands : ∀ p ∈ a.parts, p.demands.length < UInt32.size ∧ ∀ d ∈ p.demands, d.1 < UInt32.size

theorem asked_small {devices : Option String} {parts : Option (List Part)} (h : devices.mapM readParts = .ok parts)
    (type : Option String) : ({ parts := parts.getD Asked.default.parts, within := type } : Asked).Small := by
  cases devices with
  | none =>
    cases h
    exact ⟨by cases type <;> simp [Asked.names, Asked.default], by simp [Asked.default, UInt32.size],
      by simp [Asked.default, UInt32.size]⟩
  | some said =>
    simp only [Option.mapM] at h
    cases hr : readParts said with
    | error e => rw [hr] at h; cases h
    | ok ps =>
      rw [hr] at h
      cases h
      have hn := names_few { parts := ps, within := type }
      rw [readParts, read_ok] at hr
      obtain ⟨ts, ht, hp⟩ := hr
      obtain ⟨c, len⟩ := parts_room ps ts [] (parts_says _ _ _ _ hp).1
      have := tokens_few ht
      obtain ⟨l1, l2⟩ := namesIn_most ps fun p hp => (c p hp).1
      simp only [maxAsked, List.length_nil, Option.getD_some] at this len hn ⊢
      refine ⟨by omega, by simp only [UInt32.size]; omega, fun p hp => ⟨?_, fun d hd => ?_⟩⟩
      · have := l2 p hp; simp only [UInt32.size]; omega
      · have := (c p hp).2 d hd; simp only [UInt32.size]; omega

/-- The request of what has few names is made, with no names before it: there is room for them. It is the request by the numbers
that the names have then. -/
theorem request_runs (a : Asked) (h : a.names.length ≤ 1000) : ∃ names : Names, a.request.run' {} = .ok (requestWith names.at a) := by
  have t := takes_request a {}
  cases hr : a.request {} with
  | error e =>
    rw [hr] at t
    obtain ⟨-, all, nodup, -, sub, -, many⟩ := t
    have : all.length ≤ a.names.length := nodup.length_le_of_subset fun s hs => (sub s hs).resolve_left (by simp)
    simp [maxNames, UInt32.size] at many
    omega
  | ok r =>
    obtain ⟨request, after⟩ := r
    refine ⟨after, ?_⟩
    rw [← (request_made_eq hr).1]
    show (fun p => p.1) <$> a.request {} = _
    rw [hr]
    rfl

/-- What a part asks for in a request: nothing of a kind is left out. -/
def demandsWith (g : String → UInt32) (ds : List (Nat × String)) : List device_demand :=
  (ds.filter (·.1 != 0)).map fun d => ((Inhabited.default : device_demand).modify_kind fun _ => g d.2).modify_count fun _ => d.1.toUInt32

/-- A part of a request is valid exactly if it asks for something, of 16 kinds at most. -/
theorem part_fits (g : String → UInt32) (type : UInt32) (ds : List (Nat × String)) (hl : ds.length < UInt32.size)
    (hd : ∀ d ∈ ds, d.1 < UInt32.size) :
    part_valid { type := type, n_demands := (demandsWith g ds).length.toUInt32, demands := (demandsWith g ds).toArray } =
      (decide ((ds.filter (·.1 != 0)).length ≠ 0) && decide ((ds.filter (·.1 != 0)).length ≤ 16)) := by
  unfold demandsWith
  have hf := List.length_filter_le (fun d : Nat × String => d.1 != 0) ds
  have hs : UInt32.size = 4294967296 := rfl
  have hn : ((ds.filter (·.1 != 0)).length.toUInt32).toNat = (ds.filter (·.1 != 0)).length := by
    simp only [Nat.toUInt32, UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt (by omega)
  rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  constructor
  · intro h
    have few := Placement.part_valid_few h
    obtain ⟨i, hi, -⟩ := Placement.part_valid_spec h
    simp only [List.length_map, hn] at few hi
    exact ⟨by omega, few⟩
  · rintro ⟨h0, h16⟩
    refine Placement.part_valid_of (by simpa only [List.length_map, hn] using h16) ⟨0, by simp only [List.length_map, hn]; omega, ?_⟩
    obtain ⟨d, hD⟩ : ∃ d, (ds.filter (·.1 != 0))[0]? = some d := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have hm := List.mem_filter.mp (List.mem_of_getElem? hD)
    have := hd d hm.1
    have ne : d.1 ≠ 0 := by simpa using hm.2
    have e : d.1.toUInt32.toNat = d.1 := by simp only [Nat.toUInt32, UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt this
    simp only [List.getElem!_toArray, List.getElem!_eq_getElem?_getD, List.getElem?_map, hD, Option.map_some, Option.getD_some]
    simpa [e] using ne

/-- The request of what is asked for is valid exactly if the parts fit a request. -/
theorem request_fits (g : String → UInt32) (a : Asked) (h : a.Small) :
    request_valid (requestWith g a) = fit_request a.parts MAX_REQUEST_PARTS MAX_PART_DEMANDS := by
  have h8 : MAX_REQUEST_PARTS.toNat = 8 := rfl
  have h16 : MAX_PART_DEMANDS.toNat = 16 := rfl
  have hn : (requestWith g a).n_parts.toNat = a.parts.length := by
    simp only [requestWith, List.length_map, Nat.toUInt32, UInt32.toNat_ofNat']; exact Nat.mod_eq_of_lt h.parts
  have part (i : Nat) (p : Part) (hp : a.parts[i]? = some p) : part_valid (requestWith g a).parts[i]! =
      (decide ((p.demands.filter (·.1 != 0)).length ≠ 0) && decide ((p.demands.filter (·.1 != 0)).length ≤ 16)) := by
    have hm := h.demands p (List.mem_of_getElem? hp)
    simp only [requestWith, List.getElem!_toArray, List.getElem!_eq_getElem?_getD, List.getElem?_map, hp, Option.map_some,
      Option.getD_some]
    exact part_fits g _ p.demands hm.1 hm.2
  rw [Bool.eq_iff_iff]
  simp only [fit_request, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, h8, h16]
  constructor
  · intro hv
    obtain ⟨few, parts⟩ := Placement.request_valid_spec hv
    rw [hn] at few parts
    refine ⟨few, fun p hp => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp
    have := parts i hi
    rw [part i _ (List.getElem?_eq_getElem hi)] at this
    simpa using this
  · rintro ⟨few, parts⟩
    refine Placement.request_valid_of (by rw [hn]; exact few) fun i hi => ?_
    rw [hn] at hi
    rw [part i _ (List.getElem?_eq_getElem hi)]
    simpa using parts _ (List.getElem_mem hi)

/-- A property that is not named twice has the value that it is named with first, and one that is has none. -/
theorem valueOf_eq (properties : names_and_values) (name : String) :
    valueOf properties name = if Affinity.is_named_twice properties name = true then .error s!"the property {name} is there twice"
      else .ok (value_said properties name) := by
  have e : (fun p : String × String => p.1 == name) = fun p => decide (p.1 = name) := rfl
  unfold valueOf Affinity.is_named_twice value_said
  rw [Array.toList_filter, e, ← List.head?_filter]
  generalize properties.toList.filter (fun p => decide (p.1 = name)) = l
  match l with
  | [] => simp
  | [p] => simp
  | p :: q :: l => simp

/-- What is read of a property that may be there, with its name before what is wrong. -/
theorem inProperty_mapM {α : Type} {f : String → Except String α} {name : String} {value : Option String} {read : Option α}
    (h : value.mapM f = .ok read) : value.mapM (fun s => inProperty name (f s)) = .ok read := by
  cases value with
  | none => exact h
  | some v =>
    simp only [Option.mapM] at h ⊢
    cases hf : f v with
    | error e => rw [hf] at h; cases h
    | ok a => rw [hf] at h; exact h

/-- A text that may be there can be read exactly if reading it gives something. -/
theorem mapM_reads {α : Type} (f : String → Except String α) (value : Option String) :
    (value.all fun s => (f s).toOption.isSome) = true ↔ ∃ read, value.mapM f = .ok read := by
  cases value with
  | none => exact ⟨fun _ => ⟨none, rfl⟩, fun _ => rfl⟩
  | some v =>
    simp only [Option.all_some, Option.mapM]
    cases f v with
    | error e => simp [Except.toOption, Functor.map, Except.map]
    | ok a => simp [Except.toOption, Functor.map, Except.map]

/-- When the properties that an action is placed by are accepted: each is there once at most and is read, `nodes-within` is with
`nodes` and `nodes` without `devices` and `within`, and the request of what is asked for is made and is valid. -/
theorem wantedOf_ok (properties : names_and_values) (key : String) :
    Affinity.is_accepted (wantedOf properties key) = true ↔
      ∃ (devices within nodes nodesWithin : Option String) (parts : Option (List Part)) (type : Option String)
        (count : Option Nat) (place : Option String),
        valueOf properties "devices" = .ok devices ∧ devices.mapM readParts = .ok parts ∧
        valueOf properties "within" = .ok within ∧ within.mapM readType = .ok type ∧
        valueOf properties "nodes" = .ok nodes ∧ nodes.mapM nodesOf = .ok count ∧
        valueOf properties "nodes-within" = .ok nodesWithin ∧ nodesWithin.mapM readType = .ok place ∧
        (count.isNone && place.isSome) = false ∧ (count.isSome && (parts.isSome || type.isSome)) = false ∧
        ∃ request, ({ parts := parts.getD Asked.default.parts, within := type } : Asked).request.run' {} = .ok request ∧
          request_valid request = true := by
  constructor
  · intro h
    cases hw : wantedOf properties key with
    | error e => rw [hw] at h; cases h
    | ok w =>
      clear h
      unfold wantedOf at hw
      simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at hw
      split at hw
      · cases hw
      rename_i devices hd
      split at hw
      · cases hw
      rename_i parts hp
      split at hw
      · cases hw
      rename_i within hwi
      split at hw
      · cases hw
      rename_i type ht
      split at hw
      · cases hw
      rename_i nodes hn
      split at hw
      · cases hw
      rename_i count hc
      split at hw
      · cases hw
      rename_i nodesWithin hv
      split at hw
      · cases hw
      rename_i place hpl
      split at hw
      · cases hw
      rename_i c1
      split at hw
      · cases hw
      rename_i c2
      split at hw
      · cases hw
      rename_i request hr
      split at hw
      · cases hw
      rename_i valid
      exact ⟨devices, within, nodes, nodesWithin, parts, type, count, place, hd, mapM_inProperty hp, hwi, mapM_inProperty ht, hn, hc,
        hv, mapM_inProperty hpl, by simpa using c1, by simpa using c2, request, hr, by simpa using valid⟩
  · rintro ⟨devices, within, nodes, nodesWithin, parts, type, count, place, hd, hp, hwi, ht, hn, hc, hv, hpl, c1, c2, request, hr,
      valid⟩
    unfold wantedOf
    simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw, hd, inProperty_mapM hp, hwi,
      inProperty_mapM ht, hn, hc, hv, inProperty_mapM hpl, c1, c2, hr, valid]
    simp [Affinity.is_accepted]

/-- What is read of a property is there exactly if the property is named. -/
theorem read_named {α : Type} {f : String → Except String α} {properties : names_and_values} {name : String} {read : Option α}
    (twice : Affinity.is_named_twice properties name = false) (h : (value_said properties name).mapM f = .ok read) :
    read.isSome = Affinity.is_named properties name := by
  rw [mapM_isSome h]
  exact value_named (by rw [valueOf_eq, twice]; rfl)

/-- An action is accepted exactly if it has few properties, says none of the four twice, each that it says is read, `nodes` is said
without `devices` and `within` and `nodes-within` with `nodes`, and what it asks for fits a request. -/
theorem accepted_eq (properties : names_and_values) : Affinity.is_accepted (Affinity.platform_of properties) =
      (Affinity.are_few properties most_properties most_property_bytes &&
        !(Affinity.is_named_twice properties DEVICES_PROPERTY || Affinity.is_named_twice properties WITHIN_PROPERTY
          || Affinity.is_named_twice properties NODES_PROPERTY || Affinity.is_named_twice properties NODES_WITHIN_PROPERTY) &&
        (reads_as_parts (value_said properties DEVICES_PROPERTY) && reads_as_type (value_said properties WITHIN_PROPERTY)
          && reads_as_nodes (value_said properties NODES_PROPERTY) && reads_as_type (value_said properties NODES_WITHIN_PROPERTY)) &&
        (if Affinity.is_named properties NODES_PROPERTY = true
          then !Affinity.is_named properties DEVICES_PROPERTY && !Affinity.is_named properties WITHIN_PROPERTY
          else !Affinity.is_named properties NODES_WITHIN_PROPERTY) &&
        fit_request (parts_asked_with (value_said properties DEVICES_PROPERTY)) MAX_REQUEST_PARTS MAX_PART_DEMANDS) := by
  have parts_with {parts : Option (List Part)} (hp : (value_said properties "devices").mapM readParts = .ok parts) :
      parts_asked_with (value_said properties "devices") = parts.getD Asked.default.parts := by
    unfold parts_asked_with parts_of
    cases hv : value_said properties "devices" with
    | none => rw [hv] at hp; cases hp; rfl
    | some said =>
      rw [hv] at hp
      simp only [Option.mapM] at hp
      cases hr : readParts said with
      | error e => rw [hr] at hp; cases hp
      | ok ps => rw [hr] at hp; cases hp; simp [hr]
  have acc (x : Except String Wanted) : (∃ w, x = .ok w) ↔ Affinity.is_accepted x = true := by cases x <;> simp [Affinity.is_accepted]
  rw [Bool.eq_iff_iff, accepted_iff, acc, wantedOf_ok, ← few_iff, placing_kept _ _ (by decide), placing_kept _ _ (by decide),
    placing_kept _ _ (by decide), placing_kept _ _ (by decide), valueOf_eq, valueOf_eq, valueOf_eq, valueOf_eq]
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff, reads_as_parts, reads_as_type, reads_as_nodes, mapM_reads,
    parts_of, type_of, nodes_of, DEVICES_PROPERTY, WITHIN_PROPERTY, NODES_PROPERTY, NODES_WITHIN_PROPERTY]
  have none_some (o : Option Nat) : o.isNone = !o.isSome := by cases o <;> rfl
  constructor
  · rintro ⟨few, devices, within, nodes, nodesWithin, parts, type, count, place, hd, hp, hwi, ht, hn, hc, hv, hpl, c1, c2, request,
      hr, valid⟩
    have t1 : Affinity.is_named_twice properties "devices" = false := by
      cases t : Affinity.is_named_twice properties "devices" with | false => rfl | true => rw [t] at hd; cases hd
    have t2 : Affinity.is_named_twice properties "within" = false := by
      cases t : Affinity.is_named_twice properties "within" with | false => rfl | true => rw [t] at hwi; cases hwi
    have t3 : Affinity.is_named_twice properties "nodes" = false := by
      cases t : Affinity.is_named_twice properties "nodes" with | false => rfl | true => rw [t] at hn; cases hn
    have t4 : Affinity.is_named_twice properties "nodes-within" = false := by
      cases t : Affinity.is_named_twice properties "nodes-within" with | false => rfl | true => rw [t] at hv; cases hv
    rw [t1] at hd; rw [t2] at hwi; rw [t3] at hn; rw [t4] at hv
    cases hd; cases hwi; cases hn; cases hv
    obtain ⟨names, made⟩ := request_runs _ (asked_small hp type).names
    obtain rfl : requestWith names.at _ = request := Except.ok.inj (made.symm.trans hr)
    rw [request_fits _ _ (asked_small hp type)] at valid
    rw [none_some, read_named t3 hc, read_named t4 hpl] at c1
    rw [read_named t3 hc, read_named t1 hp, read_named t2 ht] at c2
    refine ⟨⟨⟨⟨few, ⟨⟨t1, t2⟩, t3⟩, t4⟩, ⟨⟨⟨_, hp⟩, ⟨_, ht⟩⟩, ⟨_, hc⟩⟩, ⟨_, hpl⟩⟩, ?_⟩, by rw [parts_with hp]; exact valid⟩
    rcases Bool.eq_false_or_eq_true (Affinity.is_named properties "nodes") with h1 | h1 <;>
      rcases Bool.eq_false_or_eq_true (Affinity.is_named properties "nodes-within") with h2 | h2 <;>
      rcases Bool.eq_false_or_eq_true (Affinity.is_named properties "devices") with h3 | h3 <;>
      rcases Bool.eq_false_or_eq_true (Affinity.is_named properties "within") with h4 | h4 <;>
      simp [h1, h2, h3, h4] at c1 c2 ⊢
  · rintro ⟨⟨⟨⟨few, ⟨⟨t1, t2⟩, t3⟩, t4⟩, ⟨⟨⟨parts, hp⟩, ⟨type, ht⟩⟩, ⟨count, hc⟩⟩, ⟨place, hpl⟩⟩, alone⟩, fits⟩
    obtain ⟨names, made⟩ := request_runs _ (asked_small hp type).names
    refine ⟨few, _, _, _, _, parts, type, count, place, by rw [t1]; rfl, hp, by rw [t2]; rfl, ht, by rw [t3]; rfl, hc,
      by rw [t4]; rfl, hpl, ?_, ?_, _, made, by rw [request_fits _ _ (asked_small hp type), ← parts_with hp]; exact fits⟩
    · rw [none_some, read_named t3 hc, read_named t4 hpl]
      rcases Bool.eq_false_or_eq_true (Affinity.is_named properties "nodes") with h1 | h1 <;>
        rcases Bool.eq_false_or_eq_true (Affinity.is_named properties "nodes-within") with h2 | h2 <;>
        simp [h1, h2] at alone ⊢
    · rw [read_named t3 hc, read_named t1 hp, read_named t2 ht]
      rcases Bool.eq_false_or_eq_true (Affinity.is_named properties "nodes") with h1 | h1 <;>
        rcases Bool.eq_false_or_eq_true (Affinity.is_named properties "devices") with h3 | h3 <;>
        rcases Bool.eq_false_or_eq_true (Affinity.is_named properties "within") with h4 | h4 <;>
        simp [h1, h3, h4] at alone ⊢

#property prop_an_action_is_accepted_if_what_it_says_can_be_read by
  intro properties
  cases h : Affinity.is_named properties NODES_PROPERTY <;>
    simp [prop_an_action_is_accepted_if_what_it_says_can_be_read, accepted_eq, says_one_twice, can_read_each, go_together,
      asks_for_what_fits, CStyle.CCond.isTrue, h]

#property prop_the_example_of_an_action_is_accepted by
  simp only [prop_the_example_of_an_action_is_accepted, accepted_eq]
  c_eval

/-! ## The properties of a worker -/

/-- Pieces with a character between one and the next. -/
def joined (sep : Char) : List (List Char) → List Char
  | [] => []
  | [p] => p
  | p :: q :: more => p ++ sep :: joined sep (q :: more)

theorem intercalate_eq (sep : Char) : ∀ (ps : List (List Char)), [sep].intercalate ps = joined sep ps
  | [] => rfl
  | [p] => by simp [List.intercalate, joined]
  | p :: q :: more => by
    have := intercalate_eq sep (q :: more)
    simp only [List.intercalate, List.intersperse_cons_cons, List.flatten_cons, joined] at this ⊢
    rw [this]
    simp

/-- The pieces of a text are some, have none of the character, and are the text with it between them. -/
theorem pieces_spec (sep : Char) : ∀ (cs : List Char),
    pieces sep cs ≠ [] ∧ (∀ p ∈ pieces sep cs, sep ∉ p) ∧ joined sep (pieces sep cs) = cs
  | [] => by simp [pieces, joined]
  | c :: rest => by
    obtain ⟨ne, no, all⟩ := pieces_spec sep rest
    rw [pieces]
    split
    · rename_i hc
      subst hc
      refine ⟨by simp, fun p hp => ?_, ?_⟩
      · rcases List.mem_cons.mp hp with rfl | hp
        · simp
        · exact no p hp
      · cases hr : pieces c rest with
        | nil => exact absurd hr ne
        | cons q more => rw [hr] at all; simp [joined, all]
    · rename_i hc
      cases hr : pieces sep rest with
      | nil => exact absurd hr ne
      | cons q more =>
        rw [hr] at no all
        refine ⟨by simp, fun p hp => ?_, ?_⟩
        · rcases List.mem_cons.mp hp with rfl | hp
          · intro hm
            rcases List.mem_cons.mp hm with e | hm
            · exact hc e.symm
            · exact no q (.head _) hm
          · exact no p (.tail _ hp)
        · cases more with
          | nil => simpa [joined] using all
          | cons q2 more => simpa [joined] using all

/-- A piece without the character is the one piece of itself, and the first piece of a text that has the character after it. -/
theorem pieces_one (sep : Char) : ∀ (p : List Char), sep ∉ p → pieces sep p = [p]
  | [], _ => rfl
  | c :: p, h => by rw [pieces, if_neg (fun e => h (by simp [e])), pieces_one sep p fun hm => h (.tail _ hm)]

theorem pieces_more (sep : Char) (rest : List Char) : ∀ (p : List Char), sep ∉ p → pieces sep (p ++ sep :: rest) = p :: pieces sep rest
  | [], _ => by simp [pieces]
  | c :: p, h => by
    rw [List.cons_append, pieces, if_neg (fun e => h (by simp [e])), pieces_more sep rest p fun hm => h (.tail _ hm)]

/-- And pieces without the character are the pieces of the text that has it between them. -/
theorem pieces_joined (sep : Char) : ∀ (ps : List (List Char)), ps ≠ [] → (∀ p ∈ ps, sep ∉ p) → pieces sep (joined sep ps) = ps
  | [], h, _ => absurd rfl h
  | [p], _, no => by simp only [joined]; exact pieces_one sep p (no p (.head _))
  | p :: q :: more, _, no => by
    simp only [joined]
    rw [pieces_more sep _ p (no p (.head _)), pieces_joined sep (q :: more) (by simp) fun x hx => no x (.tail _ hx)]

theorem pieces_iff (sep : Char) (cs : List Char) (ps : List (List Char)) :
    pieces sep cs = ps ↔ ps ≠ [] ∧ (∀ p ∈ ps, sep ∉ p) ∧ cs = joined sep ps := by
  constructor
  · rintro rfl
    obtain ⟨a, b, c⟩ := pieces_spec sep cs
    exact ⟨a, b, c.symm⟩
  · rintro ⟨a, b, rfl⟩
    exact pieces_joined sep ps a b

/-- A piece is read as a property exactly if it is the name, which is not empty, `=` and the value, and neither has `=`. -/
theorem property_iff (p : List Char) (x : String × String) :
    property p = .ok x ↔ p = x.1.toList ++ '=' :: x.2.toList ∧ x.1.toList ≠ [] ∧ '=' ∉ x.1.toList ∧ '=' ∉ x.2.toList := by
  unfold property
  constructor
  · intro h
    split at h
    · rename_i name value hp
      obtain ⟨-, no, all⟩ := (pieces_iff _ _ _).mp hp
      split at h
      · cases h
      · rename_i hn
        cases h
        simp only [String.toList_ofList]
        exact ⟨by simpa [joined] using all, by simpa using hn, no name (by simp), no value (by simp)⟩
    · cases h
  · rintro ⟨rfl, ne, n1, n2⟩
    have : pieces '=' (x.1.toList ++ '=' :: x.2.toList) = [x.1.toList, x.2.toList] :=
      (pieces_iff _ _ _).mpr ⟨by simp, by simpa using ⟨n1, n2⟩, by simp [joined]⟩
    rw [this]
    simp [ne, String.ofList_toList]

/-- Pieces are read as properties exactly if each is one of them, in their order. -/
theorem properties_iff : ∀ (l : List (List Char)) (r : List (String × String)),
    properties l = .ok r ↔ l = r.map (fun x => x.1.toList ++ '=' :: x.2.toList) ∧
      ∀ x ∈ r, x.1.toList ≠ [] ∧ '=' ∉ x.1.toList ∧ '=' ∉ x.2.toList
  | [], r => by cases r <;> simp [properties]
  | p :: more, r => by
    rw [properties]
    cases hp : property p with
    | error e =>
      simp only [reduceCtorEq, false_iff]
      rintro ⟨hl, hr⟩
      cases r with
      | nil => cases hl
      | cons x r =>
        simp only [List.map_cons, List.cons.injEq] at hl
        have := (property_iff p x).mpr ⟨hl.1, hr x (.head _)⟩
        rw [hp] at this; cases this
    | ok first =>
      have hf := (property_iff p first).mp hp
      cases hm : properties more with
      | error e =>
        simp only [reduceCtorEq, false_iff]
        rintro ⟨hl, hr⟩
        cases r with
        | nil => cases hl
        | cons x r =>
          simp only [List.map_cons, List.cons.injEq] at hl
          have := (properties_iff more r).mpr ⟨hl.2, fun y hy => hr y (.tail _ hy)⟩
          rw [hm] at this; cases this
      | ok rest =>
        have hr := (properties_iff more rest).mp hm
        simp only [Except.ok.injEq]
        constructor
        · rintro rfl
          exact ⟨by simp [hf.1, hr.1], fun x hx => by
            rcases List.mem_cons.mp hx with rfl | hx
            · exact hf.2
            · exact hr.2 x hx⟩
        · rintro ⟨hl, hall⟩
          cases r with
          | nil => cases hl
          | cons x r =>
            simp only [List.map_cons, List.cons.injEq] at hl
            have e1 := (property_iff p x).mpr ⟨hl.1, hall x (.head _)⟩
            have e2 := (properties_iff more r).mpr ⟨hl.2, fun y hy => hall y (.tail _ hy)⟩
            rw [hp] at e1; rw [hm] at e2
            cases e1; cases e2; rfl

/-- What a text is read as, by its characters. -/
theorem readProperties_iff (said : String) (ps : names_and_values) :
    readProperties said = .ok ps ↔ said.toList = joined ',' (ps.toList.map fun x => x.1.toList ++ '=' :: x.2.toList) ∧
      ∀ x ∈ ps.toList, x.1.toList ≠ [] ∧ (∀ c ∈ x.1.toList, c ≠ ',' ∧ c ≠ '=') ∧ ∀ c ∈ x.2.toList, c ≠ ',' ∧ c ≠ '=' := by
  have first (x : String × String) (more : List (String × String)) (hx : x.1.toList ≠ []) :
      joined ',' ((x :: more).map fun x => x.1.toList ++ '=' :: x.2.toList) ≠ [] := by
    cases more <;> simp [joined, hx]
  have arr (l : List (String × String)) : l.toArray = ps ↔ l = ps.toList := by
    constructor
    · rintro rfl; rfl
    · rintro rfl; rfl
  unfold readProperties
  by_cases he : said.isEmpty = true
  · rw [if_pos he]
    have e : said.toList = [] := by rw [String.isEmpty_iff.mp he]; rfl
    rw [e]
    constructor
    · intro h; cases h; simp [joined]
    · rintro ⟨h1, h2⟩
      obtain ⟨l⟩ := ps
      cases l with
      | nil => rfl
      | cons x more => exact absurd h1.symm (first x more (h2 x (.head _)).1)
  · rw [if_neg he]
    have ne : said.toList ≠ [] := fun e => he (String.isEmpty_iff.mpr (String.toList_inj.mp e))
    cases hr : properties (pieces ',' said.toList) with
    | error e =>
      simp only [reduceCtorEq, false_iff]
      rintro ⟨h1, h2⟩
      have hl : ps.toList ≠ [] := by rintro e; rw [e] at h1; exact ne h1
      have := (properties_iff _ ps.toList).mpr ⟨(pieces_iff _ _ _).mpr ⟨by simpa using hl, fun p hp => ?_, h1⟩, fun x hx =>
        ⟨(h2 x hx).1, fun h => ((h2 x hx).2.1 _ h).2 rfl, fun h => ((h2 x hx).2.2 _ h).2 rfl⟩⟩
      · rw [hr] at this; cases this
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
        intro hm
        rcases List.mem_append.mp hm with hm | hm
        · exact ((h2 x hx).2.1 _ hm).1 rfl
        · rcases List.mem_cons.mp hm with e | hm
          · cases e
          · exact ((h2 x hx).2.2 _ hm).1 rfl
    | ok all =>
      obtain ⟨hl, hall⟩ := (properties_iff _ _).mp hr
      obtain ⟨-, no, whole⟩ := (pieces_iff _ _ _).mp hl
      simp only [Except.ok.injEq, arr]
      constructor
      · rintro rfl
        refine ⟨whole, fun x hx => ⟨(hall x hx).1, fun c hc => ⟨?_, ?_⟩, fun c hc => ⟨?_, ?_⟩⟩⟩
        · rintro rfl; exact no _ (List.mem_map.mpr ⟨x, hx, rfl⟩) (List.mem_append_left _ hc)
        · rintro rfl; exact (hall x hx).2.1 hc
        · rintro rfl; exact no _ (List.mem_map.mpr ⟨x, hx, rfl⟩) (List.mem_append_right _ (.tail _ hc))
        · rintro rfl; exact (hall x hx).2.2 hc
      · rintro ⟨h1, h2⟩
        have hne : ps.toList ≠ [] := by rintro e; rw [e] at h1; exact ne h1
        have := (properties_iff _ ps.toList).mpr ⟨(pieces_iff _ _ _).mpr ⟨by simpa using hne, fun p hp => ?_, h1⟩, fun x hx =>
          ⟨(h2 x hx).1, fun h => ((h2 x hx).2.1 _ h).2 rfl, fun h => ((h2 x hx).2.2 _ h).2 rfl⟩⟩
        · rw [hr] at this; exact Except.ok.inj this
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
          intro hm
          rcases List.mem_append.mp hm with hm | hm
          · exact ((h2 x hx).2.1 _ hm).1 rfl
          · rcases List.mem_cons.mp hm with e | hm
            · cases e
            · exact ((h2 x hx).2.2 _ hm).1 rfl

#property prop_the_properties_of_a_worker_are_read_as_they_are_written by
  intro said properties
  have key : are_properties (properties_said_with said) properties =
      (Affinity.is_same_text said (properties_as_text properties) && can_be_written properties) := by
    have h1 : are_properties (properties_said_with said) properties = true ↔ readProperties said = .ok properties := by
      simp only [are_properties, properties_said_with]
      cases readProperties said with
      | error e => simp
      | ok got => simp
    have h2 : (properties_as_text properties).toList = joined ',' (properties.toList.map fun x => x.1.toList ++ '=' :: x.2.toList) := by
      rw [properties_as_text, String.toList_intercalate, ← intercalate_eq, List.map_map]
      congr 1
      apply List.map_congr_left
      intro x _
      simp [String.toList_append]
    rw [Bool.eq_iff_iff, h1, readProperties_iff, Bool.and_eq_true, ← h2]
    simp only [Affinity.is_same_text, decide_eq_true_eq, ← String.toList_inj, can_be_written, has_no_sign, List.all_eq_true,
        Bool.and_eq_true,
      bne_iff_ne, ne_eq, ← String.length_toList, List.length_eq_zero_iff]
    constructor
    · rintro ⟨a, b⟩; exact ⟨a, fun x hx => ⟨⟨(b x hx).1, (b x hx).2.1⟩, (b x hx).2.2⟩⟩
    · rintro ⟨a, b⟩; exact ⟨a, fun x hx => ⟨(b x hx).1.1, (b x hx).1.2, (b x hx).2⟩⟩
  simp [prop_the_properties_of_a_worker_are_read_as_they_are_written, key]

#witness witness_the_example_of_properties_is_read

/-! ## The key of a queue -/

/-- The digits of numbers below sixteen are different characters. -/
theorem digit_apart : ∀ a b : Fin 16, hexDigit a = hexDigit b → a = b := by decide

/-- What a character is written as does not begin with a quote. -/
theorem quotedChar_first (c : Char) : ∃ h t, quotedChar c = h :: t ∧ h ≠ '"' := by
  unfold quotedChar
  repeat' split
  all_goals first | exact ⟨_, _, rfl, by decide⟩ | exact ⟨_, _, rfl, by assumption⟩

/-- No character is written as what another begins with: what two are written as, with anything after, is the same only of the
same two. -/
theorem quotedChar_apart {c c' : Char} {r r' : List Char} (h : quotedChar c ++ r = quotedChar c' ++ r') : c = c' ∧ r = r' := by
  unfold quotedChar at h
  repeat' split at h
  all_goals try (simp_all; done)
  all_goals try (simp at h; obtain ⟨e, -⟩ := h; subst e; contradiction)
  rename_i h1 _ _ _ _ h2
  simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and] at h
  obtain ⟨d1, d2, hr⟩ := h
  have small {x : Char} (hx : x.toNat ≤ 31 ∨ x = '\x7f') : x.toNat < 128 := by
    rcases hx with hx | rfl
    · omega
    · decide
  have s1 := small h1
  have s2 := small h2
  have e1 := Fin.val_eq_of_eq (digit_apart ⟨c.toNat / 16, by omega⟩ ⟨c'.toNat / 16, by omega⟩ d1)
  have e2 := Fin.val_eq_of_eq (digit_apart ⟨c.toNat % 16, by omega⟩ ⟨c'.toNat % 16, by omega⟩ d2)
  simp only at e1 e2
  exact ⟨Char.toNat_inj.mp (by omega), hr⟩

/-- So a text between quotes, with anything after it, is the same only of the same text. -/
theorem quoted_apart : ∀ (l l' : List Char) (r r' : List Char),
    l.flatMap quotedChar ++ '"' :: r = l'.flatMap quotedChar ++ '"' :: r' → l = l' ∧ r = r'
  | [], [], r, r', h => by simpa using h
  | [], c :: l', r, r', h => by
    obtain ⟨x, t, e, ne⟩ := quotedChar_first c
    simp [e] at h
    exact absurd h.1.symm ne
  | c :: l, [], r, r', h => by
    obtain ⟨x, t, e, ne⟩ := quotedChar_first c
    simp [e] at h
    exact absurd h.1 ne
  | c :: l, c' :: l', r, r', h => by
    simp only [List.flatMap_cons, List.append_assoc] at h
    obtain ⟨rfl, h2⟩ := quotedChar_apart h
    obtain ⟨rfl, hr⟩ := quoted_apart l l' r r' h2
    exact ⟨rfl, hr⟩

theorem lineOf_toList (p : String × String) : (lineOf p).toList =
    '"' :: (p.1.toList.flatMap quotedChar ++ '"' :: '=' :: '"' :: (p.2.toList.flatMap quotedChar ++ ['"', '\n'])) := by
  simp [lineOf, quoted, String.toList_append]

/-- The line of a property, with anything after it, is the same only of the same property. -/
theorem lineOf_apart {p p' : String × String} {r r' : List Char} (h : (lineOf p).toList ++ r = (lineOf p').toList ++ r') :
    p = p' ∧ r = r' := by
  rw [lineOf_toList, lineOf_toList] at h
  simp only [List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
  obtain ⟨e1, h⟩ := quoted_apart _ _ _ _ h
  simp only [List.cons.injEq, true_and] at h
  obtain ⟨e2, h⟩ := quoted_apart _ _ _ _ h
  simp only [List.nil_append, List.cons.injEq, true_and] at h
  exact ⟨Prod.ext (String.toList_inj.mp e1) (String.toList_inj.mp e2), h⟩

/-- And lines one after the other are the same only of the same properties, in their order. -/
theorem lines_apart : ∀ (l l' : List (String × String)),
    (l.map lineOf).flatMap String.toList = (l'.map lineOf).flatMap String.toList → l = l'
  | [], [], _ => rfl
  | [], p :: l', h => by simp [lineOf_toList] at h
  | p :: l, [], h => by simp [lineOf_toList] at h
  | p :: l, p' :: l', h => by
    simp only [List.map_cons, List.flatMap_cons] at h
    obtain ⟨rfl, h2⟩ := lineOf_apart h
    rw [lines_apart l l' h2]

/-- Properties have one key exactly if they are the same in some order. -/
theorem keyOf_eq_iff (a b : names_and_values) : keyOf a = keyOf b ↔ a.toList.Perm b.toList := by
  unfold keyOf
  constructor
  · intro h
    have by_line (l : List (String × String)) : (l.map lineOf).mergeSort (fun x y => decide (x ≤ y)) =
        (l.mergeSort fun p q => decide (lineOf p ≤ lineOf q)).map lineOf :=
      (List.map_mergeSort (r := fun p q => decide (lineOf p ≤ lineOf q)) (s := fun x y => decide (x ≤ y)) (f := lineOf) (l := l)
        fun _ _ _ _ => rfl).symm
    rw [by_line, by_line] at h
    have := lines_apart _ _ (by simpa only [String.toList_join] using congrArg String.toList h)
    exact (List.mergeSort_perm _ _).symm.trans (by rw [this]; exact List.mergeSort_perm _ _)
  · intro h
    have sorted (l : List String) : (l.mergeSort fun x y => decide (x ≤ y)).Pairwise fun x y => decide (x ≤ y) = true :=
      List.pairwise_mergeSort (fun x y z h1 h2 => by simp only [decide_eq_true_eq] at *; exact Std.le_trans h1 h2)
        (fun x y => by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact Std.le_total) l
    congr 1
    exact List.Perm.eq_of_pairwise (fun x y _ _ h1 h2 => by simp only [decide_eq_true_eq] at *; exact Std.le_antisymm h1 h2)
      (sorted _) (sorted _) (((List.mergeSort_perm _ _).trans (h.map lineOf)).trans (List.mergeSort_perm _ _).symm)

#property prop_one_key_is_the_same_properties_in_some_order by
  intro a b
  have key : Affinity.is_same_text (key_of a) (key_of b) = are_same_in_some_order a b := by
    have e : Affinity.is_same_text (key_of a) (key_of b) = true ↔ a.toList.Perm b.toList := by
      rw [← keyOf_eq_iff]; exact decide_eq_true_iff
    rw [Bool.eq_iff_iff, e, List.perm_iff_count]
    simp only [are_same_in_some_order, List.all_eq_true, beq_iff_eq]
    constructor
    · exact fun h p _ => h p
    · intro h p
      by_cases hm : p ∈ a.toList ++ b.toList
      · exact h p hm
      · rw [List.mem_append, not_or] at hm
        rw [List.count_eq_zero.mpr hm.1, List.count_eq_zero.mpr hm.2]
  simp [prop_one_key_is_the_same_properties_in_some_order, key]

/-- What is made of an action is for the workers with the key that it is made with. -/
theorem wantedOf_key {properties : names_and_values} {key : String} {w : Wanted} (h : wantedOf properties key = .ok w) :
    w.key = key := by
  unfold wantedOf at h
  simp only [bind, Except.bind, pure, Except.pure, throw, throwThe, MonadExceptOf.throw] at h
  repeat' split at h
  all_goals first | (cases h; rfl) | cases h

#property prop_an_action_is_for_the_workers_with_its_other_properties by
  intro properties
  simp only [prop_an_action_is_for_the_workers_with_its_other_properties]
  cases hw : Affinity.platform_of properties with
  | error e => simp [Affinity.is_accepted, CStyle.CCond.isTrue]
  | ok w =>
    have : w.key = keyOf (forWorkers properties) := by
      unfold Affinity.platform_of wanted at hw
      split at hw
      · cases hw
      · exact wantedOf_key hw
    have same : not_for_server properties = forWorkers properties := rfl
    simp [Affinity.is_accepted, CStyle.CCond.isTrue, key_wanted, key_of, this, same, Affinity.is_same_text]

/-! ## The kind of a machine -/

#property prop_the_kind_of_a_machine_is_of_no_other by
  intro a b
  have key : Affinity.is_same_text (kind_of_machine a) (kind_of_machine b) = Affinity.is_same_text a b := by
    have e : nodeKind a = nodeKind b ↔ a = b := by
      constructor
      · intro h
        have := congrArg String.toList h
        simp only [nodeKind, toString, String.toList_append] at this
        exact String.toList_inj.mp (List.append_cancel_right this)
      · rintro rfl; rfl
    rw [Bool.eq_iff_iff]
    exact decide_eq_true_iff.trans (e.trans decide_eq_true_iff.symm)
  simp [prop_the_kind_of_a_machine_is_of_no_other, key]
