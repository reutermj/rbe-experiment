module

public import spec.claims.Inputs
public import impl.proofs.Inputs
import all spec.claims.Inputs
import all spec.claims.Requested
import all impl.ExecutionMessages
import all spec.requirements.Inputs

/-! Proves the properties of `spec.claims.Inputs`. The build checks these proofs: review the properties. -/

open CStyle.Ext.Api Inputs Execution

public section

variable (s : stored_blobs) (root : Digest)

/-- Where the walk begins: with the input root, and as many directories in one another as there may be. -/
def input_root : List (Nat × String × Digest) := [(100001, "", root)]

theorem root_enough : ∀ x ∈ input_root root, 99999 < x.1 := by simp [input_root]

theorem below_eq : directories_below s root = under s (input_root root) := by
  simp only [under, input_root, List.flatMap_cons, List.flatMap_nil, List.append_nil, directories_below]; rfl

theorem complete_iff : is_complete s root = true ↔ (found s root).refused = none ∧ (found s root).missing = #[] := by
  simp [is_complete, names_any_as_missing, is_refused, and_comm]

/-! ## How the walk ends -/

theorem decoded_in_the_model (h : are_decoded_as_in_the_model s = true) : Ties (blobs_in_the_model s) (Inputs.blob? s) := by
  have all (d : Digest) (data : ByteArray) (hd : Inputs.blob? s d = some data) : (d, data) ∈ (Store.emptyDigest, .empty) :: s := by
    unfold Inputs.blob? at hd
    split at hd
    · rename_i he; cases hd; rw [he]; exact List.mem_cons_self
    · obtain ⟨l₁, l₂, h, -⟩ := List.lookup_eq_some_iff.mp hd
      rw [h]; simp
  have each (d : Digest) (data : ByteArray) (hd : Inputs.blob? s d = some data) := List.all_eq_true.mp h _ (all d data hd)
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at each
  refine ⟨fun d => ?_, fun d data hd => (each d data hd).1.1, fun d data hd => (each d data hd).1.2, fun d data directory hd hx => ?_⟩
  · rw [← Store.emptyDigest_eq]
    simp only [Inputs.blob?, blobs_in_the_model]
    split
    · rfl
    · rfl
  · have := (each d data hd).2
    simpa [hx] using this

/-- How the model ends, in the words of the property. -/
theorem ends_as (h : are_decoded_as_in_the_model s = true) :
    Inputs.status (blobs_in_the_model s) root =
      if names_any_as_missing s root then INPUTS_MISSING
      else if is_refused_as_too_large s root || is_refused_for_a_large_directory s root then Inputs.status (blobs_in_the_model s) root
      else if is_refused s root then INPUTS_INVALID else INPUTS_COMPLETE := by
  have a := inputs_answer (Inputs.blob? s) Size.fits root (decoded_in_the_model s h) default 0
  have hs : Inputs.status (blobs_in_the_model s) root = (Inputs.check (blobs_in_the_model s) root default 0).1 := by
    simp only [Inputs.status]; rfl
  rw [show inputs (m := Id) (Inputs.blob? s) (Inputs.blob? s) Size.fits root = found s root from rfl] at a
  dsimp only at a
  rw [← hs] at a
  generalize Inputs.status (blobs_in_the_model s) root = status at a ⊢
  simp only [names_any_as_missing, is_refused_as_too_large, is_refused_for_a_large_directory, is_refused]
  cases hm : (found s root).missing[0]? with
  | some d =>
    have : (found s root).missing.isEmpty = false := by
      cases he : (found s root).missing.isEmpty with
      | false => rfl
      | true => simp [Array.isEmpty_iff.mp he] at hm
    simp only [hm] at a
    simp [this, a.1]
  | none =>
    have : (found s root).missing.isEmpty = true := by simpa using hm
    simp only [hm] at a
    have all : ∀ o : Option Refusal, o = none ∨ o = some .malformed ∨ o = some .tooMany ∨ o = some .tooLarge ∨
        o = some .largeDirectory := by
      rintro (_ | _ | _ | _ | _) <;> simp
    rcases all (found s root).refused with hr | hr | hr | hr | hr <;> simp only [hr] at a <;> simp [this, hr, a]

#property prop_the_walk_over_inputs_ends_as_the_models by
  intro s root
  simp only [prop_the_walk_over_inputs_ends_as_the_models]
  have key := ends_as s root
  cases h : are_decoded_as_in_the_model s <;> cases h1 : names_any_as_missing s root <;> cases h2 : is_refused_as_too_large s root <;>
    cases h3 : is_refused s root <;> cases h4 : is_refused_for_a_large_directory s root <;> simp_all [CStyle.CCond.isTrue]

#property prop_only_inputs_that_do_not_fit_are_too_large by
  intro s root
  have key (h : is_refused_as_too_large s root = true) : fits (inputs_below s root) = false := by
    have h : (found s root).refused = some .tooLarge := by
      obtain ⟨why, h1, h2⟩ := (Option.any_eq_true ..).mp h
      cases why <;> simp_all
    have h1 := walked_size s Size.fits (root_enough root) {}
    rw [← below_eq] at h1
    exact not_fits_of_le h1 (walked_too_large Size.fits _ h)
  cases h : is_refused_as_too_large s root <;> simp_all [prop_only_inputs_that_do_not_fit_are_too_large]

#property prop_a_walk_is_refused_otherwise_only_for_its_directories by
  intro s root
  have key (h : is_refused_otherwise s root = true) :
      has_directory_that_is_none s root = true ∨ has_too_many_directories s root = true := by
    simp only [is_refused_otherwise, is_refused, is_refused_as_too_large, is_refused_for_a_large_directory,
      Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨why, hw⟩ := Option.isSome_iff_exists.mp h.1.1
    have hn : why ≠ .tooLarge := by rintro rfl; simp [hw] at h
    have hl : why ≠ .largeDirectory := by rintro rfl; simp [hw] at h
    rcases walked_refused s Size.fits (left := 99999) (F := input_root root) (by simp [input_root]) (f := {}) rfl hw hn
      with ⟨h, -⟩ | ⟨-, ⟨a, ha, h1, h2⟩ | h1⟩
    · exact absurd h hl
    · rw [← below_eq] at ha
      exact .inl (List.any_eq_true.mpr ⟨a, ha, by simp [is_stored, h1, h2]⟩)
    · rw [← below_eq] at h1
      exact .inr (decide_eq_true (show 100000 < _ from h1))
  simp only [prop_a_walk_is_refused_otherwise_only_for_its_directories]
  cases h : is_refused_otherwise s root <;> cases h1 : has_directory_that_is_none s root <;>
    cases h2 : has_too_many_directories s root <;> simp_all

/-! ## The inputs of a walk that is complete -/

theorem too_large_for_a_directory (d : Digest) : is_too_large_for_a_directory d = !isWithin maxDirectory d := by
  simp only [is_too_large_for_a_directory, isWithin, Bool.not_and, ← Int64.not_lt, decide_not, Bool.not_not, maxDirectory]

theorem complete_has_all (h : is_complete s root = true) :
    inputs_found s root = inputs_below s root ∧ are_all_directories_readable s root = true ∧
      has_directory_that_is_too_large s root = false := by
  obtain ⟨h1, h2⟩ := (complete_iff s root).mp h
  obtain ⟨h3, h4⟩ := walked_has_all s Size.fits (root_enough root) (f := {}) rfl rfl h1 h2
  rw [← below_eq] at h3 h4
  refine ⟨h3, List.all_eq_true.mpr fun a ha => (h4 a ha).1, List.any_eq_false.mpr fun a ha => ?_⟩
  simp [too_large_for_a_directory, (h4 a ha).2]

#property prop_a_complete_walk_has_all_inputs_and_no_others by
  intro s root
  have key (h : is_complete s root = true) : are_the_same_inputs (inputs_found s root) (inputs_below s root) = true := by
    rw [(complete_has_all s root h).1]; exact List.isPerm_iff.mpr (.refl _)
  cases h : is_complete s root <;> simp_all [prop_a_complete_walk_has_all_inputs_and_no_others]

#property prop_a_complete_walk_has_read_each_directory by
  intro s root
  have key := fun h => (complete_has_all s root h).2.1
  cases h : is_complete s root <;> simp_all [prop_a_complete_walk_has_read_each_directory]

#property prop_an_input_comes_after_its_directory by
  intro s root n
  have key (h : is_complete s root = true) (hn : n.toNat < (inputs_found s root).length) :
      comes_after_its_directory s root n = true := by
    obtain ⟨h1, h2⟩ := (complete_iff s root).mp h
    have h3 := walked_inOrder s Size.fits (root_enough root) (f := {}) rfl rfl h1 h2 (all := directories_below s root)
      (by simp [below_eq]) (fun n h => by simp at h) (by simp [input_root])
    obtain ⟨a, ha, h4, h5⟩ := h3 n.toNat hn
    refine List.any_eq_true.mpr ⟨a, ha, ?_⟩
    have h5 : (inputs_found s root)[n.toNat] ∈ inputs_in s a := h5
    have h4 : a.1 = "" ∨ .directory a.1 ∈ (inputs_found s root).take n.toNat := h4
    simp only [Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem, String.isEmpty_iff, List.getElem?_eq_getElem hn, Option.any_some]
    exact ⟨h4, h5⟩
  have few : n < number_found s root → n.toNat < (inputs_found s root).length := fun h => by
    have := UInt64.lt_iff_toNat_lt.mp h
    simp only [number_found, Nat.toUInt64, UInt64.toNat_ofNat'] at this
    exact Nat.lt_of_lt_of_le this (Nat.mod_le _ _)
  simp only [prop_an_input_comes_after_its_directory]
  cases h : is_complete s root
  · simp [CStyle.CCond.isTrue]
  · by_cases hn : n < number_found s root
    · simp [CStyle.CCond.isTrue, key h (few hn)]
    · simp [CStyle.CCond.isTrue, UInt64.not_lt.mp hn]

theorem proper {name : String} (h : Messages.isName name = true) : is_proper_name name = true := by
  simpa [Messages.isName, is_proper_name] using h

#property prop_a_directory_that_is_decoded_has_only_proper_names by
  intro data
  have key : has_only_proper_names data = true := by
    simp only [has_only_proper_names]
    cases h : Messages.decodeDirectory data with
    | none => rfl
    | some directory =>
      obtain ⟨h1, h2, h3⟩ := decoded_names h
      simp only [Option.all_some, Bool.and_eq_true, Array.all_eq_true']
      exact ⟨⟨fun a ha => proper (h1 a ha), fun a ha => proper (h3 a ha)⟩, fun a ha => proper (h2 a ha)⟩
  simp [prop_a_directory_that_is_decoded_has_only_proper_names, key]

/-! ## The limit -/

#property prop_the_inputs_of_a_complete_walk_fit by
  intro s root
  have key (h : is_complete s root = true) : fits (inputs_found s root) = true := by
    obtain ⟨h1, h2⟩ := (complete_iff s root).mp h
    have h3 := inputs_limits (Inputs.blob? s) root
    exact (congrArg Size.fits (h3.exact h2)).trans (h3.fits h1)
  cases h : is_complete s root <;> simp_all [prop_the_inputs_of_a_complete_walk_fit]

#property prop_a_walk_ends_with_the_first_input_that_does_not_fit by
  intro s root
  have h := (inputs_limits (Inputs.blob? s) root).last
  rw [Array.toList_pop] at h
  exact h

/-! ## A directory that is too large -/

theorem is_file_iff (d : Digest) : is_file_below s root d = true ↔ FileIn s (under s (input_root root)) d := by
  simp only [is_file_below, below_eq, FileIn, List.any_eq_true, beq_iff_eq, Option.any_eq_true, Array.any_eq_true']

theorem names_iff (d : Digest) : names_as_missing s root d = true ↔ d ∈ (found s root).missing := by
  simp [names_as_missing]

theorem most_left : MAX_INPUT_DIRECTORIES.toNat - 1 = 99999 := by simp [MAX_INPUT_DIRECTORIES]

/-- The same walk, from any number of directories that there may be: with the number, Lean's kernel would count down from it. -/
private theorem looked_up_from (n : Nat) :
    (walk (m := StateM (List Digest)) (Requested.look (Inputs.blob? s)) (fun d => pure (Inputs.blob? s d)) Size.fits n
        [("", root)] {}).run [] =
      walkNoting s Size.fits n ((input_root root).map (·.2)) {} [] := rfl

theorem looked_up_eq (d : Digest) :
    was_looked_up_as_a_directory s root d = (walkNoting s Size.fits 99999 ((input_root root).map (·.2)) {} []).2.contains d := by
  rw [← looked_up_from, ← most_left]
  unfold was_looked_up_as_a_directory Execution.inputs
  rfl

#property prop_no_directory_that_is_too_large_is_looked_up by
  intro s root d
  have key (h : was_looked_up_as_a_directory s root d = true) : is_too_large_for_a_directory d = false := by
    have := (walkNoting_noted s Size.fits (root_enough root) {} [] d (List.contains_iff_mem.mp (looked_up_eq s root d ▸ h))).resolve_left
      (by simp)
    simp [too_large_for_a_directory, this]
  cases h : was_looked_up_as_a_directory s root d <;> simp_all [prop_no_directory_that_is_too_large_is_looked_up]

#property prop_no_directory_that_is_too_large_is_named_as_missing by
  intro s root d
  have key (h1 : is_too_large_for_a_directory d = true) (h2 : names_as_missing s root d = true) : is_file_below s root d = true := by
    refine (is_file_iff s root d).mpr ?_
    rcases (walked_met s Size.fits (root_enough root) {} d ((names_iff s root d).mp h2)).resolve_left (by simp) with
      ⟨a, ha, ⟨rfl, h⟩ | h⟩
    · simp [too_large_for_a_directory, h] at h1
    · exact ⟨a, ha, h⟩
  cases h1 : is_too_large_for_a_directory d <;> cases h2 : names_as_missing s root d <;>
    simp_all [prop_no_directory_that_is_too_large_is_named_as_missing]

#property prop_a_complete_walk_has_no_directory_that_is_too_large by
  intro s root
  have key := fun h => (complete_has_all s root h).2.2
  cases h : is_complete s root <;> simp_all [prop_a_complete_walk_has_no_directory_that_is_too_large]

#property prop_a_walk_is_refused_for_a_large_directory_only_if_there_is_one by
  intro s root
  have key (h : is_refused_for_a_large_directory s root = true) : has_directory_that_is_too_large s root = true := by
    obtain ⟨why, h1, h2⟩ := (Option.any_eq_true ..).mp h
    have h2 : why = .largeDirectory := by cases why <;> simp_all
    rcases walked_refused s Size.fits (left := 99999) (F := input_root root) (by simp [input_root]) (f := {}) rfl h1 (by simp [h2])
      with ⟨-, a, ha, h3⟩ | ⟨h3, -⟩
    · rw [← below_eq] at ha
      exact List.any_eq_true.mpr ⟨a, ha, by simp [too_large_for_a_directory, h3]⟩
    · exact absurd h2 h3
  cases h : is_refused_for_a_large_directory s root <;> simp_all [prop_a_walk_is_refused_for_a_large_directory_only_if_there_is_one]

/-! ## Blobs that are missing -/

theorem needs_iff (d : Digest) : needs s root d = true ↔ Needed s (under s (input_root root)) d := by
  simp only [needs, below_eq, Needed, List.any_eq_true, Bool.or_eq_true, beq_iff_eq, Option.any_eq_true, Array.any_eq_true']

#property prop_an_input_named_as_missing_is_not_stored by
  intro s root d
  have key (h : names_as_missing s root d = true) : is_stored s d = false := by
    have := (inputs_missing (Inputs.blob? s) Size.fits root).1 d ((names_iff s root d).mp h)
    simp [is_stored, this]
  cases h : names_as_missing s root d <;> simp_all [prop_an_input_named_as_missing_is_not_stored]

#property prop_an_input_named_as_missing_is_needed by
  intro s root d
  have key (h : names_as_missing s root d = true) : needs s root d = true :=
    (needs_iff s root d).mpr <| Met.needed s <|
      (walked_met s Size.fits (root_enough root) {} d ((names_iff s root d).mp h)).resolve_left (by simp)
  cases h : names_as_missing s root d <;> simp_all [prop_an_input_named_as_missing_is_needed]

#property prop_all_missing_inputs_are_named by
  intro s root d
  have key (h1 : is_refused s root = false) (h2 : names_fewer_than_it_may s root = true) (h3 : needs s root d = true)
      (h4 : is_stored s d = false) : names_as_missing s root d = true :=
    (names_iff s root d).mpr <| walked_all_named s Size.fits (root_enough root) Named.start
      (show (found s root).refused = none by simpa [is_refused] using h1)
      (of_decide_eq_true h2) d ((needs_iff s root d).mp h3) (by simpa [is_stored] using h4)
  simp only [prop_all_missing_inputs_are_named]
  cases h1 : is_refused s root <;> cases h2 : names_fewer_than_it_may s root <;> cases h3 : needs s root d <;>
    cases h4 : is_stored s d <;> simp_all [CStyle.CCond.isTrue]

#property prop_no_missing_input_is_named_twice by
  intro s root
  exact decide_eq_true (inputs_missing (Inputs.blob? s) Size.fits root).2.1

#property prop_no_more_missing_inputs_are_named_than_fit_an_answer by
  intro s root
  exact decide_eq_true (inputs_missing (Inputs.blob? s) Size.fits root).2.2
