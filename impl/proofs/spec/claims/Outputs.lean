module

public import spec.claims.Outputs
public import impl.proofs.Outputs
import all spec.claims.Outputs

/-! Proves the properties of `spec.claims.Outputs`. The build checks these proofs: review the properties. -/

open CStyle.Ext.Api Outputs Execution

public section

theorem result_eq (c : storing_call) : Outputs.result c = runFrom (storeOutputs (disk c.room) c.left c.before) [] := by rfl

theorem mem_files_in {directories : List named_nodes} {data : ByteArray} :
    data ∈ files_in directories ↔ ∃ x ∈ directories, ∃ name executable, (name, .file data executable) ∈ x := by
  simp only [files_in, List.mem_flatMap, List.mem_filterMap]
  refine exists_congr fun x => and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨⟨name, node⟩, h, h'⟩
    cases node <;> cases h'
    exact ⟨name, _, h⟩
  · rintro ⟨name, executable, h⟩
    exact ⟨_, h, rfl⟩

theorem mem_tree_blobs {c : storing_call} {data : ByteArray} :
    data ∈ tree_blobs c ↔
      ∃ path entries tree, (path, .directory entries) ∈ c.left ∧ tree_made_of entries = some tree ∧ tree.encode = data := by
  simp only [tree_blobs, tree_blob, List.mem_filterMap]
  constructor
  · rintro ⟨⟨path, node⟩, h, h'⟩
    cases node with
    | directory entries =>
      obtain ⟨tree, ht, he⟩ := Option.map_eq_some_iff.mp h'
      exact ⟨path, entries, tree, h, ht, he⟩
    | _ => cases h'
  · rintro ⟨path, entries, tree, h, ht, he⟩
    exact ⟨_, h, by simpa [ht, Tree.encode] using he⟩

/-- A call that fails does so as something cannot be an output, or for a blob. -/
theorem call_error (c : storing_call) {e : Failure} {s : Stored}
    (h : runFrom (storeOutputs (disk c.room) c.left c.before) [] = (.error e, s)) : e.1 ≠ RPC_OK ∧
      (has_what_cannot_be_output c = true ∨ ∃ data ∈ blobs_left c, ¬Stores c.room data ∧ e.1 = refusalFor data) := by
  rw [storeOutputs] at h
  obtain ⟨⟨path, node⟩, ha, out, s₀, s₁, h⟩ := foldlM_error _ _ _ _ _ h
  simp only [run_look] at h
  cases node with
  | nothing => cases h
  | other =>
    cases h
    refine ⟨(by decide : RPC_INVALID_ARGUMENT ≠ RPC_OK), .inl ?_⟩
    simp only [has_what_cannot_be_output, Bool.or_eq_true]
    exact .inl (.inl (List.any_eq_true.mpr ⟨_, ha, rfl⟩))
  | symlink target => cases h
  | file data executable =>
    simp only [kind, run_bind] at h
    rcases run_storeFile (room := c.room) path data executable s₀ with ⟨-, hf⟩ | ⟨hs, _, hf⟩ <;> rw [hf] at h <;> cases h
    exact ⟨refusalFor_ne data,
      .inr ⟨data, List.mem_append_left _ (mem_files_in.mpr ⟨_, List.mem_cons_self, path, executable, ha⟩), hs, rfl⟩⟩
  | directory entries =>
    have inside {x : named_nodes} (hx : x ∈ entries :: directories_below entries) : x ∈ directories_below c.left :=
      mem_below.mpr ⟨path, entries, ha, by simpa using hx⟩
    simp only [kind, run_bind] at h
    generalize hf : runFrom (storeDirectory _ _ _ _ _) s₀ = x at h
    obtain ⟨e' | ⟨root, children⟩, s₂⟩ := x
    · cases h
      obtain ⟨h1, (h2 | ⟨x, hx, ⟨name, node⟩, he, h2⟩) | ⟨x, hx, name, data, executable, he, h2⟩⟩ := storeDirectory_error _ _ _ _ _ _ _ hf
      · have := nesting_le.mp (Nat.le_refl (nesting c.left)) path entries ha
        have deep : nesting c.left > maxDepth := by omega
        exact ⟨h1, .inl (by simp [has_what_cannot_be_output, deep])⟩
      · refine ⟨h1, .inl ?_⟩
        simp only [has_what_cannot_be_output, Bool.or_eq_true]
        refine .inr (List.any_eq_true.mpr ⟨x, inside hx, List.any_eq_true.mpr ⟨_, he, ?_⟩⟩)
        rcases h2 with h2 | h2 <;> simp only at h2 <;> subst h2 <;> rfl
      · exact ⟨h1, .inr ⟨data, List.mem_append_left _ (mem_files_in.mpr ⟨x, List.mem_cons_of_mem _ (inside hx), name, executable, he⟩), h2⟩⟩
    · simp only [run_bind] at h
      rcases run_store (room := c.room) path (Tree.of root children).encode s₂ with ⟨-, hs⟩ | ⟨hs, _, hs'⟩
      · rw [hs] at h; cases h
      · rw [hs'] at h; cases h
        exact ⟨refusalFor_ne _, .inr ⟨_, List.mem_append_right _ (mem_tree_blobs.mpr ⟨path, entries, _, ha, storeDirectory_tree hf, rfl⟩),
          hs, rfl⟩⟩

/-- What is so of a call that stores all. -/
theorem success {c : storing_call} (h : succeeds c = true) : ∃ o s, Outputs.result c = (.ok o, s) ∧ Execution.NamesAll c o s := by
  simp only [succeeds] at h
  cases hr : Outputs.result c with
  | mk answer s =>
    cases answer with
    | error => simp [hr, Except.toBool] at h
    | ok o => exact ⟨o, s, rfl, storeOutputs_named c (by rw [← result_eq, hr])⟩

theorem ok_iff (c : storing_call) : Outputs.status c = RPC_OK ↔ succeeds c = true := by
  constructor
  · intro h
    simp only [Outputs.status, succeeds] at h ⊢
    cases hr : Outputs.result c with
    | mk answer s =>
      cases answer with
      | ok o => rfl
      | error e =>
        rw [hr] at h
        exact absurd h (call_error c (by rw [← result_eq, hr])).1
  · intro h
    obtain ⟨o, s, hr, -⟩ := success h
    simp [Outputs.status, hr]

/-! ## What the outputs name -/

#property prop_the_outputs_name_just_the_files_that_were_left by
  intro c
  have key (h : succeeds c = true) : names_just_the_files_left c = true := by
    obtain ⟨o, s, hr, n⟩ := success h
    simp [names_just_the_files_left, outputs, hr, n.files, List.isPerm_iff]
  cases h : succeeds c <;> simp_all [prop_the_outputs_name_just_the_files_that_were_left]

#property prop_the_outputs_name_just_the_links_that_were_left by
  intro c
  have key (h : succeeds c = true) : names_just_the_symlinks_left c = true := by
    obtain ⟨o, s, hr, n⟩ := success h
    simp [names_just_the_symlinks_left, outputs, hr, n.symlinks, List.isPerm_iff]
  cases h : succeeds c <;> simp_all [prop_the_outputs_name_just_the_links_that_were_left]

#property prop_the_outputs_name_just_the_directories_that_were_left by
  intro c
  have key (h : succeeds c = true) : names_just_the_directories_left c = true := by
    obtain ⟨o, s, hr, n⟩ := success h
    simp only [names_just_the_directories_left, outputs, hr, List.isPerm_iff]
    exact .of_eq n.directories
  cases h : succeeds c <;> simp_all [prop_the_outputs_name_just_the_directories_that_were_left]

#property prop_storing_outputs_keeps_what_was_known by
  intro c
  have key (h : succeeds c = true) : keeps_what_was_known c = true := by
    obtain ⟨o, s, hr, n⟩ := success h
    simp [keeps_what_was_known, outputs, hr, n.rest]
  cases h : succeeds c <;> simp_all [prop_storing_outputs_keeps_what_was_known]

/-! ## The `Tree` of a directory -/

#property prop_the_root_of_a_tree_shows_its_directory by
  intro entries
  have key (h : has_tree entries = true) : is_same_message (root_of entries) (message_of entries) = true := by
    obtain ⟨tree, ht⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨root, children, s, rfl, g⟩ := tree_good ht
    simp only [is_same_message, root_of, ht, Option.elim_some, beq_iff_eq]
    exact g.message
  cases h : has_tree entries <;> simp_all [prop_the_root_of_a_tree_shows_its_directory]

#property prop_a_tree_has_a_child_for_each_directory_below by
  intro entries
  have key (h : has_tree entries = true) : has_child_for_each_directory entries = true := by
    obtain ⟨tree, ht⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨root, children, s, rfl, g⟩ := tree_good ht
    refine List.all_eq_true.mpr fun below hb => List.contains_iff_mem.mpr ?_
    simpa [children_of, ht, Tree.of] using g.whole.below below hb
  cases h : has_tree entries <;> simp_all [prop_a_tree_has_a_child_for_each_directory_below]

#property prop_a_child_of_a_tree_comes_before_the_directories_in_it by
  intro entries n
  have key (h : n.toNat < (children_of entries).length) : is_directory_before_those_in_it entries n = true := by
    cases ht : tree_made_of entries with
    | none => simp [children_of, ht] at h
    | some tree =>
      obtain ⟨root, children, s, rfl, g⟩ := tree_good ht
      have e : children_of entries = children.all.toList.reverse := by simp [children_of, ht, Tree.of]
      rw [e, List.length_reverse] at h
      obtain ⟨below, h1, h2, h3⟩ := g.ok.shows (children.all.toList.length - 1 - n.toNat)
        (by show _ < children.all.toList.length; omega)
      refine List.any_eq_true.mpr ⟨below, h1, ?_⟩
      rw [Bool.and_eq_true]
      refine ⟨?_, List.all_eq_true.mpr fun inner hi => List.contains_iff_mem.mpr ?_⟩
      · rw [e, List.getElem?_eq_getElem (by simpa using h), List.getElem_reverse, beq_iff_eq]
        exact congrArg some h2
      · rw [e, List.drop_reverse, List.mem_reverse]
        have := h3 inner hi
        rwa [show children.all.toList.length - 1 - n.toNat = children.all.toList.length - (n.toNat + 1) by omega] at this
  have few (h : ¬n ≥ number_of_children entries) : n.toNat < (children_of entries).length := by
    have := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp h)
    simp only [number_of_children, Nat.toUInt64, UInt64.toNat_ofNat'] at this
    exact Nat.lt_of_lt_of_le this (Nat.mod_le _ _)
  simp only [prop_a_child_of_a_tree_comes_before_the_directories_in_it]
  by_cases h : n ≥ number_of_children entries
  · simp [h]
  · simp [key (few h)]

#property prop_a_tree_has_each_child_once by
  intro entries
  have key (h : has_collision entries = false) : has_each_child_once entries = true := by
    refine decide_eq_true ?_
    cases ht : tree_made_of entries with
    | none => simp [children_of, ht]
    | some tree =>
      obtain ⟨root, children, s, rfl, g⟩ := tree_good ht
      have e : children_of entries = children.all.toList.reverse := by simp [children_of, ht, Tree.of]
      rw [has_collision, e] at h
      rw [e]
      refine (List.reverse_perm _).nodup_iff.mpr (g.ok.once fun a ha b hb hd => ?_)
      refine Classical.byContradiction fun hne => ?_
      have := List.any_eq_false.mp h a (List.mem_reverse.mpr ha)
      exact this (List.any_eq_true.mpr ⟨b, List.mem_reverse.mpr hb, by simp [hd, hne]⟩)
  cases h : has_collision entries <;> simp_all [prop_a_tree_has_each_child_once]

/-! ## What is stored -/

#property prop_each_blob_of_the_outputs_is_stored by
  intro c data
  have key (h : succeeds c = true) (hb : is_blob_left c data = true) : has_stored c data = true := by
    obtain ⟨o, s, hr, n⟩ := success h
    rw [has_stored, hr]
    refine List.contains_iff_mem.mpr ?_
    rcases List.mem_append.mp (List.contains_iff_mem.mp hb) with hb | hb
    · obtain ⟨x, hx, name, executable, he⟩ := mem_files_in.mp hb
      rcases List.mem_cons.mp hx with rfl | hx
      · exact n.each _ he
      · obtain ⟨path, below, hd, hx⟩ := mem_below.mp hx
        exact (n.each _ hd).1.files x (by simpa using hx) name data executable he
    · obtain ⟨path, entries, tree, hd, ht, rfl⟩ := mem_tree_blobs.mp hb
      obtain ⟨tree', ht', hs⟩ := (n.each _ hd).2
      rw [ht] at ht'; cases ht'; exact hs
  cases h : succeeds c <;> cases hb : is_blob_left c data <;> simp_all [prop_each_blob_of_the_outputs_is_stored]

theorem result_clean (c : storing_call) : Clean (Outputs.result c).2 := storeOutputs_clean c.left c.before [] (by simp [Clean])

#property prop_an_output_is_stored_under_its_digest by
  intro c
  exact List.all_eq_true.mpr fun x hx => beq_iff_eq.mpr (result_clean c x hx).1

#property prop_no_output_that_is_stored_is_too_large by
  intro c
  exact List.all_eq_true.mpr fun x hx => (result_clean c x hx).2

/-! ## When outputs are not stored -/

#property prop_what_cannot_be_an_output_is_refused by
  intro c
  have key (h : succeeds c = true) : has_what_cannot_be_output c = false := by
    obtain ⟨o, s, hr, n⟩ := success h
    simp only [has_what_cannot_be_output, Bool.or_eq_false_iff]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · refine List.any_eq_false.mpr fun ⟨path, node⟩ he => ?_
      have := n.each _ he
      cases node <;> simp_all
    · exact decide_eq_false (Nat.not_lt.mpr (nesting_le.mpr fun path below he => (n.each _ he).1.shallow))
    · refine List.any_eq_false.mpr fun x hx => ?_
      obtain ⟨path, below, he, hx⟩ := mem_below.mp hx
      rw [Bool.not_eq_true]
      refine List.any_eq_false.mpr fun ⟨name, node⟩ hn => ?_
      have := (n.each _ he).1.good x (by simpa using hx) _ hn
      cases node <;> simp_all
  simp only [prop_what_cannot_be_an_output_is_refused]
  by_cases h : Outputs.status c = RPC_OK
  · simp [key ((ok_iff c).mp h)]
  · simp [h]

#property prop_outputs_are_refused_only_for_a_reason by
  intro c
  have ne : RPC_INVALID_ARGUMENT ≠ RPC_RESOURCE_EXHAUSTED := by decide
  have key (h : has_what_cannot_be_output c = false) (h' : succeeds c = false) :
      (Outputs.status c = RPC_INVALID_ARGUMENT ∧ has_blob_that_is_too_large c = true) ∨
        (Outputs.status c = RPC_RESOURCE_EXHAUSTED ∧ has_blob_without_room c = true) := by
    cases hr : Outputs.result c with
    | mk answer s =>
      cases answer with
      | ok o => simp [succeeds, hr, Except.toBool] at h'
      | error e =>
        have hs : Outputs.status c = e.1 := by simp [Outputs.status, hr]
        rcases (call_error c (by rw [← result_eq, hr])).2 with h1 | ⟨data, hd, hn, he⟩
        · rw [h] at h1; cases h1
        · rw [hs, he, refusalFor]
          cases small : is_small data with
          | false => exact .inl ⟨rfl, List.any_eq_true.mpr ⟨data, hd, by simp [small]⟩⟩
          | true =>
            refine .inr ⟨rfl, List.any_eq_true.mpr ⟨data, hd, ?_⟩⟩
            cases room : c.room data with
            | false => simp [small]
            | true => exact absurd ⟨small, room⟩ hn
  simp only [prop_outputs_are_refused_only_for_a_reason]
  cases h : has_what_cannot_be_output c
  · cases h' : succeeds c
    case true => simp [CStyle.CCond.isTrue]
    · rcases key h h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [CStyle.CCond.isTrue, h1, h2]
      · simp [CStyle.CCond.isTrue, h1, h2, ne.symm]
  · simp [CStyle.CCond.isTrue]

/-! ## What a command wrote to its standard output and error -/

theorem stored_one_cases (room : storage_room) (path : path_told) (data : blob_data) :
    (Stores room data ∧ stored_one room path data = (.ok (digestOf data), [(digestOf data, data)])) ∨
      (¬Stores room data ∧ ∃ why, stored_one room path data = (.error (refusalFor data, why), [])) :=
  run_store path data []

#property prop_what_a_command_wrote_is_stored_or_refused_for_a_reason by
  intro room path data
  simp only [prop_what_a_command_wrote_is_stored_or_refused_for_a_reason, status_of_one, gives_its_digest, has_room_for]
  rcases stored_one_cases room path data with ⟨⟨h1, h2⟩, h⟩ | ⟨h', why, h⟩
  · simp [CStyle.CCond.isTrue, h, h1, h2]
  · cases h1 : is_small data with
    | false => simp [CStyle.CCond.isTrue, h, refusalFor, h1]
    | true =>
      have h2 : room data = false := by
        cases h2 : room data with
        | false => rfl
        | true => exact absurd ⟨h1, h2⟩ h'
      simp [CStyle.CCond.isTrue, h, refusalFor, h1, h2]

#property prop_nothing_but_what_a_command_wrote_is_stored by
  intro room path data
  simp only [prop_nothing_but_what_a_command_wrote_is_stored, status_of_one, stores_nothing, stores_just_that]
  rcases stored_one_cases room path data with ⟨-, h⟩ | ⟨-, why, h⟩
  · simp [CStyle.CCond.isTrue, h]
  · simp [CStyle.CCond.isTrue, h, refusalFor_ne]
