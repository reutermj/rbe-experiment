module

public import spec.claims.Affinity
import all spec.claims.Affinity
import all impl.Affinity
import all impl.Platform

/-! Proves the properties of `spec.claims.Affinity`. The build checks these proofs: review the properties. -/

open CStyle.Ext.Api Affinity

public section

/-- The names and values that have a name. -/
def valuesOf (all : names_and_values) (name : String) : List (String × String) := all.toList.filter (·.1 == name)

/-- What `only` answers, by how often the name is there. -/
theorem only_cases (what : String) (all : names_and_values) (name : String) :
    (valuesOf all name = [] ∧ only what all name = .ok none) ∨
    (∃ one, valuesOf all name = [one] ∧ only what all name = .ok (some one.2)) ∨
    (2 ≤ (valuesOf all name).length ∧ ∃ e, only what all name = .error e) := by
  unfold only valuesOf
  generalize all.toList.filter (·.1 == name) = l
  rcases l with _ | ⟨a, _ | ⟨b, r⟩⟩
  · exact .inl ⟨rfl, rfl⟩
  · exact .inr (.inl ⟨a, rfl, rfl⟩)
  · exact .inr (.inr ⟨Nat.le_add_left 2 r.length, _, rfl⟩)

theorem decide_name (name : String) : (fun x : String × String => decide (x.1 = name)) = fun x => x.1 == name := by
  funext x; cases h : (x.1 == name) <;> simp_all

theorem twice_iff (all : names_and_values) (name : String) :
    is_named_twice all name = true ↔ 2 ≤ (valuesOf all name).length := by
  simp only [is_named_twice, valuesOf, decide_name, decide_eq_true_eq, ge_iff_le]

theorem named_iff (all : names_and_values) (name : String) : is_named all name = true ↔ valuesOf all name ≠ [] := by
  simp only [is_named, valuesOf, decide_name, ne_eq, List.filter_eq_nil_iff, List.any_eq_true]
  constructor
  · rintro ⟨x, hx, h⟩ hn; exact hn x hx h
  · intro h
    refine Classical.byContradiction fun hn => h fun x hx hp => hn ⟨x, hx, hp⟩

theorem named_with_iff (all : names_and_values) (name value : String) :
    is_named_with all name value = true ↔ ∃ x ∈ valuesOf all name, x.2 = value := by
  simp only [is_named_with, decide_eq_true_eq, valuesOf, List.mem_filter, beq_iff_eq]
  constructor
  · intro h; exact ⟨_, ⟨h, rfl⟩, rfl⟩
  · rintro ⟨⟨a, b⟩, ⟨h, rfl⟩, rfl⟩; exact h

/-! ## Who is refused -/

/-- `modeOf` refuses exactly if `affinity` is there twice, or with another value. -/
theorem modeOf_error (properties : names_and_values) :
    (∃ e, modeOf properties = .error e) ↔
      (2 ≤ (valuesOf properties modeName).length ∨ ∃ x ∈ valuesOf properties modeName, x.2 ≠ "preferred" ∧ x.2 ≠ "exclusive") := by
  unfold modeOf
  rcases only_cases "property" properties modeName with ⟨hv, ho⟩ | ⟨one, hv, ho⟩ | ⟨hv, e, ho⟩
  · simp [ho, hv]
  · rw [ho, hv]
    by_cases h1 : one.2 = "preferred"
    · simp [h1]
    · by_cases h2 : one.2 = "exclusive"
      · simp [h2]
      · simp [h1, h2]
  · simp [ho, hv]

/-- What `modeOf` answers if it does not refuse. -/
theorem modeOf_ok {properties : names_and_values} {mode : Mode} (h : modeOf properties = .ok mode) :
    mode = .exclusive ↔ ∃ x ∈ valuesOf properties modeName, x.2 = "exclusive" := by
  unfold modeOf at h
  rcases only_cases "property" properties modeName with ⟨hv, ho⟩ | ⟨one, hv, ho⟩ | ⟨hv, e, ho⟩
  · rw [ho] at h; cases h; simp [hv]
  · rw [ho] at h
    by_cases h1 : one.2 = "preferred"
    · simp [h1] at h; subst h; simp [hv, h1]
    · by_cases h2 : one.2 = "exclusive"
      · simp [h2] at h; subst h; simp [hv, h2]
      · simp [h1, h2] at h
  · rw [ho] at h; cases h

/-- `pathsOf` refuses exactly if the variable is there twice, or names too much. -/
theorem pathsOf_error (variables : names_and_values) :
    (∃ e, pathsOf variables = .error e) ↔
      (2 ≤ (valuesOf variables toolsName).length ∨
        ∃ x ∈ valuesOf variables toolsName, ¬(x.2.utf8ByteSize ≤ maxBytes ∧ (x.2.splitOn ":").length ≤ maxPaths)) := by
  unfold pathsOf
  rcases only_cases "variable" variables toolsName with ⟨hv, ho⟩ | ⟨one, hv, ho⟩ | ⟨hv, e, ho⟩
  · simp [ho, hv]
  · rw [ho, hv]
    by_cases h1 : one.2.utf8ByteSize > maxBytes
    · simp [h1] <;> omega
    · by_cases h2 : (one.2.splitOn ":").length > maxPaths
      · simp [h1, h2] <;> omega
      · simp [h1, h2] <;> omega
  · simp [ho, hv]

/-- What `pathsOf` answers if it does not refuse. -/
theorem pathsOf_ok {variables : names_and_values} {paths : Option (List String)} (h : pathsOf variables = .ok paths) :
    (paths = none ∧ valuesOf variables toolsName = []) ∨
      ∃ one, valuesOf variables toolsName = [one] ∧ paths = some (one.2.splitOn ":") := by
  unfold pathsOf at h
  rcases only_cases "variable" variables toolsName with ⟨hv, ho⟩ | ⟨one, hv, ho⟩ | ⟨hv, e, ho⟩
  · rw [ho] at h; cases h; exact .inl ⟨rfl, hv⟩
  · rw [ho] at h
    refine .inr ⟨one, hv, ?_⟩
    dsimp only at h
    split at h
    · cases h
    · split at h
      · cases h
      · cases h; rfl
  · rw [ho] at h; cases h

/-- `asks` refuses exactly if one of its parts does. -/
theorem asks_error (properties variables : names_and_values) :
    (∃ e, asks properties variables = .error e) ↔
      ((∃ e, modeOf properties = .error e) ∨ (∃ e, only "property" properties keyName = .error e)
        ∨ ∃ e, pathsOf variables = .error e) := by
  unfold asks
  cases modeOf properties <;> cases only "property" properties keyName <;> cases pathsOf variables <;> simp

/-- What `asks` answers if it does not refuse. -/
theorem asks_ok {properties variables : names_and_values} {a : Asks} (h : asks properties variables = .ok a) :
    modeOf properties = .ok a.mode ∧ only "property" properties keyName = .ok a.sent ∧ pathsOf variables = .ok a.paths := by
  unfold asks at h
  cases hm : modeOf properties <;> cases hs : only "property" properties keyName <;> cases hp : pathsOf variables <;>
    simp [hm, hs, hp] at h
  subst h
  exact ⟨rfl, rfl, rfl⟩

/-! ## The names are the same in the properties and in the code -/

theorem mode_name : MODE_PROPERTY = modeName := by unfold MODE_PROPERTY modeName; rfl
theorem key_name : KEY_PROPERTY = keyName := by unfold KEY_PROPERTY keyName; rfl
theorem tools_name : TOOLS_VARIABLE = toolsName := by unfold TOOLS_VARIABLE toolsName; rfl

theorem only_modes_iff (properties : names_and_values) :
    names_only_modes properties = true ↔ ∀ x ∈ valuesOf properties modeName, x.2 = "preferred" ∨ x.2 = "exclusive" := by
  simp only [names_only_modes, valuesOf, List.all_eq_true, List.mem_filter, beq_iff_eq, Bool.or_eq_true,
    MODE_PROPERTY, PREFERRED, EXCLUSIVE, modeName]
  constructor
  · rintro h x ⟨hx, hn⟩
    rcases h x hx with (h | h) | h
    · exact absurd hn (of_decide_eq_true h)
    · exact .inl (of_decide_eq_true h)
    · exact .inr (of_decide_eq_true h)
  · intro h x hx
    by_cases hn : x.1 = "affinity"
    · rcases h x ⟨hx, hn⟩ with h | h
      · exact .inl (.inr (decide_eq_true h))
      · exact .inr (decide_eq_true h)
    · exact .inl (.inl (decide_eq_true hn))

theorem within_iff (variables : names_and_values) :
    has_tools_within variables most_bytes most_paths = true ↔
      ∀ x ∈ valuesOf variables toolsName, x.2.utf8ByteSize ≤ maxBytes ∧ (x.2.splitOn ":").length ≤ maxPaths := by
  have hb : most_bytes.toNat = maxBytes := by decide
  have hp : most_paths.toNat = maxPaths := by decide
  simp only [has_tools_within, valuesOf, List.all_eq_true, List.mem_filter, beq_iff_eq, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, TOOLS_VARIABLE, toolsName, paths_in, hb, hp]
  constructor
  · rintro h x ⟨hx, hn⟩
    rcases h x hx with h | h
    · exact absurd hn (of_decide_eq_true h)
    · exact h
  · intro h x hx
    by_cases hn : x.1 = "RBE_AFFINITY"
    · exact .inr (h x ⟨hx, hn⟩)
    · exact .inl (decide_eq_true hn)

theorem mode_refused (properties : names_and_values) :
    (∃ e, modeOf properties = .error e) ↔
      (is_named_twice properties MODE_PROPERTY = true ∨ names_only_modes properties = false) := by
  rw [modeOf_error, mode_name, twice_iff, ← Bool.not_eq_true, only_modes_iff]
  simp only [Classical.not_forall, not_or, ne_eq]
  constructor
  · rintro (h | ⟨x, hx, h⟩)
    · exact .inl h
    · exact .inr ⟨x, hx, h⟩
  · rintro (h | ⟨x, hx, h⟩)
    · exact .inl h
    · exact .inr ⟨x, hx, h⟩

theorem key_refused (properties : names_and_values) :
    (∃ e, only "property" properties keyName = .error e) ↔ is_named_twice properties KEY_PROPERTY = true := by
  rw [key_name, twice_iff]
  rcases only_cases "property" properties keyName with ⟨hv, ho⟩ | ⟨one, hv, ho⟩ | ⟨hv, e, ho⟩
  · simp [ho, hv]
  · simp [ho, hv]
  · simp [ho, hv]

theorem paths_refused (variables : names_and_values) :
    (∃ e, pathsOf variables = .error e) ↔
      (is_named_twice variables TOOLS_VARIABLE = true ∨ has_tools_within variables most_bytes most_paths = false) := by
  rw [pathsOf_error, tools_name, twice_iff, ← Bool.not_eq_true, within_iff]
  simp only [Classical.not_forall]
  constructor
  · rintro (h | ⟨x, hx, h⟩)
    · exact .inl h
    · exact .inr ⟨x, hx, h⟩
  · rintro (h | ⟨x, hx, h⟩)
    · exact .inl h
    · exact .inr ⟨x, hx, h⟩

/-! ## What is at a path -/

theorem lookup_pairs {β : Type} (l : List (String × β)) (name : String) :
    l.lookup name = (l.find? (·.1 == name)).map (·.2) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨k, v⟩ := x
    rw [List.lookup_cons, List.find?_cons]
    by_cases h : k = name
    · subst h; simp
    · have h' : (name == k) = false := by simpa using fun e => h e.symm
      have h2 : (k == name) = false := by simpa using h
      simp [h', h2, ih]

/-- What a directory calls a name is the first file or else the first directory that the list of both has. -/
theorem entry_eq (d : Messages.Directory) (name : String) :
    entry d name = ((d.files.toList.map fun file => (file.1, file.2.1)) ++ d.directories.toList).lookup name := by
  rw [List.lookup_append, lookup_pairs, lookup_pairs, List.find?_map]
  unfold entry
  cases hf : d.files.toList.find? (·.1 == name) with
  | none =>
    have : List.find? ((fun x : String × Digest => x.1 == name) ∘ fun file : String × Digest × Bool => (file.1, file.2.1))
        d.files.toList = none := hf
    simp [this]
  | some file =>
    have : List.find? ((fun x : String × Digest => x.1 == name) ∘ fun file : String × Digest × Bool => (file.1, file.2.1))
        d.files.toList = some file := hf
    simp [this]

#property prop_a_path_without_names_leads_nowhere by
  intro blobs directory
  simp [prop_a_path_without_names_leads_nowhere, is_nothing, found_at, no_names, find, pure, Id.run]

theorem found_one (blobs : blob_source) (directory : Digest) (name : String) :
    found_at blobs directory [name] = entry_called blobs directory name := by
  have h : found_at blobs directory (one_name name) = entry_called blobs directory name := by
    unfold found_at one_name entry_called
    rw [find]
    cases hd : (blobs directory).bind Messages.decodeDirectory with
    | none => simp [bind, pure, hd]
    | some d => simp [bind, pure, hd, entry_eq]
  exact h

#property prop_a_path_of_one_name_leads_to_what_the_directory_calls_so by
  intro blobs directory name
  have h := found_one blobs directory name
  simp [prop_a_path_of_one_name_leads_to_what_the_directory_calls_so, h, is_same_found, one_name]

theorem found_below (blobs : blob_source) (directory : Digest) (name : String) (rest : List String) (h : rest ≠ []) :
    found_at blobs directory (name :: rest) =
      match directory_called blobs directory name with
      | none => none
      | some below => found_at blobs below rest := by
  unfold found_at directory_called
  rw [find]
  cases hd : (blobs directory).bind Messages.decodeDirectory with
  | none => simp [bind, pure, hd]
  | some d =>
    have hr : rest.isEmpty = false := by cases rest with
      | nil => exact absurd rfl h
      | cons => rfl
    simp only [bind, pure, hd, hr, Option.bind_some, lookup_pairs, Bool.false_eq_true, ite_false]
    cases d.directories.toList.find? (·.1 == name) <;> rfl

#property prop_a_path_of_more_names_leads_through_a_directory by
  intro blobs directory name rest
  simp only [prop_a_path_of_more_names_leads_through_a_directory]
  by_cases h1 : rest = []
  · simp [CStyle.CCond.isTrue, h1, is_no_name]
  · have h := found_below blobs directory name rest h1
    cases hb : directory_called blobs directory name with
    | none => simp [CStyle.CCond.isTrue, is_no_name, h1, is_nothing, name_and, h, hb]
    | some below => simp [CStyle.CCond.isTrue, is_no_name, h1, is_nothing, name_and, h, hb, is_same_found, digest_found]

#witness witness_two_names_without_a_directory

/-! ## Reading each directory once -/

def readKeys (r : Read) : List Digest := r.seen.map (·.1)

/-- Whether so many directories may be read. -/
def readFits (l : List Digest) : Bool := decide (l.length ≤ maxDirectories) && decide ((l.map saidSize).sum ≤ maxDirectoryBytes)

/-- What was read is what the blobs have, and it is counted rightly, and within the limits. -/
structure ReadOk (blobs : blob_source) (r : Read) : Prop where
  valid : ∀ d x, r.seen.lookup d = some x → x = (blobs d).bind Messages.decodeDirectory
  bytes : r.bytes = ((readKeys r).map saidSize).sum
  readFits : readFits (readKeys r) = true

theorem seen_isSome (l : List (Digest × Option Messages.Directory)) (d : Digest) :
    (l.lookup d).isSome = (l.map (·.1)).contains d := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨k, v⟩ := x
    rw [List.lookup_cons, List.map_cons, List.contains_cons]
    by_cases h : d = k
    · subst h; simp
    · have : (d == k) = false := by simpa using h
      simp [this, ih]

/-- What was read once a directory is looked into, too. -/
def readNext (blobs : blob_source) (r : Read) (d : Digest) : Read :=
  if (readKeys r).contains d then r
  else { seen := (d, (blobs d).bind Messages.decodeDirectory) :: r.seen, bytes := r.bytes + saidSize d }

theorem readKeys_next (blobs : blob_source) (r : Read) (d : Digest) : readKeys (readNext blobs r d) = with_one_more (readKeys r) d := by
  unfold readNext with_one_more
  split <;> simp [readKeys]

theorem readOk_next {blobs : blob_source} {r : Read} {d : Digest} (h : ReadOk blobs r)
    (hf : readFits (with_one_more (readKeys r) d) = true) : ReadOk blobs (readNext blobs r d) := by
  have hk := readKeys_next blobs r d
  unfold readNext at hk ⊢
  split
  · exact h
  · next hc =>
    simp only [hc, Bool.false_eq_true, ite_false] at hk
    refine ⟨?_, ?_, by rw [hk]; exact hf⟩
    · intro d' x hx
      rw [List.lookup_cons] at hx
      by_cases he : d' = d
      · subst he; simp at hx; exact hx.symm
      · have : (d' == d) = false := by simpa using he
        rw [this] at hx
        exact h.valid d' x hx
    · simp [readKeys, h.bytes, Nat.add_comm]

theorem readDirectory_eq {blobs : blob_source} {r : Read} (h : ReadOk blobs r) (d : Digest) :
    Read.directory (m := Id) blobs r d =
      if readFits (with_one_more (readKeys r) d) then some ((blobs d).bind Messages.decodeDirectory, readNext blobs r d) else none := by
  have hs := seen_isSome r.seen d
  unfold Read.directory readNext with_one_more
  cases hl : r.seen.lookup d with
  | some known =>
    have hc : (readKeys r).contains d = true := by rw [hl] at hs; exact hs.symm
    have hm : d ∈ readKeys r := by simpa using hc
    rw [h.valid d known hl]
    simp [hm, h.readFits, pure]
  | none =>
    have hc : (readKeys r).contains d = false := by rw [hl] at hs; exact hs.symm
    have hm : d ∉ readKeys r := by simpa using hc
    have hb := h.bytes
    by_cases h1 : r.seen.length ≥ maxDirectories
    · have : readFits (d :: readKeys r) = false := by simp [readFits, readKeys]; omega
      simp [hm, h1, this, pure]
    · by_cases h2 : r.bytes + saidSize d > maxDirectoryBytes
      · have : readFits (d :: readKeys r) = false := by simp [readFits, readKeys] at hb ⊢; omega
        simp [hm, h2, this, pure]
      · have : readFits (d :: readKeys r) = true := by simp [readFits, readKeys] at hb ⊢; omega
        simp [hm, h1, h2, this, pure, bind]

/-- What was read once each of some directories is looked into, one after the other. -/
def readAfter (blobs : blob_source) (r : Read) (l : List Digest) : Read := l.foldl (readNext blobs) r

theorem readKeys_after (blobs : blob_source) (l : List Digest) (r : Read) :
    readKeys (readAfter blobs r l) = l.foldl with_one_more (readKeys r) := by
  induction l generalizing r with
  | nil => rfl
  | cons d l ih => simp only [readAfter, List.foldl_cons] at ih ⊢; rw [ih, readKeys_next]

theorem readFits_one {ks : List Digest} {d : Digest} (h : readFits (with_one_more ks d) = true) : readFits ks = true := by
  unfold with_one_more at h
  split at h
  · exact h
  · simp [readFits] at h ⊢; omega

/-- Fewer directories are within the limits, too. -/
theorem readFits_before {l ks : List Digest} (h : readFits (l.foldl with_one_more ks) = true) : readFits ks = true := by
  induction l generalizing ks with
  | nil => exact h
  | cons d l ih => exact readFits_one (ih h)

theorem readOk_after {blobs : blob_source} {l : List Digest} {r : Read} (h : ReadOk blobs r)
    (hf : readFits (l.foldl with_one_more (readKeys r)) = true) : ReadOk blobs (readAfter blobs r l) := by
  induction l generalizing r with
  | nil => exact h
  | cons d l ih =>
    rw [List.foldl_cons] at hf
    have h1 := readOk_next h (readFits_before hf)
    rw [← readKeys_next blobs] at hf
    exact ih h1 hf

/-- Reading each directory once finds what `find` does, unless it is too much: the directories on the way, with those read
before. -/
theorem readFind_eq (blobs : blob_source) : ∀ (names : List String) (r : Read) (d : Digest), ReadOk blobs r →
    Read.find (m := Id) blobs r d names =
      if readFits ((way blobs d names).foldl with_one_more (readKeys r))
      then some (found_at blobs d names, readAfter blobs r (way blobs d names)) else none
  | [], r, d, h => by simp [Read.find, way, readAfter, h.readFits, found_at, find, pure]
  | name :: rest, r, d, h => by
    rw [Read.find]
    simp only [bind, pure]
    rw [readDirectory_eq h d]
    have hw : way blobs d (name :: rest) = d :: if rest.isEmpty then [] else match directory_called blobs d name with
        | some below => way blobs below rest
        | none => [] := rfl
    rw [hw, List.foldl_cons]
    by_cases hf1 : readFits (with_one_more (readKeys r) d) = true
    · have h1 := readOk_next h hf1
      have hk := readKeys_next blobs r d
      simp only [hf1, ite_true]
      cases hD : (blobs d).bind Messages.decodeDirectory with
      | none =>
        have hdc : directory_called blobs d name = none := by simp [directory_called, hD]
        have hfa : found_at blobs d (name :: rest) = none := by
          unfold found_at; rw [find]; simp [bind, pure, hD]
        have ht : (if rest.isEmpty then [] else match directory_called blobs d name with
            | some below => way blobs below rest
            | none => []) = [] := by rw [hdc]; split <;> rfl
        rw [ht]
        simp [hf1, hfa, readAfter]
      | some D =>
        by_cases hr : rest.isEmpty = true
        · have hn : rest = [] := by simpa using hr
          subst hn
          have hfa := found_one blobs d name
          simp [hf1, readAfter, hfa, entry_called, hD, entry_eq]
        · have hne : rest ≠ [] := by simpa using hr
          have hfa := found_below blobs d name rest hne
          cases hfd : D.directories.toList.find? (·.1 == name) with
          | none =>
            have hdc : directory_called blobs d name = none := by
              unfold directory_called; rw [hD, Option.bind_some, lookup_pairs, hfd]; rfl
            rw [hdc] at hfa
            simp only [hr, hdc, hfa, hfd]
            simp [hf1, readAfter]
          | some below =>
            have hdc : directory_called blobs d name = some below.2 := by
              unfold directory_called; rw [hD, Option.bind_some, lookup_pairs, hfd]; rfl
            rw [hdc] at hfa
            simp only [hr, hdc, hfa, hfd]
            rw [readFind_eq blobs rest (readNext blobs r d) below.2 h1, hk]
            simp [readAfter]
    · have : readFits ((if rest.isEmpty then [] else match directory_called blobs d name with
          | some below => way blobs below rest
          | none => []).foldl with_one_more (with_one_more (readKeys r) d)) = false := by
        cases hx : readFits _ with
        | false => rfl
        | true => exact absurd (readFits_before hx) hf1
      simp only [hf1, this]
      simp

/-- What is found at each path, unless they lead through too much. -/
theorem findEach_eq (blobs : blob_source) (root : Digest) : ∀ (paths : List String) (r : Read), ReadOk blobs r →
    Read.findEach (m := Id) blobs (pure false) r root paths =
      if readFits ((paths.flatMap fun path => way blobs root (path.splitOn "/")).foldl with_one_more (readKeys r))
      then some (paths.map fun path => found_at blobs root (path.splitOn "/")) else none
  | [], r, h => by simp [Read.findEach, h.readFits, pure]
  | path :: paths, r, h => by
    rw [Read.findEach]
    simp only [bind, pure, Bool.false_eq_true, ite_false]
    rw [readFind_eq blobs (path.splitOn "/") r root h, List.flatMap_cons, List.foldl_append, List.map_cons]
    by_cases hf : readFits ((way blobs root (path.splitOn "/")).foldl with_one_more (readKeys r)) = true
    · have h1 := readOk_after h hf
      have hk := readKeys_after blobs (way blobs root (path.splitOn "/")) r
      simp only [hf, ite_true]
      have ih := findEach_eq blobs root paths _ h1
      simp only [pure] at ih
      rw [ih, hk]
      split <;> rfl
    · have : readFits ((paths.flatMap fun path => way blobs root (path.splitOn "/")).foldl with_one_more
          ((way blobs root (path.splitOn "/")).foldl with_one_more (readKeys r))) = false := by
        cases hx : readFits _ with
        | false => rfl
        | true => exact absurd (readFits_before hx) hf
      simp only [hf, this]
      simp

theorem readOk_empty (blobs : blob_source) : ReadOk blobs {} :=
  ⟨(fun d x h => by cases h), rfl, (by decide)⟩

/-! ## What is said -/

/-- The digests of the tools at some paths, if there are paths and something is at each. -/
def toolsOf (blobs : blob_source) (root : Digest) (paths : Option (List String)) : Option (List Digest) :=
  paths.bind fun paths => allFound (paths.map fun path => found_at blobs root (names_in path))

/-- Whether there are paths, and they lead through too much. -/
def tooMuchFor (blobs : blob_source) (root : Digest) (paths : Option (List String)) : Bool :=
  match paths with
  | none => false
  | some paths => !readFits (looked_into blobs root paths)

/-- What is said is what is asked for, with the tools that are there, unless the paths lead through too much. -/
theorem said_eq (blobs : blob_source) (properties variables : names_and_values) (root : Digest) :
    what_is_said blobs properties variables root =
      match asks properties variables with
      | .error e => .error e
      | .ok a => if tooMuchFor blobs root a.paths then .error tooMuch else .ok (a.say (toolsOf blobs root a.paths)) := by
  unfold what_is_said said toolsOf tooMuchFor
  cases asks properties variables with
  | error e => rfl
  | ok a =>
    cases h : a.paths with
    | none => simp [h, pure]
    | some paths =>
      simp only [h, bind, pure]
      have e1 : (fun path : String => way blobs root (path.splitOn "/")) = fun path => way blobs root (names_in path) := rfl
      have e2 : (fun path : String => found_at blobs root (path.splitOn "/")) =
          fun path => found_at blobs root (names_in path) := rfl
      have hk : readKeys ({} : Read) = [] := rfl
      have he := findEach_eq blobs root paths {} (readOk_empty blobs)
      simp only [pure] at he
      rw [he, e1, e2, hk]
      simp only [looked_into, Option.bind_some]
      obtain ⟨x, hx⟩ : ∃ x, readFits (List.foldl with_one_more [] (List.flatMap (fun path => way blobs root (names_in path)) paths)) = x :=
        ⟨_, rfl⟩
      simp only [hx]
      cases x <;> simp

/-- What is said by an action that is not refused. -/
theorem said_ok {blobs : blob_source} {properties variables : names_and_values} {root : Digest}
    (h : ¬is_refused (what_is_said blobs properties variables root) = true) :
    ∃ a, asks properties variables = .ok a ∧
      what_is_said blobs properties variables root = .ok (a.say (toolsOf blobs root a.paths)) := by
  rw [said_eq] at h ⊢
  cases ha : asks properties variables with
  | error e => simp [ha, is_refused] at h
  | ok a =>
    cases ht : tooMuchFor blobs root a.paths with
    | true => simp [ha, ht, is_refused] at h
    | false => exact ⟨a, rfl, by simp [ht]⟩

theorem allFound_some : ∀ (l : List (Option Digest)) (digests : List Digest),
    allFound l = some digests ↔ l = digests.map some
  | [], [] => by simp [allFound]
  | [], d :: ds => by
    simp only [allFound, List.map_cons]
    constructor <;> intro h <;> cases h
  | none :: l, ds => by
    simp only [allFound]
    constructor
    · intro h; cases h
    · intro h; cases ds <;> cases h
  | some x :: l, ds => by
    simp only [allFound]
    cases hr : allFound l with
    | none =>
      constructor
      · intro h; cases h
      · intro h
        cases ds with
        | nil => cases h
        | cons d ds =>
          rw [List.map_cons] at h
          injection h with h1 h2
          have := (allFound_some l ds).mpr h2
          rw [hr] at this
          cases this
    | some got =>
      rw [Option.map_some]
      constructor
      · intro h
        injection h with h
        subst h
        rw [List.map_cons, (allFound_some l got).mp hr]
      · intro h
        cases ds with
        | nil => cases h
        | cons d ds =>
          rw [List.map_cons] at h
          injection h with h1 h2
          injection h1 with h1
          subst h1
          have := (allFound_some l ds).mpr h2
          rw [hr] at this
          injection this with this
          subst this
          rfl

theorem allFound_none (l : List (Option Digest)) (h : (l.any (·.isNone)) = true) : allFound l = none := by
  cases hf : allFound l with
  | none => rfl
  | some digests =>
    have := (allFound_some l digests).mp hf
    obtain ⟨x, hx, hn⟩ := List.any_eq_true.mp h
    rw [this] at hx
    obtain ⟨d, _, hd⟩ := List.mem_map.mp hx
    rw [← hd] at hn
    cases hn

/-- What `only` answers for a name that is there with a value, and for one that is not there. -/
theorem only_with {what : String} {all : names_and_values} {name value : String} {r : Option String}
    (h : only what all name = .ok r) (hn : is_named_with all name value = true) : r = some value := by
  obtain ⟨x, hx, hv⟩ := (named_with_iff all name value).mp hn
  rcases only_cases what all name with ⟨hv', ho⟩ | ⟨one, hv', ho⟩ | ⟨hv', e, ho⟩
  · rw [hv'] at hx; cases hx
  · rw [hv'] at hx
    rw [ho] at h
    cases h
    rw [← hv, List.mem_singleton.mp hx]
  · rw [ho] at h; cases h

theorem only_without {what : String} {all : names_and_values} {name : String} {r : Option String}
    (h : only what all name = .ok r) (hn : ¬is_named all name = true) : r = none := by
  have hv : valuesOf all name = [] := Classical.byContradiction fun h => hn ((named_iff all name).mpr h)
  rcases only_cases what all name with ⟨hv', ho⟩ | ⟨one, hv', ho⟩ | ⟨hv', e, ho⟩
  · rw [ho] at h; cases h; rfl
  · rw [hv] at hv'; cases hv'
  · rw [ho] at h; cases h

/-- Whether what the input root has at each of some paths is these digests, in that order. -/
def found_are (blobs : blob_source) (root : Digest) (paths : text_list) (digests : digest_list) : Bool :=
  paths.map (fun path => found_at blobs root (names_in path)) = digests.map some

/-- The tools are found if the variable names them and each is there. -/
theorem tools_found {blobs : blob_source} {root : Digest} {variables : names_and_values} {paths : Option (List String)}
    {value : String} {digests : List Digest} (h : pathsOf variables = .ok paths)
    (hn : is_named_with variables TOOLS_VARIABLE value = true) (ha : found_are blobs root (paths_in value) digests = true) :
    toolsOf blobs root paths = some digests := by
  obtain ⟨x, hx, hv⟩ := (named_with_iff variables _ value).mp hn
  rw [tools_name] at hx
  rcases pathsOf_ok h with ⟨_, hv'⟩ | ⟨one, hv', rfl⟩
  · rw [hv'] at hx; cases hx
  · rw [hv'] at hx
    rw [List.mem_singleton.mp hx] at hv
    simp only [toolsOf, Option.bind_some, hv]
    unfold found_are paths_in at ha
    exact (allFound_some _ digests).mpr (of_decide_eq_true ha)

/-- None are found if the variable is not there, or one of those that it names is not. -/
theorem tools_missing {blobs : blob_source} {root : Digest} {variables : names_and_values} {paths : Option (List String)}
    {value : String} (h : pathsOf variables = .ok paths)
    (hn : ¬is_named variables TOOLS_VARIABLE = true ∨
      (is_named_with variables TOOLS_VARIABLE value = true ∧ lacks_one blobs root (paths_in value) = true)) :
    toolsOf blobs root paths = none := by
  rcases pathsOf_ok h with ⟨rfl, _⟩ | ⟨one, hv', rfl⟩
  · rfl
  · rcases hn with hn | ⟨hn, hm⟩
    · exact absurd ((named_iff variables _).mpr (by rw [tools_name, hv']; simp)) hn
    · obtain ⟨x, hx, hv⟩ := (named_with_iff variables _ value).mp hn
      rw [tools_name, hv'] at hx
      rw [List.mem_singleton.mp hx] at hv
      simp only [toolsOf, Option.bind_some, hv]
      unfold lacks_one paths_in at hm
      exact allFound_none _ (by rw [List.any_map]; exact hm)

/-! ## The properties -/

#property prop_a_test_names_1000_tools_in_100000_bytes_at_most by
  decide

#property prop_tools_are_looked_up_in_1000_directories_of_4_MiB_and_a_command_of_1_MiB by
  decide

theorem readTooMuch_iff (l : List Digest) : are_too_much l most_directories most_directory_bytes = !readFits l := by
  have hc : most_directories.toNat = maxDirectories := by decide
  have hb : most_directory_bytes.toNat = maxDirectoryBytes := by decide
  have hs : (l.map fun d => d.size_bytes.toUInt64.toNat) = l.map saidSize := rfl
  unfold are_too_much readFits
  rw [hc, hb, hs]
  by_cases h1 : l.length ≤ maxDirectories <;> by_cases h2 : (l.map saidSize).sum ≤ maxDirectoryBytes <;> simp [h1, h2] <;> omega

/-- Whether the paths lead through too much is said of the one value that the variable has, if it has one. -/
theorem readLeads_iff {blobs : blob_source} {root : Digest} {variables : names_and_values} {paths : Option (List String)}
    (h : pathsOf variables = .ok paths) : leads_through_too_much blobs variables root = tooMuchFor blobs root paths := by
  have ha : leads_through_too_much blobs variables root =
      (valuesOf variables toolsName).any fun p =>
        are_too_much (looked_into blobs root (paths_in p.2)) most_directories most_directory_bytes := by
    unfold leads_through_too_much valuesOf
    rw [List.any_filter, tools_name]
    congr 1
  rw [ha]
  rcases pathsOf_ok h with ⟨rfl, hv⟩ | ⟨one, hv, rfl⟩
  · simp [hv, tooMuchFor]
  · simp [hv, tooMuchFor, readTooMuch_iff, paths_in]

#property prop_an_action_is_refused_if_it_says_its_affinity_wrongly by
  intro blobs properties variables root
  simp only [prop_an_action_is_refused_if_it_says_its_affinity_wrongly]
  have hE : (∃ e, asks properties variables = .error e) ↔
      ((is_named_twice properties MODE_PROPERTY || is_named_twice properties KEY_PROPERTY
          || is_named_twice variables TOOLS_VARIABLE)
        || (!names_only_modes properties || !has_tools_within variables most_bytes most_paths)) = true := by
    rw [asks_error, mode_refused, key_refused, paths_refused]
    generalize is_named_twice properties MODE_PROPERTY = a
    generalize is_named_twice properties KEY_PROPERTY = b
    generalize is_named_twice variables TOOLS_VARIABLE = c
    generalize names_only_modes properties = d
    generalize has_tools_within variables most_bytes most_paths = e
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> simp
  have key : is_refused (what_is_said blobs properties variables root) =
      (((is_named_twice properties MODE_PROPERTY || is_named_twice properties KEY_PROPERTY
          || is_named_twice variables TOOLS_VARIABLE)
        || (!names_only_modes properties || !has_tools_within variables most_bytes most_paths))
        || leads_through_too_much blobs variables root) := by
    rw [said_eq]
    cases ha : asks properties variables with
    | error e => rw [hE.mp ⟨e, ha⟩]; simp [is_refused]
    | ok a =>
      have hne : ((is_named_twice properties MODE_PROPERTY || is_named_twice properties KEY_PROPERTY
          || is_named_twice variables TOOLS_VARIABLE)
        || (!names_only_modes properties || !has_tools_within variables most_bytes most_paths)) = false := by
        refine Bool.eq_false_iff.mpr fun hx => ?_
        obtain ⟨e, he⟩ := hE.mpr hx
        rw [ha] at he
        cases he
      rw [hne, readLeads_iff (asks_ok ha).2.2]
      cases ht : tooMuchFor blobs root a.paths <;> simp [is_refused, ht]
  simp [CStyle.CCond.isTrue, key, says_something_twice, Bool.or_assoc]

#witness witness_another_mode_is_refused

#property prop_an_action_that_says_its_affinity_wrongly_is_INVALID_ARGUMENT by
  decide

theorem tools_key {blobs : blob_source} {properties variables : names_and_values} {root : Digest} {value : String}
    {digests : List Digest} (h1 : ¬is_refused (what_is_said blobs properties variables root) = true)
    (h2 : is_named_with variables TOOLS_VARIABLE value = true) (h3 : found_are blobs root (paths_in value) digests = true) :
    has_key_of_tools (what_is_said blobs properties variables root) (hash_of (what_is_hashed digests)) = true := by
  obtain ⟨a, ha, hx⟩ := said_ok h1
  obtain ⟨_, _, hp⟩ := asks_ok ha
  rw [hx, tools_found hp h2 h3]
  simp [has_key_of_tools, Asks.say, Asks.key, hash_of, what_is_hashed]

theorem sent_key {blobs : blob_source} {properties variables : names_and_values} {root : Digest} {value key : String}
    (h1 : ¬is_refused (what_is_said blobs properties variables root) = true)
    (h2 : is_named_with properties KEY_PROPERTY key = true)
    (h3 : ¬is_named variables TOOLS_VARIABLE = true ∨
      (is_named_with variables TOOLS_VARIABLE value = true ∧ lacks_one blobs root (paths_in value) = true)) :
    has_key_sent (what_is_said blobs properties variables root) (hash_of (what_is_hashed_for_text key)) = true := by
  obtain ⟨a, ha, hx⟩ := said_ok h1
  obtain ⟨_, hs, hp⟩ := asks_ok ha
  rw [key_name] at h2
  rw [hx, tools_missing hp h3]
  simp [has_key_sent, Asks.say, Asks.key, only_with hs h2, hash_of, what_is_hashed_for_text, sentKey]

theorem no_key {blobs : blob_source} {properties variables : names_and_values} {root : Digest} {value : String}
    (h1 : ¬is_refused (what_is_said blobs properties variables root) = true)
    (h2 : ¬is_named properties KEY_PROPERTY = true)
    (h3 : ¬is_named variables TOOLS_VARIABLE = true ∨
      (is_named_with variables TOOLS_VARIABLE value = true ∧ lacks_one blobs root (paths_in value) = true)) :
    has_no_key (what_is_said blobs properties variables root) = true := by
  obtain ⟨a, ha, hx⟩ := said_ok h1
  obtain ⟨_, hs, hp⟩ := asks_ok ha
  rw [key_name] at h2
  rw [hx, tools_missing hp h3]
  simp [has_no_key, Asks.say, Asks.key, only_without hs h2]

/-- A name that is there has the value that `value_of` gives, among others if it is there more than once. -/
theorem named_value {all : names_and_values} {name : String} (h : is_named all name = true) :
    is_named_with all name (value_of all name) = true := by
  unfold is_named at h
  unfold is_named_with value_of
  generalize all.toList = l at h ⊢
  induction l with
  | nil => cases h
  | cons p rest ih =>
    obtain ⟨n, v⟩ := p
    by_cases hn : name = n
    · subst hn; simp [List.lookup]
    · have hne : (name == n) = false := by simpa using hn
      have hr : rest.any (·.1 = name) = true := by
        simpa [List.any_cons, show ¬n = name from fun e => hn e.symm] using h
      have := ih hr
      simp only [List.lookup, hne, decide_eq_true_eq, List.mem_cons] at this ⊢
      exact .inr this

/-- Where nothing is missing, what is at the paths is `digests_at`. -/
theorem at_digests {blobs : blob_source} {root : Digest} {paths : List String} (h : ¬lacks_one blobs root paths = true) :
    found_are blobs root paths (digests_at blobs root paths) = true := by
  unfold lacks_one at h
  unfold found_are digests_at
  refine decide_eq_true ?_
  induction paths with
  | nil => rfl
  | cons path rest ih =>
    have h1 : ¬rest.any (fun path => (found_at blobs root (names_in path)).isNone) = true := fun hx => h (by simp [hx])
    cases hf : found_at blobs root (names_in path) with
    | none => exact absurd (by simp [hf]) h
    | some d => simp only [List.map_cons, List.filterMap_cons, hf, ih h1]

#property prop_an_action_with_tools_has_the_key_of_its_tools by
  intro blobs properties variables root
  simp only [prop_an_action_with_tools_has_the_key_of_its_tools]
  by_cases h1 : is_refused (what_is_said blobs properties variables root) = true
  · simp [CStyle.CCond.isTrue, has_its_tools, h1]
  · by_cases h3 : is_named variables TOOLS_VARIABLE = true
    · by_cases h5 : lacks_one blobs root (paths_in (value_of variables TOOLS_VARIABLE)) = true
      · by_cases h2 : is_named properties KEY_PROPERTY = true
        · simp [CStyle.CCond.isTrue, has_its_tools, h1, h2, h3, h5, sent_key h1 (named_value h2) (.inr ⟨named_value h3, h5⟩)]
        · simp [CStyle.CCond.isTrue, has_its_tools, h1, h2, h3, h5, no_key h1 h2 (.inr ⟨named_value h3, h5⟩)]
      · simp [CStyle.CCond.isTrue, has_its_tools, h1, h3, h5, tools_key h1 (named_value h3) (at_digests h5)]
    · by_cases h2 : is_named properties KEY_PROPERTY = true
      · simp [CStyle.CCond.isTrue, has_its_tools, h1, h2, h3, sent_key (value := "") h1 (named_value h2) (.inl h3)]
      · simp [CStyle.CCond.isTrue, has_its_tools, h1, h2, h3, no_key (value := "") h1 h2 (.inl h3)]

#property prop_an_action_without_tools_has_the_key_of_what_bazel_sent by
  intro blobs properties variables root
  simp only [prop_an_action_without_tools_has_the_key_of_what_bazel_sent]
  by_cases h1 : is_refused (what_is_said blobs properties variables root) = true
  · simp [CStyle.CCond.isTrue, has_its_tools, h1]
  · by_cases h3 : is_named variables TOOLS_VARIABLE = true
    · by_cases h5 : lacks_one blobs root (paths_in (value_of variables TOOLS_VARIABLE)) = true
      · by_cases h2 : is_named properties KEY_PROPERTY = true
        · simp [CStyle.CCond.isTrue, has_its_tools, h1, h2, h3, h5, sent_key h1 (named_value h2) (.inr ⟨named_value h3, h5⟩)]
        · simp [CStyle.CCond.isTrue, has_its_tools, h1, h2, h3, h5, no_key h1 h2 (.inr ⟨named_value h3, h5⟩)]
      · simp [CStyle.CCond.isTrue, has_its_tools, h1, h3, h5, tools_key h1 (named_value h3) (at_digests h5)]
    · by_cases h2 : is_named properties KEY_PROPERTY = true
      · simp [CStyle.CCond.isTrue, has_its_tools, h1, h2, h3, sent_key (value := "") h1 (named_value h2) (.inl h3)]
      · simp [CStyle.CCond.isTrue, has_its_tools, h1, h2, h3, no_key (value := "") h1 h2 (.inl h3)]

#property prop_an_action_without_tools_or_a_sent_key_has_no_key by
  intro blobs properties variables root
  simp only [prop_an_action_without_tools_or_a_sent_key_has_no_key]
  by_cases h1 : is_refused (what_is_said blobs properties variables root) = true
  · simp [CStyle.CCond.isTrue, has_its_tools, h1]
  · by_cases h3 : is_named variables TOOLS_VARIABLE = true
    · by_cases h5 : lacks_one blobs root (paths_in (value_of variables TOOLS_VARIABLE)) = true
      · by_cases h2 : is_named properties KEY_PROPERTY = true
        · simp [CStyle.CCond.isTrue, has_its_tools, h1, h2, h3, h5, sent_key h1 (named_value h2) (.inr ⟨named_value h3, h5⟩)]
        · simp [CStyle.CCond.isTrue, has_its_tools, h1, h2, h3, h5, no_key h1 h2 (.inr ⟨named_value h3, h5⟩)]
      · simp [CStyle.CCond.isTrue, has_its_tools, h1, h3, h5, tools_key h1 (named_value h3) (at_digests h5)]
    · by_cases h2 : is_named properties KEY_PROPERTY = true
      · simp [CStyle.CCond.isTrue, has_its_tools, h1, h2, h3, sent_key (value := "") h1 (named_value h2) (.inl h3)]
      · simp [CStyle.CCond.isTrue, has_its_tools, h1, h2, h3, no_key (value := "") h1 h2 (.inl h3)]

#property prop_what_is_hashed_for_a_sent_key_says_which_text by
  intro a b
  simp [prop_what_is_hashed_for_a_sent_key_says_which_text, are_same_bytes, what_is_hashed_for_text, sentBytes, is_same_text,
    String.toByteArray_inj]

#property prop_a_key_that_bazel_sent_is_no_key_of_tools by
  intro a sent tools
  simp only [prop_a_key_that_bazel_sent_is_no_key_of_tools, has_key_sent, has_key_of_tools]
  rcases a with _ | _ | ⟨_ | _, _⟩ <;> simp

#witness witness_bazels_key_is_used
#witness witness_affinity_alone_is_no_key

theorem exclusive_iff {blobs : blob_source} {properties variables : names_and_values} {root : Digest}
    (h1 : ¬is_refused (what_is_said blobs properties variables root) = true)
    (h2 : ¬has_no_key (what_is_said blobs properties variables root) = true) :
    is_exclusive (what_is_said blobs properties variables root) = is_named_with properties MODE_PROPERTY EXCLUSIVE := by
  obtain ⟨a, ha, hx⟩ := said_ok h1
  obtain ⟨hm, _, _⟩ := asks_ok ha
  rw [hx] at h2 ⊢
  have hmode : ∀ s, a.say (toolsOf blobs root a.paths) = some s → s.mode = a.mode := by
    intro s hs
    unfold Asks.say at hs
    cases hk : a.key (toolsOf blobs root a.paths) with
    | none => rw [hk] at hs; cases hs
    | some key =>
      rw [hk, Option.map_some] at hs
      injection hs with hs
      rw [← hs]
  cases hs : a.say (toolsOf blobs root a.paths) with
  | none => simp [hs, has_no_key] at h2
  | some s =>
    rw [Bool.eq_iff_iff, named_with_iff, mode_name]
    simp only [is_exclusive, decide_eq_true_eq, hmode s hs]
    exact modeOf_ok hm

#property prop_a_key_is_exclusive_if_the_action_says_so by
  intro blobs properties variables root
  simp only [prop_a_key_is_exclusive_if_the_action_says_so]
  by_cases h1 : is_refused (what_is_said blobs properties variables root) = true
  · simp [CStyle.CCond.isTrue, h1]
  · by_cases h2 : has_no_key (what_is_said blobs properties variables root) = true
    · simp [CStyle.CCond.isTrue, h1, h2]
    · simp [CStyle.CCond.isTrue, h1, h2, exclusive_iff h1 h2]

#witness witness_exclusive_and_not

theorem same_answer_self (a : affinity_answer) : is_same_answer a a = true := by
  cases a <;> simp [is_same_answer]

#property prop_the_affinity_of_an_action_is_what_its_properties_command_and_inputs_say by
  intro blobs action
  have h : what_action_says blobs action =
      what_is_said blobs (properties_of action) (variables_of blobs action) (root_of action) := by
    have hm : most_command_bytes.toNat = maxCommandBytes := by decide
    have hs : action.command.size_bytes.toUInt64.toNat = saidSize action.command := rfl
    unfold what_action_says Affinity.read what_is_said variables_of properties_of root_of
    rw [hm, hs]
    by_cases hl : saidSize action.command > maxCommandBytes
    · simp [hl, bind, pure]
    · simp only [hl, bind, pure, Bool.false_eq_true, ite_false]
      cases (blobs action.command).bind Messages.decodeCommand <;> rfl
  simp [prop_the_affinity_of_an_action_is_what_its_properties_command_and_inputs_say, h, same_answer_self]

#property prop_the_log_tells_what_was_read_of_an_actions_affinity by
  intro a b
  simp only [prop_the_log_tells_what_was_read_of_an_actions_affinity]
  rcases a with _ | _ | ⟨_ | _, _ | _⟩ <;> rcases b with _ | _ | ⟨_ | _, _ | _⟩ <;>
    simp [CStyle.CCond.isTrue, is_refused, has_no_key, has_any_key_sent, is_exclusive, is_same_text, log_of, logged]

/-! ## What is hashed -/

theorem byte_eq {a b : Nat} (h : (a % 256).toUInt8 = (b % 256).toUInt8) : a % 256 = b % 256 := by
  have := congrArg UInt8.toNat h
  simpa using this

theorem wordBytes_inj {a b : UInt64} (h : wordBytes a = wordBytes b) : a = b := by
  have ha := a.toNat_lt
  have hb := b.toNat_lt
  simp only [wordBytes, List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := h
  have h0 := byte_eq h0
  have h1 := byte_eq h1
  have h2 := byte_eq h2
  have h3 := byte_eq h3
  have h4 := byte_eq h4
  have h5 := byte_eq h5
  have h6 := byte_eq h6
  have h7 := byte_eq h7
  apply UInt64.toNat_inj.mp
  omega

theorem digestBytes_length (d : Digest) : (digestBytes d).length = 40 := by
  obtain ⟨⟨⟨a0, a1, a2, a3⟩, wa⟩, sa⟩ := d
  rfl

/-- The bytes of a digest say all of it. -/
theorem digestBytes_inj {a b : Digest} (h : digestBytes a = digestBytes b) : a = b := by
  obtain ⟨⟨⟨a0, a1, a2, a3⟩, wa⟩, sa⟩ := a
  obtain ⟨⟨⟨b0, b1, b2, b3⟩, wb⟩, sb⟩ := b
  simp only [digestBytes] at h
  have l (w : UInt64) : (wordBytes w).length = 8 := rfl
  obtain ⟨h, h4⟩ := List.append_inj h (by simp [l])
  obtain ⟨h, h3⟩ := List.append_inj h (by simp [l])
  obtain ⟨h, h2⟩ := List.append_inj h (by simp [l])
  obtain ⟨h0, h1⟩ := List.append_inj h (by simp [l])
  have e0 := wordBytes_inj h0
  have e1 := wordBytes_inj h1
  have e2 := wordBytes_inj h2
  have e3 := wordBytes_inj h3
  have e4 := wordBytes_inj h4
  subst e0 e1 e2 e3
  obtain ⟨sa⟩ := sa
  obtain ⟨sb⟩ := sb
  simp only at e4
  subst e4
  rfl

theorem flat_inj : ∀ {a b : List Digest}, a.flatMap digestBytes = b.flatMap digestBytes → a = b
  | [], [], _ => rfl
  | [], d :: b, h => by
    have := congrArg List.length h
    simp only [List.flatMap_nil, List.flatMap_cons, List.length_nil, List.length_append, digestBytes_length] at this
    omega
  | d :: a, [], h => by
    have := congrArg List.length h
    simp only [List.flatMap_nil, List.flatMap_cons, List.length_nil, List.length_append, digestBytes_length] at this
    omega
  | d :: a, e :: b, h => by
    rw [List.flatMap_cons, List.flatMap_cons] at h
    obtain ⟨h1, h2⟩ := List.append_inj h (by rw [digestBytes_length, digestBytes_length])
    rw [digestBytes_inj h1, flat_inj h2]

/-- The number of a digest is of no other. -/
theorem digestRank_inj {a b : Digest} (h : rank a = rank b) : a = b := by
  obtain ⟨⟨⟨a0, a1, a2, a3⟩, wa⟩, sa⟩ := a
  obtain ⟨⟨⟨b0, b1, b2, b3⟩, wb⟩, sb⟩ := b
  simp only [rank] at h
  have := a0.toNat_lt; have := a1.toNat_lt; have := a2.toNat_lt; have := a3.toNat_lt; have := sa.toUInt64.toNat_lt
  have := b0.toNat_lt; have := b1.toNat_lt; have := b2.toNat_lt; have := b3.toNat_lt; have := sb.toUInt64.toNat_lt
  have e0 : a0 = b0 := UInt64.toNat_inj.mp (by omega)
  have e1 : a1 = b1 := UInt64.toNat_inj.mp (by omega)
  have e2 : a2 = b2 := UInt64.toNat_inj.mp (by omega)
  have e3 : a3 = b3 := UInt64.toNat_inj.mp (by omega)
  have e4 : sa.toUInt64 = sb.toUInt64 := UInt64.toNat_inj.mp (by omega)
  subst e0 e1 e2 e3
  obtain ⟨sa⟩ := sa
  obtain ⟨sb⟩ := sb
  simp only at e4
  subst e4
  rfl

theorem mem_insertDigest (d x : Digest) (l : List Digest) : x ∈ Affinity.insert d l ↔ x = d ∨ x ∈ l := by
  induction l with
  | nil => simp [Affinity.insert]
  | cons e rest ih =>
    unfold Affinity.insert
    split
    · simp
    · split
      · next he =>
        have := digestRank_inj he
        subst this
        simp
      · rw [List.mem_cons, ih, List.mem_cons]
        constructor
        · rintro (h | h | h)
          · exact .inr (.inl h)
          · exact .inl h
          · exact .inr (.inr h)
        · rintro (h | h | h)
          · exact .inr (.inl h)
          · exact .inl h
          · exact .inr (.inr h)

/-- In the order of their numbers, and none twice. -/
def ByRank (l : List Digest) : Prop := l.Pairwise fun a b => rank a < rank b

theorem byRank_insert (d : Digest) {l : List Digest} (h : ByRank l) : ByRank (Affinity.insert d l) := by
  induction l with
  | nil => simp [Affinity.insert, ByRank]
  | cons e rest ih =>
    have h' := List.pairwise_cons.mp h
    unfold Affinity.insert
    split
    · next hlt =>
      refine List.pairwise_cons.mpr ⟨fun x hx => ?_, h⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hlt
      · exact Nat.lt_trans hlt (h'.1 x hx)
    · split
      · exact h
      · next h1 h2 =>
        refine List.pairwise_cons.mpr ⟨fun x hx => ?_, ih h'.2⟩
        rcases (mem_insertDigest d x rest).mp hx with rfl | hx
        · omega
        · exact h'.1 x hx

theorem mem_onceDigest (x : Digest) (l : List Digest) : x ∈ once l ↔ x ∈ l := by
  induction l with
  | nil => simp [once]
  | cons d l ih =>
    unfold once at ih ⊢
    rw [List.foldr_cons, mem_insertDigest, ih, List.mem_cons]

theorem byRank_once (l : List Digest) : ByRank (once l) := by
  induction l with
  | nil => simp [once, ByRank]
  | cons d l ih =>
    unfold once at ih ⊢
    rw [List.foldr_cons]
    exact byRank_insert d ih

/-- Two such lists with the same digests are the same list. -/
theorem byRank_ext : ∀ {a b : List Digest}, ByRank a → ByRank b → (∀ x, x ∈ a ↔ x ∈ b) → a = b
  | [], [], _, _, _ => rfl
  | [], y :: b, _, _, h => absurd ((h y).mpr List.mem_cons_self) List.not_mem_nil
  | x :: a, [], _, _, h => absurd ((h x).mp List.mem_cons_self) List.not_mem_nil
  | x :: a, y :: b, ha, hb, h => by
    have ha' := List.pairwise_cons.mp ha
    have hb' := List.pairwise_cons.mp hb
    have hxy : x = y := by
      rcases List.mem_cons.mp ((h x).mp List.mem_cons_self) with e | hx
      · exact e
      · rcases List.mem_cons.mp ((h y).mpr List.mem_cons_self) with e | hy
        · exact e.symm
        · have := hb'.1 x hx
          have := ha'.1 y hy
          omega
    subst hxy
    congr 1
    refine byRank_ext ha'.2 hb'.2 fun z => ⟨fun hz => ?_, fun hz => ?_⟩
    · rcases List.mem_cons.mp ((h z).mp (List.mem_cons_of_mem _ hz)) with e | hz'
      · subst e
        have := ha'.1 z hz
        omega
      · exact hz'
    · rcases List.mem_cons.mp ((h z).mpr (List.mem_cons_of_mem _ hz)) with e | hz'
      · subst e
        have := hb'.1 z hz
        omega
      · exact hz'

theorem sameMembers_iff (a b : List Digest) : has_same_members a b = true ↔ ∀ x, x ∈ a ↔ x ∈ b := by
  simp only [has_same_members, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem]
  constructor
  · rintro ⟨h1, h2⟩ x; exact ⟨h1 x, h2 x⟩
  · intro h; exact ⟨fun x hx => (h x).mp hx, fun x hx => (h x).mpr hx⟩

#property prop_what_is_hashed_for_tools_says_which_digests by
  intro a b
  have key : are_same_bytes (what_is_hashed a) (what_is_hashed b) = has_same_members a b := by
    rw [Bool.eq_iff_iff, sameMembers_iff]
    constructor
    · intro h
      have hb : hashed a = hashed b := of_decide_eq_true h
      have hl : ((once a).flatMap digestBytes).toArray = ((once b).flatMap digestBytes).toArray := congrArg ByteArray.data hb
      have ho : once a = once b := flat_inj (by simpa using hl)
      intro x
      rw [← mem_onceDigest x a, ← mem_onceDigest x b, ho]
    · intro h
      have ho : once a = once b := byRank_ext (byRank_once a) (byRank_once b) fun x => by rw [mem_onceDigest, mem_onceDigest]; exact h x
      simp [are_same_bytes, what_is_hashed, hashed, ho]
  simp [prop_what_is_hashed_for_tools_says_which_digests, key]

/-! ## What a worker has to have -/

/-- An action is accepted exactly if it is within the limits, and what it is placed by makes sense. -/
theorem accepted_iff (properties : names_and_values) :
    is_accepted (platform_of properties) = true ↔
      (Platform.withinLimits properties = .ok () ∧
        ∃ w, Platform.wantedOf (Platform.forPlacing properties) (Platform.keyOf (Platform.forWorkers properties)) = .ok w) := by
  unfold platform_of Platform.wanted
  cases Platform.withinLimits properties with
  | error e => simp [is_accepted]
  | ok u =>
    cases Platform.wantedOf (Platform.forPlacing properties) (Platform.keyOf (Platform.forWorkers properties)) <;>
      simp [is_accepted]

theorem forWorkers_without (properties : names_and_values) :
    Platform.forWorkers (without_affinity properties) = Platform.forWorkers properties := by
  apply Array.ext'
  simp only [Platform.forWorkers, without_affinity, Array.toList_filter, List.filter_filter]
  apply List.filter_congr
  intro x _
  by_cases h1 : x.1 = "affinity" <;> by_cases h2 : x.1 = "persistentWorkerKey" <;>
    simp [Platform.ours, modeName, keyName, MODE_PROPERTY, KEY_PROPERTY, h1, h2]

theorem forPlacing_without (properties : names_and_values) :
    Platform.forPlacing (without_affinity properties) = Platform.forPlacing properties := by
  apply Array.ext'
  simp only [Platform.forPlacing, without_affinity, Array.toList_filter, List.filter_filter]
  apply List.filter_congr
  intro x _
  by_cases h1 : x.1 = "affinity" <;> by_cases h2 : x.1 = "persistentWorkerKey" <;>
    simp [Platform.placing, MODE_PROPERTY, KEY_PROPERTY, h1, h2]

#property prop_affinity_properties_change_nothing_of_the_platform by
  intro properties
  simp only [prop_affinity_properties_change_nothing_of_the_platform]
  cases h1 : platform_of properties with
  | error e => simp [CStyle.CCond.isTrue, is_accepted]
  | ok a =>
    cases h2 : platform_of (without_affinity properties) with
    | error e => simp [CStyle.CCond.isTrue, is_accepted]
    | ok b =>
      have : a = b := by
        unfold platform_of Platform.wanted at h1 h2
        cases hl1 : Platform.withinLimits properties with
        | error e => rw [hl1] at h1; cases h1
        | ok u =>
          cases hl2 : Platform.withinLimits (without_affinity properties) with
          | error e => rw [hl2] at h2; cases h2
          | ok v =>
            rw [hl1] at h1
            rw [hl2, forPlacing_without, forWorkers_without] at h2
            exact Except.ok.inj (h1.symm.trans h2)
      simp [CStyle.CCond.isTrue, is_accepted, is_same_platform, this]

theorem sum_filter_le {α : Type} (l : List α) (f : α → Bool) (g : α → Nat) : ((l.filter f).map g).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.filter_cons]
    split
    · simp only [List.map_cons, List.sum_cons]; omega
    · simp only [List.map_cons, List.sum_cons]; omega

theorem few_iff (properties : names_and_values) :
    are_few properties most_properties most_property_bytes = true ↔ Platform.withinLimits properties = .ok () := by
  have hc : most_properties.toNat = Platform.maxProperties := by decide
  have hb : most_property_bytes.toNat = Platform.maxPropertyBytes := by decide
  unfold are_few Platform.withinLimits
  rw [hc, hb]
  by_cases h1 : properties.size > Platform.maxProperties
  · simp [h1]; omega
  · by_cases h2 : (properties.toList.map fun p => p.1.utf8ByteSize + p.2.utf8ByteSize).sum > Platform.maxPropertyBytes
    · simp [h1, h2] <;> omega
    · simp [h1, h2] <;> omega

/-- Fewer properties are within the limits, too. -/
theorem few_without {properties : names_and_values} (h : Platform.withinLimits properties = .ok ()) :
    Platform.withinLimits (without_affinity properties) = .ok () := by
  have hc : most_properties.toNat = Platform.maxProperties := by decide
  have hb : most_property_bytes.toNat = Platform.maxPropertyBytes := by decide
  rw [← few_iff] at h ⊢
  simp only [are_few, Bool.and_eq_true, decide_eq_true_eq, hc, hb] at h ⊢
  refine ⟨Nat.le_trans (Array.size_filter_le ..) h.1, Nat.le_trans ?_ h.2⟩
  unfold without_affinity
  rw [Array.toList_filter]
  exact sum_filter_le _ _ _

#property prop_an_action_has_100_properties_in_10000_bytes_at_most by
  decide

#property prop_properties_with_affinity_are_accepted_as_without_if_they_are_few by
  intro properties
  have key : is_accepted (platform_of properties) =
      (is_accepted (platform_of (without_affinity properties)) && are_few properties most_properties most_property_bytes) := by
    rw [Bool.eq_iff_iff, Bool.and_eq_true, accepted_iff, accepted_iff, forPlacing_without, forWorkers_without, few_iff]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨few_without h1, h2⟩, h1⟩
    · rintro ⟨⟨_, h2⟩, h1⟩; exact ⟨h1, h2⟩
  simp [prop_properties_with_affinity_are_accepted_as_without_if_they_are_few, CStyle.CCond.isTrue, key]

theorem named_any (all : names_and_values) (name : String) : is_named all name = true ↔ ∃ x ∈ all.toList, x.1 = name := by
  simp only [is_named, List.any_eq_true, decide_eq_true_eq]

#property prop_no_worker_says_what_actions_say by
  intro properties
  have key : refuses_worker properties =
      ((is_named properties MODE_PROPERTY || is_named properties KEY_PROPERTY) ||
        (is_named properties DEVICES_PROPERTY || is_named properties WITHIN_PROPERTY || is_named properties NODES_PROPERTY
          || is_named properties NODES_WITHIN_PROPERTY)) := by
    have hl : refuses_worker properties = true ↔ ∃ x ∈ properties.toList, Platform.ours.contains x.1 = true := by
      unfold refuses_worker Platform.refusedOfWorker
      cases h1 : (properties.toList.any fun p => Platform.placing.contains p.1) with
      | true =>
        simp only [ite_true, Option.isSome_some, true_iff]
        obtain ⟨x, hx, hp⟩ := List.any_eq_true.mp h1
        exact ⟨x, hx, by simp [Platform.ours] at hp ⊢; exact .inl hp⟩
      | false =>
        cases h2 : (properties.toList.any fun p => Platform.ours.contains p.1) with
        | true =>
          simp only [Bool.false_eq_true, ite_false, ite_true, Option.isSome_some, true_iff]
          exact List.any_eq_true.mp h2
        | false =>
          simp only [Bool.false_eq_true, ite_false, Option.isSome_none]
          constructor
          · intro h; cases h
          · rintro ⟨x, hx, hp⟩
            have : (properties.toList.any fun p => Platform.ours.contains p.1) = true := List.any_eq_true.mpr ⟨x, hx, hp⟩
            rw [h2] at this
            cases this
    rw [Bool.eq_iff_iff, hl]
    simp only [Bool.or_eq_true, named_any, MODE_PROPERTY, KEY_PROPERTY, DEVICES_PROPERTY, WITHIN_PROPERTY, NODES_PROPERTY,
      NODES_WITHIN_PROPERTY]
    constructor
    · rintro ⟨x, hx, hp⟩
      simp [Platform.ours, Platform.placing, modeName, keyName] at hp
      rcases hp with h | h | h | h | h | h
      · exact .inr (.inl (.inl (.inl ⟨x, hx, h⟩)))
      · exact .inr (.inl (.inl (.inr ⟨x, hx, h⟩)))
      · exact .inr (.inl (.inr ⟨x, hx, h⟩))
      · exact .inr (.inr ⟨x, hx, h⟩)
      · exact .inl (.inl ⟨x, hx, h⟩)
      · exact .inl (.inr ⟨x, hx, h⟩)
    · rintro ((⟨x, hx, h⟩ | ⟨x, hx, h⟩) | (((⟨x, hx, h⟩ | ⟨x, hx, h⟩) | ⟨x, hx, h⟩) | ⟨x, hx, h⟩)) <;>
        exact ⟨x, hx, by simp [Platform.ours, Platform.placing, modeName, keyName, h]⟩
  simp [prop_no_worker_says_what_actions_say, CStyle.CCond.isTrue, key]

#witness witness_a_worker_with_affinity_is_refused
