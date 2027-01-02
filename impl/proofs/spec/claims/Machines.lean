module

public import spec.claims.Machines
public import impl.proofs.Nodes
import all spec.claims.Machines
import all spec.claims.Platform
import all spec.claims.Affinity
import all spec.claims.Waiting
import all impl.Nodes
import all spec.claims.Nodes.History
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

/-! ## Machines after any history -/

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

theorem there_as_iff {s : machines_state} {name : machine_name} {location : machine_places} {whose : machine_owner} :
    Waiting.is_there_as s name location whose = true ↔ ∃ n ∈ s.nodes, n.name = name ∧ n.location = location ∧ n.gang = whose := by
  simp [Waiting.is_there_as, and_assoc]

#property prop_the_machines_of_an_action_that_is_done_are_nobodys by
  intro s a name location whose
  have key : Waiting.is_there_as s name location whose = true → is_of whose a = true →
      Waiting.is_there_as (after_done s a) name location no_action = true := by
    intro there its
    obtain ⟨n, hn, h1, h2, rfl⟩ := there_as_iff.mp there
    exact there_as_iff.mpr ⟨{ n with gang := none }, List.mem_map.mpr ⟨n, hn, by rw [show (n.gang == some a.id) = true from its]; rfl⟩,
      h1, h2, rfl⟩
  simp only [prop_the_machines_of_an_action_that_is_done_are_nobodys]
  cases h1 : Waiting.is_there_as s name location whose <;> cases h2 : is_of whose a <;> simp_all [CStyle.CCond.isTrue]

#property prop_an_action_that_is_done_gives_back_only_its_machines by
  intro s a name location whose
  have key : Waiting.is_there_as s name location whose = true → is_of whose a = false →
      Waiting.is_there_as (after_done s a) name location whose = true := by
    intro there other
    obtain ⟨n, hn, h1, h2, rfl⟩ := there_as_iff.mp there
    exact there_as_iff.mpr ⟨n, List.mem_map.mpr ⟨n, hn, by rw [show (n.gang == some a.id) = false from other]; rfl⟩, h1, h2, rfl⟩
  simp only [prop_an_action_that_is_done_gives_back_only_its_machines]
  cases h1 : Waiting.is_there_as s name location whose <;> cases h2 : is_of whose a <;> simp_all [CStyle.CCond.isTrue]

/-! ## The machines that are there -/

#property prop_no_two_machines_have_one_name_after_any_history by
  intro h
  have : have_names_of_their_own (Waiting.after_history h) = true := decide_eq_true (after_sound h).unlike
  simp [prop_no_two_machines_have_one_name_after_any_history, CStyle.CCond.isTrue, this]

#property prop_a_platform_may_have_400_machines_each_in_8_places by decide

#property prop_no_more_machines_are_there_than_may_be_after_any_history by
  intro h
  have : are_no_more_than_may_be (Waiting.after_history h) = true := decide_eq_true (after_sound h).few
  simp [prop_no_more_machines_are_there_than_may_be_after_any_history, CStyle.CCond.isTrue, this]

/-- Each machine that is there, or went and is remembered, is in few places. -/
theorem all_shallow (h : machines_history) :
    ∀ n ∈ (Nodes.after h).nodes ++ (Nodes.after h).gone.map (·.1), n.location.length ≤ maxDepth := by
  intro n hn
  rcases List.mem_append.mp hn with hn | hn
  · exact (after_shallow h).nodes n hn
  · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hn
    exact (after_shallow h).gone m hm

#property prop_no_machine_is_in_more_places_than_may_be_after_any_history by
  intro h
  have : are_in_no_more_places_than_may_be (Waiting.after_history h) = true :=
    List.all_eq_true.mpr fun n hn => decide_eq_true (all_shallow h n hn)
  simp [prop_no_machine_is_in_more_places_than_may_be_after_any_history, CStyle.CCond.isTrue, this]

/-- Machines that differ only in who has them are the same. -/
theorem same_if_bare {a b : machines_state} (h : a.nodes.map Node.bare = b.nodes.map Node.bare) : are_same_machines a b = true := by
  have e (l : List Node) : l.map (fun n => (n.name, n.location)) = (l.map Node.bare).map fun n => (n.name, n.location) := by
    simp [(bare_same _).1, (bare_same _).2, Function.comp_def]
  rw [are_same_machines, e a.nodes, e b.nodes, h]
  exact List.isPerm_iff.mpr .rfl

#property prop_only_machines_that_come_or_go_change_which_are_there by
  intro s e
  simp only [prop_only_machines_that_come_or_go_change_which_are_there, Waiting.after_event]
  have key : is_coming_or_going e = false → are_same_machines s (s.then e) = true := by
    intro other
    cases e with
    | join | lose | remove => cases other
    | expire | fresh => exact same_if_bare rfl
    | arrive count within => exact same_if_bare (by rw [State.then, arrive_nodes])
    | grant => exact same_if_bare (grantAll_bare _ _).symm
    | release id => exact same_if_bare (release_bare s id).symm
  cases h : is_coming_or_going e <;> simp_all [CStyle.CCond.isTrue]

/-! ## Whether there are machines for an action -/

/-- The places that an action asks for, in the words of the property. -/
theorem asked_for_iff (machines : some_machines) (within : place_type) (p : place_said) :
    p ∈ places_asked_for machines within ↔ Asked (machines.map (·.location)) within p := by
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

/-- A place that is asked for of some machines is also asked for of others, if one of them is in it. -/
theorem asked_of_others {a b : List (List String)} {within : Option String} {p : List String} (h : Asked a within p)
    (one : ∃ l ∈ b, p <+: l) : Asked b within p := by
  cases within with
  | none => exact h
  | some t => exact ⟨mem_places_iff_prefix.mpr ⟨(mem_places_iff_prefix.mp h.1).1, one⟩, h.2⟩

theorem names_in_iff {machines : some_machines} {p : place_said} {name : machine_name} :
    name ∈ names_in machines p ↔ ∃ n ∈ machines, n.name = name ∧ p <+: n.location := by
  simp only [names_in, says_place, List.mem_map, List.mem_filter, List.isPrefixOf_iff_prefix]
  exact ⟨fun ⟨n, ⟨a, b⟩, c⟩ => ⟨n, a, c, b⟩, fun ⟨n, a, c, b⟩ => ⟨n, ⟨a, b⟩, c⟩⟩

theorem are_enough_iff {machines : some_machines} {a : asking_action} : are_enough machines a = true ↔
    a.count ≠ 0 ∧ ∃ p, Asked (machines.map (·.location)) a.within p ∧ a.count ≤ machines.countP fun n => p.isPrefixOf n.location := by
  simp only [are_enough, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, asked_for_iff, names_in, List.length_map,
    ← List.countP_eq_length_filter, says_place, Nat.one_le_iff_ne_zero]

/-- It does not matter who has the machines. -/
theorem enough_same {m n : some_machines} (h : m.map (·.location) = n.map (·.location)) (a : asking_action) :
    are_enough m a = are_enough n a := by
  have e (l : List Node) (p : List String) : l.countP (fun n => p.isPrefixOf n.location) =
      (l.map (·.location)).countP (p.isPrefixOf ·) := by
    rw [List.countP_map]; rfl
  rw [Bool.eq_iff_iff, are_enough_iff, are_enough_iff]
  simp only [e, h]

/-- The server finds machines for an action among those that are free if they are enough, and only then. -/
theorem finds_iff {nodes : List Node} (free : Node → Bool) (a : asking_action) (few : nodes.length ≤ 2 * maxNodes)
    (shallow : ∀ n ∈ nodes, n.location.length ≤ maxDepth) (once : (nodes.map (·.name)).Nodup) :
    (find nodes free a).isSome = are_enough (nodes.filter free) a := by
  have h400 : maxNodes = 400 := rfl
  have hs : UInt32.size = 4294967296 := rfl
  rw [Bool.eq_iff_iff, are_enough_iff]
  constructor
  · intro h
    obtain ⟨names, hf⟩ := Option.isSome_iff_exists.mp h
    have some_ : a.count ≠ 0 := fun h0 => by simp [find, h0] at hf
    have many := find_count (by omega) hf
    obtain ⟨p, hp, all⟩ := find_in_place few shallow hf
    have sub : ∀ name ∈ names, name ∈ names_in (nodes.filter free) p := fun name hn => by
      obtain ⟨n, h1, h2, h3, h4⟩ := all name hn
      exact names_in_iff.mpr ⟨n, List.mem_filter.mpr ⟨h1, h3⟩, h2, h4⟩
    refine ⟨some_, p, asked_of_others hp ?_, ?_⟩
    · obtain ⟨name, hn⟩ := List.exists_mem_of_length_pos (l := names) (by omega)
      obtain ⟨n, h1, -, h2⟩ := names_in_iff.mp (sub name hn)
      exact ⟨_, List.mem_map.mpr ⟨n, h1, rfl⟩, h2⟩
    · have := (find_nodup once hf).length_le_of_subset sub
      simpa only [many, names_in, List.length_map, ← List.countP_eq_length_filter, says_place] using this
  · rintro ⟨some_, p, hp, enough⟩
    have one : 0 < (nodes.filter free).countP fun n => p.isPrefixOf n.location := by omega
    obtain ⟨n, h1, h2⟩ := List.countP_pos_iff.mp one
    refine find_if_enough few shallow some_
      (asked_of_others hp ⟨_, List.mem_map.mpr ⟨n, (List.mem_filter.mp h1).1, rfl⟩, by simpa using h2⟩)
      (Nat.le_trans enough ?_)
    rw [List.countP_filter]
    exact Nat.le_of_eq (List.countP_congr fun n _ => by simp [and_comm])

/-- The same of all machines, whoever has them. -/
theorem finds_all_iff {nodes : List Node} (a : asking_action) (few : nodes.length ≤ 2 * maxNodes)
    (shallow : ∀ n ∈ nodes, n.location.length ≤ maxDepth) (once : (nodes.map (·.name)).Nodup) :
    (find nodes (fun _ => true) a).isSome = are_enough nodes a := by
  rw [finds_iff _ a few shallow once, List.filter_eq_self.mpr fun _ _ => rfl]

theorem few_there (h : machines_history) : (Nodes.after h).nodes.length ≤ 2 * maxNodes :=
  Nat.le_trans (after_sound h).few (by decide)

#property prop_there_are_machines_if_some_place_has_enough_after_any_history by
  intro h count within
  have : Waiting.has_machines_for (Waiting.after_history h) count within =
      are_enough (machines_there (Waiting.after_history h)) (asking_for count within) := by
    rw [there_are_iff _ _ _ 0]
    exact finds_all_iff _ (few_there h) (after_shallow h).nodes (after_sound h).unlike
  simp [prop_there_are_machines_if_some_place_has_enough_after_any_history, CStyle.CCond.isTrue, this]

/-- The same of the machines that are there, and some of those that are remembered, as if no action had any. -/
theorem finds_with_gone (h : machines_history) {kept : List (Node × Nat)} (sub : kept.Sublist (Nodes.after h).gone) (a : asking_action) :
    (find (((Nodes.after h).nodes ++ kept.map (·.1)).map fun n => { n with gang := none }) (·.gang.isNone) a).isSome =
      are_enough ((Nodes.after h).nodes ++ kept.map (·.1)) a := by
  have few := (after_sound h).few
  have fewGone := (after_shallow h).fewGone
  have fewKept := sub.length_le
  have apart := after_apart h
  rw [← find_cleared]
  refine finds_all_iff a ?_ (fun n hn => all_shallow h n ?_) ?_
  · simp only [List.length_append, List.length_map]; omega
  · exact (List.Sublist.append (.refl _) (sub.map _)).subset hn
  · simp only [List.map_append, List.map_map]
    refine List.nodup_append.mpr ⟨(after_sound h).unlike, (sub.map _).nodup apart.once, fun a ha b hb e => ?_⟩
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hb
    exact apart.apart m (sub.subset hm) (Eq.subst (motive := (· ∈ _)) e ha)

#property prop_there_are_or_were_machines_if_some_place_has_enough_after_any_history by
  intro h count within
  have : Waiting.has_or_had_machines_for (Waiting.after_history h) count within =
      are_enough (machines_there_and_gone (Waiting.after_history h)) (asking_for count within) :=
    finds_with_gone h (.refl _) (asking_for count within)
  simp [prop_there_are_or_were_machines_if_some_place_has_enough_after_any_history, CStyle.CCond.isTrue, this]

/-- An action that waits and asks for so many is one of those that wait. -/
theorem asks_for_iff {s : machines_state} {id count : UInt32} {within : place_type} : Waiting.asks_for s id count within = true ↔
    ∃ g, s.waiting.find? (·.id == id.toNat) = some g ∧ g.count = count.toNat ∧ g.within = within := by
  cases h : s.waiting.find? (·.id == id.toNat) <;> simp [Waiting.asks_for, h]

#property prop_an_action_has_machines_left_if_some_place_has_enough_after_any_history by
  intro h now grace id count within
  have key : Waiting.asks_for (Nodes.after h) id count within = true → Waiting.has_machines_left_for (Nodes.after h) now grace id =
      are_enough (machines_there_and_gone_of_late (Nodes.after h) now grace) (asking_for count within) := by
    intro asks
    obtain ⟨g, hf, hc, hw⟩ := asks_for_iff.mp asks
    rw [Waiting.has_machines_left_for, hf, Option.any_some, finds_with_gone h List.filter_sublist g]
    simp only [are_enough, asking_for, hc, hw, machines_there_and_gone_of_late]
    rfl
  simp only [prop_an_action_has_machines_left_if_some_place_has_enough_after_any_history, Waiting.after_history]
  by_cases h1 : Waiting.asks_for (Nodes.after h) id count within = true
  · simp [CStyle.CCond.isTrue, h1, key h1]
  · simp [CStyle.CCond.isTrue, h1]

/-- What is so once a machine went is so after a history, too. -/
theorem after_going_eq (h : machines_history) (name : machine_name) (now : UInt64) :
    ∃ h', Waiting.after_going (Nodes.after h) name now = Nodes.after h' := by
  have then_ (h more : machines_history) : Nodes.after (h ++ more) = more.foldl .then (Nodes.after h) := List.foldl_append
  by_cases hr : (Nodes.after h).gone.length < maxNodes
  · exact ⟨h ++ [.lose name now.toNat], by rw [then_ h]; exact (leave_room _ name now.toNat hr).2⟩
  · exact ⟨h ++ [.lose name now.toNat, .expire 0 1], by rw [then_ h]; exact (leave_full _ name now.toNat hr).2⟩

#property prop_an_action_has_machines_left_as_one_goes_if_some_place_has_enough_after_any_history by
  intro h name now id count within
  have key : Waiting.asks_for (Nodes.after h) id count within = true →
      Waiting.has_machines_left_in (Nodes.after h) (Waiting.after_going (Nodes.after h) name now) id =
        are_enough (machines_there_and_gone (Waiting.after_going (Nodes.after h) name now)) (asking_for count within) := by
    intro asks
    obtain ⟨g, hf, hc, hw⟩ := asks_for_iff.mp asks
    obtain ⟨h', e⟩ := after_going_eq h name now
    rw [Waiting.has_machines_left_in, hf, Option.any_some, e, finds_with_gone h' (.refl _) g]
    simp only [are_enough, asking_for, hc, hw, machines_there_and_gone]
    rfl
  simp only [prop_an_action_has_machines_left_as_one_goes_if_some_place_has_enough_after_any_history, Waiting.after_history]
  by_cases h1 : Waiting.asks_for (Nodes.after h) id count within = true
  · simp [CStyle.CCond.isTrue, h1, key h1]
  · simp [CStyle.CCond.isTrue, h1]

/-! ## Who is given machines -/

theorem given_any_iff {s : machines_state} {a : asking_action} : is_given_any s a = true ↔ ∃ p ∈ s.grant.1, p.1 = a.id := by
  simp [is_given_any]

theorem waits_for_iff {s : machines_state} {a : asking_action} : waits_for_machines s a = true ↔ a ∈ s.waiting := by
  simp [waits_for_machines]

/-- Of two that wait, one is the other if they have one number. -/
theorem one_of_number {l : List Gang} (once : (l.map (·.id)).Nodup) {a b : Gang} (ha : a ∈ l) (hb : b ∈ l) (e : a.id = b.id) : a = b := by
  have h1 := find_waiting_of_mem once ha
  have h2 := find_waiting_of_mem once hb
  rw [e, h2] at h1
  exact (Option.some.inj h1).symm

/-- What an action is given is all in one entry. -/
theorem one_entry (h : machines_history) {a : asking_action} {p : Nat × List String} (hp : p ∈ (Nodes.after h).grant.1)
    (e : p.1 = a.id) : (Nodes.after h).grant.1.filter (·.1 == a.id) = [p] := by
  have once : ((Nodes.after h).grant.1.map (·.1)).Nodup := (grantAll_sublists _ _).2.nodup (after_numbered h).once
  have key : ∀ l : List (Nat × List String), (l.map (·.1)).Nodup → p ∈ l → l.filter (·.1 == a.id) = [p] := by
    intro l
    induction l with
    | nil => exact fun _ h => nomatch h
    | cons q l ih =>
      intro nd hq
      obtain ⟨new, nd⟩ := List.nodup_cons.mp nd
      rcases List.mem_cons.mp hq with rfl | hq
      · rw [List.filter_cons_of_pos (by simp [e]), List.filter_eq_nil_iff.mpr]
        exact fun x hx => by
          simp only [beq_iff_eq]
          exact fun h => new (List.mem_map.mpr ⟨x, hx, h.trans e.symm⟩)
      · rw [List.filter_cons_of_neg, ih nd hq]
        simp only [beq_iff_eq]
        exact fun h => new (List.mem_map.mpr ⟨p, hq, e.trans h.symm⟩)
  exact key _ once hp

#property prop_only_an_action_that_waits_is_given_machines_after_any_history by
  intro h a
  have key : is_given_any (Nodes.after h) a = true → has_number_of_one_that_waits (Nodes.after h) a = true := by
    intro given
    obtain ⟨p, hp, e⟩ := given_any_iff.mp given
    obtain ⟨g, hg, e', -⟩ := grant_found _ p hp
    exact List.any_eq_true.mpr ⟨g, hg, by simp [e', e]⟩
  simp only [prop_only_an_action_that_waits_is_given_machines_after_any_history, Waiting.after_history]
  cases h1 : is_given_any (Nodes.after h) a <;> simp_all [CStyle.CCond.isTrue]

#property prop_an_action_that_waits_is_given_machines_or_waits_on_after_any_history by
  intro h a
  have key : waits_for_machines (Nodes.after h) a = true →
      waits_for_machines (Waiting.after_giving (Nodes.after h)) a = !is_given_any (Nodes.after h) a := by
    intro waits
    rw [Bool.eq_iff_iff, waits_for_iff, Bool.not_eq_true', ← Bool.not_eq_true, given_any_iff]
    constructor
    · exact fun still ⟨p, hp, e⟩ => grantAll_not_both _ (after_numbered h).once p hp a still e
    · exact fun no => (grant_keeps _ a (waits_for_iff.mp waits)).resolve_right no
  simp only [prop_an_action_that_waits_is_given_machines_or_waits_on_after_any_history, Waiting.after_history]
  by_cases h1 : waits_for_machines (Nodes.after h) a = true
  · simp [CStyle.CCond.isTrue, h1, key h1]
  · simp [CStyle.CCond.isTrue, h1]

/-- What an action that waited is given: as many as it asks for, each once, and all were free in one place. It leaves all places whole that
are once the older ones have theirs, if other machines would do that. -/
theorem given_right (h : machines_history) {a : asking_action} (waits : waits_for_machines (Nodes.after h) a = true)
    (given : is_given_any (Nodes.after h) a = true) :
    is_told_once_of_as_many_as_it_asks_for (Nodes.after h) a = true ∧ is_given_free_ones_in_one_place (Nodes.after h) a = true ∧
      ∀ other, would_do (Nodes.after h) a other = true → breaks_up_a_place (Nodes.after h) a other = false →
        breaks_up_a_place (Nodes.after h) a (names_given (Nodes.after h) a) = false := by
  have few := (after_sound h).few
  have unlike_ := (after_sound h).unlike
  obtain ⟨p, hp, e⟩ := given_any_iff.mp given
  obtain ⟨g, hg, e', before, after, all_, had, same, hf⟩ := grant_found _ p hp
  obtain rfl := one_of_number (after_numbered h).once hg (waits_for_iff.mp waits) (e'.trans e)
  have names : ((Nodes.after h).nodes.map had).map (·.name) = (Nodes.after h).nodes.map (·.name) := by
    rw [List.map_map]; exact List.map_congr_left fun n _ => (same n).1
  have locations : ((Nodes.after h).nodes.map had).map (·.location) = (Nodes.after h).nodes.map (·.location) := by
    rw [List.map_map]; exact List.map_congr_left fun n _ => (same n).2.1
  have h400 : maxNodes = 400 := rfl
  have hs : UInt32.size = 4294967296 := rfl
  have short : ((Nodes.after h).nodes.map had).length ≤ 2 * maxNodes := by simp; omega
  have shallow : ∀ n ∈ (Nodes.after h).nodes.map had, n.location.length ≤ maxDepth := by
    intro n hn
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hn
    exact (same m).2.1 ▸ (after_shallow h).nodes m hm
  have many := find_count (by omega) hf
  -- The older ones are those before it in what is given.
  have order : ((Nodes.after h).grant.1.map (·.1)).Pairwise (· < ·) :=
    (List.pairwise_map.mpr (after_numbered h).order).sublist (grantAll_sublists _ _).2
  rw [all_, List.map_append, List.map_cons] at order
  obtain ⟨-, o2, o3⟩ := List.pairwise_append.mp order
  have left_iff (n : Node) (hn : n ∈ (Nodes.after h).nodes) :
      n ∈ machines_left_for (Nodes.after h) g ↔ (had n).gang = none := by
    rw [(same n).2.2, machines_left_for, List.mem_filter, free_machines, List.mem_filter, and_iff_right hn, all_]
    refine and_congr (by simp) ?_
    simp only [Bool.not_eq_true', ← Bool.not_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem]
    constructor
    · exact fun no q hq hn => no ⟨q, by simp [hq], e' ▸ o3 _ (List.mem_map.mpr ⟨q, hq, rfl⟩) _ (.head _), hn⟩
    · rintro no ⟨q, hq, old, hn⟩
      rw [e'] at old
      rcases List.mem_append.mp hq with hq | hq
      · exact no q hq hn
      · rcases List.mem_cons.mp hq with rfl | hq
        · exact Nat.lt_irrefl _ old
        · exact Nat.lt_asymm old ((List.pairwise_cons.mp o2).1 _ (List.mem_map.mpr ⟨q, hq, rfl⟩))
  have left_there {n : Node} (hn : n ∈ machines_left_for (Nodes.after h) g) : n ∈ (Nodes.after h).nodes :=
    (List.mem_filter.mp (List.mem_filter.mp hn).1).1
  have whole_iff (x : List machine_name) : breaks_up_a_place (Nodes.after h) g x = false ↔
      LeavesWhole ((Nodes.after h).nodes.map had) (·.gang.isNone) x := by
    simp only [breaks_up_a_place, machines_there, LeavesWhole, ← Bool.not_eq_true, List.any_eq_true, List.all_eq_true,
      Bool.and_eq_true, List.contains_iff_mem]
    constructor
    · intro no _ among hx q pre
      obtain ⟨n, hn, rfl⟩ := List.mem_map.mp among
      rw [(same n).1] at hx
      rw [(same n).2.1] at pre
      refine Classical.byContradiction fun none_ => no ⟨n, hn, hx, q, ?_, fun name hm => ?_⟩
      · have := pre.length_le
        exact List.mem_map.mpr ⟨q.length, by simp; omega, (List.prefix_iff_eq_take.mp pre).symm⟩
      · obtain ⟨m, there, rfl, pre'⟩ := names_in_iff.mp hm
        refine names_in_iff.mpr ⟨m, (left_iff m there).mpr ?_, rfl, pre'⟩
        cases hg : (had m).gang with
        | none => rfl
        | some _ => exact absurd ⟨had m, List.mem_map.mpr ⟨m, there, rfl⟩, (same m).2.1 ▸ pre', by simp [hg]⟩ none_
    · rintro whole ⟨n, hn, hx, q, hq, all⟩
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hq
      obtain ⟨_, among, pre, taken⟩ := whole _ (List.mem_map.mpr ⟨n, hn, rfl⟩) ((same n).1 ▸ hx) (n.location.take i)
        (by rw [(same n).2.1]; exact List.take_prefix ..)
      obtain ⟨m, hm, rfl⟩ := List.mem_map.mp among
      obtain ⟨k, hk, ek, -⟩ := names_in_iff.mp (all _ (names_in_iff.mpr ⟨m, hm, rfl, (same m).2.1 ▸ pre⟩))
      obtain rfl := unlike unlike_ (left_there hk) hm ek
      rw [(left_iff _ hm).mp hk] at taken; exact absurd rfl taken
  obtain ⟨q, hq, all⟩ := find_in_place short shallow hf
  have sub : ∀ name ∈ p.2, name ∈ names_in (free_machines (Nodes.after h)) q := by
    intro name hn
    obtain ⟨n, hn', rfl, free, pre⟩ := all name hn
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hn'
    exact names_in_iff.mpr ⟨m, (List.mem_filter.mp ((left_iff m hm).mpr (by simpa using free))).1, (same m).1.symm, (same m).2.1 ▸ pre⟩
  have some_ : g.count ≠ 0 := fun h0 => by simp [find, h0] at hf
  obtain ⟨name, hn⟩ := List.exists_mem_of_length_pos (l := p.2) (by omega)
  obtain ⟨n, h1, -, h2⟩ := names_in_iff.mp (sub name hn)
  rw [locations] at hq
  have hq := (asked_for_iff _ _ _).mpr (asked_of_others (b := (free_machines (Nodes.after h)).map (·.location)) hq
    ⟨_, List.mem_map.mpr ⟨n, h1, rfl⟩, h2⟩)
  have told : names_given (Nodes.after h) g = p.2 := by rw [names_given, one_entry h hp e, List.flatMap_singleton]
  rw [is_told_once_of_as_many_as_it_asks_for, is_given_free_ones_in_one_place, told, one_entry h hp e]
  refine ⟨by simpa [many] using find_nodup (names ▸ unlike_) hf,
    List.any_eq_true.mpr ⟨q, hq, List.all_eq_true.mpr fun name hn => List.contains_iff_mem.mpr (sub name hn)⟩, fun other does whole => ?_⟩
  simp only [would_do, are_in_one_place, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.any_eq_true, List.all_eq_true,
    List.contains_iff_mem] at does
  obtain ⟨⟨count, once⟩, r, hr, there⟩ := does
  have there_ : ∀ name ∈ other, ∃ n ∈ (Nodes.after h).nodes.map had, n.name = name ∧ n.gang.isNone = true ∧ r <+: n.location := by
    intro name hn
    obtain ⟨n, hl, rfl, pre⟩ := names_in_iff.mp (there name hn)
    have hm := left_there hl
    exact ⟨had n, List.mem_map.mpr ⟨n, hm, rfl⟩, (same n).1, by simp [(left_iff n hm).mp hl], (same n).2.1 ▸ pre⟩
  obtain ⟨name, hn⟩ := List.exists_mem_of_length_pos (l := other) (by omega)
  obtain ⟨n, hn, -, -, pre⟩ := there_ name hn
  exact (whole_iff _).mpr (find_leaves_whole short shallow (names ▸ unlike_) hf count once
    (asked_of_others ((asked_for_iff _ _ _).mp hr) ⟨_, List.mem_map.mpr ⟨n, hn, rfl⟩, pre⟩) there_ ((whole_iff _).mp whole))

#property prop_an_action_is_told_once_of_as_many_machines_as_it_asks_for_after_any_history by
  intro h a
  simp only [prop_an_action_is_told_once_of_as_many_machines_as_it_asks_for_after_any_history, Waiting.after_history]
  by_cases h1 : waits_for_machines (Nodes.after h) a = true <;> by_cases h2 : is_given_any (Nodes.after h) a = true
  · simp [CStyle.CCond.isTrue, h1, h2, (given_right h h1 h2).1]
  all_goals simp [CStyle.CCond.isTrue, h1, h2]

#property prop_an_action_is_given_free_machines_in_one_place_after_any_history by
  intro h a
  simp only [prop_an_action_is_given_free_machines_in_one_place_after_any_history, Waiting.after_history]
  by_cases h1 : waits_for_machines (Nodes.after h) a = true <;> by_cases h2 : is_given_any (Nodes.after h) a = true
  · simp [CStyle.CCond.isTrue, h1, h2, (given_right h h1 h2).2.1]
  all_goals simp [CStyle.CCond.isTrue, h1, h2]

#property prop_an_action_breaks_up_no_place_if_it_can_do_without_after_any_history by
  intro h a other
  simp only [prop_an_action_breaks_up_no_place_if_it_can_do_without_after_any_history, Waiting.after_history]
  by_cases h1 : waits_for_machines (Nodes.after h) a = true <;> by_cases h2 : is_given_any (Nodes.after h) a = true <;>
    by_cases h3 : would_do (Nodes.after h) a other = true <;> by_cases h4 : breaks_up_a_place (Nodes.after h) a other = true
  case neg => simp [CStyle.CCond.isTrue, h1, h2, h3, h4, (given_right h h1 h2).2.2 other h3 (Bool.eq_false_iff.mpr h4)]
  all_goals simp [CStyle.CCond.isTrue, h1, h2, h3, h4]

/-- What is so after machines are given is what is so after a history, too. -/
theorem after_giving_eq (h : machines_history) : Waiting.after_giving (Nodes.after h) = Nodes.after (h ++ [.grant]) := by
  simp [Waiting.after_giving, Nodes.after, State.then]

/-- Whether an action could have machines if no other had any is the same before they are given and after. -/
theorem could_iff (h : machines_history) (a : asking_action) :
    (Nodes.after h).could a = are_enough (machines_there (Waiting.after_giving (Nodes.after h))) a := by
  rw [State.could, finds_all_iff a (few_there h) (after_shallow h).nodes (after_sound h).unlike]
  exact enough_same (grant_right _ (after_sound h).few (after_sound h).unlike).locations.symm a

/-- If an action still waits that could have machines, then so does one that is as old or older, for which not enough are free. None that is
given machines is younger than that one. -/
theorem waits_behind (h : machines_history) {a : asking_action} (waits : a ∈ (Waiting.after_giving (Nodes.after h)).waiting)
    (could : are_enough (machines_there (Waiting.after_giving (Nodes.after h))) a = true) :
    ∃ first ∈ (Waiting.after_giving (Nodes.after h)).waiting, (first = a ∨ first.id < a.id) ∧
      are_enough (machines_there (Waiting.after_giving (Nodes.after h))) first = true ∧
      are_enough (free_machines (Waiting.after_giving (Nodes.after h))) first = false ∧
      ∀ p ∈ (Nodes.after h).grant.1, p.1 < a.id := by
  obtain ⟨older, first, younger, e, among, can, none_, before, rest, e'⟩ := grant_order _ a waits ((could_iff h a).trans could)
  have order := (after_numbered h).order
  rw [e] at order
  obtain ⟨-, o2, o3⟩ := List.pairwise_append.mp order
  refine ⟨first, by rw [Waiting.after_giving, e']; simp, ?_, (could_iff h first).symm.trans can, ?_, fun p hp => ?_⟩
  · exact (List.mem_cons.mp among).imp Eq.symm fun ha => (List.pairwise_cons.mp o2).1 a ha
  · have r := finds_iff (·.gang.isNone) first (few_there (h ++ [.grant]))
      (after_shallow (h ++ [.grant])).nodes (after_sound (h ++ [.grant])).unlike
    rw [← after_giving_eq] at r
    rw [free_machines, ← r, Waiting.after_giving, none_]; rfl
  · obtain ⟨o, ho, e⟩ := before p hp
    exact e ▸ o3 o ho a among

#property prop_no_action_waits_though_enough_machines_are_free_after_any_history by
  intro h a
  have key : waits_for_machines (Waiting.after_giving (Nodes.after h)) a = true →
      are_enough (free_machines (Waiting.after_giving (Nodes.after h))) a = true →
      waits_behind_one_that_could_have_machines (Waiting.after_giving (Nodes.after h)) a = true := by
    intro waits enough
    have could : are_enough (machines_there (Waiting.after_giving (Nodes.after h))) a = true := by
      obtain ⟨some_, p, hp, many⟩ := are_enough_iff.mp enough
      obtain ⟨n, h1, h2⟩ := List.countP_pos_iff.mp (Nat.lt_of_lt_of_le (Nat.pos_of_ne_zero some_) many)
      exact are_enough_iff.mpr ⟨some_, p,
        asked_of_others hp ⟨_, List.mem_map.mpr ⟨n, (List.mem_filter.mp h1).1, rfl⟩, by simpa using h2⟩,
        Nat.le_trans many (List.filter_sublist.countP_le)⟩
    obtain ⟨first, hf, old, can, few, -⟩ := waits_behind h (waits_for_iff.mp waits) could
    rcases old with rfl | old
    · rw [few] at enough; cases enough
    · exact List.any_eq_true.mpr ⟨first, hf, by simp [is_older, old, can]⟩
  simp only [prop_no_action_waits_though_enough_machines_are_free_after_any_history, Waiting.after_history]
  by_cases h1 : waits_for_machines (Waiting.after_giving (Nodes.after h)) a = true <;>
    by_cases h2 : are_enough (free_machines (Waiting.after_giving (Nodes.after h))) a = true
  · simp [CStyle.CCond.isTrue, h1, h2, key h1 h2]
  all_goals simp [CStyle.CCond.isTrue, h1, h2]

#property prop_no_action_overtakes_one_that_could_have_machines_after_any_history by
  intro h a b
  have key : waits_for_machines (Waiting.after_giving (Nodes.after h)) a = true →
      are_enough (machines_there (Waiting.after_giving (Nodes.after h))) a = true → is_older a b = true →
      is_given_any (Nodes.after h) b = false := by
    intro waits could old
    refine Bool.eq_false_iff.mpr fun given => ?_
    obtain ⟨p, hp, e⟩ := given_any_iff.mp given
    obtain ⟨-, -, -, -, -, all⟩ := waits_behind h (waits_for_iff.mp waits) could
    exact Nat.lt_asymm (e ▸ all p hp) (by simpa [is_older] using old)
  simp only [prop_no_action_overtakes_one_that_could_have_machines_after_any_history, Waiting.after_history]
  by_cases h1 : waits_for_machines (Waiting.after_giving (Nodes.after h)) a = true <;>
    by_cases h2 : are_enough (machines_there (Waiting.after_giving (Nodes.after h))) a = true <;>
    by_cases h3 : is_older a b = true
  · simp [CStyle.CCond.isTrue, h1, h2, h3, key h1 h2 h3]
  all_goals simp [CStyle.CCond.isTrue, h1, h2, h3]

/-! ## Whose a machine is -/

#property prop_a_machine_that_is_given_is_that_actions_after_any_history by
  intro h a name
  have key : is_given (Nodes.after h) a name = true → has_machine (Waiting.after_giving (Nodes.after h)) a name = true := by
    intro given
    obtain ⟨l, hl, hn⟩ := List.mem_flatMap.mp (List.contains_iff_mem.mp given)
    obtain ⟨hp, e⟩ := List.mem_filter.mp hl
    have g := grant_right _ (after_sound h).few (after_sound h).unlike
    obtain ⟨n, hm, rfl, -⟩ := g.unused l hp name hn
    have there : n.name ∈ (Nodes.after h).grant.2.nodes.map (·.name) := g.names ▸ List.mem_map.mpr ⟨n, hm, rfl⟩
    obtain ⟨m, hm, en⟩ := List.mem_map.mp there
    have whose := g.taken l hp m hm (en ▸ hn)
    exact List.any_eq_true.mpr ⟨m, hm, by simpa [en, whose] using e⟩
  simp only [prop_a_machine_that_is_given_is_that_actions_after_any_history, Waiting.after_history]
  cases h1 : is_given (Nodes.after h) a name <;> simp_all [CStyle.CCond.isTrue]

#property prop_a_machine_that_is_not_given_is_nobodys_still_after_any_history by
  intro h name location
  have key : Waiting.is_there_as (Nodes.after h) name location no_action = true → is_given_to_anybody (Nodes.after h) name = false →
      Waiting.is_there_as (Waiting.after_giving (Nodes.after h)) name location no_action = true := by
    intro there no
    obtain ⟨n, hn, rfl, h1, h2⟩ := there_as_iff.mp there
    refine there_as_iff.mpr ⟨n, grantAll_others _ hn fun p hp hm => ?_, rfl, h1, h2⟩
    exact Bool.eq_false_iff.mp no (List.any_eq_true.mpr ⟨p, hp, List.contains_iff_mem.mpr hm⟩)
  simp only [prop_a_machine_that_is_not_given_is_nobodys_still_after_any_history, Waiting.after_history]
  by_cases h1 : Waiting.is_there_as (Nodes.after h) name location no_action = true <;>
    by_cases h2 : is_given_to_anybody (Nodes.after h) name = true
  · simp [CStyle.CCond.isTrue, h1, h2]
  · simp [CStyle.CCond.isTrue, h1, h2, key h1 (Bool.eq_false_iff.mpr h2)]
  all_goals simp [CStyle.CCond.isTrue, h1]

/-! ## Examples -/

#witness witness_an_action_that_is_done_gives_back_its_machine

#witness witness_two_machines_are_in_one_leaf_and_three_in_one_spine

#witness witness_a_machine_of_a_broken_ultraserver_breaks_up_no_place
