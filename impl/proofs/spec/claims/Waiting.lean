module

public import spec.claims.Waiting
import all spec.claims.Waiting
import all impl.Nodes
import all spec.claims.Nodes.History

/-! Proves the properties of `spec.claims.Waiting`. The build checks these proofs: review the properties. -/

open CStyle.Ext.Api Nodes

public section

/-- Whether there could be machines for an action, in the words of the properties. -/
theorem could_eq (nodes : List Node) (waiting : List Gang) (next : Nat) (g : Gang) :
    ({ nodes, waiting, next } : State).could g = (find (nodes.map fun n => { n with gang := none }) (·.gang.isNone) g).isSome := by
  have e1 : (nodes.map fun n => ({ n with gang := none } : Node)).map (·.location) = nodes.map (·.location) := by
    simp [List.map_map, Function.comp_def]
  have e2 : (nodes.map fun n => ({ n with gang := none } : Node)).map (·.gang.isNone) = nodes.map fun _ => true := by
    simp [List.map_map, Function.comp_def]
  simp only [State.could, find, e1, e2, List.length_map]
  split <;> simp

/-- Which action it is does not matter for whether there are machines. -/
theorem find_id (nodes : List Node) (free : Node → Bool) (g : Gang) (id : Nat) :
    find nodes free { g with id } = find nodes free g := by simp only [find]

theorem waits_iff (s : machines_state) (id : UInt32) : waits s id = true ↔ ∃ g, s.waiting.find? (·.id == id.toNat) = some g := by
  simp only [waits, List.any_eq_true]
  constructor
  · rintro ⟨g, hg, he⟩
    cases hf : s.waiting.find? (·.id == id.toNat) with
    | none => exact absurd he (List.find?_eq_none.mp hf g hg)
    | some x => exact ⟨x, rfl⟩
  · rintro ⟨g, hf⟩
    exact ⟨g, List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf⟩

theorem join_same (s : machines_state) (name : String) (location : List String) (gang : Option Nat) :
    (s.then (.join name location gang)).waiting = s.waiting ∧ (s.then (.join name location gang)).next = s.next := by
  simp only [State.then, State.join]
  by_cases h1 : (s.nodes.any fun x => x.name == name) = true
  · simp [h1]
  · by_cases h2 : s.nodes.length ≥ maxNodes
    · simp [h1, h2]
    · by_cases h3 : location.length > maxDepth <;> simp [h1, h2, h3]

theorem let_in_iff (s : machines_state) (count : UInt32) (within : place_type) :
    is_let_in s count within = s.could { id := s.next, count := count.toNat, within } := by
  simp only [is_let_in, State.arrive]
  split <;> simp_all

#property prop_refused_just_if_the_machines_are_not_there by
  intro s count within
  have h : is_let_in s count within = there_are_the_machines s count within := by
    rw [let_in_iff, could_eq s.nodes s.waiting s.next]
    exact congrArg Option.isSome (find_id _ _ { id := 0, count := count.toNat, within } s.next)
  simp [prop_refused_just_if_the_machines_are_not_there, CStyle.CCond.isTrue, h]

#property prop_who_is_refused_changes_nothing by
  intro s count within
  simp only [prop_who_is_refused_changes_nothing]
  by_cases hc : s.could { id := s.next, count := count.toNat, within } = true
  · simp [CStyle.CCond.isTrue, let_in_iff, hc]
  · simp [CStyle.CCond.isTrue, let_in_iff, hc, after_arrival, State.arrive, same_machines, same_waiting, same_next_number]

#property prop_who_is_let_in_waits by
  intro s count within
  simp only [prop_who_is_let_in_waits]
  split
  · rfl
  · next hv =>
    have hv : is_let_in s count within = true ∧ s.next < UInt32.size ∧ ∀ g ∈ s.waiting, g.id < s.next := by
      simpa [CStyle.CCond.isTrue, numbers_fit, waiting_numbers_are_old] using hv
    have hc : s.could { id := s.next, count := count.toNat, within } = true := by rw [← let_in_iff]; exact hv.1
    have e1 : (number_of_arrival s).toNat = s.next := by simp [number_of_arrival, Nat.toUInt32, Nat.mod_eq_of_lt hv.2.1]
    have hnone : s.waiting.find? (·.id == s.next) = none :=
      List.find?_eq_none.mpr fun g hg => by have := hv.2.2 g hg; simp; omega
    have h1 : waits s (number_of_arrival s) = false := by
      refine Bool.eq_false_iff.mpr fun hw => ?_
      obtain ⟨g, hg⟩ := (waits_iff s _).mp hw
      rw [e1, hnone] at hg; cases hg
    have hafter : after_arrival s count within =
        { s with next := s.next + 1, waiting := s.waiting ++ [{ id := s.next, count := count.toNat, within }] } := by
      simp [after_arrival, State.arrive, hc]
    have hfind : (s.waiting ++ [({ id := s.next, count := count.toNat, within := within } : Gang)]).find?
        (·.id == s.next) = some { id := s.next, count := count.toNat, within := within } := by
      rw [List.find?_append, hnone]; simp
    have h2 : waits (after_arrival s count within) (number_of_arrival s) = true := by
      rw [waits_iff, e1, hafter]; exact ⟨_, hfind⟩
    have h4 : same_machines s (after_arrival s count within) = true := by simp [same_machines, hafter]
    have h5 : asks_for (after_arrival s count within) (number_of_arrival s) count within = true := by
      unfold asks_for
      simp only [e1, hafter, hfind]
      simp
    have h6 : same_others s (after_arrival s count within) (number_of_arrival s) = true := by
      simp [same_others, hafter, e1, List.filter_append]
    simp [CStyle.CCond.isTrue, h1, h2, h4, h5, h6]

#property prop_who_is_refused_is_told_unavailable by
  decide

/-! ## A machine goes -/

/-- The machines once one is gone, and whether there could then be machines for an action. -/
def without (s : machines_state) (name : String) : machines_state := { s with nodes := s.nodes.filter (·.name != name) }

theorem lose_eq (s : machines_state) (name : String) :
    (s.lose name).2.1 = (s.waiting.filter (!(without s name).could ·)).map (·.id) ∧
      (s.lose name).2.2 = { without s name with waiting := s.waiting.filter ((without s name).could ·) } := ⟨rfl, rfl⟩

theorem remain_iff (s : machines_state) (name : String) (id : UInt32) {g : Gang}
    (hf : s.waiting.find? (·.id == id.toNat) = some g) : machines_remain_for s name id = (without s name).could g := by
  simp only [machines_remain_for, hf, Option.any_some, without]
  exact (could_eq _ _ _ g).symm

/-- Where no two that wait have one number, one of that number is the one that is found. -/
theorem find_waiting_of_mem {l : List Gang} (hd : (l.map (·.id)).Nodup) {g : Gang} (hg : g ∈ l) : l.find? (·.id == g.id) = some g := by
  induction l with
  | nil => cases hg
  | cons x l ih =>
    rw [List.map_cons, List.nodup_cons] at hd
    rcases List.mem_cons.mp hg with rfl | hg
    · simp [List.find?_cons]
    · have hne : x.id ≠ g.id := fun h => hd.1 (List.mem_map.mpr ⟨g, hg, h.symm⟩)
      simp [List.find?_cons, hne, ih hd.2 hg]

theorem gives_up_iff (s : machines_state) (hd : each_waits_once s = true) (name : String) (id : UInt32) :
    gives_up s name id = true ↔ ∃ g, s.waiting.find? (·.id == id.toNat) = some g ∧ (without s name).could g = false := by
  have hd : (s.waiting.map (·.id)).Nodup := by simpa [each_waits_once] using hd
  simp only [gives_up, (lose_eq s name).1, List.contains_iff_mem, List.mem_map, List.mem_filter, Bool.not_eq_true']
  constructor
  · rintro ⟨g, ⟨hg, hc⟩, he⟩
    exact ⟨g, he ▸ find_waiting_of_mem hd hg, hc⟩
  · rintro ⟨g, hf, hc⟩
    exact ⟨g, ⟨List.mem_of_find?_eq_some hf, hc⟩, by simpa using List.find?_some hf⟩

#property prop_gives_up_just_if_its_machines_are_gone by
  intro s name id
  simp only [prop_gives_up_just_if_its_machines_are_gone]
  split
  · rfl
  · next hd =>
    have hd : each_waits_once s = true := by simpa [CStyle.CCond.isTrue] using hd
    have key : gives_up s name id = (waits s id && !machines_remain_for s name id) := by
      rw [Bool.eq_iff_iff, gives_up_iff s hd]
      cases hf : s.waiting.find? (·.id == id.toNat) with
      | none =>
        have : waits s id = false := Bool.eq_false_iff.mpr fun hw => by
          obtain ⟨g, hg⟩ := (waits_iff s id).mp hw; rw [hf] at hg; cases hg
        simp [this]
      | some g =>
        have : waits s id = true := (waits_iff s id).mpr ⟨g, hf⟩
        simp [this, remain_iff s name id hf]
    simp [CStyle.CCond.isTrue, key]

theorem waits_after_loss (s : machines_state) (hd : each_waits_once s = true) (name : String) (id : UInt32) :
    waits (after_loss s name) id = (waits s id && !gives_up s name id) := by
  have hn : (s.waiting.map (·.id)).Nodup := by simpa [each_waits_once] using hd
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, gives_up_iff s hd]
  simp only [waits, after_loss, (lose_eq s name).2, List.any_eq_true, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨g, ⟨hg, hc⟩, e⟩
    refine ⟨⟨g, hg, e⟩, ?_⟩
    rintro ⟨g', hf, hc'⟩
    have := find_waiting_of_mem hn hg
    rw [e, hf] at this
    obtain rfl := Option.some.inj this
    exact hc' hc
  · rintro ⟨⟨g, hg, e⟩, hno⟩
    refine ⟨g, ⟨hg, ?_⟩, e⟩
    cases hc : (without s name).could g with
    | true => rfl
    | false => exact absurd ⟨g, e ▸ find_waiting_of_mem hn hg, by simp [hc]⟩ hno

#property prop_who_gives_up_waits_no_more by
  intro s name id
  simp only [prop_who_gives_up_waits_no_more]
  split
  · rfl
  · next hd =>
    have hd : each_waits_once s = true := by simpa [CStyle.CCond.isTrue] using hd
    have h := waits_after_loss s hd name id
    cases hg : gives_up s name id <;> simp [CStyle.CCond.isTrue, hg, h]

#property prop_a_machine_that_goes_changes_nothing_else by
  intro s name
  simp [prop_a_machine_that_goes_changes_nothing_else, CStyle.CCond.isTrue, after_loss, (lose_eq s name).2, without,
    same_machines_but, still_waiting_in_order, same_next_number]

/-! ## What else happens -/

#property prop_machines_that_come_change_no_waiting by
  intro s e
  simp only [prop_machines_that_come_change_no_waiting]
  cases e with
  | join name location gang =>
    simp [CStyle.CCond.isTrue, after_event, same_waiting, comes_or_takes_a_number, (join_same s name location gang).1]
  | fresh => simp [CStyle.CCond.isTrue, after_event, State.then, State.fresh, same_waiting, comes_or_takes_a_number]
  | lose name => simp [CStyle.CCond.isTrue, comes_or_takes_a_number]
  | arrive count within => simp [CStyle.CCond.isTrue, comes_or_takes_a_number]
  | grant => simp [CStyle.CCond.isTrue, comes_or_takes_a_number]
  | release id => simp [CStyle.CCond.isTrue, comes_or_takes_a_number]

#property prop_who_is_done_waits_no_more by
  intro s id
  simp [prop_who_is_done_waits_no_more, CStyle.CCond.isTrue, after_release, State.release, waits, same_others, same_next_number,
    List.filter_filter]

theorem grantAll_sublist (nodes : List Node) (waiting : List Gang) : (grantAll nodes waiting).2.1.Sublist waiting := by
  induction waiting generalizing nodes with
  | nil => exact .slnil
  | cons w rest ih =>
    simp only [grantAll]
    split
    · exact .cons _ (ih _)
    · split
      · exact List.Sublist.refl _
      · exact .cons₂ _ (ih _)

#property prop_giving_machines_leaves_the_others_waiting by
  intro s
  simp [prop_giving_machines_leaves_the_others_waiting, CStyle.CCond.isTrue, after_giving, State.grant, still_waiting_in_order,
    same_next_number, grantAll_sublist]

#property prop_numbers_are_taken_one_at_a_time by
  intro s e
  simp only [prop_numbers_are_taken_one_at_a_time]
  cases e with
  | join name location gang =>
    simp [CStyle.CCond.isTrue, takes_a_number, after_event, same_next_number, (join_same s name location gang).2]
  | lose name =>
    simp [CStyle.CCond.isTrue, takes_a_number, after_event, same_next_number, State.then, (lose_eq s name).2, without]
  | fresh => simp [CStyle.CCond.isTrue, takes_a_number, after_event, next_number_is_one_more, State.then, State.fresh]
  | arrive count within =>
    by_cases hc : s.could { id := s.next, count, within } = true
    · simp [CStyle.CCond.isTrue, takes_a_number, after_event, next_number_is_one_more, State.then, State.arrive, hc]
    · simp [CStyle.CCond.isTrue, takes_a_number, after_event, same_next_number, State.then, State.arrive, hc]
  | grant => simp [CStyle.CCond.isTrue, takes_a_number, after_event, same_next_number, State.then, State.grant]
  | release id => simp [CStyle.CCond.isTrue, takes_a_number, after_event, same_next_number, State.then, State.release]

/-- What is so of the numbers after any history. -/
structure Numbered (s : machines_state) : Prop where
  once : (s.waiting.map (·.id)).Nodup
  old : ∀ g ∈ s.waiting, g.id < s.next

theorem Numbered.sub {s t : machines_state} (h : Numbered s) (hw : t.waiting.Sublist s.waiting) (hn : s.next ≤ t.next) :
    Numbered t :=
  ⟨(hw.map _).nodup h.once, fun g hg => Nat.lt_of_lt_of_le (h.old g (hw.subset hg)) hn⟩

theorem Numbered.then {s : machines_state} (h : Numbered s) (e : machines_event) : Numbered (s.then e) := by
  cases e with
  | join name location gang =>
    have j := join_same s name location gang
    exact h.sub (by rw [j.1]; exact List.Sublist.refl _) (by rw [j.2]; exact Nat.le_refl _)
  | lose name => exact h.sub (by simp only [State.then, (lose_eq s name).2]; exact List.filter_sublist) (Nat.le_refl _)
  | fresh => exact h.sub (List.Sublist.refl _) (Nat.le_succ _)
  | arrive count within =>
    by_cases hc : s.could { id := s.next, count, within } = true
    · have he : s.then (.arrive count within) =
          { s with next := s.next + 1, waiting := s.waiting ++ [{ id := s.next, count, within }] } := by
        simp [State.then, State.arrive, hc]
      rw [he]
      refine ⟨?_, ?_⟩
      · simp only [List.map_append, List.map_cons, List.map_nil]
        refine List.nodup_append.mpr ⟨h.once, by simp, ?_⟩
        intro a ha b hb
        obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ha
        have := h.old g hg
        simp at hb
        omega
      · intro g hg
        simp only [List.mem_append, List.mem_singleton] at hg ⊢
        rcases hg with hg | rfl
        · exact Nat.lt_succ_of_lt (h.old g hg)
        · exact Nat.lt_succ_self _
    · have he : s.then (.arrive count within) = s := by simp [State.then, State.arrive, hc]
      rw [he]; exact h
  | grant => exact h.sub (grantAll_sublist _ _) (Nat.le_refl _)
  | release id => exact h.sub List.filter_sublist (Nat.le_refl _)

theorem after_numbered (events : machines_history) : Numbered (Nodes.after events) := by
  have : ∀ s, Numbered s → Numbered (events.foldl .then s) := by
    induction events with
    | nil => exact fun _ h => h
    | cons e events ih => exact fun s h => ih _ (h.then e)
  exact this {} ⟨.nil, fun _ h => nomatch h⟩

#property prop_numbers_are_of_one_action_after_any_history by
  intro h
  have n := after_numbered h
  have h1 : each_waits_once (after_history h) = true := by
    simp only [each_waits_once, after_history]; exact decide_eq_true n.once
  have h2 : waiting_numbers_are_old (after_history h) = true := by
    simp only [waiting_numbers_are_old, after_history, List.all_eq_true]; exact fun g hg => decide_eq_true (n.old g hg)
  simp [prop_numbers_are_of_one_action_after_any_history, CStyle.CCond.isTrue, h1, h2]

#witness witness_it_is_refused_without_machines
