module

public import spec.claims.Waiting
import all spec.claims.Waiting
import all impl.Nodes
import all spec.claims.Nodes.History

/-! Proves the properties of `spec.claims.Waiting`. The build checks these proofs: review the properties. -/

open CStyle.Ext.Api Nodes

public section

/-- The state once there were seen to be machines for an action, and once it gave up. -/
def seen (s : machines_state) (id now : Nat) : machines_state :=
  { s with waiting := s.waiting.map fun x => if x.id == id then { x with since := now } else x }
def gone (s : machines_state) (id : Nat) : machines_state := { s with waiting := s.waiting.filter (·.id != id) }

/-- What a look does, by what there is to find. -/
theorem look_cases (s : machines_state) (id now wait : Nat) :
    (s.waiting.find? (·.id == id) = none ∧ s.look id now wait = (false, s)) ∨
    ∃ g, s.waiting.find? (·.id == id) = some g ∧
      ((s.could g = true ∧ s.look id now wait = (false, seen s id now)) ∨
       (s.could g = false ∧ g.since + wait ≤ now ∧ s.look id now wait = (true, gone s id)) ∨
       (s.could g = false ∧ ¬g.since + wait ≤ now ∧ s.look id now wait = (false, s))) := by
  simp only [State.look, seen, gone]
  cases hf : s.waiting.find? (·.id == id) with
  | none => exact .inl ⟨rfl, rfl⟩
  | some g =>
    refine .inr ⟨g, rfl, ?_⟩
    by_cases hc : s.could g = true
    · exact .inl ⟨hc, by simp [hc]⟩
    · have hc' : s.could g = false := by simpa using hc
      by_cases hw : g.since + wait ≤ now
      · exact .inr (.inl ⟨hc', hw, by simp [hc', hw]⟩)
      · exact .inr (.inr ⟨hc', hw, by simp [hc', hw]⟩)

/-- There could be machines for an action just if it would be given some when no action had any. -/
theorem could_eq (s : machines_state) (g : Gang) :
    s.could g = (find (s.nodes.map fun n => { n with gang := none }) (·.gang.isNone) g).isSome := by
  have e1 : (s.nodes.map fun n => ({ n with gang := none } : Node)).map (·.location) = s.nodes.map (·.location) := by
    simp [List.map_map, Function.comp_def]
  have e2 : (s.nodes.map fun n => ({ n with gang := none } : Node)).map (·.gang.isNone) = s.nodes.map fun _ => true := by
    simp [List.map_map, Function.comp_def]
  simp only [State.could, find, e1, e2, List.length_map]
  split <;> simp

theorem machines_for (s : machines_state) (id : UInt32) {g : Gang} (hf : s.waiting.find? (·.id == id.toNat) = some g) :
    there_are_machines_for s id = s.could g := by
  simp [there_are_machines_for, hf, could_eq]

theorem waits_iff (s : machines_state) (id : UInt32) : waits s id = true ↔ ∃ g, s.waiting.find? (·.id == id.toNat) = some g := by
  simp only [waits, List.any_eq_true]
  constructor
  · rintro ⟨g, hg, he⟩
    cases hf : s.waiting.find? (·.id == id.toNat) with
    | none => exact absurd he (List.find?_eq_none.mp hf g hg)
    | some x => exact ⟨x, rfl⟩
  · rintro ⟨g, hf⟩
    exact ⟨g, List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf⟩

theorem find_map (waiting : List Gang) (id now : Nat) :
    (waiting.map fun x => if x.id == id then { x with since := now } else x).find? (·.id == id) =
      (waiting.find? (·.id == id)).map fun g => { g with since := now } := by
  induction waiting with
  | nil => rfl
  | cons x l ih =>
    have e1 : ((if (x.id == id) = true then ({ x with since := now } : Gang) else x).id == id) = (x.id == id) := by
      split <;> rfl
    simp only [List.map_cons, List.find?_cons, e1]
    cases hb : x.id == id
    · exact ih
    · simp [hb]

theorem any_map (waiting : List Gang) (id now other : Nat) :
    (waiting.map fun x => if x.id == id then { x with since := now } else x).any (·.id == other) =
      waiting.any (·.id == other) := by
  induction waiting with
  | nil => rfl
  | cons x l ih =>
    have e1 : ((if (x.id == id) = true then ({ x with since := now } : Gang) else x).id == other) = (x.id == other) := by
      split <;> rfl
    simp only [List.map_cons, List.any_cons, e1, ih]

theorem waits_seen (s : machines_state) (id now : Nat) (other : UInt32) : waits (seen s id now) other = waits s other :=
  any_map s.waiting id now other.toNat

theorem since_seen (s : machines_state) (id : UInt32) (now : UInt64) {g : Gang}
    (hf : s.waiting.find? (·.id == id.toNat) = some g) : since_is (seen s id.toNat now.toNat) id now = true := by
  unfold since_is seen
  rw [find_map, hf]
  simp

theorem waits_gone (s : machines_state) (id other : UInt32) :
    waits (gone s id.toNat) other = (waits s other && other != id) := by
  rw [Bool.eq_iff_iff]
  simp only [waits, gone, List.any_eq_true, List.mem_filter, bne_iff_ne, ne_eq, beq_iff_eq, Bool.and_eq_true]
  constructor
  · rintro ⟨g, ⟨hg, hne⟩, e⟩
    exact ⟨⟨g, hg, e⟩, fun h => hne (by rw [e, h])⟩
  · rintro ⟨⟨g, hg, e⟩, hne⟩
    exact ⟨g, ⟨hg, fun h => hne (UInt32.toNat_inj.mp (e.symm.trans h))⟩, e⟩

theorem same_refl (s : machines_state) : same_machines s s = true := by simp [same_machines]
theorem same_seen (s : machines_state) (id now : Nat) : same_machines s (seen s id now) = true := by simp [same_machines, seen]
theorem same_gone (s : machines_state) (id : Nat) : same_machines s (gone s id) = true := by simp [same_machines, gone]

theorem filter_seen (waiting : List Gang) (id now : Nat) :
    (waiting.map fun x => if x.id == id then { x with since := now } else x).filter (·.id != id) = waiting.filter (·.id != id) := by
  induction waiting with
  | nil => rfl
  | cons x l ih =>
    by_cases hb : x.id = id <;> simp_all

theorem times_seen (waiting : List Gang) (id now : Nat) :
    (waiting.map fun x => if x.id == id then { x with since := now } else x).map (fun g => { g with since := 0 }) =
      waiting.map (fun g => { g with since := 0 }) := by
  induction waiting with
  | nil => rfl
  | cons x l ih =>
    by_cases hb : x.id = id <;> simp_all

theorem others_seen (s : machines_state) (id : UInt32) (now : Nat) : same_others s (seen s id.toNat now) id = true := by
  simp only [same_others, seen, filter_seen, beq_self_eq_true]
theorem times_same_seen (s : machines_state) (id now : Nat) : same_waiting_but_times s (seen s id now) = true := by
  simp only [same_waiting_but_times, seen, times_seen, beq_self_eq_true]
theorem others_gone (s : machines_state) (id : UInt32) : same_others s (gone s id.toNat) id = true := by
  simp [same_others, gone, List.filter_filter]
theorem others_refl (s : machines_state) (id : UInt32) : same_others s s id = true := by simp [same_others]

theorem next_seen (s : machines_state) (id now : Nat) : same_next_number s (seen s id now) = true := by
  simp [same_next_number, seen]
theorem next_gone (s : machines_state) (id : Nat) : same_next_number s (gone s id) = true := by simp [same_next_number, gone]

theorem join_same (s : machines_state) (name : String) (location : List String) (gang : Option Nat) :
    (s.then (.join name location gang)).waiting = s.waiting ∧ (s.then (.join name location gang)).next = s.next := by
  simp only [State.then, State.join]
  by_cases h1 : (s.nodes.any fun x => x.name == name) = true
  · simp [h1]
  · by_cases h2 : s.nodes.length ≥ maxNodes
    · simp [h1, h2]
    · by_cases h3 : location.length > maxDepth <;> simp [h1, h2, h3]

#property prop_who_gives_up_is_told_unavailable by
  decide

#property prop_the_wait_is_a_minute by
  simp [prop_the_wait_is_a_minute, CStyle.CCond.isTrue, usual_wait, usualWait, nap_between_asking, nap]

theorem between_toNat (wait : UInt64) : (time_between_looks wait).toNat = lookEvery wait.toNat := by
  have hb : lookEvery wait.toNat < UInt64.size := by simp only [lookEvery, UInt64.size]; omega
  simp [time_between_looks, Nat.toUInt64, Nat.mod_eq_of_lt hb]

#property prop_the_time_between_looks by
  intro wait
  simp only [prop_the_time_between_looks]
  have hto := between_toNat wait
  by_cases c1 : wait < 40
  · have h : wait.toNat < 40 := UInt64.lt_iff_toNat_lt.mp c1
    have e : time_between_looks wait = 10 := UInt64.toNat_inj.mp (by rw [hto]; show lookEvery wait.toNat = 10; unfold lookEvery; omega)
    simp [CStyle.CCond.isTrue, c1, e]
  · have h : ¬wait.toNat < 40 := fun h => c1 (UInt64.lt_iff_toNat_lt.mpr h)
    by_cases c2 : wait > 4000
    · have h2 : 4000 < wait.toNat := UInt64.lt_iff_toNat_lt.mp c2
      have e : time_between_looks wait = 1000 :=
        UInt64.toNat_inj.mp (by rw [hto]; show lookEvery wait.toNat = 1000; unfold lookEvery; omega)
      simp [CStyle.CCond.isTrue, c1, c2, e]
    · have h2 : ¬4000 < wait.toNat := fun h => c2 (UInt64.lt_iff_toNat_lt.mpr h)
      have e : time_between_looks wait = wait / 4 :=
        UInt64.toNat_inj.mp (by rw [hto, UInt64.toNat_div]; show lookEvery wait.toNat = wait.toNat / 4; unfold lookEvery; omega)
      simp [CStyle.CCond.isTrue, c1, c2, e]

#property prop_a_look_is_due_in_time by
  intro looked now wait
  simp only [prop_a_look_is_due_in_time]
  have h1 : first_look_is_due now wait = true := by simp [first_look_is_due, lookDue]
  by_cases hf : time_fits looked = true
  · have hto := between_toNat wait
    have hle : lookEvery wait.toNat ≤ 1000 := by unfold lookEvery; omega
    have hf' : looked.toNat + 1000 < UInt64.size := by simpa [time_fits] using hf
    have hsum : (looked + time_between_looks wait).toNat = looked.toNat + lookEvery wait.toNat := by
      have hs : UInt64.size = 18446744073709551616 := rfl
      rw [UInt64.toNat_add, hto]; exact Nat.mod_eq_of_lt (by omega)
    have key : look_is_due looked now wait = decide (now ≥ looked + time_between_looks wait) := by
      rw [Bool.eq_iff_iff]
      simp only [look_is_due, lookDue, decide_eq_true_eq, ge_iff_le, UInt64.le_iff_toNat_le, hsum]
    simp [CStyle.CCond.isTrue, h1, hf, key]
  · simp [CStyle.CCond.isTrue, h1, hf]

#property prop_gives_up_only_after_the_wait by
  intro s id now wait
  simp only [prop_gives_up_only_after_the_wait]
  have key : gives_up s id now wait = (waits s id && !there_are_machines_for s id && has_waited s id now wait) := by
    rw [Bool.eq_iff_iff]
    simp only [gives_up, Bool.and_eq_true, Bool.not_eq_true', waits_iff, has_waited]
    rcases look_cases s id.toNat now.toNat wait.toNat with ⟨hf, hl⟩ | ⟨g, hf, ⟨hc, hl⟩ | ⟨hc, hw, hl⟩ | ⟨hc, hw, hl⟩⟩
    · simp [hf, hl, there_are_machines_for]
    · simp [hf, hl, machines_for s id hf, hc]
    · simp [hf, hl, machines_for s id hf, hc, hw]
    · simp [hf, hl, machines_for s id hf, hc, hw]
  simp [CStyle.CCond.isTrue, key]

#property prop_who_gives_up_waits_no_more by
  intro s id now wait
  simp only [prop_who_gives_up_waits_no_more]
  rcases look_cases s id.toNat now.toNat wait.toNat with ⟨hf, hl⟩ | ⟨g, hf, ⟨hc, hl⟩ | ⟨hc, hw, hl⟩ | ⟨hc, hw, hl⟩⟩
  · simp [CStyle.CCond.isTrue, gives_up, after_look, hl]
  · simp [CStyle.CCond.isTrue, gives_up, after_look, hl, waits_seen]
  · simp [CStyle.CCond.isTrue, gives_up, after_look, hl, waits_gone]
  · simp [CStyle.CCond.isTrue, gives_up, after_look, hl]

#property prop_machines_are_remembered by
  intro s id now wait time
  simp only [prop_machines_are_remembered]
  split
  · rfl
  · next hc0 =>
    have hc0 : waits s id = true ∧ gives_up s id now wait = false := by simpa [CStyle.CCond.isTrue] using hc0
    rcases look_cases s id.toNat now.toNat wait.toNat with ⟨hf, hl⟩ | ⟨g, hf, ⟨hc, hl⟩ | ⟨hc, hw, hl⟩ | ⟨hc, hw, hl⟩⟩
    · obtain ⟨g, hg⟩ := (waits_iff s id).mp hc0.1
      rw [hf] at hg; cases hg
    · have h1 : there_are_machines_for s id = true := by rw [machines_for s id hf, hc]
      simp [CStyle.CCond.isTrue, h1, after_look, hl, since_seen s id now hf]
    · simp [gives_up, hl] at hc0
    · have h1 : there_are_machines_for s id = false := by rw [machines_for s id hf, hc]
      simp [CStyle.CCond.isTrue, h1, after_look, hl]

#property prop_a_look_changes_nothing_else by
  intro s id now wait
  simp only [prop_a_look_changes_nothing_else]
  rcases look_cases s id.toNat now.toNat wait.toNat with ⟨hf, hl⟩ | ⟨g, hf, ⟨hc, hl⟩ | ⟨hc, hw, hl⟩ | ⟨hc, hw, hl⟩⟩
  · simp [CStyle.CCond.isTrue, after_look, gives_up, hl, same_refl, others_refl, same_next_number, same_waiting_but_times]
  · simp [CStyle.CCond.isTrue, after_look, gives_up, hl, same_seen, others_seen, times_same_seen, next_seen]
  · simp [CStyle.CCond.isTrue, after_look, gives_up, hl, same_gone, others_gone, next_gone]
  · simp [CStyle.CCond.isTrue, after_look, gives_up, hl, same_refl, others_refl, same_next_number, same_waiting_but_times]

#property prop_waits_from_when_it_comes by
  intro s count within now
  simp only [prop_waits_from_when_it_comes]
  split
  · rfl
  · next hv =>
    have hv : s.next < UInt32.size ∧ ∀ g ∈ s.waiting, g.id < s.next := by
      simpa [CStyle.CCond.isTrue, numbers_fit, waiting_numbers_are_old] using hv
    have e1 : (number_of_arrival s).toNat = s.next := by simp [number_of_arrival, Nat.toUInt32, Nat.mod_eq_of_lt hv.1]
    have hnone : s.waiting.find? (·.id == s.next) = none :=
      List.find?_eq_none.mpr fun g hg => by have := hv.2 g hg; simp; omega
    have h1 : waits s (number_of_arrival s) = false := by
      refine Bool.eq_false_iff.mpr fun hw => ?_
      obtain ⟨g, hg⟩ := (waits_iff s _).mp hw
      rw [e1, hnone] at hg; cases hg
    have hfind : (s.waiting ++ [({ id := s.next, count := count.toNat, within := within, since := now.toNat } : Gang)]).find?
        (·.id == s.next) = some { id := s.next, count := count.toNat, within := within, since := now.toNat } := by
      rw [List.find?_append, hnone]; simp
    have h2 : waits (after_arrival s count within now) (number_of_arrival s) = true := by
      rw [waits_iff, e1]; exact ⟨_, hfind⟩
    have h3 : since_is (after_arrival s count within now) (number_of_arrival s) now = true := by
      unfold since_is after_arrival State.arrive
      simp only [e1, hfind]
      simp
    have h4 : same_machines s (after_arrival s count within now) = true := by simp [same_machines, after_arrival, State.arrive]
    have h5 : asks_for (after_arrival s count within now) (number_of_arrival s) count within = true := by
      unfold asks_for after_arrival State.arrive
      simp only [e1, hfind]
      simp
    have h6 : same_others s (after_arrival s count within now) (number_of_arrival s) = true := by
      simp [same_others, after_arrival, State.arrive, e1, List.filter_append]
    simp [CStyle.CCond.isTrue, h1, h2, h3, h4, h5, h6]

#property prop_machines_that_come_and_go_change_no_waiting by
  intro s e
  simp only [prop_machines_that_come_and_go_change_no_waiting]
  cases e with
  | join name location gang =>
    simp [CStyle.CCond.isTrue, after_event, same_waiting, comes_goes_or_takes_a_number, (join_same s name location gang).1]
  | lose name => simp [CStyle.CCond.isTrue, after_event, State.then, State.lose, same_waiting, comes_goes_or_takes_a_number]
  | fresh => simp [CStyle.CCond.isTrue, after_event, State.then, State.fresh, same_waiting, comes_goes_or_takes_a_number]
  | arrive count within now => simp [CStyle.CCond.isTrue, comes_goes_or_takes_a_number]
  | look id now wait => simp [CStyle.CCond.isTrue, comes_goes_or_takes_a_number]
  | grant => simp [CStyle.CCond.isTrue, comes_goes_or_takes_a_number]
  | release id => simp [CStyle.CCond.isTrue, comes_goes_or_takes_a_number]

#property prop_who_is_done_waits_no_more by
  intro s id
  simp [prop_who_is_done_waits_no_more, CStyle.CCond.isTrue, after_release, State.release, waits, same_others, same_next_number,
    List.filter_filter]

#property prop_numbers_are_taken_one_at_a_time by
  intro s e
  simp only [prop_numbers_are_taken_one_at_a_time]
  cases e with
  | join name location gang =>
    simp [CStyle.CCond.isTrue, takes_a_number, after_event, same_next_number, (join_same s name location gang).2]
  | lose name => simp [CStyle.CCond.isTrue, takes_a_number, after_event, same_next_number, State.then, State.lose]
  | fresh => simp [CStyle.CCond.isTrue, takes_a_number, after_event, next_number_is_one_more, State.then, State.fresh]
  | arrive count within now =>
    simp [CStyle.CCond.isTrue, takes_a_number, after_event, next_number_is_one_more, State.then, State.arrive]
  | look id now wait =>
    rcases look_cases s id now wait with ⟨hf, hl⟩ | ⟨g, hf, ⟨hc, hl⟩ | ⟨hc, hw, hl⟩ | ⟨hc, hw, hl⟩⟩
    · simp [CStyle.CCond.isTrue, takes_a_number, after_event, same_next_number, State.then, hl]
    · simp [CStyle.CCond.isTrue, takes_a_number, after_event, State.then, hl, next_seen]
    · simp [CStyle.CCond.isTrue, takes_a_number, after_event, State.then, hl, next_gone]
    · simp [CStyle.CCond.isTrue, takes_a_number, after_event, same_next_number, State.then, hl]
  | grant => simp [CStyle.CCond.isTrue, takes_a_number, after_event, same_next_number, State.then, State.grant]
  | release id => simp [CStyle.CCond.isTrue, takes_a_number, after_event, same_next_number, State.then, State.release]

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

/-- What is so of the numbers after any history. -/
structure Numbered (s : machines_state) : Prop where
  once : (s.waiting.map (·.id)).Nodup
  old : ∀ g ∈ s.waiting, g.id < s.next

theorem Numbered.sub {s t : machines_state} (h : Numbered s) (hw : t.waiting.Sublist s.waiting) (hn : s.next ≤ t.next) :
    Numbered t :=
  ⟨(hw.map _).nodup h.once, fun g hg => Nat.lt_of_lt_of_le (h.old g (hw.subset hg)) hn⟩

theorem ids_seen (waiting : List Gang) (id now : Nat) :
    (waiting.map fun x => if x.id == id then { x with since := now } else x).map (·.id) = waiting.map (·.id) := by
  induction waiting with
  | nil => rfl
  | cons x l ih =>
    by_cases hb : x.id = id <;> simp_all

theorem Numbered.then {s : machines_state} (h : Numbered s) (e : machines_event) : Numbered (s.then e) := by
  cases e with
  | join name location gang =>
    have j := join_same s name location gang
    exact h.sub (by rw [j.1]; exact List.Sublist.refl _) (by rw [j.2]; exact Nat.le_refl _)
  | lose name => exact h.sub (List.Sublist.refl _) (Nat.le_refl _)
  | fresh => exact h.sub (List.Sublist.refl _) (Nat.le_succ _)
  | arrive count within now =>
    refine ⟨?_, ?_⟩
    · simp only [State.then, State.arrive, List.map_append, List.map_cons, List.map_nil]
      refine List.nodup_append.mpr ⟨h.once, by simp, ?_⟩
      intro a ha b hb
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ha
      have := h.old g hg
      simp at hb
      omega
    · intro g hg
      simp only [State.then, State.arrive, List.mem_append, List.mem_singleton] at hg ⊢
      rcases hg with hg | rfl
      · exact Nat.lt_succ_of_lt (h.old g hg)
      · exact Nat.lt_succ_self _
  | look id now wait =>
    rcases look_cases s id now wait with ⟨hf, hl⟩ | ⟨g, hf, ⟨hc, hl⟩ | ⟨hc, hw, hl⟩ | ⟨hc, hw, hl⟩⟩
    · simp only [State.then, hl]; exact h
    · simp only [State.then, hl]
      refine ⟨by simp only [seen, ids_seen]; exact h.once, ?_⟩
      intro x hx
      simp only [seen, List.mem_map] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      have := h.old y hy
      split <;> exact this
    · simp only [State.then, hl]
      exact h.sub List.filter_sublist (Nat.le_refl _)
    · simp only [State.then, hl]; exact h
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

#witness witness_it_gives_up_without_machines
