module

public import spec.claims.Waiting
import all spec.claims.Waiting
import all impl.Nodes
import all spec.claims.Nodes.History
public import impl.proofs.Nodes

/-! Proves the properties of `spec.claims.Waiting`. The build checks these proofs: review the properties. -/

open CStyle.Ext.Api Nodes Waiting

public section

/-- A list has the members that it has, as often. -/
@[local simp] theorem isPerm_self {α : Type} [BEq α] [LawfulBEq α] (l : List α) : l.isPerm l = true := List.isPerm_iff.mpr .rfl

/-- Whether machines are found when all may be taken, in the words of the properties. -/
theorem find_cleared (nodes : List Node) (g : Gang) :
    (find nodes (fun _ => true) g).isSome = (find (nodes.map fun n => { n with gang := none }) (·.gang.isNone) g).isSome := by
  have e1 : (nodes.map fun n => ({ n with gang := none } : Node)).map (·.location) = nodes.map (·.location) := by
    simp [List.map_map, Function.comp_def]
  have e2 : (nodes.map fun n => ({ n with gang := none } : Node)).map (·.gang.isNone) = nodes.map fun _ => true := by
    simp [List.map_map, Function.comp_def]
  simp only [find, e1, e2, List.length_map]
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
    is_let_in s count within = s.mayWait count.toNat within := by
  simp only [is_let_in, State.arrive]
  split <;> simp_all

theorem or_had_iff (s : machines_state) (count : UInt32) (within : place_type) :
    has_or_had_machines_for s count within = s.couldSoon { id := s.next, count := count.toNat, within } := by
  rw [State.couldSoon, find_cleared]
  exact (congrArg Option.isSome (find_id _ _ { id := 0, count := count.toNat, within } s.next)).symm

#property prop_an_action_is_let_in_if_its_machines_are_or_were_there_and_there_is_room by
  intro s count within
  simp [prop_an_action_is_let_in_if_its_machines_are_or_were_there_and_there_is_room, CStyle.CCond.isTrue, let_in_iff, State.mayWait,
    or_had_iff, has_room_to_wait]

#property prop_1000_actions_may_wait_for_machines by
  simp [prop_1000_actions_may_wait_for_machines, CStyle.CCond.isTrue, may_wait_at_most, maxWaiting]

#property prop_an_action_that_is_refused_changes_nothing by
  intro s count within
  simp only [prop_an_action_that_is_refused_changes_nothing]
  by_cases hc : s.mayWait count.toNat within = true
  · simp [CStyle.CCond.isTrue, let_in_iff, hc]
  · simp [CStyle.CCond.isTrue, let_in_iff, hc, after_arrival, State.arrive, has_same_machines, has_same_waiting, has_same_next_number]

#property prop_an_action_that_is_let_in_waits by
  intro s count within
  simp only [prop_an_action_that_is_let_in_waits]
  split
  · rfl
  · next hv =>
    have hv : is_let_in s count within = true ∧ s.next < UInt32.size ∧ ∀ g ∈ s.waiting, g.id < s.next := by
      simpa [CStyle.CCond.isTrue, has_numbers_that_fit, has_only_old_numbers] using hv
    have hc : s.mayWait count.toNat within = true := by rw [← let_in_iff]; exact hv.1
    have e1 : (number_told s count within).toNat = s.next := by
      simp [number_told, State.arrive, hc, Nat.toUInt32, Nat.mod_eq_of_lt hv.2.1]
    have told : is_told_number s count within (number_told s count within) = true := by
      simp [is_told_number, e1, State.arrive, hc]
    have hnone : s.waiting.find? (·.id == s.next) = none :=
      List.find?_eq_none.mpr fun g hg => by have := hv.2.2 g hg; simp; omega
    have h1 : waits s (number_told s count within) = false := by
      refine Bool.eq_false_iff.mpr fun hw => ?_
      obtain ⟨g, hg⟩ := (waits_iff s _).mp hw
      rw [e1, hnone] at hg; cases hg
    have hafter : after_arrival s count within =
        { s with next := s.next + 1, waiting := s.waiting ++ [{ id := s.next, count := count.toNat, within }] } := by
      simp [after_arrival, State.arrive, hc]
    have hfind : (s.waiting ++ [({ id := s.next, count := count.toNat, within := within } : Gang)]).find?
        (·.id == s.next) = some { id := s.next, count := count.toNat, within := within } := by
      rw [List.find?_append, hnone]; simp
    have h2 : waits (after_arrival s count within) (number_told s count within) = true := by
      rw [waits_iff, e1, hafter]; exact ⟨_, hfind⟩
    have h4 : has_same_machines s (after_arrival s count within) = true := by simp [has_same_machines, hafter]
    have h5 : asks_for (after_arrival s count within) (number_told s count within) count within = true := by
      unfold asks_for
      simp only [e1, hafter, hfind]
      simp
    have h6 : has_same_waiting_but s (after_arrival s count within) (number_told s count within) = true := by
      simp [has_same_waiting_but, hafter, e1, List.filter_append]
    simp [CStyle.CCond.isTrue, told, h1, h2, h4, h5, h6]

#property prop_an_action_refused_as_too_many_wait_is_RESOURCE_EXHAUSTED by
  intro s count within
  simp only [prop_an_action_refused_as_too_many_wait_is_RESOURCE_EXHAUSTED, or_had_iff, status_of_refusal, Pool.Steps.notLetIn]
  by_cases hi : is_let_in s count within = true <;> by_cases hc : s.couldSoon { id := s.next, count := count.toNat, within } = true <;>
    simp [hi, hc, Pool.Steps.refused, bazel_asks_again_after, CStyle.CCond.isTrue] <;> first | decide | rfl

#property prop_an_action_refused_by_a_platform_with_a_machine_is_UNAVAILABLE by
  intro s count within
  by_cases hc : s.couldSoon { id := s.next, count := count.toNat, within } = true
  · simp [prop_an_action_refused_by_a_platform_with_a_machine_is_UNAVAILABLE, or_had_iff, hc, CStyle.CCond.isTrue]
  by_cases h : (s.nodes.isEmpty && s.gone.isEmpty) = true <;>
    simp_all [prop_an_action_refused_by_a_platform_with_a_machine_is_UNAVAILABLE, has_or_remembers_machine, or_had_iff,
      status_of_refusal, Pool.Steps.notLetIn, Pool.Steps.withoutMachines, Pool.Steps.isRefusal, Pool.Steps.noWorkers,
      Pool.Steps.noMachines, Pool.Steps.refused, bazel_asks_again_after, CStyle.CCond.isTrue] <;>
    first | decide | rfl | (split <;> rfl)

/-- Nobody has machines where there are none. -/
theorem find_nil (free : Node → Bool) (g : Gang) : find [] free g = none := by
  simp only [find, List.length_nil]
  rw [if_pos]
  simp; omega

#property prop_an_action_refused_by_a_platform_without_machines_has_no_workers by
  intro s count within
  rcases hn : s.nodes with _ | _ <;> rcases hg : s.gone with _ | _ <;>
    simp [prop_an_action_refused_by_a_platform_without_machines_has_no_workers, has_or_remembers_machine, is_refused_as_without_workers,
      Pool.Steps.notLetIn, State.couldSoon, find_nil, Pool.Steps.withoutMachines, Pool.Steps.isRefusal,
      Pool.Steps.noWorkers, Pool.Steps.refused, CStyle.CCond.isTrue, hn, hg]
  rfl

/-! ## A machine goes -/

theorem find_name {l : List Node} {name : String} {node : Node} (h : l.find? (·.name == name) = some node) : node.name = name := by
  simpa using List.find?_some h

theorem join_cases (s : machines_state) (name : String) (location : List String) (gang : Option Nat) :
    s.then (.join name location gang) = s ∨ s.then (.join name location gang) =
      { s with
        nodes := s.nodes ++ [{ name, location, gang, went := (s.gone.find? (·.1.name == name)).map fun g => (g.1.location, g.2) }]
        gone := s.gone.filter (·.1.name != name) } := by
  simp only [State.then, State.join]
  by_cases h1 : (s.nodes.any fun x => x.name == name) = true
  · simp [h1]
  · by_cases h2 : s.nodes.length ≥ maxNodes
    · simp [h1, h2]
    · by_cases h3 : location.length > maxDepth <;> simp [h1, h2, h3]

/-- Whether a machine is taken, by what `join` looks at. -/
theorem taken_iff (s : machines_state) (name : String) (location : List String) (gang : Option Nat) :
    is_taken s name location gang = (!is_there s name && has_room_for_machine s && is_in_few_places location) := by
  simp only [is_taken, State.join, is_there, has_room_for_machine, is_in_few_places]
  by_cases h1 : (s.nodes.any fun x => x.name == name) = true
  · simp [h1, Except.toBool]
  · by_cases h2 : s.nodes.length ≥ maxNodes
    · simp [h1, h2, Except.toBool, Nat.not_lt.mpr h2]
    · by_cases h3 : location.length > maxDepth
      · simp [h1, h2, h3, Except.toBool, Nat.not_le.mpr h3]
      · simp [h1, h2, h3, Except.toBool, Nat.lt_of_not_ge h2, Nat.le_of_not_gt h3]

#property prop_no_machine_and_no_waiting_action_is_there_at_first by
  decide

#property prop_a_machine_is_taken_if_it_is_new_and_there_is_room by
  intro s name location whose
  simp [prop_a_machine_is_taken_if_it_is_new_and_there_is_room, CStyle.CCond.isTrue, taken_iff]

#property prop_a_machine_that_is_taken_is_there by
  intro s name location whose
  simp only [prop_a_machine_that_is_taken_is_there]
  cases hj : s.join name location whose with
  | error e => simp [CStyle.CCond.isTrue, is_taken, hj, Except.toBool]
  | ok t =>
    have hnew : is_there s name = false := by
      have := taken_iff s name location whose
      simp only [is_taken, hj, Except.toBool] at this
      cases h : is_there s name <;> simp_all
    have hno : ∀ n ∈ s.nodes, ¬n.name = name := by simpa [is_there] using hnew
    have hfilter : s.nodes.filter (·.name != name) = s.nodes :=
      List.filter_eq_self.mpr fun n hn => by simpa [bne] using hno n hn
    have ht : t = { s with
        nodes := s.nodes ++
          [{ name, location, gang := whose, went := (s.gone.find? (·.1.name == name)).map fun g => (g.1.location, g.2) }]
        gone := s.gone.filter (·.1.name != name) } := by
      simp only [State.join] at hj
      split at hj
      · cases hj
      split at hj
      · cases hj
      split at hj
      · cases hj
      · cases hj; rfl
    simp [CStyle.CCond.isTrue, is_taken, hj, Except.toBool, after_event, coming, State.then, ht, is_there_as, has_same_machines_but,
      List.filter_append, hfilter]

#property prop_a_machine_that_is_not_taken_changes_nothing by
  intro s name location whose
  simp only [prop_a_machine_that_is_not_taken_changes_nothing]
  cases hj : s.join name location whose with
  | error e => simp [CStyle.CCond.isTrue, is_taken, hj, Except.toBool, after_event, coming, State.then, has_same_machines, remembers_same]
  | ok t => simp [CStyle.CCond.isTrue, is_taken, hj, Except.toBool]

/-- What a machine that goes changes, and what not. -/
theorem lose_facts (s : machines_state) (name : machine_name) (now : UInt64) :
    (has_same_waiting s (after_loss s name now) = true ∧ has_same_machines_but s (after_loss s name now) name = true ∧
      has_same_next_number s (after_loss s name now) = true) ∧
    (is_there s name = true → is_gone_since s (after_loss s name now) name now = true) ∧
    (is_there s name = false → remembers_same s (after_loss s name now) = true) ∧
    (is_there s name = true → has_room_to_remember s = true → remembers_same_but s (after_loss s name now) name = true) := by
  cases hf : s.nodes.find? (·.name == name) with
  | none =>
    have hno : is_there s name = false := by
      simp only [is_there]
      exact Bool.eq_false_iff.mpr fun h => by
        obtain ⟨n, hn, e⟩ := List.any_eq_true.mp h
        exact absurd e (List.find?_eq_none.mp hf n hn)
    have hfilter : s.nodes.filter (·.name != name) = s.nodes :=
      List.filter_eq_self.mpr fun n hn => by
        have := List.find?_eq_none.mp hf n hn
        simpa [bne] using this
    simp [CStyle.CCond.isTrue, hno, after_loss, State.lose, hf, has_same_machines_but, has_same_waiting, has_same_next_number, hfilter,
      remembers_same]
  | some node =>
    have hname := find_name hf
    have hmem : node ∈ s.nodes := List.mem_of_find?_eq_some hf
    have hthere : is_there s name = true := by
      simp only [is_there]; exact List.any_eq_true.mpr ⟨node, hmem, by simp [hname]⟩
    have hafter : after_loss s name now = { s with
        nodes := s.nodes.filter (·.name != name)
        gone := (({ node with gang := none }, now.toNat) :: s.gone.filter (·.1.name != name)).take maxNodes } := by
      simp [after_loss, State.lose, hf]
    have hpos : 0 < maxNodes := by decide
    have hgone : is_gone_since s (after_loss s name now) name now = true := by
      simp only [is_gone_since, hafter, List.take_cons hpos, List.any_cons, Bool.or_eq_true, Bool.and_eq_true]
      exact .inl ⟨by simp [hname], List.any_eq_true.mpr ⟨node, hmem, by simp [hname]⟩⟩
    have h2 : has_same_machines_but s (after_loss s name now) name = true := by simp [hafter, has_same_machines_but]
    have h3 : has_same_waiting s (after_loss s name now) = true := by simp [hafter, has_same_waiting]
    have h4 : has_same_next_number s (after_loss s name now) = true := by simp [hafter, has_same_next_number]
    have h5 : has_room_to_remember s = true → remembers_same_but s (after_loss s name now) name = true := by
      intro hroom
      have hlen : (({ node with gang := none }, now.toNat) :: s.gone.filter (·.1.name != name)).length ≤ maxNodes := by
        have h1 : s.gone.length < maxNodes := by simpa [has_room_to_remember] using hroom
        have h2 := (List.filter_sublist (p := fun (m : Node × Nat) => m.1.name != name) (l := s.gone)).length_le
        simp only [List.length_cons]; omega
      have htake := List.take_of_length_le hlen
      simp only [remembers_same_but, hafter, htake]
      simp [List.filter_cons, List.filter_filter, hname]
    exact ⟨⟨h3, h2, h4⟩, fun _ => hgone, (fun h => by rw [hthere] at h; cases h), fun _ => h5⟩

#property prop_no_action_gives_up_when_a_machine_goes by
  intro s name now
  obtain ⟨⟨h1, h2, h3⟩, -⟩ := lose_facts s name now
  simp [prop_no_action_gives_up_when_a_machine_goes, CStyle.CCond.isTrue, h1, h2, h3]

#property prop_a_machine_that_goes_is_remembered by
  intro s name now
  have h := (lose_facts s name now).2.1
  cases a : is_there s name <;> simp_all [prop_a_machine_that_goes_is_remembered, CStyle.CCond.isTrue]

#property prop_machines_that_went_are_remembered_when_another_goes by
  intro s name now
  obtain ⟨-, -, h1, h2⟩ := lose_facts s name now
  cases a : is_there s name <;> cases b : has_room_to_remember s <;>
    simp_all [prop_machines_that_went_are_remembered_when_another_goes, CStyle.CCond.isTrue]

#property prop_a_machine_that_comes_leaves_the_others_remembered by
  intro s e name
  simp only [prop_a_machine_that_comes_leaves_the_others_remembered]
  cases e with
  | join n location gang =>
    by_cases hn : n = name
    · subst hn
      rcases join_cases s n location gang with e | e
      · simp [CStyle.CCond.isTrue, is_coming_of, after_event, e, remembers_same_but]
      · simp [CStyle.CCond.isTrue, is_coming_of, after_event, e, remembers_same_but, List.filter_filter]
    · simp [CStyle.CCond.isTrue, is_coming_of, hn]
  | lose name now => simp [CStyle.CCond.isTrue, is_coming_of]
  | expire now grace => simp [CStyle.CCond.isTrue, is_coming_of]
  | fresh => simp [CStyle.CCond.isTrue, is_coming_of]
  | remove name => simp [CStyle.CCond.isTrue, is_coming_of]
  | arrive count within => simp [CStyle.CCond.isTrue, is_coming_of]
  | grant => simp [CStyle.CCond.isTrue, is_coming_of]
  | release id => simp [CStyle.CCond.isTrue, is_coming_of]

#property prop_only_machines_change_what_is_remembered by
  intro s e
  simp only [prop_only_machines_change_what_is_remembered]
  cases e with
  | join name location gang => simp [CStyle.CCond.isTrue, is_about_machines]
  | lose name now => simp [CStyle.CCond.isTrue, is_about_machines]
  | expire now grace => simp [CStyle.CCond.isTrue, is_about_machines]
  | fresh => simp [CStyle.CCond.isTrue, is_about_machines, after_event, State.then, State.fresh, remembers_same]
  | remove name => simp [CStyle.CCond.isTrue, is_about_machines]
  | arrive count within =>
    by_cases hc : s.mayWait count within = true <;>
      simp [CStyle.CCond.isTrue, is_about_machines, after_event, State.then, State.arrive, remembers_same, hc]
  | grant => simp [CStyle.CCond.isTrue, is_about_machines, after_event, State.then, State.grant, remembers_same]
  | release id => simp [CStyle.CCond.isTrue, is_about_machines, after_event, State.then, State.release, remembers_same]

/-- The state once machines that went long ago are forgotten. -/
def recent (s : machines_state) (now grace : Nat) : machines_state := { s with gone := s.gone.filter fun g => now < g.2 + grace }

theorem expire_eq (s : machines_state) (now grace : Nat) :
    (s.expire now grace).1 = (s.waiting.filter (!(recent s now grace).couldSoon ·)).map (·.id) ∧
      (s.expire now grace).2 = { recent s now grace with waiting := s.waiting.filter ((recent s now grace).couldSoon ·) } :=
  ⟨rfl, rfl⟩

theorem remain_iff (s : machines_state) (now grace : UInt64) (id : UInt32) {g : Gang}
    (hf : s.waiting.find? (·.id == id.toNat) = some g) :
    has_machines_left_for s now grace id = (recent s now.toNat grace.toNat).couldSoon g := by
  simp only [has_machines_left_for, hf, Option.any_some, State.couldSoon, recent, went_of_late, decide_eq_true_eq]
  exact (find_cleared _ g).symm

theorem find_waiting_of_mem {l : List Gang} (hd : (l.map (·.id)).Nodup) {g : Gang} (hg : g ∈ l) : l.find? (·.id == g.id) = some g := by
  induction l with
  | nil => cases hg
  | cons x l ih =>
    rw [List.map_cons, List.nodup_cons] at hd
    rcases List.mem_cons.mp hg with rfl | hg
    · simp [List.find?_cons]
    · have hne : x.id ≠ g.id := fun h => hd.1 (List.mem_map.mpr ⟨g, hg, h.symm⟩)
      simp [List.find?_cons, hne, ih hd.2 hg]

theorem gives_up_iff (s : machines_state) (hd : has_each_number_once s = true) (now grace : UInt64) (id : UInt32) :
    gives_up s now grace id = true ↔
      ∃ g, s.waiting.find? (·.id == id.toNat) = some g ∧ (recent s now.toNat grace.toNat).couldSoon g = false := by
  have hd : (s.waiting.map (·.id)).Nodup := by simpa [has_each_number_once] using hd
  simp only [gives_up, (expire_eq s _ _).1, List.contains_iff_mem, List.mem_map, List.mem_filter, Bool.not_eq_true']
  constructor
  · rintro ⟨g, ⟨hg, hc⟩, he⟩
    exact ⟨g, he ▸ find_waiting_of_mem hd hg, hc⟩
  · rintro ⟨g, hf, hc⟩
    exact ⟨g, ⟨List.mem_of_find?_eq_some hf, hc⟩, by simpa using List.find?_some hf⟩

#property prop_an_action_gives_up_if_its_machines_are_gone_for_long by
  intro s now grace id
  simp only [prop_an_action_gives_up_if_its_machines_are_gone_for_long]
  split
  · rfl
  · next hd =>
    have hd : has_each_number_once s = true := by simpa [CStyle.CCond.isTrue] using hd
    have key : gives_up s now grace id = (waits s id && !has_machines_left_for s now grace id) := by
      rw [Bool.eq_iff_iff, gives_up_iff s hd]
      cases hf : s.waiting.find? (·.id == id.toNat) with
      | none =>
        have : waits s id = false := Bool.eq_false_iff.mpr fun hw => by
          obtain ⟨g, hg⟩ := (waits_iff s id).mp hw; rw [hf] at hg; cases hg
        simp [this]
      | some g =>
        have : waits s id = true := (waits_iff s id).mpr ⟨g, hf⟩
        simp [this, remain_iff s now grace id hf]
    simp [CStyle.CCond.isTrue, key]

theorem waits_after_forgetting (s : machines_state) (hd : has_each_number_once s = true) (now grace : UInt64) (id : UInt32) :
    waits (after_forgetting s now grace) id = (waits s id && !gives_up s now grace id) := by
  have hn : (s.waiting.map (·.id)).Nodup := by simpa [has_each_number_once] using hd
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, gives_up_iff s hd]
  simp only [waits, after_forgetting, (expire_eq s _ _).2, List.any_eq_true, List.mem_filter, beq_iff_eq]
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
    cases hc : (recent s now.toNat grace.toNat).couldSoon g with
    | true => rfl
    | false => exact absurd ⟨g, e ▸ find_waiting_of_mem hn hg, by simp [hc]⟩ hno

#property prop_an_action_that_gives_up_waits_no_more by
  intro s now grace id
  simp only [prop_an_action_that_gives_up_waits_no_more]
  split
  · rfl
  · next hd =>
    have hd : has_each_number_once s = true := by simpa [CStyle.CCond.isTrue] using hd
    have h := waits_after_forgetting s hd now grace id
    cases hg : gives_up s now grace id <;> simp [CStyle.CCond.isTrue, hg, h]

#property prop_forgetting_machines_leaves_the_others_as_they_were by
  intro s now grace
  simp [prop_forgetting_machines_leaves_the_others_as_they_were, CStyle.CCond.isTrue, after_forgetting,
    (expire_eq s _ _).2, recent, has_same_machines,
    remembers_what_went_of_late, went_of_late, keeps_order_of_waiting, has_same_next_number]

/-! ## What else happens -/

theorem lose_same (s : machines_state) (name : String) (now : Nat) :
    (s.lose name now).2.waiting = s.waiting ∧ (s.lose name now).2.next = s.next := by
  simp only [State.lose]
  split <;> exact ⟨rfl, rfl⟩

/-! ## A machine goes without room to remember it -/

/-- A machine that goes with room to remember it: nobody gives up. -/
theorem leave_room (s : machines_state) (name : String) (now : Nat) (h : s.gone.length < maxNodes) :
    (s.leave name now).2.1 = [] ∧ (s.leave name now).2.2 = (s.lose name now).2 := by
  simp [State.leave, h]

/-- One that goes without room: it is looked at once, at a time at which none is forgotten for its age. -/
theorem leave_full (s : machines_state) (name : String) (now : Nat) (h : ¬ s.gone.length < maxNodes) :
    (s.leave name now).2.1 = ((s.lose name now).2.expire 0 1).1 ∧ (s.leave name now).2.2 = ((s.lose name now).2.expire 0 1).2 := by
  simp [State.leave, h]

/-- Such a look forgets nothing. -/
theorem recent_all (s : machines_state) : recent s 0 1 = s := by
  simp only [recent]
  rw [List.filter_eq_self.mpr fun g _ => by simp]

theorem gives_up_eq (s : machines_state) (hd : has_each_number_once s = true) (now grace : UInt64) (id : UInt32) :
    gives_up s now grace id = (waits s id && !has_machines_left_for s now grace id) := by
  rw [Bool.eq_iff_iff, gives_up_iff s hd]
  cases hf : s.waiting.find? (·.id == id.toNat) with
  | none =>
    have : waits s id = false := Bool.eq_false_iff.mpr fun hw => by
      obtain ⟨g, hg⟩ := (waits_iff s id).mp hw; rw [hf] at hg; cases hg
    simp [this]
  | some g =>
    have : waits s id = true := (waits_iff s id).mpr ⟨g, hf⟩
    simp [this, remain_iff s now grace id hf]

/-- What is there and remembered after a machine went is so whether anybody gives up or not. -/
theorem leave_kept (s : machines_state) (name : String) (now : Nat) :
    (s.leave name now).2.2.nodes = (s.lose name now).2.nodes ∧ (s.leave name now).2.2.gone = (s.lose name now).2.gone ∧
      (s.leave name now).2.2.next = s.next := by
  by_cases h : s.gone.length < maxNodes
  · rw [(leave_room s name now h).2]; exact ⟨rfl, rfl, (lose_same s name now).2⟩
  · rw [(leave_full s name now h).2, (expire_eq _ 0 1).2, recent_all]; exact ⟨rfl, rfl, (lose_same s name now).2⟩

#property prop_no_action_gives_up_as_a_machine_goes_while_there_is_room by
  intro s name now id
  by_cases h : has_room_to_remember s = true
  · have hr : s.gone.length < maxNodes := by simpa [has_room_to_remember] using h
    simp [prop_no_action_gives_up_as_a_machine_goes_while_there_is_room, CStyle.CCond.isTrue, h, gives_up_as_it_goes,
      (leave_room s name now.toNat hr).1]
  · simp [prop_no_action_gives_up_as_a_machine_goes_while_there_is_room, CStyle.CCond.isTrue, h]

/-- Who gives up as a machine goes without room, and who waits after it. -/
theorem going_full (s : machines_state) (hd : has_each_number_once s = true) (name : machine_name) (now : UInt64) (id : UInt32)
    (h : ¬ s.gone.length < maxNodes) :
    gives_up_as_it_goes s name now id = (waits s id && !has_machines_left_in s (after_going s name now) id) ∧
      waits (after_going s name now) id = (waits s id && !gives_up_as_it_goes s name now id) := by
  have hw := (lose_same s name now.toNat).1
  have hd' : has_each_number_once (s.lose name now.toNat).2 = true := by simpa [has_each_number_once, hw] using hd
  have e1 : gives_up_as_it_goes s name now id = gives_up (s.lose name now.toNat).2 0 1 id := by
    simp only [gives_up_as_it_goes, gives_up, (leave_full s name now.toNat h).1]; rfl
  have e2 : waits (s.lose name now.toNat).2 id = waits s id := by simp only [waits, hw]
  have e3 : has_machines_left_in s (after_going s name now) id = has_machines_left_for (s.lose name now.toNat).2 0 1 id := by
    obtain ⟨k1, k2, -⟩ := leave_kept s name now.toNat
    simp only [has_machines_left_in, has_machines_left_for, after_going, k1, k2, hw, went_of_late]
    rw [List.filter_eq_self.mpr fun g _ => by simp]
  refine ⟨by rw [e1, gives_up_eq _ hd', e2, e3], ?_⟩
  have := waits_after_forgetting (s.lose name now.toNat).2 hd' 0 1 id
  rw [e2, ← e1] at this
  rw [← this]
  simp only [after_going, after_forgetting, (leave_full s name now.toNat h).2]; rfl

#property prop_an_action_that_waits_in_vain_gives_up_as_a_machine_goes_without_room by
  intro s name now id
  by_cases h : has_room_to_remember s = true
  · simp [prop_an_action_that_waits_in_vain_gives_up_as_a_machine_goes_without_room, CStyle.CCond.isTrue, h]
  · by_cases hd : has_each_number_once s = true
    · have hr : ¬ s.gone.length < maxNodes := by simpa [has_room_to_remember] using h
      simp [prop_an_action_that_waits_in_vain_gives_up_as_a_machine_goes_without_room, CStyle.CCond.isTrue, h, hd,
        (going_full s hd name now id hr).1]
    · simp [prop_an_action_that_waits_in_vain_gives_up_as_a_machine_goes_without_room, CStyle.CCond.isTrue, h, hd]

#property prop_an_action_that_gives_up_as_a_machine_goes_waits_no_more by
  intro s name now id
  by_cases hd : has_each_number_once s = true
  · have key : waits (after_going s name now) id = (waits s id && !gives_up_as_it_goes s name now id) := by
      by_cases hr : s.gone.length < maxNodes
      · simp [after_going, gives_up_as_it_goes, (leave_room s name now.toNat hr).1, (leave_room s name now.toNat hr).2, waits,
          (lose_same s name now.toNat).1]
      · exact (going_full s hd name now id hr).2
    cases hg : gives_up_as_it_goes s name now id <;>
      simp [prop_an_action_that_gives_up_as_a_machine_goes_waits_no_more, CStyle.CCond.isTrue, hd, hg, key]
  · simp [prop_an_action_that_gives_up_as_a_machine_goes_waits_no_more, CStyle.CCond.isTrue, hd]

#property prop_giving_up_as_a_machine_goes_changes_nothing_else by
  intro s name now
  obtain ⟨k1, k2, k3⟩ := leave_kept s name now.toNat
  have kw : (s.leave name now.toNat).2.2.waiting.Sublist s.waiting := by
    by_cases hr : s.gone.length < maxNodes
    · rw [(leave_room s name now.toNat hr).2, (lose_same s name now.toNat).1]; exact .refl _
    · rw [(leave_full s name now.toNat hr).2, (expire_eq _ 0 1).2]
      exact (lose_same s name now.toNat).1 ▸ List.filter_sublist
  simp [prop_giving_up_as_a_machine_goes_changes_nothing_else, CStyle.CCond.isTrue, after_going, after_loss, has_same_machines,
    remembers_same, keeps_order_of_waiting, has_same_next_number, k1, k2, k3, kw]

#property prop_a_machine_that_goes_is_one_event_or_two by
  intro s name now
  by_cases hr : s.gone.length < maxNodes
  · simp [prop_a_machine_that_goes_is_one_event_or_two, CStyle.CCond.isTrue, has_room_to_remember, hr, after_going, after_event, going,
      State.then, (leave_room s name now.toNat hr).2, is_same_state]
  · simp [prop_a_machine_that_goes_is_one_event_or_two, CStyle.CCond.isTrue, has_room_to_remember, hr, after_going, after_event, going,
      look, State.then, (leave_full s name now.toNat hr).2, is_same_state]

#property prop_400_machines_that_went_are_remembered by
  simp [prop_400_machines_that_went_are_remembered, CStyle.CCond.isTrue, remembers_at_most, maxNodes]

/-- What is so after a machine went whose worker is refused: what is remembered anew is of its name, and is so only if there is room. -/
theorem remove_same (s : machines_state) (name : String) :
    (s.remove name).2.waiting = s.waiting ∧ (s.remove name).2.next = s.next ∧
      (s.remove name).2.nodes = s.nodes.filter (·.name != name) ∧
      ∃ again : List (Node × Nat), (s.remove name).2.gone = again ++ s.gone ∧ (∀ g ∈ again, g.1.name = name) ∧
        (again = [] ∨ again.length = 1 ∧ s.gone.length < maxNodes ∧ ∃ n ∈ s.nodes, n.name = name) := by
  simp only [State.remove]
  split
  · next hf =>
    refine ⟨rfl, rfl, (List.filter_eq_self.mpr fun n hn => ?_).symm, [], rfl, (fun _ h => nomatch h), .inl rfl⟩
    have := List.find?_eq_none.mp hf n hn
    simpa [bne] using this
  · next node hf =>
    refine ⟨rfl, rfl, rfl, _, rfl, fun g hg => ?_, ?_⟩
    · split at hg
      · obtain ⟨w, -, rfl⟩ := List.mem_map.mp hg; rfl
      · cases hg
    · split
      · next hr =>
        cases node.went with
        | none => exact .inl rfl
        | some w => exact .inr ⟨rfl, hr, node, List.mem_of_find?_eq_some hf, find_name hf⟩
      · exact .inl rfl

#property prop_a_machine_whose_worker_is_refused_has_no_other_forgotten by
  intro s name
  obtain ⟨h1, h2, h3, again, h4, h5, -⟩ := remove_same s name
  have h6 : again.filter (·.1.name != name) = [] := List.filter_eq_nil_iff.mpr fun g hg => by simp [h5 g hg]
  simp [prop_a_machine_whose_worker_is_refused_has_no_other_forgotten, CStyle.CCond.isTrue, after_refusal, has_same_machines_but,
    has_same_waiting, has_same_next_number, remembers_same_but, h1, h2, h3, h4, h6]

#property prop_machines_that_come_and_go_change_no_waiting by
  intro s e
  simp only [prop_machines_that_come_and_go_change_no_waiting]
  cases e with
  | join name location gang =>
    simp [CStyle.CCond.isTrue, after_event, has_same_waiting, comes_goes_or_takes_number, (join_same s name location gang).1]
  | fresh => simp [CStyle.CCond.isTrue, after_event, State.then, State.fresh, has_same_waiting, comes_goes_or_takes_number]
  | remove name =>
    simp [CStyle.CCond.isTrue, after_event, State.then, (remove_same s name).1, has_same_waiting, comes_goes_or_takes_number]
  | lose name now =>
    simp [CStyle.CCond.isTrue, after_event, State.then, has_same_waiting, comes_goes_or_takes_number, (lose_same s name now).1]
  | expire now grace => simp [CStyle.CCond.isTrue, comes_goes_or_takes_number]
  | arrive count within => simp [CStyle.CCond.isTrue, comes_goes_or_takes_number]
  | grant => simp [CStyle.CCond.isTrue, comes_goes_or_takes_number]
  | release id => simp [CStyle.CCond.isTrue, comes_goes_or_takes_number]

#property prop_an_action_that_is_done_waits_no_more by
  intro s id
  simp [prop_an_action_that_is_done_waits_no_more, CStyle.CCond.isTrue, after_release, State.release, waits, has_same_waiting_but,
      has_same_next_number,
    List.filter_filter]

#property prop_giving_machines_leaves_the_others_waiting by
  intro s
  simp [prop_giving_machines_leaves_the_others_waiting, CStyle.CCond.isTrue, after_giving, State.grant, keeps_order_of_waiting,
    has_same_next_number, (grantAll_sublists _ _).1]

#property prop_only_an_action_that_is_let_in_takes_a_number by
  intro s e
  simp only [prop_only_an_action_that_is_let_in_takes_a_number]
  cases e with
  | join name location gang =>
    simp [CStyle.CCond.isTrue, takes_number, after_event, has_same_next_number, (join_same s name location gang).2]
  | lose name now =>
    simp [CStyle.CCond.isTrue, takes_number, after_event, has_same_next_number, State.then, (lose_same s name now).2]
  | expire now grace =>
    simp [CStyle.CCond.isTrue, takes_number, after_event, has_same_next_number, State.then, (expire_eq s now grace).2, recent]
  | fresh => simp [CStyle.CCond.isTrue, takes_number, after_event, has_later_next_number, State.then, State.fresh]
  | remove name =>
    simp [CStyle.CCond.isTrue, takes_number, after_event, has_same_next_number, State.then, (remove_same s name).2.1]
  | arrive count within =>
    by_cases hc : s.mayWait count within = true
    · simp [CStyle.CCond.isTrue, takes_number, after_event, has_later_next_number, State.then, State.arrive, hc]
    · simp [CStyle.CCond.isTrue, takes_number, after_event, has_same_next_number, State.then, State.arrive, hc]
  | grant => simp [CStyle.CCond.isTrue, takes_number, after_event, has_same_next_number, State.then, State.grant]
  | release id => simp [CStyle.CCond.isTrue, takes_number, after_event, has_same_next_number, State.then, State.release]

/-- What is so of the numbers after any history. -/
structure Numbered (s : machines_state) : Prop where
  once : (s.waiting.map (·.id)).Nodup
  old : ∀ g ∈ s.waiting, g.id < s.next
  order : s.waiting.Pairwise (·.id < ·.id)
  few : s.waiting.length ≤ maxWaiting

theorem Numbered.sub {s t : machines_state} (h : Numbered s) (hw : t.waiting.Sublist s.waiting) (hn : s.next ≤ t.next) :
    Numbered t :=
  ⟨(hw.map _).nodup h.once, fun g hg => Nat.lt_of_lt_of_le (h.old g (hw.subset hg)) hn,
    h.order.sublist hw, Nat.le_trans hw.length_le h.few⟩

theorem Numbered.then {s : machines_state} (h : Numbered s) (e : machines_event) : Numbered (s.then e) := by
  cases e with
  | join name location gang =>
    have j := join_same s name location gang
    exact h.sub (by rw [j.1]; exact List.Sublist.refl _) (by rw [j.2]; exact Nat.le_refl _)
  | lose name now =>
    have j := lose_same s name now
    exact h.sub (by simp only [State.then]; rw [j.1]; exact List.Sublist.refl _) (by simp only [State.then]; rw [j.2]; exact Nat.le_refl _)
  | expire now grace =>
    exact h.sub (by simp only [State.then, (expire_eq s now grace).2]; exact List.filter_sublist) (Nat.le_refl _)
  | fresh => exact h.sub (List.Sublist.refl _) (Nat.le_succ _)
  | remove name =>
    have j := remove_same s name
    exact h.sub (by simp only [State.then]; rw [j.1]; exact List.Sublist.refl _)
      (by simp only [State.then]; rw [j.2.1]; exact Nat.le_refl _)
  | arrive count within =>
    by_cases hc : s.mayWait count within = true
    · have he : s.then (.arrive count within) =
          { s with next := s.next + 1, waiting := s.waiting ++ [{ id := s.next, count, within }] } := by
        simp [State.then, State.arrive, hc]
      rw [he]
      have room : s.waiting.length < maxWaiting := by simpa [State.mayWait] using (Bool.and_eq_true_iff.mp hc).2
      refine ⟨?_, ?_, List.pairwise_append.mpr ⟨h.order, List.pairwise_singleton .., fun g hg a ha => ?_⟩, by simp; omega⟩
      rotate_right
      · obtain rfl := List.mem_singleton.mp ha; exact h.old g hg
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
  | grant => exact h.sub (grantAll_sublists _ _).1 (Nat.le_refl _)
  | release id => exact h.sub List.filter_sublist (Nat.le_refl _)

theorem after_numbered (events : machines_history) : Numbered (Nodes.after events) := by
  have : ∀ s, Numbered s → Numbered (events.foldl .then s) := by
    induction events with
    | nil => exact fun _ h => h
    | cons e events ih => exact fun s h => ih _ (h.then e)
  exact this {} ⟨.nil, (fun _ h => nomatch h), .nil, Nat.zero_le _⟩

#property prop_no_more_actions_wait_than_may_after_any_history by
  intro h
  simp [prop_no_more_actions_wait_than_may_after_any_history, CStyle.CCond.isTrue, has_few_waiting, after_history, (after_numbered h).few]

#property prop_numbers_are_of_one_action_after_any_history by
  intro h
  have n := after_numbered h
  have h1 : has_each_number_once (after_history h) = true := by
    simp only [has_each_number_once, after_history]; exact decide_eq_true n.once
  have h2 : has_only_old_numbers (after_history h) = true := by
    simp only [has_only_old_numbers, after_history, List.all_eq_true]; exact fun g hg => decide_eq_true (n.old g hg)
  simp [prop_numbers_are_of_one_action_after_any_history, CStyle.CCond.isTrue, h1, h2]

/-- What is so of the machines that went, after any history. -/
structure Apart (s : machines_state) : Prop where
  once : (s.gone.map (·.1.name)).Nodup
  apart : ∀ m ∈ s.gone, m.1.name ∉ s.nodes.map (·.name)
  few : s.gone.length ≤ maxNodes

theorem Apart.same {s t : machines_state} (h : Apart s) (hg : t.gone = s.gone) (hn : t.nodes.map (·.name) = s.nodes.map (·.name)) :
    Apart t :=
  ⟨hg ▸ h.once, fun m hm => by rw [hn]; exact h.apart m (hg ▸ hm), hg ▸ h.few⟩

theorem Apart.then {s : machines_state} (hs : Sound s) (h : Apart s) (e : machines_event) : Apart (s.then e) := by
  cases e with
  | join name location gang =>
    have key := join_cases s name location gang
    rcases key with e | e
    · rw [e]; exact h
    · rw [e]
      refine ⟨((List.filter_sublist).map _).nodup h.once, ?_, Nat.le_trans (List.length_filter_le ..) h.few⟩
      intro m hm
      obtain ⟨hm, hne⟩ := List.mem_filter.mp hm
      simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton]
      rintro (hin | heq)
      · exact h.apart m hm hin
      · simp [heq] at hne
  | lose name now =>
    cases hf : s.nodes.find? (·.name == name) with
    | none => simp only [State.then, State.lose, hf]; exact h
    | some node =>
      have hname := find_name hf
      have he : s.then (.lose name now) = { s with
          nodes := s.nodes.filter (·.name != name)
          gone := (({ node with gang := none }, now) :: s.gone.filter (·.1.name != name)).take maxNodes } := by
        simp only [State.then, State.lose, hf]
      rw [he]
      have hcons : (((({ node with gang := none } : Node), now) :: s.gone.filter (·.1.name != name)).map (·.1.name)).Nodup := by
        rw [List.map_cons, List.nodup_cons]
        refine ⟨?_, ((List.filter_sublist).map _).nodup h.once⟩
        intro hin
        obtain ⟨m, hm, e⟩ := List.mem_map.mp hin
        have := (List.mem_filter.mp hm).2
        simp [e, hname] at this
      refine ⟨((List.take_sublist _ _).map _).nodup hcons, ?_, List.length_take_le _ _⟩
      intro m hm hin
      have hm := List.mem_of_mem_take hm
      obtain ⟨n, hn, e⟩ := List.mem_map.mp hin
      obtain ⟨hn, hne⟩ := List.mem_filter.mp hn
      rcases List.mem_cons.mp hm with rfl | hm
      · have : n.name = name := by rw [e]; exact hname
        simp [this] at hne
      · exact h.apart m (List.mem_filter.mp hm).1 (List.mem_map.mpr ⟨n, hn, e⟩)
  | expire now grace =>
    simp only [State.then, (expire_eq s now grace).2, recent]
    exact ⟨((List.filter_sublist).map _).nodup h.once, fun m hm => h.apart m (List.mem_filter.mp hm).1,
      Nat.le_trans (List.length_filter_le ..) h.few⟩
  | fresh => exact h.same rfl rfl
  | remove name =>
    have j := remove_same s name
    simp only [State.then]
    obtain ⟨-, -, hn, again, hg, named, room⟩ := j
    have apart : ∀ m ∈ s.gone, m.1.name ∉ (s.nodes.filter (·.name != name)).map (·.name) := fun m hm hin => by
      obtain ⟨n, hn, e⟩ := List.mem_map.mp hin
      exact h.apart m hm (List.mem_map.mpr ⟨n, (List.mem_filter.mp hn).1, e⟩)
    rcases room with rfl | ⟨one, room, n, hnode, hname⟩
    · exact ⟨by rw [hg]; exact h.once, by rw [hg, hn]; exact apart, by rw [hg]; exact h.few⟩
    · obtain ⟨g, rfl⟩ := List.length_eq_one_iff.mp one
      have hgn := named g (.head _)
      refine ⟨?_, ?_, by rw [hg]; simp; omega⟩
      · rw [hg, List.singleton_append, List.map_cons, List.nodup_cons]
        refine ⟨fun hin => ?_, h.once⟩
        obtain ⟨m, hm, e⟩ := List.mem_map.mp hin
        exact h.apart m hm (List.mem_map.mpr ⟨n, hnode, by rw [e, hgn, hname]⟩)
      · rw [hg, hn]
        intro m hm
        rcases List.mem_cons.mp hm with rfl | hm
        · simp [hgn]
        · exact apart m hm
  | arrive count within =>
    refine h.same ?_ (congrArg _ (arrive_nodes s count within))
    simp only [State.then, State.arrive]; split <;> rfl
  | grant => exact h.same rfl (grant_right s hs.few hs.unlike).names
  | release id => exact h.same rfl (release_right s id).1

theorem after_apart (events : machines_history) : Apart (Nodes.after events) := by
  have : ∀ s, Sound s → Apart s → Apart (events.foldl .then s) := by
    induction events with
    | nil => exact fun _ _ h => h
    | cons e events ih => exact fun s hs h => ih _ (hs.then e) (h.then hs e)
  exact this {} ⟨.nil, Nat.zero_le _⟩ ⟨.nil, (fun _ h => nomatch h), Nat.zero_le _⟩

/-- What is so of a machine from when it comes until it goes: it says how one of its name was that went before, and none of its name is
remembered as gone. -/
structure CameBack (s : machines_state) (name : String) (went : Option (List String × Nat)) : Prop where
  there : ∃ n ∈ s.nodes, n.name = name
  says : ∀ n ∈ s.nodes, n.name = name → n.went = went
  gone : ∀ g ∈ s.gone, g.1.name ≠ name

theorem CameBack.same {s t : machines_state} {name : String} {went : Option (List String × Nat)} (h : CameBack s name went)
    (hg : ∀ g ∈ t.gone, g ∈ s.gone) (hn : t.nodes.map Node.bare = s.nodes.map Node.bare) : CameBack t name went := by
  refine ⟨?_, fun n hn' e => ?_, fun g hg' => h.gone g (hg g hg')⟩
  · obtain ⟨n, hn', e⟩ := h.there
    obtain ⟨m, hm, e1, -⟩ := of_bare hn.symm hn'
    exact ⟨m, hm, e1.trans e⟩
  · obtain ⟨m, hm, e1, -, e2⟩ := of_bare hn hn'
    exact e2 ▸ h.says m hm (e1.trans e)

theorem CameBack.then {s : machines_state} {name : String} {went : Option (List String × Nat)} (h : CameBack s name went)
    (e : machines_event) (stays : goes_in [e] name = false) : CameBack (s.then e) name went := by
  have others {other : String} (ne : other ≠ name) {t : machines_state} (hn : t.nodes = s.nodes.filter (·.name != other))
      (hg : ∀ g ∈ t.gone, g ∈ s.gone ∨ g.1.name = other) : CameBack t name went := by
    obtain ⟨n, hn', e⟩ := h.there
    refine ⟨⟨n, ?_, e⟩, fun m hm => h.says m ?_, fun g hg' => (hg g hg').elim (h.gone g) fun e => e ▸ ne⟩
    · rw [hn]; exact List.mem_filter.mpr ⟨hn', by simpa [e] using ne.symm⟩
    · rw [hn] at hm; exact (List.mem_filter.mp hm).1
  cases e with
  | join other location gang =>
    obtain ⟨n, hn, e⟩ := h.there
    by_cases same : other = name
    · have : s.nodes.any (·.name == other) = true := List.any_eq_true.mpr ⟨n, hn, by simp [e, same]⟩
      simp only [State.then, State.join, this, if_true]; exact h
    · rcases join_cases s other location gang with e' | e' <;> rw [e']
      · exact h
      · refine ⟨⟨n, List.mem_append_left _ hn, e⟩, fun m hm em => ?_, fun g hg => h.gone g (List.mem_filter.mp hg).1⟩
        rcases List.mem_append.mp hm with hm | hm
        · exact h.says m hm em
        · obtain rfl := List.mem_singleton.mp hm
          exact absurd em same
  | lose other now =>
    have ne : other ≠ name := by simpa [goes_in] using stays
    simp only [State.then, State.lose]
    split
    · exact h
    · next node hf =>
      refine others ne rfl fun g hg => ?_
      rcases List.mem_cons.mp (List.mem_of_mem_take hg) with rfl | hg
      · exact .inr (show node.name = other from find_name hf)
      · exact .inl (List.mem_filter.mp hg).1
  | remove other =>
    have ne : other ≠ name := by simpa [goes_in] using stays
    obtain ⟨-, -, hn, again, hg, named, -⟩ := remove_same s other
    refine others ne hn fun g hg' => ?_
    simp only [State.then, hg] at hg'
    exact (List.mem_append.mp hg').symm.imp_right (named g)
  | expire now grace => exact h.same (fun g hg => (List.mem_filter.mp hg).1) rfl
  | arrive count within =>
    refine h.same ?_ (congrArg _ (arrive_nodes s count within))
    simp only [State.then, State.arrive]; split <;> exact fun _ h => h
  | grant => exact h.same (fun _ h => h) (grantAll_bare _ _)
  | release id => exact h.same (fun _ h => h) (release_bare s id)
  | fresh => exact h.same (fun _ h => h) rfl

theorem CameBack.after {s : machines_state} {name : String} {went : Option (List String × Nat)} (h : CameBack s name went)
    (events : machines_history) (stays : goes_in events name = false) : CameBack (after_events s events) name went := by
  induction events generalizing s with
  | nil => exact h
  | cons e events ih =>
    have both : goes_in [e] name = false ∧ goes_in events name = false := by
      simpa only [goes_in, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff] using stays
    exact ih (h.then e both.1) both.2

/-- Of a list in which no two have one name, those of a name are the one that is found, or none. -/
theorem filter_name {l : List (Node × Nat)} (once : (l.map (·.1.name)).Nodup) (name : String) :
    l.filter (·.1.name == name) = (l.find? (·.1.name == name)).toList := by
  induction l with
  | nil => rfl
  | cons g l ih =>
    rw [List.map_cons, List.nodup_cons] at once
    by_cases h : g.1.name = name
    · have : l.filter (·.1.name == name) = [] := List.filter_eq_nil_iff.mpr fun m hm e =>
        once.1 (List.mem_map.mpr ⟨m, hm, by rw [h]; simpa using e⟩)
      simp [h, this]
    · simp [h, ih once.2]

#property prop_a_machine_whose_worker_is_refused_is_remembered_as_before_it_came by
  intro h name location whose between
  have key : is_taken (after_history h) name location whose = true → goes_in between name = false →
      has_room_to_remember (after_events (after_event (after_history h) (coming name location whose)) between) = true →
      remembers_one_alike (after_history h)
        (after_refusal (after_events (after_event (after_history h) (coming name location whose)) between) name) name = true := by
    intro taken stays room
    have a := after_apart h
    rw [taken_iff] at taken
    simp only [Bool.and_eq_true, Bool.not_eq_true', is_there, has_room_for_machine, is_in_few_places, decide_eq_true_eq] at taken
    obtain ⟨⟨new, few⟩, shallow⟩ := taken
    have first : CameBack (after_event (after_history h) (coming name location whose)) name
        (((after_history h).gone.find? (·.1.name == name)).map fun g => (g.1.location, g.2)) := by
      simp only [after_event, coming, State.then, State.join, new, Nat.not_le.mpr few, Nat.not_lt.mpr shallow, if_false,
        Bool.false_eq_true, ge_iff_le, gt_iff_lt]
      refine ⟨⟨_, List.mem_append_right _ (.head _), rfl⟩, fun n hn e => ?_, fun g hg => by simpa using (List.mem_filter.mp hg).2⟩
      rcases List.mem_append.mp hn with hn | hn
      · exact absurd (beq_iff_eq.mpr e) (List.any_eq_false.mp new n hn)
      · obtain rfl := List.mem_singleton.mp hn; rfl
    have held := first.after between stays
    generalize after_events (after_event (after_history h) (coming name location whose)) between = s at held room
    obtain ⟨node, hf⟩ : ∃ node, s.nodes.find? (·.name == name) = some node := by
      obtain ⟨n, hn, e⟩ := held.there
      exact Option.isSome_iff_exists.mp (List.find?_isSome.mpr ⟨n, hn, beq_iff_eq.mpr e⟩)
    have says := held.says node (List.mem_of_find?_eq_some hf) (find_name hf)
    have none_left : s.gone.filter (·.1.name == name) = [] :=
      List.filter_eq_nil_iff.mpr fun g hg e => held.gone g hg (by simpa using e)
    have room : s.gone.length < maxNodes := by simpa [has_room_to_remember] using room
    simp only [remembers_one_alike, after_refusal, State.remove, hf, room, if_true, says, List.filter_append, none_left,
      filter_name a.once, after_history]
    cases (Nodes.after h).gone.find? (·.1.name == name) <;> simp
  simp only [prop_a_machine_whose_worker_is_refused_is_remembered_as_before_it_came]
  by_cases h1 : is_taken (after_history h) name location whose = true <;> by_cases h2 : goes_in between name = true <;>
    by_cases h3 : has_room_to_remember (after_events (after_event (after_history h) (coming name location whose)) between) = true <;>
    simp_all [CStyle.CCond.isTrue]

#property prop_no_machine_counts_twice_after_any_history by
  intro h
  have a := after_apart h
  have h1 : counts_no_machine_twice (after_history h) = true := by
    simp only [counts_no_machine_twice, after_history, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true']
    refine ⟨decide_eq_true a.once, fun m hm => Bool.eq_false_iff.mpr fun hany => ?_⟩
    obtain ⟨n, hn, e⟩ := List.any_eq_true.mp hany
    exact a.apart m hm (List.mem_map.mpr ⟨n, hn, by simpa using e⟩)
  have h2 : remembers_few (after_history h) = true := by simp only [remembers_few, after_history]; exact decide_eq_true a.few
  simp [prop_no_machine_counts_twice_after_any_history, CStyle.CCond.isTrue, h1, h2]

#property prop_a_number_that_is_taken_is_of_no_action_that_waits_after_any_history by
  intro h
  have n := after_numbered h
  have h1 : takes_number_that_waits (after_history h) = false := by
    simp only [takes_number_that_waits, after_history, State.fresh, List.any_eq_false, beq_iff_eq]
    exact fun g hg e => Nat.lt_irrefl _ (e ▸ n.old g hg)
  simp [prop_a_number_that_is_taken_is_of_no_action_that_waits_after_any_history, CStyle.CCond.isTrue, h1, goes_on_after_number_taken,
    State.fresh]

/-- After any history, machines that are found among those that are there are found with some of those that went, too. -/
theorem found_with_gone (h : machines_history) (g : Gang) (gone : List (Node × Nat)) (sub : gone.Sublist (Nodes.after h).gone)
    {free : Node → Bool} (found : (find (Nodes.after h).nodes free g).isSome = true) :
    (find ((Nodes.after h).nodes ++ gone.map (·.1)) (fun _ => true) g).isSome = true := by
  have few := (after_sound h).few
  have shallow := after_shallow h
  have h400 : maxNodes = 400 := rfl
  have := sub.length_le
  have := shallow.fewGone
  refine find_of_fewer (by simp only [List.length_append, List.length_map]; omega) (fun n hn => ?_) found
  rcases List.mem_append.mp hn with hn | hn
  · exact shallow.nodes n hn
  · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hn
    exact shallow.gone m (sub.subset hm)

theorem there_are_iff (s : machines_state) (count : UInt32) (within : place_type) (id : Nat) :
    has_machines_for s count within = (find s.nodes (fun _ => true) { id, count := count.toNat, within }).isSome := by
  rw [has_machines_for, ← find_cleared]
  exact congrArg Option.isSome (find_id _ _ { id, count := count.toNat, within } 0)

#property prop_nobody_waits_in_vain_once_a_look_leaves_no_machine_remembered by
  intro s now grace id count within
  have key : needs_no_more_looks (after_forgetting s now grace) = true → asks_for (after_forgetting s now grace) id count within = true →
      has_machines_for (after_forgetting s now grace) count within = true := by
    intro quiet asks
    simp only [after_forgetting, (expire_eq s _ _).2] at quiet asks ⊢
    have hgone : (recent s now.toNat grace.toNat).gone = [] := by simpa [needs_no_more_looks, State.quiet] using quiet
    cases hf : (s.waiting.filter ((recent s now.toNat grace.toNat).couldSoon ·)).find? (·.id == id.toNat) with
    | none => simp [asks_for, hf] at asks
    | some g =>
      simp only [asks_for, hf, Option.any_some, Bool.and_eq_true, beq_iff_eq] at asks
      have could : (recent s now.toNat grace.toNat).couldSoon g = true := (List.mem_filter.mp (List.mem_of_find?_eq_some hf)).2
      have same : ({ id := g.id, count := count.toNat, within } : Gang) = g := by
        cases g; simp only [Gang.mk.injEq, true_and]; exact ⟨asks.1.symm, asks.2.symm⟩
      rw [there_are_iff _ _ _ g.id, same]
      simpa [State.couldSoon, hgone] using could
  simp only [prop_nobody_waits_in_vain_once_a_look_leaves_no_machine_remembered]
  by_cases quiet : needs_no_more_looks (after_forgetting s now grace) = true <;>
    by_cases asks : asks_for (after_forgetting s now grace) id count within = true
  · simp [CStyle.CCond.isTrue, quiet, asks, key quiet asks]
  all_goals simp [CStyle.CCond.isTrue, quiet, asks]

#property prop_somebody_has_to_look_while_a_machine_is_remembered by
  intro s
  simp [prop_somebody_has_to_look_while_a_machine_is_remembered, CStyle.CCond.isTrue, needs_no_more_looks, State.quiet, remembers_nothing]

#property prop_an_action_that_could_have_machines_is_let_in_after_any_history by
  intro h count within
  have key : has_machines_for (after_history h) count within = true → has_room_to_wait (after_history h) = true →
      is_let_in (after_history h) count within = true := by
    intro there room
    rw [there_are_iff _ _ _ (after_history h).next] at there
    rw [let_in_iff, State.mayWait, State.couldSoon, Bool.and_eq_true]
    exact ⟨found_with_gone h _ _ (List.Sublist.refl _) there, room⟩
  simp only [prop_an_action_that_could_have_machines_is_let_in_after_any_history]
  by_cases there : has_machines_for (after_history h) count within = true <;>
    by_cases room : has_room_to_wait (after_history h) = true
  · simp [CStyle.CCond.isTrue, there, room, key there room]
  · simp [CStyle.CCond.isTrue, there, room]
  · simp [CStyle.CCond.isTrue, there]
  · simp [CStyle.CCond.isTrue, there]

#property prop_an_action_that_could_have_machines_does_not_give_up_after_any_history by
  intro h now grace id count within
  have once : has_each_number_once (after_history h) = true := by
    simp only [has_each_number_once, after_history]; exact decide_eq_true (after_numbered h).once
  have key : asks_for (after_history h) id count within = true → has_machines_for (after_history h) count within = true →
      gives_up (after_history h) now grace id = false := by
    intro asks there
    refine Bool.eq_false_iff.mpr fun up => ?_
    obtain ⟨g, hf, no⟩ := (gives_up_iff _ once now grace id).mp up
    simp only [asks_for, hf, Option.any_some, Bool.and_eq_true, beq_iff_eq] at asks
    rw [there_are_iff _ _ _ g.id] at there
    have same : ({ id := g.id, count := count.toNat, within } : Gang) = g := by
      cases g; simp only [Gang.mk.injEq, true_and]; exact ⟨asks.1.symm, asks.2.symm⟩
    rw [same] at there
    have := found_with_gone h g _ (List.filter_sublist (p := fun m => now.toNat < m.2 + grace.toNat)) there
    simp only [State.couldSoon, recent] at no
    rw [after_history, this] at no
    cases no
  simp only [prop_an_action_that_could_have_machines_does_not_give_up_after_any_history]
  by_cases asks : asks_for (after_history h) id count within = true <;>
    by_cases there : has_machines_for (after_history h) count within = true
  · simp [CStyle.CCond.isTrue, asks, there, key asks there]
  · simp [CStyle.CCond.isTrue, asks, there]
  · simp [CStyle.CCond.isTrue, asks, there]
  · simp [CStyle.CCond.isTrue, asks, there]

#witness witness_it_is_refused_without_machines
#witness witness_a_machine_is_taken
#witness witness_a_machine_whose_worker_is_refused_is_remembered_still
