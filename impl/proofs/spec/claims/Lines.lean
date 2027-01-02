module

public import spec.claims.Lines
import all spec.claims.Lines
import all spec.claims.Actions
import all spec.claims.Queued
import all spec.claims.Platform
import all spec.claims.Affinity
public import impl.proofs.Pool
public import impl.proofs.spec.claims.Actions

/-! Proves the properties of `spec.claims.Lines`, from what `impl.proofs.Pool` says of steps with callers and wakers of any type. The
build checks these proofs: review the properties. -/

open CStyle.Ext.Api Queued Actions Lines Pool.Steps

public section

namespace Lines

/-! ## What the functions of the properties say, in the words of `impl.proofs.Pool` -/

theorem has_line_iff (s : pool_steps) (n : Nat) : has_line s n = true ↔ ∃ l, (Pool.Steps.after s).state.lines[n]? = some l := by
  rw [has_line, state_after, Std.TreeMap.contains_eq_isSome_getElem?, Option.isSome_iff_exists]

theorem there_iff (s : pool_steps) (w : Nat) : is_there s w = true ↔ ∃ m, (Pool.Steps.after s).state.members[w]? = some m := by
  rw [is_there, state_after, Std.TreeMap.contains_eq_isSome_getElem?, Option.isSome_iff_exists]

theorem is_called_iff (s : pool_steps) (w : Nat) (name : ByteArray) :
    is_called s w name = true ↔ ∃ m, (Pool.Steps.after s).state.members[w]? = some m ∧ m.token = name := by
  simp only [is_called, name_of, state_after, beq_iff_eq, Option.map_eq_some_iff]

theorem runs_something_iff (s : pool_steps) (n : Nat) :
    runs_something s n = true ↔ ∃ l, (Pool.Steps.after s).state.lines[n]? = some l ∧ l.work ≠ none := by
  simp only [runs_something, state_after, Option.any_eq_true, Option.isSome_iff_ne_none]

theorem runs_for_iff (s : pool_steps) (n c : Nat) : runs_for s n c = true ↔ ∃ l work job, (Pool.Steps.after s).state.lines[n]? = some l ∧
    l.work = some work ∧ (Pool.Steps.after s).state.jobs[work.job]? = some job ∧ job.to = c := by
  simp only [runs_for, what_is_of, state_after, Option.any_eq_true, Option.bind_eq_some_iff, beq_iff_eq]
  exact ⟨fun ⟨w, ⟨l, h1, h2⟩, j, h3, h4⟩ => ⟨l, w, j, h1, h2, h3, h4⟩, fun ⟨l, w, j, h1, h2, h3, h4⟩ => ⟨w, ⟨l, h1, h2⟩, j, h3, h4⟩⟩

theorem idle_with_iff (s : pool_steps) (n w : Nat) : is_idle_with s n w = true ↔ (Pool.Steps.after s).state.Idle n w := by
  simp only [is_idle_with, state_after, List.any_eq_true, List.contains_iff_mem, State.Idle]
  exact ⟨fun ⟨⟨k, m⟩, h1, h2⟩ => ⟨k, m, Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp h1, h2⟩,
    fun ⟨k, m, h1, h2⟩ => ⟨(k, m), Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr h1, h2⟩⟩

theorem given_iff (told : join_answer) (line : Nat) : is_given_line told line = true ↔ told = .ok line := by
  cases told <;> simp [is_given_line]

theorem refused_iff (told : join_answer) : is_refused told = true ↔ ∃ e, told = .error e := by
  cases told <;> simp [is_refused, Except.isOk, Except.toBool]

theorem gone_iff (told : look_answer) : is_told_that_it_is_gone told = true ↔ ∃ e, told = .error e := by
  cases told <;> simp [is_told_that_it_is_gone, Except.isOk, Except.toBool]

theorem told_for_iff (told : look_answer) (c : Nat) : is_told_to_run_for told c = true ↔ ∃ d, told = .ok (some (c, d)) := by
  rcases told with _ | _ | ⟨to, d⟩ <;> simp [is_told_to_run_for]

/-- A step that leaves the state as it is changes nothing. -/
theorem same_state (s : pool_steps) (next : pool_step) (h : next.run (Pool.Steps.after s).state = (Pool.Steps.after s).state) :
    changes_nothing s next = true := by
  have ho : (Pool.Steps.after s).state.out = [] := by
    rcases List.eq_nil_or_concat s with rfl | ⟨r, x, rfl⟩
    · rfl
    · simp [Pool.Steps.after, World.next, State.flush]
  have hk : ((Pool.Steps.after s).state.queue.keys.toList == (Pool.Steps.after s).state.queue.keys.toList) = true := beq_self_eq_true _
  simp only [changes_nothing, state_after, h, is_same_queue, State.flush, ho, beq_self_eq_true, Bool.and_true, Bool.true_and,
    List.reverse_nil, List.isEmpty_nil]

/-- The names in use are those that `State.Uses` says. -/
theorem in_use_iff (s : pool_steps) (name : String) : name ∈ names_in_use s ↔ (Pool.Steps.after s).state.Uses name := by
  simp only [names_in_use, state_after, List.mem_map, List.mem_filter, List.contains_iff_mem, List.mem_append, List.mem_flatMap, State.Uses]
  constructor
  · rintro ⟨⟨n, number⟩, ⟨h1, h2⟩, rfl⟩
    refine ⟨number, Std.HashMap.mem_toList_iff_getElem?_eq_some.mp h1, ?_⟩
    rcases h2 with (h2 | ⟨⟨id, job⟩, h2, h3⟩) | h2
    · exact .inl h2
    · exact .inr (.inl ⟨id, job, Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp h2, h3⟩)
    · exact .inr (.inr h2)
  · rintro ⟨number, h1, h2⟩
    refine ⟨(name, number), ⟨Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr h1, ?_⟩, rfl⟩
    rcases h2 with h2 | ⟨id, job, h2, h3⟩ | h2
    · exact .inl (.inl h2)
    · exact .inl (.inr ⟨(id, job), Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr h2, h3⟩)
    · exact .inr h2

/-- Names that are refused are too many. -/
theorem too_many {s : pool_steps} {α : Type} {act : StateT Platform.Names (Except String) α} {names : List String}
    (hf : Platform.Takes act names) {most : Nat} (hmost : most ≤ Platform.maxNames) {e : String}
    (h : (Pool.Steps.after s).state.named act most = .error e) : are_too_many_names s names most = true := by
  obtain ⟨-, all, h1, h2, ⟨x, hx, hnew⟩, h3⟩ := named_error s hf hmost h
  have a : has_a_new_name s names = true := List.any_eq_true.mpr ⟨x, hx, by
    rw [Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem, in_use_iff]; exact hnew⟩
  have b : all.length ≤ how_many_with s names := h1.length_le_of_subset fun y hy => by
    rw [List.mem_eraseDups, List.mem_append, in_use_iff]; exact h2 y hy
  have c : how_many_with s names > most ∨ has_no_numbers_for s (how_many_with s names) = true := by
    rcases h3 with h3 | h3
    · exact .inl (Nat.lt_of_lt_of_le h3 b)
    · refine .inr (decide_eq_true ?_)
      have : UInt32.size = 2 ^ 32 := rfl
      simp only [state_after]; omega
  simp only [are_too_many_names, a]
  rcases c with c | c <;> simp [CStyle.CCond.isTrue, c]

/-- A worker that is refused is told something, and the state stays. -/
theorem refused_words {s : pool_steps} {name : ByteArray} {items : List Platform.Item} {e : String}
    (h : ((Pool.Steps.after s).state.join name items).1 = .error e) :
    e ≠ "" ∧ ((Pool.Steps.after s).state.join name items).2 = (Pool.Steps.after s).state := by
  unfold State.join at h ⊢
  split at h
  · cases h
  rename_i hm
  simp only [hm]
  split at h
  · rename_i hc; rw [if_pos hc]; cases h; exact ⟨by decide, rfl⟩
  rename_i hc
  rw [if_neg hc]
  split at h
  · rename_i e' he
    cases h
    exact ⟨(named_error s (Platform.takes_shape items) (Nat.le_refl _) he).1, rfl⟩
  · rename_i shape names hs
    split at h
    · rename_i hv; rw [if_pos hv]; cases h; exact ⟨by decide, rfl⟩
    · cases h

/-- A line that is told that it is gone is told something. -/
theorem gone_words {s : State Nat Nat} {line w now : Nat} {gone : Bool} {e : String} (h : (s.look line w gone now).1 = .error e) :
    e ≠ "" := by
  unfold State.look at h
  split at h
  · cases h; decide
  split at h
  · cases h
  split at h
  · cases h; decide
  split at h
  · cases h; decide
  split at h
  · cases h
  · split at h <;> cases h

/-- What is told to a line that looks leaves the actions as they are. -/
theorem look_jobs {s : State Nat Nat} {line w now : Nat} {gone : Bool} {x : Option (Nat × String)}
    (h : (s.look line w gone now).1 = .ok x) : (s.look line w gone now).2.jobs = s.jobs := by
  revert h
  unfold State.look
  split
  · exact nofun
  split
  · exact fun _ => rfl
  split
  · exact nofun
  split
  · exact nofun
  split
  · exact fun _ => rfl
  · split <;> exact fun _ => rfl

theorem is_line_of_iff (s : pool_steps) (line : Option Nat) (w : Nat) : is_line_of s line w = true ↔
    ∃ n l, line = some n ∧ (Pool.Steps.after s).state.lines[n]? = some l ∧ l.worker = w := by
  simp only [is_line_of, worker_of, state_after, beq_iff_eq, Option.bind_eq_some_iff, Option.map_eq_some_iff]
  exact ⟨fun ⟨n, h1, l, h2, h3⟩ => ⟨n, l, h1, h2, h3⟩, fun ⟨n, l, h1, h2, h3⟩ => ⟨n, h1, l, h2, h3⟩⟩

/-- What the server writes of the devices of a start is what `names_of_devices` says. -/
theorem written (items : List Platform.Item) (start : Schedule.Start) :
    State.view.deviceList (Platform.deviceNames items) start = names_of_devices items (some start) := by
  unfold State.view.deviceList names_of_devices devices_of_part Platform.names_given
  refine congrArg _ (List.map_congr_left fun part hp => congrArg _ ?_)
  have hp : part < start.request.n_parts.toNat := List.mem_range.mp hp
  have small : start.request.n_parts.toNat < 2 ^ 32 := start.request.n_parts.toNat_lt
  have same (d : Nat) : (start.gets[d]! == (part + 1).toUInt32) = (start.gets[d]!.toNat == part + 1) := by
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, ← UInt32.toNat_inj, Nat.toUInt32_eq,
      UInt32.toNat_ofNat_of_lt' (by simp [UInt32.size]; omega)]
  generalize Platform.deviceNames items = names
  have : ∀ l : List Nat, (∀ d ∈ l, d < names.size) →
      l.filterMap (fun d => if start.gets[d]! == (part + 1).toUInt32 then names[d]? else none) =
      (l.filter fun d => start.gets[d]!.toNat == part + 1).map (names[·]!) := by
    intro l
    induction l with
    | nil => exact fun _ => rfl
    | cons d l ih =>
      intro h
      have hd := h d (.head _)
      rw [List.filterMap_cons, List.filter_cons, ih fun d hd => h d (.tail _ hd), same]
      cases start.gets[d]!.toNat == part + 1 <;> simp [hd]
  exact this _ fun d hd => List.mem_range.mp hd

/-- What is looked up of a worker that joined once is what it joined with. -/
theorem looked_up {k : Nat} {items : List Platform.Item} : ∀ {joined : List (Nat × List Platform.Item)},
    joined.Pairwise (·.1 ≠ ·.1) → (k, items) ∈ joined → joined.lookup k = some items
  | [], _, h => nomatch h
  | (n, i) :: rest, hp, h => by
    rw [List.pairwise_cons] at hp
    rcases List.mem_cons.mp h with h | h
    · cases h; simp [List.lookup]
    · have : (k == n) = false := by simpa using fun e : k = n => hp.1 _ h e.symm
      rw [List.lookup, this]; exact looked_up hp.2 h

end Lines

/-! ## The properties -/

#property prop_a_line_that_joins_is_new by
  intro steps name items line
  cases h : is_given_line (told_as_it_joins steps name items) line
  · simp [prop_a_line_that_joins_is_new, CStyle.CCond.isTrue, h]
  · obtain ⟨h1, l, m, h2, h3, -, -⟩ := join_gives steps ((given_iff _ _).mp h)
    have f1 : has_line steps line = false := by
      rw [← Bool.not_eq_true, has_line_iff, h1]; exact fun ⟨_, h⟩ => nomatch h
    have f3 : runs_something (and_then_step steps (joining name items)) line = false := by
      rw [← Bool.not_eq_true, runs_something_iff]
      rintro ⟨l', h4, h5⟩
      obtain rfl := Option.some.inj (h2.symm.trans h4)
      exact h5 h3
    simp [prop_a_line_that_joins_is_new, CStyle.CCond.isTrue, f1, f3]

#property prop_a_line_that_joins_is_of_the_worker_of_that_name by
  intro steps name items line
  cases h : is_given_line (told_as_it_joins steps name items) line
  · simp [prop_a_line_that_joins_is_of_the_worker_of_that_name, CStyle.CCond.isTrue, h]
  · obtain ⟨-, l, m, h2, -, h4, h5⟩ := join_gives steps ((given_iff _ _).mp h)
    have : worker_of_line_is_called (and_then_step steps (joining name items)) line name = true := by
      have hw : worker_of (and_then_step steps (joining name items)) line = some l.worker := by
        show ((Pool.Steps.after (steps ++ [.join name items])).state.lines[line]?).map (·.worker) = _
        rw [h2]; rfl
      rw [worker_of_line_is_called, hw]
      exact (is_called_iff _ _ _).mpr ⟨m, h4, h5⟩
    simp [prop_a_line_that_joins_is_of_the_worker_of_that_name, CStyle.CCond.isTrue, this]

#property prop_a_worker_is_refused_for_a_reason by
  intro steps name items
  cases h : is_refused (told_as_it_joins steps name items)
  · simp [prop_a_worker_is_refused_for_a_reason, CStyle.CCond.isTrue, h]
  · obtain ⟨e, he⟩ := (refused_iff _).mp h
    rcases join_error steps he with h1 | ⟨e, h1⟩ | ⟨shape, names, h1, h2⟩
    · have : is_of_the_last_lost steps name = true := List.contains_iff_mem.mpr h1
      simp [prop_a_worker_is_refused_for_a_reason, CStyle.CCond.isTrue, this]
    · have : Platform.is_no_shape (shape_that_joins steps items) = true := by
        rw [shape_that_joins, state_after, h1]; rfl
      simp [prop_a_worker_is_refused_for_a_reason, CStyle.CCond.isTrue, this]
    · have : Platform.shape_in (shape_that_joins steps items) = shape := by rw [shape_that_joins, state_after, h1]; rfl
      rcases h2 with h2 | h2 <;> simp [prop_a_worker_is_refused_for_a_reason, CStyle.CCond.isTrue, this, h2]

#property prop_a_worker_that_is_refused_is_told_why by
  intro steps name items
  cases h : is_refused (told_as_it_joins steps name items)
  · simp [prop_a_worker_that_is_refused_is_told_why, CStyle.CCond.isTrue, h]
  · obtain ⟨e, he⟩ := (refused_iff _).mp h
    have : says_why_it_is_refused (told_as_it_joins steps name items) = true := by
      rw [he]; simpa [says_why_it_is_refused, String.isEmpty_iff] using (refused_words he).1
    simp [prop_a_worker_that_is_refused_is_told_why, CStyle.CCond.isTrue, this]

#property prop_a_worker_that_is_refused_changes_nothing by
  intro steps name items
  cases h : is_refused (told_as_it_joins steps name items)
  · simp [prop_a_worker_that_is_refused_changes_nothing, CStyle.CCond.isTrue, h]
  · obtain ⟨e, he⟩ := (refused_iff _).mp h
    have : changes_nothing steps (joining name items) = true := same_state steps _ (refused_words he).2
    simp [prop_a_worker_that_is_refused_changes_nothing, CStyle.CCond.isTrue, this]

#property prop_a_lost_worker_stays_away by
  intro steps name items
  cases h : is_of_the_last_lost steps name
  · simp [prop_a_lost_worker_stays_away, CStyle.CCond.isTrue, h]
  · obtain ⟨e, he⟩ := join_refuses steps items (List.contains_iff_mem.mp h)
    have : is_refused (told_as_it_joins steps name items) = true := (refused_iff _).mpr ⟨e, congrArg Prod.fst he⟩
    simp [prop_a_lost_worker_stays_away, CStyle.CCond.isTrue, this]

#property prop_a_worker_is_refused_for_its_names_only_if_they_are_too_many by
  intro steps items
  cases h : shape_that_joins steps items with
  | ok r =>
    simp [prop_a_worker_is_refused_for_its_names_only_if_they_are_too_many, CStyle.CCond.isTrue, h, Platform.is_no_shape,
      Except.toOption]
  | error e =>
    have : are_too_many_names steps (names_of_worker items) most_names = true := too_many (Platform.takes_shape items) (Nat.le_refl _) h
    simp [prop_a_worker_is_refused_for_its_names_only_if_they_are_too_many, CStyle.CCond.isTrue, this]

#property prop_an_action_is_refused_for_its_names_only_if_they_are_too_many by
  intro steps asked
  cases h : request_that_is_asked steps asked with
  | ok r =>
    simp [prop_an_action_is_refused_for_its_names_only_if_they_are_too_many, CStyle.CCond.isTrue, h, Platform.is_no_request,
      Except.toOption]
  | error e =>
    have : are_too_many_names steps (names_of_action asked) most_names_for_actions = true :=
      too_many (Platform.takes_request asked) (Nat.div_le_self _ _) h
    simp [prop_an_action_is_refused_for_its_names_only_if_they_are_too_many, CStyle.CCond.isTrue, this]

#property prop_no_two_workers_have_one_name by
  intro steps w v name
  cases h : is_called steps w name
  · simp [prop_no_two_workers_have_one_name, CStyle.CCond.isTrue, h]
  cases h1 : is_called steps v name
  · simp [prop_no_two_workers_have_one_name, CStyle.CCond.isTrue, h1]
  · obtain ⟨m, h2, h3⟩ := (is_called_iff _ _ _).mp h
    obtain ⟨n, h4, h5⟩ := (is_called_iff _ _ _).mp h1
    have : is_same_worker w v = true := beq_iff_eq.mpr (tokens_apart steps h2 h4 (h3.trans h5.symm))
    simp [prop_no_two_workers_have_one_name, CStyle.CCond.isTrue, this]

#property prop_a_worker_keeps_its_name by
  intro steps next w name
  cases h : is_called steps w name
  · simp [prop_a_worker_keeps_its_name, CStyle.CCond.isTrue, h]
  cases h1 : is_there (and_then_step steps next) w
  · simp [prop_a_worker_keeps_its_name, CStyle.CCond.isTrue, h1]
  · obtain ⟨m, h2, h3⟩ := (is_called_iff _ _ _).mp h
    have : is_called (and_then_step steps next) w name = true := by
      rw [is_called_iff]
      rcases worker_stays steps next h2 with ⟨n, h4, h5⟩ | ⟨line, l, hl, rfl, h4⟩
      · exact ⟨n, h4, h5.trans h3⟩
      · obtain ⟨n, hn⟩ := (there_iff _ _).mp h1
        cases (worker_goes steps next hl h4).symm.trans hn
    simp [prop_a_worker_keeps_its_name, CStyle.CCond.isTrue, this]

#property prop_a_line_keeps_its_worker by
  intro steps next line
  cases h : has_line steps line
  · simp [prop_a_line_keeps_its_worker, CStyle.CCond.isTrue, h]
  cases h1 : has_line (and_then_step steps next) line
  · simp [prop_a_line_keeps_its_worker, CStyle.CCond.isTrue, h1]
  · obtain ⟨l, h2⟩ := (has_line_iff _ _).mp h
    obtain ⟨l', h3⟩ := (has_line_iff _ _).mp h1
    have : worker_of (and_then_step steps next) line = worker_of steps line := by
      rw [worker_of, worker_of, state_after, state_after, h2, h3]
      exact congrArg some (line_stays steps next h2 h3)
    simp [prop_a_line_keeps_its_worker, CStyle.CCond.isTrue, this]

#property prop_a_line_stays_until_it_goes by
  intro steps next line
  cases h : has_line steps line
  · simp [prop_a_line_stays_until_it_goes, CStyle.CCond.isTrue, h]
  · obtain ⟨l, h1⟩ := (has_line_iff _ _).mp h
    rcases line_there steps next h1 with h2 | ⟨began, now, rfl⟩ | ⟨w, gone, now, e, rfl, he⟩
    · have := (has_line_iff (and_then_step steps next) line).mpr h2
      simp [prop_a_line_stays_until_it_goes, CStyle.CCond.isTrue, this]
    · simp [prop_a_line_stays_until_it_goes, CStyle.CCond.isTrue, is_failure_of]
    · have : is_look_of_a_line_that_is_gone steps (.look line w gone now) line = true := by
        rw [is_look_of_a_line_that_is_gone, beq_self_eq_true, Bool.true_and, gone_iff]; exact ⟨e, he⟩
      simp [prop_a_line_stays_until_it_goes, CStyle.CCond.isTrue, this]

#property prop_a_line_is_told_that_it_is_gone_for_a_reason by
  intro steps line w gone now
  cases h : is_told_that_it_is_gone (told_as_it_looks steps line w gone now)
  · simp [prop_a_line_is_told_that_it_is_gone_for_a_reason, CStyle.CCond.isTrue, h]
  · obtain ⟨e, he⟩ := (gone_iff _).mp h
    rcases (look_error steps he).2 with h1 | ⟨l, h1, h2, h3⟩
    · have : has_line steps line = false := by rw [← Bool.not_eq_true, has_line_iff, h1]; exact fun ⟨_, h⟩ => nomatch h
      simp [prop_a_line_is_told_that_it_is_gone_for_a_reason, CStyle.CCond.isTrue, this]
    · have f1 : runs_something steps line = false := by rw [runs_something, state_after, h1]; simp [h2]
      have f2 : gone = true ∨ worker_of_line_is_there steps line = false := h3.imp_right fun h3 => by
        rw [worker_of_line_is_there, worker_of, state_after, h1, ← Bool.not_eq_true]
        simp only [Option.map_some, Option.any_some]
        rw [there_iff, h3]; exact fun ⟨_, h⟩ => nomatch h
      rcases f2 with f2 | f2 <;> simp [prop_a_line_is_told_that_it_is_gone_for_a_reason, CStyle.CCond.isTrue, f1, f2]

#property prop_a_line_that_is_told_that_it_is_gone_is_so by
  intro steps line w gone now
  cases h : is_told_that_it_is_gone (told_as_it_looks steps line w gone now)
  · simp [prop_a_line_that_is_told_that_it_is_gone_is_so, CStyle.CCond.isTrue, h]
  · obtain ⟨e, he⟩ := (gone_iff _).mp h
    have : has_line (and_then_step steps (looking line w gone now)) line = false := by
      rw [← Bool.not_eq_true, has_line_iff]
      rintro ⟨l, hl⟩
      cases (look_error steps he).1.symm.trans hl
    simp [prop_a_line_that_is_told_that_it_is_gone_is_so, CStyle.CCond.isTrue, this]

#property prop_a_line_that_is_gone_is_told_why by
  intro steps line w gone now
  cases h : is_told_that_it_is_gone (told_as_it_looks steps line w gone now)
  · simp [prop_a_line_that_is_gone_is_told_why, CStyle.CCond.isTrue, h]
  · obtain ⟨e, he⟩ := (gone_iff _).mp h
    have : says_why_it_is_gone (told_as_it_looks steps line w gone now) = true := by
      rw [he]; simpa [says_why_it_is_gone, String.isEmpty_iff] using gone_words he
    simp [prop_a_line_that_is_gone_is_told_why, CStyle.CCond.isTrue, this]

#property prop_a_worker_is_lost_with_one_of_its_lines by
  intro steps next w
  cases h : is_there steps w
  · simp [prop_a_worker_is_lost_with_one_of_its_lines, CStyle.CCond.isTrue, h]
  obtain ⟨m, hm⟩ := (there_iff _ _).mp h
  have gone : is_there (and_then_step steps next) w = false ↔ is_line_of steps (line_of_the_step next) w = true ∧
      (is_failure next = true ∨ is_line_that_runs_something steps (line_of_the_step next) = false) := by
    rw [← Bool.not_eq_true, there_iff, is_line_of_iff]
    constructor
    · intro hn
      rcases worker_stays steps next hm with ⟨n, h1, -⟩ | ⟨line, l, hl, e, ⟨began, now, rfl⟩ | ⟨wake, now, rfl, hw⟩⟩
      · exact absurd ⟨n, h1⟩ hn
      · exact ⟨⟨line, l, rfl, hl, e⟩, .inl rfl⟩
      · refine ⟨⟨line, l, rfl, hl, e⟩, .inr ?_⟩
        show runs_something steps line = false
        rw [runs_something, state_after, hl]; simp [hw]
    · rintro ⟨⟨line, l, h1, hl, rfl⟩, h2⟩ ⟨n, hn⟩
      refine nomatch (worker_goes steps next hl ?_).symm.trans hn
      cases next with
      | fail n began now => cases h1; exact .inl ⟨_, _, rfl⟩
      | look n wake gone now =>
        cases gone with
        | false => cases h1
        | true =>
          cases h1
          refine .inr ⟨_, _, rfl, ?_⟩
          have h2 : runs_something steps line = false := h2.resolve_left nofun
          rw [runs_something, state_after, hl] at h2
          simpa using h2
      | _ => cases h1
  cases h1 : is_there (and_then_step steps next) w
  · obtain ⟨h2, h3⟩ := gone.mp h1
    rcases h3 with h3 | h3 <;> simp [prop_a_worker_is_lost_with_one_of_its_lines, CStyle.CCond.isTrue, h1, h2, h3]
  · have h2 := mt gone.mpr (by simp [h1])
    cases h3 : is_line_of steps (line_of_the_step next) w
    · simp [prop_a_worker_is_lost_with_one_of_its_lines, CStyle.CCond.isTrue, h1, h3]
    · have h4 : is_failure next = false ∧ is_line_that_runs_something steps (line_of_the_step next) = true := by simpa [h3] using h2
      simp [prop_a_worker_is_lost_with_one_of_its_lines, CStyle.CCond.isTrue, h1, h4.1, h4.2]

#property prop_a_line_keeps_its_action_until_it_is_done by
  intro steps next w line a
  cases h : has steps w (on_line line) a
  · simp [prop_a_line_keeps_its_action_until_it_is_done, CStyle.CCond.isTrue, h]
  · rcases work_stays steps next ((has_iff _ _ _ _).mp h) with h1 | ⟨n, e, h1⟩ | ⟨e, -⟩
    · have := (has_iff (and_then_step steps next) _ _ _).mpr h1
      simp [prop_a_line_keeps_its_action_until_it_is_done, CStyle.CCond.isTrue, this]
    · cases e
      rcases h1 with ⟨p, rfl⟩ | ⟨began, now, rfl⟩
      · simp [prop_a_line_keeps_its_action_until_it_is_done, CStyle.CCond.isTrue, is_finish_of]
      · simp [prop_a_line_keeps_its_action_until_it_is_done, CStyle.CCond.isTrue, is_failure_of]
    · cases e

#property prop_an_action_stays_in_the_inbox_until_a_line_takes_it by
  intro steps next w a
  cases h : has steps w in_the_inbox a
  · simp [prop_an_action_stays_in_the_inbox_until_a_line_takes_it, CStyle.CCond.isTrue, h]
  · rcases work_stays steps next ((has_iff _ _ _ _).mp h) with h1 | ⟨n, e, h1⟩ | ⟨-, ⟨line, wake, gone, now, rfl, h1⟩ | h1⟩
    · have := (has_iff (and_then_step steps next) _ _ _).mpr h1
      simp [prop_an_action_stays_in_the_inbox_until_a_line_takes_it, CStyle.CCond.isTrue, this]
    · cases e
    · have : is_look_of_a_line_that_takes steps (.look line wake gone now) w a = true := (has_iff _ _ _ _).mpr h1
      simp [prop_an_action_stays_in_the_inbox_until_a_line_takes_it, CStyle.CCond.isTrue, this]
    · have : is_there (and_then_step steps next) w = false := by
        rw [← Bool.not_eq_true, there_iff]; rintro ⟨m, hm⟩; cases h1.symm.trans hm
      simp [prop_an_action_stays_in_the_inbox_until_a_line_takes_it, CStyle.CCond.isTrue, this]

#property prop_a_line_has_what_it_is_told_to_run by
  intro steps line w gone now c
  cases h : is_told_to_run_for (told_as_it_looks steps line w gone now) c
  · simp [prop_a_line_has_what_it_is_told_to_run, CStyle.CCond.isTrue, h]
  · obtain ⟨d, hd⟩ := (told_for_iff _ _).mp h
    obtain ⟨l, work, job, h1, h2, h3, h4, -⟩ := look_gives steps line w gone now hd
    have : runs_for (and_then_step steps (looking line w gone now)) line c = true :=
      (runs_for_iff _ _ _).mpr ⟨l, work, job, h1, h2, by
        rw [and_then_step, looking, after_step]
        exact (congrArg (·[work.job]?) (look_jobs hd)).trans h3, h4⟩
    simp [prop_a_line_has_what_it_is_told_to_run, CStyle.CCond.isTrue, this]

#property prop_a_line_that_has_an_action_is_told_of_it by
  intro steps line w gone now c
  cases h : runs_for steps line c
  · simp [prop_a_line_that_has_an_action_is_told_of_it, CStyle.CCond.isTrue, h]
  · obtain ⟨l, work, job, h1, h2, h3, h4⟩ := (runs_for_iff _ _ _).mp h
    obtain ⟨job', d, h5, h6⟩ := look_work steps w gone now h1 h2
    obtain rfl := Option.some.inj (h3.symm.trans h5)
    have : is_told_to_run_for (told_as_it_looks steps line w gone now) c = true :=
      (told_for_iff _ _).mpr ⟨d, h4 ▸ congrArg Prod.fst h6⟩
    simp [prop_a_line_that_has_an_action_is_told_of_it, CStyle.CCond.isTrue, this]

#property prop_a_line_is_told_the_names_of_its_devices by
  intro steps line w gone now
  cases h : is_told_to_run (told_as_it_looks steps line w gone now)
  · simp [prop_a_line_is_told_the_names_of_its_devices, CStyle.CCond.isTrue, h]
  · obtain ⟨to, d, h'⟩ : ∃ to d, told_as_it_looks steps line w gone now = .ok (some (to, d)) := by
      revert h; rcases told_as_it_looks steps line w gone now with _ | _ | ⟨to, d⟩ <;> simp [is_told_to_run]
    obtain ⟨l, work, job, h1, h2, h3, -, h5⟩ := look_gives steps line w gone now h'
    obtain ⟨⟨items, h6, h7⟩, h8⟩ := names_right _ h1
    have f0 : devices_told (told_as_it_looks steps line w gone now) = d := by rw [h']; rfl
    have f1 : wants_to_know_its_devices (and_then_step steps (looking line w gone now)) line = job.wanted.says := by
      have hj : (Pool.Steps.after (steps ++ [.look line w gone now])).state.jobs[work.job]? = some job := by
        rw [after_step]; exact (congrArg (·[work.job]?) (look_jobs h')).trans h3
      simp only [wants_to_know_its_devices, what_is_of, state_after, and_then_step, looking, h1, h2, hj, Option.bind_some, Option.any_some]
    have f2 : items_of_line (and_then_step steps (looking line w gone now)) line = items := by
      simp only [items_of_line, worker_of, state_after, and_then_step, looking, h1, Option.map_some, Option.bind_some, looked_up h8 h6,
        Option.getD_some]
    have f3 : start_on_line (and_then_step steps (looking line w gone now)) line = some work.start := by
      simp only [start_on_line, state_after, and_then_step, looking, h1, h2, Option.map_some, Option.bind_some]
    cases h9 : job.wanted.says
    · obtain rfl : d = "" := by simpa [h9] using h5
      simp [prop_a_line_is_told_the_names_of_its_devices, CStyle.CCond.isTrue, h, f0, f1, h9, Platform.has_no_character]
    · have f4 : d = names_of_devices items (some work.start) := by
        rw [h9, ite_eq_left rfl, h7] at h5; exact h5.trans (written _ _)
      have f5 : Affinity.is_same_text d (names_of_devices items (some work.start)) = true := decide_eq_true f4
      simp [prop_a_line_is_told_the_names_of_its_devices, CStyle.CCond.isTrue, h, f0, f1, f2, f3, f5, h9]

#property prop_a_line_that_is_told_of_nothing_is_idle by
  intro steps line w gone now
  cases h : is_told_of_nothing (told_as_it_looks steps line w gone now)
  · simp [prop_a_line_that_is_told_of_nothing_is_idle, CStyle.CCond.isTrue, h]
  · have h' : told_as_it_looks steps line w gone now = .ok none := by
      revert h; rcases told_as_it_looks steps line w gone now with _ | _ | _ <;> simp [is_told_of_nothing]
    obtain ⟨v, h1, h2⟩ := look_none steps h'
    have h1 := (idle_with_iff (and_then_step steps (looking line w gone now)) _ _).mpr h1
    rcases h2 with rfl | ⟨k, m, h2, h3⟩
    · simp [prop_a_line_that_is_told_of_nothing_is_idle, CStyle.CCond.isTrue, h1]
    · have : is_idle_as_before steps (looking line w gone now) line = true :=
        List.any_eq_true.mpr ⟨(k, m), Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr h2,
          List.any_eq_true.mpr ⟨(line, v), h3, by simp [h1]⟩⟩
      simp [prop_a_line_that_is_told_of_nothing_is_idle, CStyle.CCond.isTrue, this]

#property prop_a_line_is_idle_only_since_it_looked by
  intro steps next line w
  cases h : is_idle_with (and_then_step steps next) line w
  · simp [prop_a_line_is_idle_only_since_it_looked, CStyle.CCond.isTrue, h]
  · rcases idle_new steps next ((idle_with_iff _ _ _).mp h) with h1 | ⟨gone, now, rfl⟩
    · have := (idle_with_iff _ _ _).mpr h1
      simp [prop_a_line_is_idle_only_since_it_looked, CStyle.CCond.isTrue, this]
    · simp [prop_a_line_is_idle_only_since_it_looked, CStyle.CCond.isTrue, is_look_with]

#property prop_an_idle_line_has_nothing_to_do by
  intro steps w line
  cases h : is_idle_line_of steps w line
  · simp [prop_an_idle_line_has_nothing_to_do, CStyle.CCond.isTrue, h]
  · obtain ⟨m, hm, h1⟩ := (Option.any_eq_true _ _).mp h
    obtain ⟨⟨n, v⟩, h2, e⟩ := List.any_eq_true.mp h1
    obtain rfl : n = line := beq_iff_eq.mp e
    obtain ⟨h3, l, h4, h5, h6⟩ := idle_lines steps hm h2
    have f1 : is_line_of_worker steps n w = true := by
      rw [is_line_of_worker, worker_of, state_after, h4]; simp [h5]
    have f2 : runs_something steps n = false := by rw [runs_something, state_after, h4]; simp [h6]
    have f3 : has_empty_inbox steps w = true := by rw [has_empty_inbox, hm]; simp [h3]
    simp [prop_an_idle_line_has_nothing_to_do, CStyle.CCond.isTrue, f1, f2, f3]

#property prop_a_line_that_is_idle_no_more_is_woken by
  intro steps next line w
  cases h : is_idle_with steps line w
  · simp [prop_a_line_that_is_idle_no_more_is_woken, CStyle.CCond.isTrue, h]
  · rcases idle_or_woken steps next ((idle_with_iff _ _ _).mp h) with h1 | h1
    · have := (idle_with_iff (and_then_step steps next) _ _).mpr h1
      simp [prop_a_line_that_is_idle_no_more_is_woken, CStyle.CCond.isTrue, this]
    · have : wakes steps next w = true := List.contains_iff_mem.mpr h1
      simp [prop_a_line_that_is_idle_no_more_is_woken, CStyle.CCond.isTrue, this]
