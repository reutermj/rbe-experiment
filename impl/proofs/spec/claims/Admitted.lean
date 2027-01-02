module

public import spec.claims.Admitted
import all spec.claims.Admitted
import all spec.claims.Lines
import all spec.claims.Actions
import all spec.claims.Queued
import all spec.claims.Platform
import all spec.claims.Schedule
public import impl.proofs.Pool
import all impl.proofs.spec.claims.Schedule
public import impl.proofs.spec.claims.Lines

/-! Proves the properties of `spec.claims.Admitted`, from what `impl.proofs.Pool` says of steps with callers and wakers of any type. The
build checks these proofs: review the properties. -/

open CStyle.Ext.Api Queued Actions Lines Admitted Pool.Steps

public section

namespace Admitted

/-! ## What the functions of the properties say, in the words of `impl.proofs.Pool` -/

/-- An action that has a request has it by the names that are known then. -/
theorem request_of_coming {s : pool_steps} {wanted : Platform.Wanted} (h : Platform.is_no_request (request_if_it_comes s wanted) = false) :
    ∃ request names, request_if_it_comes s wanted = .ok (request, names) ∧
      (Pool.Steps.after s).state.named wanted.asked.request maxAskedNames = .ok (request, names) := by
  cases h1 : request_if_it_comes s wanted with
  | error e => rw [h1] at h; cases h
  | ok r => exact ⟨r.1, r.2, rfl, h1⟩

theorem let_in {s : pool_steps} {c : Nat} {wanted : Platform.Wanted} {request : device_request} {names : Platform.Names}
    (h : (Pool.Steps.after s).state.admit wanted = .ok (request, names)) : is_let_in s c wanted = true := by
  obtain ⟨job, h1, h2, h3⟩ := admitted_stays s c h
  refine (Bool.and_eq_true _ _).mpr ⟨(is_for_iff _ _ _).mpr ⟨job, h1, h2⟩, ?_⟩
  show ((Pool.Steps.after (s ++ [.arrive c wanted false])).state.jobs[(Pool.Steps.after s).state.nextJob]?).any (·.wanted == wanted) = true
  rw [h1]; exact beq_iff_eq.mpr h3

theorem could_eq (s : pool_steps) (r : device_request) :
    some_worker_could_run s r = (request_valid r && (one_that_is_there_could_run s r || one_that_went_could_run s r)) := by
  rw [Bool.eq_iff_iff]
  refine (could_iff _ r).trans ?_
  simp only [Bool.and_eq_true, Bool.or_eq_true, one_that_is_there_could_run, one_that_went_could_run, queue_of, state_after,
    List.any_eq_true, Schedule.could_run]

theorem waited_for_iff (s : pool_steps) (r : device_request) (wanted : Platform.Wanted) :
    is_waited_for_already s r (claim_of_wanted wanted) = true ↔ ∃ l ∈ (Pool.Steps.after s).state.queue.lines, l.request = r ∧
      (Affinity.claimOf wanted.said = none ∨ l.claim = Affinity.claimOf wanted.said) := by
  cases h : Affinity.claimOf wanted.said <;>
    simp [is_waited_for_already, CStyle.CCond.isTrue, says_exclusive, claim_of_wanted, h, a_line_waits_for, a_line_waits_with, queue_of,
      state_after]

/-- What is remembered after a step that does not look at the time. -/
theorem remembered_next (s : pool_steps) (next : pool_step) (h : ∀ now grace, next ≠ .expire now grace) :
    remembered (and_then_step s next) = remembered s ∨
      ∃ x, remembered (and_then_step s next) = (x :: remembered s).take maxGone := by
  have e : remembered (and_then_step s next) = (next.run (Pool.Steps.after s).state).went := by
    rw [remembered, state_after, and_then_step, after_step]; rfl
  rw [e]
  rcases run_gains (Pool.Steps.after s).state next h with h | ⟨_, _, now, _, _, w, _, _, _, h⟩
  · exact .inl h
  · exact .inr ⟨(w.shape, now), h⟩

theorem remembered_expire (s : pool_steps) (now grace : Nat) :
    remembered (and_then_step s (.expire now grace)) = (remembered s).filter fun g => now < g.2 + grace := by
  rw [remembered, state_after, and_then_step, after_step]
  exact expire_went _ _ _

theorem few_remembered (s : pool_steps) : (remembered s).length ≤ maxGone := by
  suffices ∀ r : pool_steps, (remembered r.reverse).length ≤ maxGone by simpa using this s.reverse
  intro r
  induction r with
  | nil => exact Nat.zero_le _
  | cons next r ih =>
    rw [List.reverse_cons]
    generalize r.reverse = s at *
    by_cases he : ∃ now grace, next = .expire now grace
    · obtain ⟨now, grace, rfl⟩ := he
      exact (remembered_expire s now grace).symm ▸ Nat.le_trans (List.length_filter_le _ _) ih
    · rcases remembered_next s next fun now grace e => he ⟨now, grace, e⟩ with h | ⟨x, h⟩
      · exact (show remembered (s ++ [next]) = _ from h) ▸ ih
      · rw [show remembered (s ++ [next]) = _ from h, List.length_take]; exact Nat.min_le_left _ _

/-- Of a full list, one more at the front has only the last go. -/
theorem first_goes {α : Type} {l : List α} {x y : α} {n : Nat} (hn : l.length ≤ n) (hy : y ∈ l) (h : y ∉ (x :: l).take n) :
    n ≤ l.length ∧ l.getLast? = some y := by
  have hl : n = l.length := by
    refine Nat.le_antisymm (Nat.le_of_not_lt fun hlt => h ?_) hn
    rw [List.take_of_length_le (by rw [List.length_cons]; omega)]; exact .tail _ hy
  refine ⟨Nat.le_of_eq hl, ?_⟩
  subst hl
  rcases List.eq_nil_or_concat l with rfl | ⟨r, z, rfl⟩
  · cases hy
  · have e : (x :: (r ++ [z])).take (r ++ [z]).length = x :: r := by simp
    rw [List.concat_eq_append] at *
    rw [e] at h
    rcases List.mem_append.mp hy with hy | hy
    · exact absurd (.tail _ hy) h
    · simp at hy; subst hy; simp

theorem time_iff (next : pool_step) (now : Nat) : time_of_going next = some now ↔
    (∃ line began, next = .fail line began now) ∨ ∃ line wake, next = .look line wake true now := by
  cases next with
  | fail line began n => simp [time_of_going]
  | look line wake gone n => cases gone <;> simp [time_of_going]
  | _ => simp [time_of_going]

end Admitted

/-! ## The properties -/

#property prop_some_worker_could_run_it_if_one_that_is_there_or_went_could by
  intro steps r
  simp [prop_some_worker_could_run_it_if_one_that_is_there_or_went_could, could_eq]

#property prop_an_action_that_some_worker_could_run_is_let_in by
  intro steps c wanted
  cases h : Platform.is_no_request (request_if_it_comes steps wanted)
  rotate_left
  · simp [prop_an_action_that_some_worker_could_run_is_let_in, CStyle.CCond.isTrue, h]
  obtain ⟨request, names, h1, h2⟩ := request_of_coming h
  have f0 : Platform.request_in (request_if_it_comes steps wanted) = request := by rw [h1]; rfl
  cases h3 : some_worker_could_run steps request
  · simp [prop_an_action_that_some_worker_could_run_is_let_in, CStyle.CCond.isTrue, f0, h3]
  by_cases h4 : lines_that_wait steps < most_lines_that_wait
  · have : is_let_in steps c wanted = true := let_in (admit_could h2 h3 h4)
    simp [prop_an_action_that_some_worker_could_run_is_let_in, CStyle.CCond.isTrue, this]
  · have := Nat.le_of_not_lt h4
    simp [prop_an_action_that_some_worker_could_run_is_let_in, CStyle.CCond.isTrue, this]

#property prop_an_action_is_let_in_if_a_line_waits_for_the_same by
  intro steps c wanted
  cases h : Platform.is_no_request (request_if_it_comes steps wanted)
  rotate_left
  · simp [prop_an_action_is_let_in_if_a_line_waits_for_the_same, CStyle.CCond.isTrue, h]
  obtain ⟨request, names, h1, h2⟩ := request_of_coming h
  have f0 : Platform.request_in (request_if_it_comes steps wanted) = request := by rw [h1]; rfl
  cases h3 : some_worker_could_run steps request
  · simp [prop_an_action_is_let_in_if_a_line_waits_for_the_same, CStyle.CCond.isTrue, f0, h3]
  cases h4 : is_waited_for_already steps request (claim_of_wanted wanted)
  · simp [prop_an_action_is_let_in_if_a_line_waits_for_the_same, CStyle.CCond.isTrue, f0, h4]
  · have := let_in (c := c) (admit_to_line h2 h3 ((waited_for_iff _ _ _).mp h4))
    simp [prop_an_action_is_let_in_if_a_line_waits_for_the_same, CStyle.CCond.isTrue, this]

#property prop_an_action_is_told_if_too_many_lines_wait by
  intro steps c wanted left
  cases h : Platform.is_no_request (request_if_it_comes steps wanted)
  rotate_left
  · simp [prop_an_action_is_told_if_too_many_lines_wait, CStyle.CCond.isTrue, h]
  obtain ⟨request, names, h1, h2⟩ := request_of_coming h
  have f0 : Platform.request_in (request_if_it_comes steps wanted) = request := by rw [h1]; rfl
  cases h3 : some_worker_could_run steps request
  · simp [prop_an_action_is_told_if_too_many_lines_wait, CStyle.CCond.isTrue, f0, h3]
  cases h4 : is_waited_for_already steps request (claim_of_wanted wanted)
  rotate_left
  · simp [prop_an_action_is_told_if_too_many_lines_wait, CStyle.CCond.isTrue, f0, h4]
  by_cases h5 : lines_that_wait steps < most_lines_that_wait
  · simp [prop_an_action_is_told_if_too_many_lines_wait, CStyle.CCond.isTrue, h5]
  have h6 : (Pool.Steps.after steps).state.admit wanted = .error tooManyDifferent := by
    refine admit_too_many h2 h3 (fun hl => ?_) (Nat.le_of_not_lt h5)
    rw [(waited_for_iff _ _ _).mpr hl] at h4; cases h4
  have : is_all_that_is_answered steps c wanted left answer_if_too_many_wait = true :=
    beq_iff_eq.mpr (refused_stays_out steps c wanted left h6).2
  simp [prop_an_action_is_told_if_too_many_lines_wait, CStyle.CCond.isTrue, this]

#property prop_an_action_is_told_if_no_worker_is_there by
  intro steps c wanted left
  cases h : Platform.is_no_request (request_if_it_comes steps wanted)
  rotate_left
  · simp [prop_an_action_is_told_if_no_worker_is_there, CStyle.CCond.isTrue, h]
  obtain ⟨request, names, -, h2⟩ := request_of_coming h
  cases h3 : has_no_worker steps
  · simp [prop_an_action_is_told_if_no_worker_is_there, CStyle.CCond.isTrue, h3]
  · have h4 : (Pool.Steps.after steps).state.queue.workers = [] ∧ (Pool.Steps.after steps).state.went = [] := by
      simpa [has_no_worker, state_after] using h3
    have : is_all_that_is_answered steps c wanted left answer_without_any_worker = true :=
      beq_iff_eq.mpr (refused_stays_out steps c wanted left (admit_without_workers h2 h4.1 h4.2)).2
    simp [prop_an_action_is_told_if_no_worker_is_there, CStyle.CCond.isTrue, this]

#property prop_an_action_is_told_if_no_worker_could_run_it by
  intro steps c wanted left
  cases h : Platform.is_no_request (request_if_it_comes steps wanted)
  rotate_left
  · simp [prop_an_action_is_told_if_no_worker_could_run_it, CStyle.CCond.isTrue, h]
  obtain ⟨request, names, h1, h2⟩ := request_of_coming h
  have f0 : Platform.request_in (request_if_it_comes steps wanted) = request := by rw [h1]; rfl
  cases h3 : some_worker_could_run steps request
  rotate_left
  · simp [prop_an_action_is_told_if_no_worker_could_run_it, CStyle.CCond.isTrue, f0, h3]
  cases h4 : has_no_worker steps
  rotate_left
  · simp [prop_an_action_is_told_if_no_worker_could_run_it, CStyle.CCond.isTrue, h4]
  · have h5 : (Pool.Steps.after steps).state.admit wanted = .error fitsNowhere := by
      refine (admit_hopeless h2 h3).resolve_left fun e => ?_
      rcases admit_error e with ⟨e', h5, -⟩ | ⟨_, _, _, ⟨-, h5, h6⟩ | ⟨h5, -⟩ | ⟨h5, -⟩⟩
      · cases h2.symm.trans h5
      · simp [has_no_worker, state_after, h5, h6] at h4
      · exact absurd h5 (by decide)
      · exact absurd h5 (by decide)
    have : is_all_that_is_answered steps c wanted left answer_if_none_could_run_it = true :=
      beq_iff_eq.mpr (refused_stays_out steps c wanted left h5).2
    simp [prop_an_action_is_told_if_no_worker_could_run_it, CStyle.CCond.isTrue, this]

#property prop_an_action_that_waits_could_run by
  intro steps a
  cases h : waits steps a
  · simp [prop_an_action_that_waits_could_run, CStyle.CCond.isTrue, h]
  · obtain ⟨job, hj, n, hn⟩ := (waits_iff _ _).mp h
    have : some_worker_could_run steps (request_of steps a) = true := by
      rw [request_of, what_is_of, state_after, hj]; exact runnable steps a job hj (by simp [hn])
    simp [prop_an_action_that_waits_could_run, CStyle.CCond.isTrue, this]

#property prop_nothing_is_remembered_at_first by
  decide

#property prop_a_worker_that_goes_is_remembered by
  intro steps next w
  cases h : is_there steps w
  · simp [prop_a_worker_that_goes_is_remembered, CStyle.CCond.isTrue, h]
  cases h1 : is_there (and_then_step steps next) w
  rotate_left
  · simp [prop_a_worker_that_goes_is_remembered, CStyle.CCond.isTrue, h1]
  obtain ⟨m, hm⟩ := (is_there_iff _ _).mp h
  have hn : (Pool.Steps.after (steps ++ [next])).state.members[w]? = none := by
    rw [← Bool.not_eq_true, is_there_iff] at h1
    exact Option.eq_none_iff_forall_ne_some.mpr fun m e => h1 ⟨m, e⟩
  have : is_last_that_went (and_then_step steps next) (shape_of_worker steps w) (time_of_going next) = true := by
    obtain ⟨v, hv, hid, now, h2, h3⟩ := lost_remembered steps next hm hn
    have f1 : time_of_going next = some now := (time_iff _ _).mpr h3
    have f2 : shape_of_worker steps w = some v.shape := by
      rw [shape_of_worker, queue_of, state_after]
      cases hf : (Pool.Steps.after steps).state.queue.workers.find? (·.id == w) with
      | none => exact absurd (List.find?_eq_none.mp hf v hv) (by simp [hid])
      | some u =>
        have hu : u.id = w := by simpa using List.find?_some hf
        rw [Schedule.unique_id (workers_once steps) (List.mem_of_find?_eq_some hf) hv (hu.trans hid.symm)]; rfl
    have f3 : remembered (and_then_step steps next) = (v.shape, now) :: (remembered steps).take 999 := h2
    simp only [is_last_that_went, f1, f2, f3, beq_self_eq_true]
  simp [prop_a_worker_that_goes_is_remembered, CStyle.CCond.isTrue, this]

#property prop_workers_that_went_stay_in_order by
  intro steps next
  have : are_among_in_order (remembered (and_then_step steps next)) (remembered steps) = true ∨
      are_among_in_order (without_the_last (remembered (and_then_step steps next))) (remembered steps) = true := by
    simp only [are_among_in_order, List.isSublist_iff_sublist]
    by_cases he : ∃ now grace, next = .expire now grace
    · obtain ⟨now, grace, rfl⟩ := he
      exact .inl (remembered_expire steps now grace ▸ List.filter_sublist)
    · rcases remembered_next steps next fun now grace e => he ⟨now, grace, e⟩ with h | ⟨x, h⟩
      · exact .inl (h ▸ List.Sublist.refl _)
      · refine .inr ?_
        rw [h, without_the_last, show maxGone = 999 + 1 from rfl, List.take_succ_cons, List.tail_cons]
        exact List.take_sublist _ _
  rcases this with h | h <;> simp [prop_workers_that_went_stay_in_order, CStyle.CCond.isTrue, h]

#property prop_only_workers_that_went_are_remembered by
  intro steps next shape time
  cases h : remembers (and_then_step steps next) shape time
  · simp [prop_only_workers_that_went_are_remembered, CStyle.CCond.isTrue, h]
  cases h1 : remembers steps shape time
  rotate_left
  · simp [prop_only_workers_that_went_are_remembered, CStyle.CCond.isTrue, h1]
  · have h1 : (shape, time) ∉ (Pool.Steps.after steps).state.went := by
      rw [← List.contains_iff_mem]; exact fun e => Bool.noConfusion (h1.symm.trans e)
    obtain ⟨k, m, w, hm, hn, hw, rfl, e, ht⟩ := (remembered_went steps next (List.contains_iff_mem.mp h)).resolve_left h1
    have : one_goes_with steps next shape time = true := by
      refine (Bool.and_eq_true _ _).mpr ⟨beq_iff_eq.mpr ((time_iff _ _).mpr ht), List.any_eq_true.mpr ⟨w, hw, ?_⟩⟩
      have f1 : is_there steps w.id = true := (is_there_iff _ _).mpr ⟨m, hm⟩
      have f2 : is_there (and_then_step steps next) w.id = false := by
        rw [← Bool.not_eq_true, is_there_iff]; rintro ⟨_, h⟩; cases hn.symm.trans h
      simp [f1, f2, show w.shape = shape from e.symm]
    simp [prop_only_workers_that_went_are_remembered, CStyle.CCond.isTrue, this]

#property prop_a_worker_stays_remembered_until_its_time_is_over by
  intro steps next shape time
  cases h : remembers steps shape time
  · simp [prop_a_worker_stays_remembered_until_its_time_is_over, CStyle.CCond.isTrue, h]
  cases h1 : remembers (and_then_step steps next) shape time
  rotate_left
  · simp [prop_a_worker_stays_remembered_until_its_time_is_over, CStyle.CCond.isTrue, h1]
  have h := List.contains_iff_mem.mp h
  have h1 : (shape, time) ∉ remembered (and_then_step steps next) := by
    rw [← List.contains_iff_mem]; exact fun e => Bool.noConfusion (h1.symm.trans e)
  by_cases he : ∃ now grace, next = .expire now grace
  · obtain ⟨now, grace, rfl⟩ := he
    rw [remembered_expire, List.mem_filter] at h1
    have : has_its_time_over (.expire now grace) time = true := decide_eq_true (Nat.le_of_not_lt fun e => h1 ⟨h, decide_eq_true e⟩)
    simp [prop_a_worker_stays_remembered_until_its_time_is_over, CStyle.CCond.isTrue, this]
  · rcases remembered_next steps next fun now grace e => he ⟨now, grace, e⟩ with h2 | ⟨x, h2⟩
    · exact absurd (h2 ▸ h) h1
    · obtain ⟨h3, h4⟩ := first_goes (few_remembered steps) h (h2 ▸ h1)
      have f1 : remembers_as_many_as_may_be steps = true := decide_eq_true h3
      have f2 : is_first_that_went steps shape time = true := beq_iff_eq.mpr h4
      simp [prop_a_worker_stays_remembered_until_its_time_is_over, CStyle.CCond.isTrue, f1, f2]

#property prop_a_thousand_workers_that_went_are_remembered by
  decide

#property prop_workers_are_forgotten_when_their_time_is_over by
  intro steps now grace shape time
  have : remembers (and_then_step steps (looking_at_the_time now grace)) shape time =
      (remembers steps shape time && !is_over time now grace) := by
    rw [Bool.eq_iff_iff, Bool.and_eq_true, Bool.not_eq_true', remembers, remembers, looking_at_the_time, remembered_expire,
      List.contains_iff_mem, List.contains_iff_mem, List.mem_filter]
    simp [is_over]
  simp [prop_workers_are_forgotten_when_their_time_is_over, this]

#property prop_an_action_gives_up_if_no_worker_is_left by
  intro steps now grace a
  cases h : is_unanswered steps a
  · simp [prop_an_action_gives_up_if_no_worker_is_left, CStyle.CCond.isTrue, h]
  obtain ⟨job, hj⟩ : ∃ job, (Pool.Steps.after steps).state.jobs[a]? = some job := Option.isSome_iff_exists.mp h
  have h1 := (expired steps now grace).2.1 a job hj
  have hr : request_of steps a = job.request := by rw [request_of, what_is_of, state_after, hj]; rfl
  have hw : waits steps a = true ↔ job.number ≠ none := by
    rw [waits, what_is_of, state_after, hj]; simp [Option.isSome_iff_ne_none]
  have : is_unanswered (and_then_step steps (looking_at_the_time now grace)) a =
      (!waits steps a || some_worker_could_run (and_then_step steps (looking_at_the_time now grace)) (request_of steps a)) := by
    have h2 : is_unanswered (and_then_step steps (looking_at_the_time now grace)) a = false ↔
        job.number ≠ none ∧ some_worker_could_run (and_then_step steps (looking_at_the_time now grace)) job.request = false :=
      (Option.isSome_eq_false_iff.trans Option.isNone_iff_eq_none).trans h1
    rw [← hw] at h2
    rw [hr]
    generalize is_unanswered (and_then_step steps (looking_at_the_time now grace)) a = x at *
    generalize some_worker_could_run (and_then_step steps (looking_at_the_time now grace)) job.request = y at *
    generalize waits steps a = z at *
    cases x <;> cases y <;> cases z <;> simp_all
  simp [prop_an_action_gives_up_if_no_worker_is_left, CStyle.CCond.isTrue, this]

#property prop_who_gives_up_is_told_that_no_worker_is_left by
  intro steps now grace a c p
  have : was_answered_with (and_then_step steps (looking_at_the_time now grace)) a c p = (was_answered_with steps a c p ||
      ((is_for steps a c && !is_unanswered (and_then_step steps (looking_at_the_time now grace)) a) && p == answer_if_none_is_left)) := by
    rw [Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, Bool.and_eq_true, was_answered_with, what_was_answered, List.contains_iff_mem, is_for_iff, beq_iff_eq,
      Bool.not_eq_true', is_unanswered, what_is_of, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none]
    refine ((expired steps now grace).2.2.2 (a, c, p)).trans (or_congr Iff.rfl ?_)
    exact ⟨fun ⟨h1, job, h2, h3, h4⟩ => ⟨⟨⟨job, h2, h3⟩, h4⟩, h1⟩, fun ⟨⟨⟨job, h2, h3⟩, h4⟩, h1⟩ => ⟨h1, job, h2, h3, h4⟩⟩
  simp [prop_who_gives_up_is_told_that_no_worker_is_left, this]
