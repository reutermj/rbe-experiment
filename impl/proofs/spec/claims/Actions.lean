module

public import spec.claims.Actions
import all spec.claims.Actions
import all spec.claims.Queued
import all spec.claims.Platform
import all spec.claims.Schedule
import all spec.claims.Schedule.History
import all spec.claims.Progress.Rules
public import impl.proofs.Pool
import all impl.proofs.spec.claims.Schedule
public import impl.proofs.spec.claims.Queued

/-! Proves the properties of `spec.claims.Actions`, from what `impl.proofs.Pool` says of steps with callers and wakers of any type. The
build checks these proofs: review the properties. -/

open CStyle.Ext.Api Queued Actions Pool.Steps

public section

namespace Actions

/-! ## What the functions of the properties say, in the words of `impl.proofs.Pool` -/

theorem is_answered_iff (s : pool_steps) (a : Nat) : is_answered s a = true ↔ ∃ x ∈ (Pool.Steps.after s).answers, x.1 = a := by
  simp only [is_answered, what_was_answered, List.any_eq_true, beq_iff_eq]

theorem is_answered_to_iff (s : pool_steps) (a c : Nat) : is_answered_to s a c = true ↔ ∃ p, (a, c, p) ∈ (Pool.Steps.after s).answers := by
  simp only [is_answered_to, what_was_answered, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  exact ⟨fun ⟨⟨_, _, p⟩, h, e1, e2⟩ => ⟨p, by subst e1; subst e2; exact h⟩, fun ⟨p, h⟩ => ⟨_, h, rfl, rfl⟩⟩

theorem is_for_iff (s : pool_steps) (a c : Nat) :
    is_for s a c = true ↔ ∃ job, (Pool.Steps.after s).state.jobs[a]? = some job ∧ job.to = c := by
  simp only [is_for, what_is_of, state_after, Option.any_eq_true, beq_iff_eq]

theorem could_eq (s : pool_steps) (r : device_request) :
    some_worker_could_run s r = (Pool.Steps.after s).state.couldRun r := by
  rw [Bool.eq_iff_iff]
  refine Iff.trans ?_ (could_iff _ r).symm
  simp only [some_worker_could_run, Bool.and_eq_true, Bool.or_eq_true, queue_of, state_after, List.any_eq_true, Schedule.could_run]

theorem at_worker {s : pool_steps} {w : Nat} {p : Place} {a : Work} (h : (Pool.Steps.after s).state.Has w p a) :
    is_at_a_worker s a.job = true := by
  rw [is_at_a_worker, Bool.or_eq_true]
  cases p with
  | line line =>
    obtain ⟨l, hl, -, e⟩ := h
    exact .inl (List.any_eq_true.mpr ⟨(line, l), Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hl, by simp [e]⟩)
  | inbox =>
    obtain ⟨m, hm, e⟩ := h
    exact .inr (List.any_eq_true.mpr ⟨(w, m), Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hm,
      List.any_eq_true.mpr ⟨a, e, beq_self_eq_true _⟩⟩)

theorem waits_false {s : pool_steps} {a : Nat} {job : Job Nat} (hj : (Pool.Steps.after s).state.jobs[a]? = some job)
    (hn : job.number = none) : waits s a = false := by
  rw [waits, what_is_of, state_after, hj]; simp [hn]

/-- Why an answer is new, by the step that gives it, in the words that `is_refused_as_it_comes` and the others use. -/
theorem reasons (steps : pool_steps) (next : pool_step) (a c : Nat) (p : Execution.Performed)
    (h : (a, c, p) ∈ (Pool.Steps.after (steps ++ [next])).answers) (old : (a, c, p) ∉ (Pool.Steps.after steps).answers) :
    (p = abandoned ∧ a ∈ (Pool.Steps.after (steps ++ [next])).left) ∨
    (p = tooManyLost MAX_LOST_WORKERS.toNat ∧ (Pool.Steps.after (steps ++ [next])).failed.count a = MAX_LOST_WORKERS.toNat) ∨
    is_said_by_its_line steps next a p = true ∨ (is_refused_as_it_comes steps next a c p = true ∧ p.executed.message ≠ "") ∨
    (is_told_that_no_worker_is_left steps next a c p = true ∧ p = workersWent) := by
  refine ((why_answered steps next _ h).resolve_left old).imp_right <| .imp_right fun h => ?_
  have gone (line : Nat) (job : Job Nat) (hl : line_that_goes next = some line) (ht : is_look_at_the_time next = false)
      (hp : p = workersWent) (hj : (Pool.Steps.after steps).state.jobs[a]? = some job) (hc : job.to = c)
      (hn : (next.run (Pool.Steps.after steps).state).couldRun job.request = false)
      (hw : (Pool.Steps.after steps).state.WentWith line a) : is_told_that_no_worker_is_left steps next a c p = true := by
    have h1 : is_for steps a c = true := (is_for_iff _ _ _).mpr ⟨job, hj, hc⟩
    have h2 : some_worker_could_run (and_then_step steps next) (request_of steps a) = false := by
      rw [could_eq, request_of, what_is_of, state_after, hj]
      exact (next_could steps _ _).trans hn
    have h3 : is_at_worker_that_goes steps next a = true ∨ (remembers_as_many_as_may_be steps = true ∧ waits steps a = true) := by
      rcases hw with ⟨l, place, work, hl', hh, e⟩ | ⟨h6, x, hx, hn⟩
      · left
        rw [is_at_worker_that_goes, hl, Option.bind_some, state_after, hl']
        refine (Bool.or_eq_true _ _).mpr ?_
        cases place with
        | line n =>
          obtain ⟨k, hk, hw, hk'⟩ := hh
          exact .inl (List.any_eq_true.mpr ⟨(n, k), Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hk, by simp [hw, hk', e]⟩)
        | inbox =>
          obtain ⟨m, hm, hi⟩ := hh
          exact .inr ((Option.any_eq_true _ _).mpr ⟨m, hm, List.any_eq_true.mpr ⟨work, hi, beq_iff_eq.mpr e⟩⟩)
      · refine .inr ⟨decide_eq_true h6, (waits_iff _ _).mpr ⟨x, hx, ?_⟩⟩
        cases h : x.number with
        | none => exact absurd h hn
        | some n => exact ⟨n, rfl⟩
    have h4 : has_a_line_go next = true := by rw [has_a_line_go, hl]; rfl
    rcases h3 with h3 | ⟨h3, h5⟩
    · simp [is_told_that_no_worker_is_left, CStyle.CCond.isTrue, hp, answer_if_none_is_left, h1, h2, h3, h4, ht]
    · simp [is_told_that_no_worker_is_left, CStyle.CCond.isTrue, hp, answer_if_none_is_left, h1, h2, h3, h4, h5, ht]
  cases next with
  | arrive to wanted left =>
    obtain ⟨h1, rfl, rfl⟩ := h
    refine .inr (.inl ?_)
    have f1 : is_coming_of (.arrive c wanted left) c = true := beq_self_eq_true c
    have f2 : next_id steps = (Pool.Steps.after steps).state.nextJob := rfl
    rcases admit_error h1 with ⟨e, h2, rfl⟩ | ⟨request, names, h2, h3⟩
    · have g : request_that_comes steps (.arrive c wanted left) = .error e := h2
      refine ⟨?_, (named_error steps (Platform.takes_request wanted.asked) (Nat.div_le_self _ _) h2).1⟩
      simp [is_refused_as_it_comes, CStyle.CCond.isTrue, f1, f2, g, Platform.is_no_request, Except.toOption,
        is_told_why_no_request, refused]
    · have g : request_that_comes steps (.arrive c wanted left) = .ok (request, names) := h2
      rcases h3 with ⟨rfl, h3, h4⟩ | ⟨rfl, h3⟩ | ⟨rfl, h3⟩
      · have : has_no_worker steps = true := by simp [has_no_worker, state_after, h3, h4]
        refine ⟨?_, by decide⟩
        simp [is_refused_as_it_comes, CStyle.CCond.isTrue, f1, f2, g, Platform.is_no_request, Except.toOption,
          answer_without_any_worker, this]
      · have : some_worker_could_run steps request = false := (could_eq _ _).trans h3
        have n : (fitsNowhere == noWorkers) = false := by decide
        refine ⟨?_, by decide⟩
        simp [is_refused_as_it_comes, CStyle.CCond.isTrue, f1, f2, g, Platform.is_no_request, Platform.request_in, Except.toOption,
          answer_without_any_worker, answer_if_none_could_run_it, n, this]
      · have : most_lines_that_wait ≤ lines_that_wait steps := h3
        have n : (tooManyDifferent == noWorkers) = false := by decide
        have n' : (tooManyDifferent == fitsNowhere) = false := by decide
        refine ⟨?_, by decide⟩
        simp [is_refused_as_it_comes, CStyle.CCond.isTrue, f1, f2, g, Platform.is_no_request, Platform.request_in, Except.toOption,
          answer_without_any_worker, answer_if_none_could_run_it, answer_if_too_many_wait, n, n', this]
  | finish line performed =>
    obtain ⟨l, work, h1, h2, h3, rfl⟩ := h
    exact .inl (by simp [is_said_by_its_line, state_after, h1, h2, show work.job = a from h3.symm])
  | expire now grace =>
    obtain ⟨h1, job, h2, h3, h4, h5⟩ := h
    have f1 : is_for steps a c = true := (is_for_iff _ _ _).mpr ⟨job, h2, h3⟩
    have f2 : some_worker_could_run (and_then_step steps (.expire now grace)) (request_of steps a) = false := by
      rw [could_eq, request_of, what_is_of, state_after, show (Pool.Steps.after steps).state.jobs[a]? = _ from h2]
      exact (next_could steps _ _).trans ((expire_could _ _ _ _).trans h5)
    have f3 : waits steps a = true := (waits_iff _ _).mpr ⟨job, h2, Option.ne_none_iff_exists'.mp h4⟩
    have f4 : is_look_at_the_time (.expire now grace) = true := rfl
    obtain rfl : p = workersWent := h1
    exact .inr (.inr ⟨by
      simp [is_told_that_no_worker_is_left, CStyle.CCond.isTrue, answer_if_none_is_left, f1, f2, f3, f4], rfl⟩)
  | fail line began now =>
    obtain ⟨h1, job, h2, h3, h4, h5⟩ := h
    exact .inr (.inr ⟨gone line job rfl rfl h1 h2 h3 h4 h5, h1⟩)
  | look line wake isGone now =>
    obtain ⟨h1, rfl, job, h2, h3, h4, h5⟩ := h
    exact .inr (.inr ⟨gone line job rfl rfl h1 h2 h3 h4 h5, h1⟩)
  | _ => exact h.elim

end Actions

#property prop_an_action_that_comes_gets_its_number by
  intro steps c wanted left
  have : what_came (and_then_step steps (coming c wanted left)) = with_another (what_came steps) (id_given steps c wanted left) c wanted :=
    arrive_gives steps c wanted left
  simp [prop_an_action_that_comes_gets_its_number, this]

#property prop_no_two_actions_get_one_number by
  intro steps a
  have : times_came steps a ≤ 1 := Schedule.Means.countP_le_one (fun x : Nat × Nat × Platform.Wanted => x.1) (arrived_once steps) a
  simp [prop_no_two_actions_get_one_number, this]

#property prop_an_action_is_heard_to_wait_unless_it_is_answered by
  intro steps c wanted left
  have : hears_that_it_waits steps c wanted left =
      !is_answered (and_then_step steps (coming c wanted left)) (id_given steps c wanted left) := by
    have h := arrived_hears steps c wanted left
    rw [Bool.eq_iff_iff, Bool.not_eq_true', ← Bool.not_eq_true, is_answered_iff]
    exact (beq_iff_eq.trans h).trans ⟨fun h ⟨x, hx, e⟩ => h x hx e, fun h x hx e => h ⟨x, hx, e⟩⟩
  have none : hears_nothing steps c wanted left = !hears_that_it_waits steps c wanted left := by
    simp only [hears_nothing, hears_that_it_waits, State.arriveAndHear, Progress.onArrival]
    split <;> rfl
  cases h : is_answered (and_then_step steps (coming c wanted left)) (id_given steps c wanted left) <;>
    simp [prop_an_action_is_heard_to_wait_unless_it_is_answered, CStyle.CCond.isTrue, h, none, this]

#property prop_every_action_is_answered_or_waits_or_is_at_a_worker by
  intro steps a c wanted
  cases h : has_come steps a c wanted
  · simp [prop_every_action_is_answered_or_waits_or_is_at_a_worker, CStyle.CCond.isTrue, h]
  cases h1 : is_answered_to steps a c
  · obtain ⟨job, hj, e1, e2, h2⟩ := (none_lost steps (a, c, wanted) (by simpa [has_come, what_came] using h)).resolve_left
      fun h => by rw [(is_answered_to_iff _ _ _).mpr h] at h1; cases h1
    have f1 : is_for steps a c = true := (is_for_iff _ _ _).mpr ⟨job, hj, e1⟩
    have f2 : is_wanted_as steps a wanted = true := by
      rw [is_wanted_as, what_is_of, state_after, hj]; exact beq_iff_eq.mpr e2
    have f3 : waits steps a = true ∨ is_at_a_worker steps a = true := by
      rcases h2 with ⟨n, hn⟩ | ⟨w, p, x, hx, e⟩
      · exact .inl ((waits_iff _ _).mpr ⟨job, hj, n, hn⟩)
      · exact .inr ((show x.job = a from e) ▸ at_worker hx)
    rcases f3 with f3 | f3 <;>
      simp [prop_every_action_is_answered_or_waits_or_is_at_a_worker, CStyle.CCond.isTrue, f1, f2, f3]
  · simp [prop_every_action_is_answered_or_waits_or_is_at_a_worker, CStyle.CCond.isTrue, h1]

#property prop_an_action_at_a_worker_neither_waits_nor_is_answered by
  intro steps w p a
  cases h : has steps w p a
  · simp [prop_an_action_at_a_worker_neither_waits_nor_is_answered, CStyle.CCond.isTrue, h]
  · have h := (has_iff _ _ _ _).mp h
    obtain ⟨-, -, -, job, hj, hn⟩ := one_place steps h h rfl
    have h1 : is_unanswered steps (id_of a) = true := by
      rw [is_unanswered, what_is_of, state_after]; exact Option.isSome_iff_exists.mpr ⟨job, hj⟩
    have h2 : waits steps (id_of a) = false := waits_false hj hn
    simp [prop_an_action_at_a_worker_neither_waits_nor_is_answered, CStyle.CCond.isTrue, h1, h2]

#property prop_no_action_is_at_two_workers by
  intro steps w p a v q b
  cases h1 : has steps w p a
  · simp [prop_no_action_is_at_two_workers, CStyle.CCond.isTrue, h1]
  cases h2 : has steps v q b
  · simp [prop_no_action_is_at_two_workers, CStyle.CCond.isTrue, h2]
  by_cases h3 : id_of a = id_of b
  · obtain ⟨rfl, rfl, rfl, -⟩ := one_place steps ((has_iff _ _ _ _).mp h1) ((has_iff _ _ _ _).mp h2) h3
    simp [prop_no_action_is_at_two_workers, CStyle.CCond.isTrue, is_same_place, is_same_at_worker]
  · simp [prop_no_action_is_at_two_workers, CStyle.CCond.isTrue, h3]

#property prop_an_action_that_is_answered_is_forgotten by
  intro steps a
  cases h : is_answered steps a
  · simp [prop_an_action_that_is_answered_is_forgotten, CStyle.CCond.isTrue, h]
  · obtain ⟨x, hx, rfl⟩ := (is_answered_iff _ _).mp h
    have : is_unanswered steps x.1 = false :=
      Option.isSome_eq_false_iff.mpr (Option.isNone_iff_eq_none.mpr (answered_gone steps hx))
    simp [prop_an_action_that_is_answered_is_forgotten, CStyle.CCond.isTrue, this]

#property prop_no_action_is_answered_twice by
  intro steps a
  have : times_answered steps a ≤ 1 :=
    Schedule.Means.countP_le_one (fun x : Nat × Nat × Execution.Performed => x.1) (answered_once steps).1 a
  simp [prop_no_action_is_answered_twice, this]

#property prop_an_answer_goes_to_who_asked by
  intro steps a c
  cases h : is_answered_to steps a c
  · simp [prop_an_answer_goes_to_who_asked, CStyle.CCond.isTrue, h]
  · obtain ⟨p, hp⟩ := (is_answered_to_iff _ _ _).mp h
    obtain ⟨wanted, hw⟩ := (answered_once steps).2 _ hp
    have : was_asked_for_by steps a c = true := List.any_eq_true.mpr ⟨_, hw, by simp⟩
    simp [prop_an_answer_goes_to_who_asked, CStyle.CCond.isTrue, this]

#property prop_what_a_line_says_goes_to_who_asked by
  intro steps w line a c p
  cases h : has steps w (on_line line) a
  · simp [prop_what_a_line_says_goes_to_who_asked, CStyle.CCond.isTrue, h]
  cases h1 : is_for steps (id_of a) c
  · simp [prop_what_a_line_says_goes_to_who_asked, CStyle.CCond.isTrue, h1]
  · obtain ⟨l, hl, -, hw⟩ := (has_iff _ _ _ _).mp h
    obtain ⟨job, hj, e⟩ := finish_answers steps hl hw p
    obtain ⟨job', hj', rfl⟩ := (is_for_iff _ _ _).mp h1
    obtain rfl := Option.some.inj (hj.symm.trans hj')
    have : what_was_answered (and_then_step steps (finishing line p)) = with_answer (what_was_answered steps) (id_of a) job.to p := e
    simp [prop_what_a_line_says_goes_to_who_asked, CStyle.CCond.isTrue, this]

#property prop_no_action_takes_many_workers_with_it by
  intro steps a
  have : times_lost steps a ≤ most_times_lost := lost_few steps a
  simp [prop_no_action_takes_many_workers_with_it, this]

#property prop_an_action_that_nobody_wants_does_not_wait by
  intro steps a
  cases h : has_been_left steps a
  · simp [prop_an_action_that_nobody_wants_does_not_wait, CStyle.CCond.isTrue, h]
  · have : waits steps a = false := by
      rw [← Bool.not_eq_true, waits_iff]
      rintro ⟨job, hj, n, hn⟩
      rw [left_wait_not steps (by simpa [has_been_left] using h) hj] at hn; cases hn
    simp [prop_an_action_that_nobody_wants_does_not_wait, CStyle.CCond.isTrue, this]

#property prop_every_answer_has_a_reason by
  intro steps next a c p
  cases h : is_new_answer steps next a c p
  · simp [prop_every_answer_has_a_reason, CStyle.CCond.isTrue, h]
  · have h' := h
    simp only [is_new_answer, was_answered_with, what_was_answered, Bool.and_eq_true, Bool.not_eq_true', List.contains_iff_mem,
      ← Bool.not_eq_true] at h'
    rcases reasons steps next a c p h'.1 h'.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | h1 | ⟨h1, -⟩ | ⟨h1, -⟩
    · have h2 : has_been_left (and_then_step steps next) a = true := List.contains_iff_mem.mpr h2
      simp [prop_every_answer_has_a_reason, CStyle.CCond.isTrue, h1, h2, answer_to_nobody]
    · have h2 : times_lost (and_then_step steps next) a = most_times_lost := h2
      simp [prop_every_answer_has_a_reason, CStyle.CCond.isTrue, h1, h2, answer_after_too_many_lost]
    all_goals simp [prop_every_answer_has_a_reason, CStyle.CCond.isTrue, h1]

#property prop_an_answer_of_the_server_has_words by
  intro steps next a c p
  cases h : is_new_answer steps next a c p
  · simp [prop_an_answer_of_the_server_has_words, CStyle.CCond.isTrue, h]
  · have h' := h
    simp only [is_new_answer, was_answered_with, what_was_answered, Bool.and_eq_true, Bool.not_eq_true', List.contains_iff_mem,
      ← Bool.not_eq_true] at h'
    have : is_said_by_its_line steps next a p = true ∨ has_words p = true := by
      rcases reasons steps next a c p h'.1 h'.2 with ⟨rfl, -⟩ | ⟨rfl, -⟩ | h1 | ⟨-, h1⟩ | ⟨-, rfl⟩
      · exact .inr (by decide)
      · exact .inr (by simp [has_words, String.isEmpty_iff, tooManyLost, refused, toString])
      · exact .inl h1
      · exact .inr (by simpa [has_words, String.isEmpty_iff] using h1)
      · exact .inr (by decide)
    rcases this with h1 | h1 <;> simp [prop_an_answer_of_the_server_has_words, CStyle.CCond.isTrue, h1]
