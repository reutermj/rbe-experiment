module

public import spec.claims.Queued
import all spec.claims.Queued
import all spec.claims.Platform
import all spec.claims.Schedule
import all spec.claims.Schedule.History
import all impl.Schedule
public import impl.proofs.Pool

/-! Proves the properties of `spec.claims.Queued`, from what `impl.proofs.Pool` says of steps with callers and wakers of any type. The build
checks these proofs: review the properties. -/

open CStyle.Ext.Api Queued Pool.Steps

public section

namespace Queued

/-! ## What the functions of the properties say, in the words of `impl.proofs.Pool` -/

theorem has_iff (s : pool_steps) (w : Nat) (p : Place) (a : Work) : has s w p a = true ↔ (Pool.Steps.after s).state.Has w p a := by
  cases p with
  | line line =>
    show ((Pool.Steps.after s).state.lines[line]?.any fun l => l.worker == w && l.work == some a) = true ↔
      ∃ l, (Pool.Steps.after s).state.lines[line]? = some l ∧ l.worker = w ∧ l.work = some a
    rw [Option.any_eq_true]
    exact exists_congr fun l => and_congr_right fun _ => by rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq]
  | inbox =>
    show ((Pool.Steps.after s).state.members[w]?.any (·.inbox.contains a)) = true ↔
      ∃ m, (Pool.Steps.after s).state.members[w]? = some m ∧ a ∈ m.inbox
    rw [Option.any_eq_true]
    exact exists_congr fun m => and_congr_right fun _ => List.contains_iff_mem

theorem is_there_iff (s : pool_steps) (w : Nat) : is_there s w = true ↔ ∃ m, (Pool.Steps.after s).state.members[w]? = some m := by
  rw [is_there, Std.TreeMap.contains_eq_isSome_getElem?, Option.isSome_iff_exists]; rfl

theorem waits_with_number_iff (s : pool_steps) (a n : Nat) : waits_with_number s a n = true ↔
    ∃ job, (Pool.Steps.after s).state.jobs[a]? = some job ∧ job.number = some n := by
  simp [waits_with_number, what_is_of, state_after, Option.any_eq_true]

theorem waits_iff (s : pool_steps) (a : Nat) : waits s a = true ↔
    ∃ job, (Pool.Steps.after s).state.jobs[a]? = some job ∧ ∃ n, job.number = some n := by
  simp [waits, what_is_of, state_after, Option.any_eq_true, Option.isSome_iff_exists]

theorem some_action_iff (s : pool_steps) (n : Nat) (r : device_request) : some_action_waits_with s n r = true ↔
    ∃ (id : Nat) (job : Job Nat), (Pool.Steps.after s).state.jobs[id]? = some job ∧ job.number = some n ∧ job.request = r := by
  simp [some_action_waits_with, state_after, List.any_eq_true, Std.TreeMap.mem_toList_iff_getElem?_eq_some]

theorem after_next (s : pool_steps) (next : pool_step) : (Pool.Steps.after (and_then_step s next)).queued =
    (Pool.Steps.after s).queued ++ next.queued (Pool.Steps.after s).state := by
  rw [and_then_step, after_step]; rfl

theorem made_iff {α : Type} [BEq α] [LawfulBEq α] {made : Except String (α × Platform.Names)} {a : α} {names : Platform.Names}
    (h : made = .ok (a, names)) : is_made_without_new_names made a names = true := by
  rw [h]; simp [is_made_without_new_names]

end Queued

#property prop_the_queue_is_that_after_what_happened_to_it by
  intro steps
  have h : queue_of steps = queue_after (happened_to_queue steps) := (the_queue steps).2.1
  simp [prop_the_queue_is_that_after_what_happened_to_it, h, is_same_queue]

#property prop_what_happened_to_the_queue_stays by
  intro steps next
  have : goes_on_from (happened_to_queue (and_then_step steps next)) (happened_to_queue steps) = true := by
    rw [happened_to_queue, happened_to_queue, after_next]; simp [goes_on_from]
  simp [prop_what_happened_to_the_queue_stays, this]

#property prop_what_can_start_does_in_each_step by
  intro steps
  obtain ⟨before, h⟩ := (the_queue steps).1
  have : ends_with_start (happened_to_queue steps) = true := by
    rw [happened_to_queue, h]; simp [ends_with_start, Schedule.is_starting]
  simp [prop_what_can_start_does_in_each_step, this]

#property prop_the_queue_has_the_actions_that_wait by
  intro steps n r
  have : Schedule.waits_for (happened_to_queue steps) n r = some_action_waits_with steps n r := by
    rw [Bool.eq_iff_iff, some_action_iff, ← (the_queue steps).2.2.1 n r]
    simp [Schedule.waits_for, Schedule.History.waits, happened_to_queue]
  simp [prop_the_queue_has_the_actions_that_wait, this]

#property prop_the_queue_has_the_workers_that_are_there by
  intro steps w
  have : is_in_queue (happened_to_queue steps) w = is_there steps w := by
    rw [Bool.eq_iff_iff, is_there_iff, ← (the_queue steps).2.2.2.1 w]
    simp [is_in_queue, happened_to_queue]
  simp [prop_the_queue_has_the_workers_that_are_there, this]

#property prop_what_runs_in_the_queue_is_at_its_worker by
  intro steps start
  cases h : Schedule.runs_as (happened_to_queue steps) start
  · simp [prop_what_runs_in_the_queue_is_at_its_worker, CStyle.CCond.isTrue, h]
  · obtain ⟨p, a, ha, rfl⟩ := (the_queue steps).2.2.2.2.1 start (by simpa [Schedule.runs_as, happened_to_queue] using h)
    have : is_had_from steps a.start = true := by
      rw [is_had_from, Bool.or_eq_true]
      cases p with
      | line line =>
        obtain ⟨l, hl, hw, e⟩ := ha
        exact .inl (List.any_eq_true.mpr ⟨(line, l), Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hl, by simp [hw, e]⟩)
      | inbox =>
        obtain ⟨m, hm, e⟩ := ha
        exact .inr (by rw [state_after, hm]; exact List.any_eq_true.mpr ⟨a, e, by simp⟩)
    simp [prop_what_runs_in_the_queue_is_at_its_worker, CStyle.CCond.isTrue, this]

#property prop_what_a_worker_has_did_start by
  intro steps w p a
  cases h : has steps w p a
  · simp [prop_what_a_worker_has_did_start, CStyle.CCond.isTrue, h]
  · obtain ⟨h1, -⟩ := (the_queue steps).2.2.2.2.2 w p a ((has_iff _ _ _ _).mp h)
    have h1 : Schedule.has_started_as (happened_to_queue steps) a.start = true := by
      simpa [Schedule.has_started_as, happened_to_queue] using h1
    simp [prop_what_a_worker_has_did_start, CStyle.CCond.isTrue, start_of, h1]

#property prop_what_a_worker_has_started_there by
  intro steps w p a
  cases h : has steps w p a
  · simp [prop_what_a_worker_has_started_there, CStyle.CCond.isTrue, h]
  · obtain ⟨-, h2, -⟩ := (the_queue steps).2.2.2.2.2 w p a ((has_iff _ _ _ _).mp h)
    simp [prop_what_a_worker_has_started_there, CStyle.CCond.isTrue, start_of, Schedule.number_of, Schedule.its_worker, h2]

#property prop_what_a_worker_has_runs_while_the_worker_is_there by
  intro steps w p a
  cases h : has steps w p a
  · simp [prop_what_a_worker_has_runs_while_the_worker_is_there, CStyle.CCond.isTrue, h]
  cases hw : is_there steps w
  · simp [prop_what_a_worker_has_runs_while_the_worker_is_there, CStyle.CCond.isTrue, hw]
  · have h1 := ((the_queue steps).2.2.2.2.2 w p a ((has_iff _ _ _ _).mp h)).2.2 ((is_there_iff _ _).mp hw)
    have h1 : Schedule.runs_as (happened_to_queue steps) a.start = true := by
      simpa [Schedule.runs_as, happened_to_queue] using h1
    simp [prop_what_a_worker_has_runs_while_the_worker_is_there, CStyle.CCond.isTrue, start_of, h1]

#property prop_no_two_actions_of_a_worker_share_a_device by
  intro steps w p a q b d
  cases hw : is_there steps w
  · simp [prop_no_two_actions_of_a_worker_share_a_device, CStyle.CCond.isTrue, hw]
  cases ha : has steps w p a
  · simp [prop_no_two_actions_of_a_worker_share_a_device, CStyle.CCond.isTrue, ha]
  cases hb : has steps w q b
  · simp [prop_no_two_actions_of_a_worker_share_a_device, CStyle.CCond.isTrue, hb]
  cases hd : Schedule.is_device_of (Schedule.its_worker (start_of a)) d
  · simp [prop_no_two_actions_of_a_worker_share_a_device, CStyle.CCond.isTrue, hd]
  cases h1 : Schedule.is_given (start_of a) d
  · simp [prop_no_two_actions_of_a_worker_share_a_device, CStyle.CCond.isTrue, h1]
  cases h2 : Schedule.is_given (start_of b) d
  · simp [prop_no_two_actions_of_a_worker_share_a_device, CStyle.CCond.isTrue, h2]
  · have here : ∃ v ∈ (Pool.Steps.after steps).state.queue.workers, v.id = w := by
      have := ((the_queue steps).2.2.2.1 w).mpr ((is_there_iff _ _).mp hw)
      rwa [← (the_queue steps).2.1] at this
    obtain ⟨rfl, rfl⟩ := devices_apart steps here ((has_iff _ _ _ _).mp ha) ((has_iff _ _ _ _).mp hb) (d := d.toNat)
      (by simpa [Schedule.is_device_of, Schedule.its_worker, start_of, UInt32.lt_iff_toNat_lt] using hd)
      (by simpa [Schedule.is_given, start_of] using h1) (by simpa [Schedule.is_given, start_of] using h2)
    simp [prop_no_two_actions_of_a_worker_share_a_device, CStyle.CCond.isTrue, is_same_place, is_same_at_worker]

#property prop_an_action_keeps_its_place_while_it_waits by
  intro steps next a n
  cases h1 : waits_with_number steps a n
  · simp [prop_an_action_keeps_its_place_while_it_waits, CStyle.CCond.isTrue, h1]
  cases h2 : waits (and_then_step steps next) a
  · simp [prop_an_action_keeps_its_place_while_it_waits, CStyle.CCond.isTrue, h2]
  · obtain ⟨job, hj, hn⟩ := (waits_with_number_iff _ _ _).mp h1
    obtain ⟨job', hj', m, hm⟩ := (waits_iff _ _).mp h2
    have := (waits_with_number_iff _ _ _).mpr ⟨job', hj', (numbers_stay steps next hj hn hj').resolve_right (by simp [hm])⟩
    simp [prop_an_action_keeps_its_place_while_it_waits, CStyle.CCond.isTrue, this]

#property prop_the_queue_has_the_key_that_an_action_said by
  intro steps a
  cases h : waits steps a
  · simp [prop_the_queue_has_the_key_that_an_action_said, CStyle.CCond.isTrue, h]
  · obtain ⟨job, hj, n, hn⟩ := (waits_iff _ _).mp h
    have : key_in_queue steps a = key_wanted steps a := by
      simp [key_in_queue, key_wanted, what_is_of, state_after, queue_of, hj, hn, keys_mean steps a job hj n hn]
    simp [prop_the_queue_has_the_key_that_an_action_said, CStyle.CCond.isTrue, this]

#property prop_an_action_waits_in_a_line_with_its_claim by
  intro steps a
  cases h : waits steps a
  · simp [prop_an_action_waits_in_a_line_with_its_claim, CStyle.CCond.isTrue, h]
  · obtain ⟨job, hj, n, hn⟩ := (waits_iff _ _).mp h
    obtain ⟨l, hl, hw, hc⟩ := claims_mean steps a job hj n hn
    have : is_in_line_with_claim steps a (exclusive_key_wanted steps a) = true := by
      simp only [is_in_line_with_claim, exclusive_key_wanted, what_is_of, state_after, queue_of, hj, hn, Option.bind_some, Option.any_some]
      exact List.any_eq_true.mpr ⟨l, hl, by simp [hw, hc]⟩
    simp [prop_an_action_waits_in_a_line_with_its_claim, CStyle.CCond.isTrue, this]

#property prop_an_action_starts_with_the_key_that_it_said by
  intro steps w p a k
  cases h : has steps w p a
  · simp [prop_an_action_starts_with_the_key_that_it_said, CStyle.CCond.isTrue, h]
  · have h := (has_iff _ _ _ _).mp h
    obtain ⟨-, -, -, job, hj, -⟩ := one_place steps h h rfl
    have : Schedule.came_with_key (happened_to_queue steps) (Schedule.its_action (start_of a)) k =
        is_key (key_wanted steps (id_of a)) k := by
      rw [key_wanted, what_is_of, state_after, id_of, hj, Bool.eq_iff_iff]
      exact List.contains_iff_mem.trans (((starts_mean steps h hj).1 k).trans beq_iff_eq.symm)
    simp [prop_an_action_starts_with_the_key_that_it_said, CStyle.CCond.isTrue, this]

#property prop_an_action_starts_with_its_claim by
  intro steps w p a
  cases h : has steps w p a
  · simp [prop_an_action_starts_with_its_claim, CStyle.CCond.isTrue, h]
  · have h := (has_iff _ _ _ _).mp h
    obtain ⟨-, -, -, job, hj, -⟩ := one_place steps h h rfl
    have : claim_of (start_of a) = exclusive_key_wanted steps (id_of a) := by
      rw [exclusive_key_wanted, what_is_of, state_after, id_of, hj]
      exact (starts_mean steps h hj).2
    simp [prop_an_action_starts_with_its_claim, CStyle.CCond.isTrue, this]

#property prop_the_request_of_an_action_is_what_it_asked_for by
  intro steps a
  cases h : is_unanswered steps a
  · simp [prop_the_request_of_an_action_is_what_it_asked_for, CStyle.CCond.isTrue, h]
  · obtain ⟨job, hj⟩ := Option.isSome_iff_exists.mp h
    have : has_request_of_what_it_asked steps a = true := by
      rw [has_request_of_what_it_asked, hj]
      exact made_iff ((names_mean steps).1 a job hj)
    simp [prop_the_request_of_an_action_is_what_it_asked_for, CStyle.CCond.isTrue, this]

#property prop_an_action_starts_with_its_request by
  intro steps w p a
  cases h : has steps w p a
  · simp [prop_an_action_starts_with_its_request, CStyle.CCond.isTrue, h]
  · have h := (has_iff _ _ _ _).mp h
    obtain ⟨-, -, -, job, hj, -⟩ := one_place steps h h rfl
    have : has_request steps (id_of a) (Schedule.its_request (start_of a)) = true := by
      simp [has_request, what_is_of, state_after, id_of, hj, Schedule.its_request, start_of, (names_mean steps).2.1 w p a job h hj]
    simp [prop_an_action_starts_with_its_request, CStyle.CCond.isTrue, this]

#property prop_a_worker_in_the_queue_has_what_it_said by
  intro steps w
  cases h : Schedule.is_worker (happened_to_queue steps) w
  · simp [prop_a_worker_in_the_queue_has_what_it_said, CStyle.CCond.isTrue, h]
  · have hw : w ∈ (Pool.Steps.after steps).state.queue.workers := by
      rw [(the_queue steps).2.1]; simpa [Schedule.is_worker, happened_to_queue] using h
    obtain ⟨items, h1, h2⟩ := (names_mean steps).2.2.1 w hw
    have : is_shape_of_joined steps (Schedule.number_of w) (Schedule.shape_of w) = true :=
      List.any_eq_true.mpr ⟨(w.id, items), h1, (Bool.and_eq_true _ _).mpr ⟨beq_self_eq_true _, made_iff h2⟩⟩
    simp [prop_a_worker_in_the_queue_has_what_it_said, CStyle.CCond.isTrue, this]

#property prop_a_worker_that_went_is_remembered_with_what_it_said by
  intro steps shape
  cases h : is_remembered steps shape
  · simp [prop_a_worker_that_went_is_remembered_with_what_it_said, CStyle.CCond.isTrue, h]
  · obtain ⟨x, hx, e⟩ := List.any_eq_true.mp h
    obtain rfl : x.1 = shape := by simpa using e
    obtain ⟨worker, items, h1, h2⟩ := (names_mean steps).2.2.2.1 x hx
    have : is_shape_of_any_joined steps x.1 = true := List.any_eq_true.mpr ⟨(worker, items), h1, made_iff h2⟩
    simp [prop_a_worker_that_went_is_remembered_with_what_it_said, CStyle.CCond.isTrue, this]

#property prop_no_two_names_have_one_number by
  intro steps a b n
  cases ha : Platform.is_number_of (names_known steps) a n
  · simp [prop_no_two_names_have_one_number, CStyle.CCond.isTrue, ha]
  cases hb : Platform.is_number_of (names_known steps) b n
  · simp [prop_no_two_names_have_one_number, CStyle.CCond.isTrue, hb]
  · obtain rfl := (names_mean steps).2.2.2.2.1 a b n (by simpa [Platform.is_number_of, names_known, state_after] using ha)
      (by simpa [Platform.is_number_of, names_known, state_after] using hb)
    simp [prop_no_two_names_have_one_number, CStyle.CCond.isTrue]

#property prop_no_name_has_the_number_of_a_whole_worker by
  intro steps a
  cases h : Platform.is_number_of (names_known steps) a WHOLE_WORKER
  · simp [prop_no_name_has_the_number_of_a_whole_worker, CStyle.CCond.isTrue, h]
  · exact absurd rfl ((names_mean steps).2.2.2.2.2 a WHOLE_WORKER (by simpa [Platform.is_number_of, names_known, state_after] using h))
