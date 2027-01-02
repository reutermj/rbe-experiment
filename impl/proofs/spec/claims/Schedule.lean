module

public import spec.claims.Schedule
import all spec.claims.Schedule
import all spec.claims.Platform
import all impl.Schedule
import all spec.claims.Schedule.History
public import impl.proofs.Schedule
import all impl.proofs.Schedule

/-! Proves the properties of `spec.claims.Schedule`. The build checks these proofs: review the properties. -/

open CStyle.Ext.Api Schedule

public section

namespace Schedule.Means

/-! ## What the functions of the properties say, in the words of `impl.proofs.Schedule` -/

theorem waits_for_iff (h : queue_history) (a : Nat) (r : device_request) : waits_for h a r = true ↔ (after h).waits a r := by
  simp [waits_for, History.waits]

theorem waits_iff (h : queue_history) (a : Nat) : waits h a = true ↔ ∃ r, (after h).waits a r := by
  simp only [waits, History.waits, List.any_eq_true, List.contains_iff_mem]
  exact ⟨fun ⟨l, hl, ha⟩ => ⟨_, l, hl, ha, rfl⟩, fun ⟨_, l, hl, ha, _⟩ => ⟨l, hl, ha⟩⟩

theorem holds_iff (h : queue_history) (a : Nat) (k : Hold) : holds h a k = true ↔ (after h).holds a k := by
  simp [holds, History.holds]

theorem holds_some_iff (h : queue_history) (a : Nat) : holds_some h a = true ↔ ∃ k, (after h).holds a k := by
  simp only [holds_some, History.holds, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists]
  exact ⟨fun ⟨l, hl, e, k, hk⟩ => ⟨k, l, hl, e, hk⟩, fun ⟨k, l, hl, e, hk⟩ => ⟨l, hl, e, k, hk⟩⟩

theorem and_then_start (h : queue_history) : and_then h starting = h ++ [.start] := by simp [and_then, starting]

theorem is_worker_iff (h : queue_history) (w : Worker) : is_worker h w = true ↔ w ∈ (after h).queue.workers := by
  simp [is_worker]

theorem device_lt {shape : worker_shape} {d : UInt32} : d < shape.n_devices ↔ d.toNat < shape.n_devices.toNat :=
  UInt32.lt_iff_toNat_lt

/-- If no two of a list have one number, then each number is there once at most. -/
theorem countP_le_one {α β : Type} [DecidableEq β] (f : α → β) {l : List α} (h : l.Pairwise (f · ≠ f ·)) (b : β) :
    l.countP (f · == b) ≤ 1 := by
  induction h with
  | nil => simp
  | @cons x l hx _ ih =>
    rw [List.countP_cons]
    by_cases e : f x = b
    · have : l.countP (f · == b) = 0 := List.countP_eq_zero.mpr fun y hy => by simpa using fun e' => hx y hy (e.trans e'.symm)
      simp [e, this]
    · simpa [e] using ih

theorem older_holds_iff (h : queue_history) (a : Nat) (w : Worker) (gets : Array UInt32) :
    older_holds_one_of h a w gets = true ↔ ∃ older hold, older < a ∧ (after h).holds older hold ∧ hold.worker = w.id ∧
      ∃ d < w.shape.n_devices.toNat, gets[d]! ≠ 0 ∧ hold.gets[d]! ≠ 0 := by
  simp only [older_holds_one_of, has_one_of, History.holds, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, Option.any_eq_true,
    beq_iff_eq, List.mem_range, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨l, hl, hlt, k, hk, e, d, hd, g1, g2⟩
    exact ⟨l.first, k, hlt, ⟨l, hl, rfl, hk⟩, e, d, hd, g1, g2⟩
  · rintro ⟨_, k, hlt, ⟨l, hl, rfl, hk⟩, e, d, hd, g1, g2⟩
    exact ⟨l, hl, hlt, k, hk, e, d, hd, g1, g2⟩

theorem no_older_iff (h : queue_history) (a : Nat) : no_older_could_run h a = true ↔
    ∀ older request, older < a → (after h).waits older request → ∀ w ∈ (after h).queue.workers, couldRun w.shape request = false := by
  simp only [no_older_could_run, History.waits, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
  constructor
  · rintro H older request hlt ⟨l, hl, ho, rfl⟩ w hw
    exact (H l hl older ho).resolve_left (fun hn => hn hlt) w hw
  · intro H l hl o ho
    by_cases hlt : o < a
    · exact .inr fun w hw => H o l.request hlt ⟨l, hl, ho, rfl⟩ w hw
    · exact .inl hlt

/-- How many lines hold something for an older action that `p` takes is how many such holds there are. -/
theorem rivalsOf_eq (p : Hold → Bool) (lines : List Line) (a : Nat) :
    rivalsOf p lines a = (lines.filter fun l => l.first < a && l.hold.any p).length := by
  induction lines with
  | nil => simp [rivalsOf, holdsOf]
  | cons l lines ih =>
    rw [rivalsOf_cons, ih, List.filter_cons]
    by_cases h1 : l.first < a <;> by_cases h2 : l.hold.any p = true <;> simp [h1, h2]

theorem length_filter_ne {L : List Nat} (hp : L.Pairwise (· ≠ ·)) (a : Nat) : L.length ≤ (L.filter (· != a)).length + 1 := by
  induction hp with
  | nil => simp
  | @cons x L hx _ ih =>
    by_cases e : x = a
    · subst e
      have : L.filter (· != x) = L := List.filter_eq_self.mpr fun y hy => by simpa using (hx y hy).symm
      simp [this]
    · simp only [List.filter_cons, bne_iff_ne, ne_eq, e, not_false_eq_true, decide_true, if_true, List.length_cons]
      omega

/-- Numbers below a bound of which no two are the same, and of each of which something is so, are no more than the numbers below
the bound of which it is so. -/
theorem length_le_countP_range (q : Nat → Bool) : ∀ (a : Nat) (L : List Nat), L.Pairwise (· ≠ ·) → (∀ o ∈ L, o < a ∧ q o = true) →
    L.length ≤ (List.range a).countP q
  | 0, L, _, hl => by
    cases L with
    | nil => simp
    | cons o _ => exact absurd (hl o (.head _)).1 (Nat.not_lt_zero _)
  | a + 1, L, hp, hl => by
    have ih := length_le_countP_range q a (L.filter (· != a)) (hp.sublist List.filter_sublist) fun o ho => by
      obtain ⟨h1, h2⟩ := List.mem_filter.mp ho
      have h3 := hl o h1
      have : o ≠ a := by simpa using h2
      exact ⟨by omega, h3.2⟩
    rw [List.range_succ, List.countP_append]
    by_cases ha : a ∈ L
    · have := length_filter_ne hp a
      have : [a].countP q = 1 := by simp [(hl a ha).2]
      omega
    · have : L.filter (· != a) = L := List.filter_eq_self.mpr fun y hy => by
        simp only [bne_iff_ne, ne_eq, decide_eq_true_eq]; rintro rfl; exact ha hy
      rw [this] at ih
      omega

theorem events_ne {e : queue_event} {a w : Nat} (h1 : is_starting e = false) (h2 : is_leaving_of e a = false)
    (h3 : is_losing_of e w = false) : e ≠ .start ∧ e ≠ .leave a ∧ e ≠ .lose w := by
  cases e <;> simp_all [is_starting, is_leaving_of, is_losing_of]

theorem has_one_iff (s : Start) (k : Hold) : has_one_that_is_held s k = true ↔
    ∃ d < s.worker.shape.n_devices.toNat, s.gets[d]! ≠ 0 ∧ k.gets[d]! ≠ 0 := by
  simp [has_one_that_is_held]

end Schedule.Means

open Schedule.Means

/-! ## At first -/

#property prop_the_queue_has_nothing_at_first by
  intro a w
  simp [prop_the_queue_has_nothing_at_first, CStyle.CCond.isTrue, waits, has_started, is_worker, no_events, after]

/-! ## What waits and what starts -/

#property prop_what_waits_came_with_its_request by
  intro h a r
  have key : waits_for h a r = true → came_with h a r = true := fun hw => by
    simpa [came_with] using (what_waits h ((waits_for_iff h a r).mp hw)).1
  simp only [prop_what_waits_came_with_its_request]
  by_cases h1 : waits_for h a r = true <;> simp [CStyle.CCond.isTrue, h1, key]

#property prop_what_waits_has_neither_left_nor_started by
  intro h a
  have key : waits h a = true → has_left h a = false ∧ has_started h a = false := fun hw => by
    obtain ⟨r, hr⟩ := (waits_iff h a).mp hw
    obtain ⟨-, h1, h2⟩ := what_waits h hr
    exact ⟨by simpa [has_left] using h1, by simpa [has_started] using h2⟩
  simp only [prop_what_waits_has_neither_left_nor_started]
  by_cases h1 : waits h a = true <;> simp [CStyle.CCond.isTrue, h1, key]

#property prop_no_action_is_forgotten by
  intro h a r
  simp only [prop_no_action_is_forgotten]
  by_cases h1 : came_with h a r = true
  · rcases nothing_forgotten h (a, r) (by simpa [came_with] using h1) with k | ⟨s, hs, e⟩ | k
    · simp [CStyle.CCond.isTrue, h1, (waits_for_iff h a r).mpr k]
    · have : has_started h a = true := by simp only [has_started, List.any_eq_true, beq_iff_eq]; exact ⟨s, hs, e⟩
      simp [CStyle.CCond.isTrue, h1, this]
    · have : has_left h a = true := by simpa [has_left] using k
      simp [CStyle.CCond.isTrue, h1, this]
  · simp [CStyle.CCond.isTrue, h1]

#property prop_no_two_actions_have_one_number by
  intro h a
  have := countP_le_one (fun p : Nat × device_request => p.1) (numbers_differ h) a
  simp only [prop_no_two_actions_have_one_number, CStyle.CCond.isTrue, is_once_at_most, times_came]
  exact decide_eq_true this

#property prop_no_action_starts_twice by
  intro h a
  have := countP_le_one (fun s : Start => s.action) (starts_once h) a
  simp only [prop_no_action_starts_twice, CStyle.CCond.isTrue, is_once_at_most, times_started]
  exact decide_eq_true this

#property prop_what_starts_waited_until_then by
  intro h s
  have key : starts_next_as h s = true → waits h (its_action s) = true := fun hs =>
    (waits_iff h _).mpr (starts_are_there h s (by simpa [starts_next_as] using hs)).1
  simp only [prop_what_starts_waited_until_then]
  by_cases h1 : starts_next_as h s = true <;> simp [CStyle.CCond.isTrue, h1, key]

#property prop_what_starts_has_a_worker_that_is_there by
  intro h s
  have key : starts_next_as h s = true → joined_as h (its_worker s) = true ∧ was_lost h (its_worker s) = false := fun hs => by
    obtain ⟨-, h1, h2⟩ := starts_are_there h s (by simpa [starts_next_as] using hs)
    exact ⟨by simpa [joined_as, its_worker] using h1, by simpa [was_lost, its_worker] using h2⟩
  simp only [prop_what_starts_has_a_worker_that_is_there]
  by_cases h1 : starts_next_as h s = true <;> simp [CStyle.CCond.isTrue, h1, key]

#property prop_what_started_came_with_its_request by
  intro h s
  have key : has_started_as h s = true → came_with h (its_action s) (its_request s) = true := fun hs => by
    simpa [came_with, its_action, its_request] using (starts_do h s (by simpa [has_started_as] using hs)).1
  simp only [prop_what_started_came_with_its_request]
  by_cases h1 : has_started_as h s = true <;> simp [CStyle.CCond.isTrue, h1, key]

#property prop_what_started_got_devices_that_do_for_it by
  intro h s
  have key : has_started_as h s = true → gets_what_does s = true := fun hs =>
    (starts_do h s (by simpa [has_started_as] using hs)).2
  simp only [prop_what_started_got_devices_that_do_for_it]
  by_cases h1 : has_started_as h s = true <;> simp [CStyle.CCond.isTrue, h1, key]

/-! ## Workers and their devices -/

#property prop_the_workers_are_those_that_joined_and_were_not_lost by
  intro h i
  have : ((after h).queue.workers.map fun w => (w.id, w.shape))[i]? =
      ((after h).joined.filter fun p => !(after h).lost.contains p.1)[i]? := by rw [(after_tied h).here]
  simpa [prop_the_workers_are_those_that_joined_and_were_not_lost, CStyle.CCond.isTrue, is_same_worker_or_none, worker_at,
    joined_and_stayed_at] using this

#property prop_a_device_is_free_if_no_action_that_runs_has_it by
  intro h w d
  have key : is_worker h w = true → is_device_of w d = true → is_free w d = !is_taken_by_running h w d := fun hw hd => by
    have := free_iff_nobodys h ((is_worker_iff h w).mp hw) (device_lt.mp (by simpa [is_device_of] using hd))
    rw [Bool.eq_iff_iff]
    simp only [is_free, is_taken_by_running, this]
    simp
  simp only [prop_a_device_is_free_if_no_action_that_runs_has_it]
  by_cases h1 : is_worker h w = true <;> by_cases h2 : is_device_of w d = true <;> simp [CStyle.CCond.isTrue, h1, h2, key]

#property prop_no_device_is_for_two_actions_that_run by
  intro h r s d
  have key : runs_as h r = true → runs_as h s = true → is_on_one_worker r s = true → is_device_of (its_worker r) d = true →
      is_given r d = true → is_given s d = true → is_same_action (its_action r) (its_action s) = true := fun hr hs hw h0 h1 h2 => by
    simp only [is_given, bne_iff_ne, ne_eq] at h1 h2
    simpa [is_same_action, its_action] using no_device_twice h (by simpa [runs_as] using hr) (by simpa [runs_as] using hs)
      (by simpa [is_on_one_worker] using hw) (device_lt.mp (of_decide_eq_true h0 : d < r.worker.shape.n_devices)) h1 h2
  simp only [prop_no_device_is_for_two_actions_that_run]
  by_cases h1 : runs_as h r = true <;> by_cases h2 : runs_as h s = true <;> by_cases h3 : is_on_one_worker r s = true <;>
    by_cases h0 : is_device_of (its_worker r) d = true <;> by_cases h4 : is_given r d = true <;> by_cases h5 : is_given s d = true <;>
    simp [CStyle.CCond.isTrue, h1, h2, h3, h0, h4, h5, key]

#property prop_a_start_says_what_was_free_on_its_worker by
  intro h later s earlier d
  have key : starts_next_in_order h later s earlier = true → is_device_of (its_worker s) d = true →
      is_free (its_worker s) d = !is_taken_before h earlier s d := fun hs hd => by
    have := starts_know_what_is_free h (by simpa [starts_next_in_order] using hs)
      (device_lt.mp (of_decide_eq_true hd : d < s.worker.shape.n_devices))
    rw [Bool.eq_iff_iff]
    simp only [is_free, is_taken_before, its_worker, this]
    simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, Bool.not_eq_true', Bool.eq_false_iff]
  simp only [prop_a_start_says_what_was_free_on_its_worker]
  by_cases h1 : starts_next_in_order h later s earlier = true <;> by_cases h2 : is_device_of (its_worker s) d = true <;>
    simp [CStyle.CCond.isTrue, h1, h2, key]

/-! ## Who is let in -/

#property prop_an_action_is_let_in_if_some_worker_could_run_it by
  intro h r
  have key : is_let_in h r = (request_valid r && some_worker_could_run h r) := by
    rw [Bool.eq_iff_iff, is_let_in, accepts_iff]
    simp [some_worker_could_run]
  simp [prop_an_action_is_let_in_if_some_worker_could_run_it, CStyle.CCond.isTrue, key]

#property prop_a_worker_that_could_run_something_has_devices_for_it by
  intro shape r
  have key : could_run shape r = true → would_do_with_nothing_to_do shape r (found_with_nothing_to_do shape r) = true := fun hc => by
    obtain ⟨gets, hg⟩ := Option.isSome_iff_exists.mp (show (Placement.place shape (allFree shape) r).isSome = true from hc)
    simp only [would_do_with_nothing_to_do, found_with_nothing_to_do, hg, Option.getD_some]
    exact Placement.place_gives _ _ _ _ hg
  simp only [prop_a_worker_that_could_run_something_has_devices_for_it]
  by_cases h1 : shape_valid shape = true <;> by_cases h2 : request_valid r = true <;> by_cases h3 : could_run shape r = true <;>
    simp [CStyle.CCond.isTrue, h1, h2, h3, key]

#property prop_a_worker_with_devices_for_something_could_run_it by
  intro shape r gets
  have key : shape_valid shape = true → request_valid r = true → would_do_with_nothing_to_do shape r gets = true →
      could_run shape r = true := fun hs hr hd => (couldRun_iff hr hs).mpr ⟨gets, hd⟩
  simp only [prop_a_worker_with_devices_for_something_could_run_it]
  by_cases h1 : shape_valid shape = true <;> by_cases h2 : request_valid r = true <;>
    by_cases h3 : would_do_with_nothing_to_do shape r gets = true <;> simp [CStyle.CCond.isTrue, h1, h2, h3, key]

/-! ## The oldest goes first -/

#property prop_nothing_waits_without_a_reason by
  intro h a r w gets
  have key : waits_for (and_then h starting) a r = true → is_worker (and_then h starting) w = true → request_valid r = true →
      shape_valid (shape_of w) = true → would_do_now w r gets = true → older_holds_one_of (and_then h starting) a w gets = true :=
    fun hw hi hr hs hd => (older_holds_iff _ a w gets).mpr
      (waits_for_a_reason h ((waits_for_iff _ a r).mp hw) ((is_worker_iff _ w).mp hi) hr hs hd)
  simp only [prop_nothing_waits_without_a_reason]
  by_cases h1 : waits_for (and_then h starting) a r = true <;> by_cases h2 : is_worker (and_then h starting) w = true <;>
    by_cases h3 : request_valid r = true <;> by_cases h4 : shape_valid (shape_of w) = true <;>
    by_cases h5 : would_do_now w r gets = true <;> simp [CStyle.CCond.isTrue, h1, h2, h3, h4, h5, key]

#property prop_the_oldest_goes_first by
  intro h s a r gets
  have key : starts_next_as h s = true → is_older a (its_action s) = true → waits_for (and_then h starting) a r = true →
      request_valid r = true → shape_valid (shape_of (its_worker s)) = true → would_do_now (its_worker s) r gets = true →
      older_holds_one_of (and_then h starting) a (its_worker s) gets = true :=
    fun hs ho hw hr hv hd => (older_holds_iff _ a _ gets).mpr
      (oldest_first h (by simpa [starts_next_as] using hs) (of_decide_eq_true ho : a < s.action) ((waits_for_iff _ a r).mp hw) hr hv hd)
  simp only [prop_the_oldest_goes_first]
  by_cases h1 : starts_next_as h s = true <;> by_cases h2 : is_older a (its_action s) = true <;>
    by_cases h3 : waits_for (and_then h starting) a r = true <;> by_cases h4 : request_valid r = true <;>
    by_cases h5 : shape_valid (shape_of (its_worker s)) = true <;> by_cases h6 : would_do_now (its_worker s) r gets = true <;>
    simp [CStyle.CCond.isTrue, h1, h2, h3, h4, h5, h6, key]

/-! ## Devices that are held -/

#property prop_what_is_overtaken_often_holds_devices by
  intro h a r w
  have key : waits_for (and_then h starting) a r = true → was_overtaken_often (and_then h starting) a r = true →
      is_worker (and_then h starting) w = true → could_run (shape_of w) r = true →
      (oldest_of_its_request_holds (and_then h starting) a r || many_older_hold_where_it_could_run (and_then h starting) a r) = true :=
    fun hw ho hi hc => by
      have hg := after_good (h ++ [.start])
      obtain ⟨l, hl, ha, rfl, hle, hold⟩ := overtaken_line h ((waits_for_iff _ a _).mp hw)
        (by simpa [was_overtaken_often, and_then_start] using ho) ((is_worker_iff _ w).mp hi) hc
      rw [Bool.or_eq_true]
      rcases hold with hold | many
      · refine .inl ?_
        simp only [oldest_of_its_request_holds, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
        exact ⟨l, hl, ⟨rfl, hle⟩, hold⟩
      · refine .inr ?_
        simp only [many_older_hold_where_it_could_run, older_holders_where_it_could_run]
        refine decide_eq_true (Nat.le_trans many ?_)
        rw [rivalsOf_eq]
        -- The lines that count are among those that hold devices where it could run for an action that is older than `a`.
        let P : Line → Bool := fun m => m.first < a && m.hold.any fun k => is_held_where_could_run (and_then h starting) k l.request
        have sub : ((after (h ++ [.start])).queue.lines.filter fun m =>
            m.first < l.first && m.hold.any fun k => l.able.contains k.worker).length ≤
            ((after (h ++ [.start])).queue.lines.filter P).length := by
          rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
          refine List.countP_mono_left fun m _ hm => ?_
          simp only [P, Bool.and_eq_true, decide_eq_true_eq, Option.any_eq_true] at hm ⊢
          obtain ⟨hlt, k, hk, hable⟩ := hm
          refine ⟨Nat.lt_of_lt_of_le hlt hle, k, hk, ?_⟩
          obtain ⟨v, hv, e, hcv⟩ := ((hg.lines l hl).able _).mp (by simpa using hable)
          simp only [is_held_where_could_run, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
          exact ⟨v, hv, e, hcv⟩
        refine Nat.le_trans sub ?_
        have firsts : (after (h ++ [.start])).queue.lines.Pairwise fun m n => m.first ≠ n.first :=
          hg.apart.imp fun {m n} hmn (e : m.first = n.first) => hmn _ (first_mem m) (e ▸ first_mem n)
        have := length_le_countP_range (fun o => holds_where_could_run (and_then h starting) o l.request) a
          (((after (h ++ [.start])).queue.lines.filter P).map (·.first))
          (List.pairwise_map.mpr (firsts.sublist List.filter_sublist)) fun o ho => by
            obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ho
            obtain ⟨hm, hP⟩ := List.mem_filter.mp hm
            simp only [P, Bool.and_eq_true, decide_eq_true_eq] at hP
            refine ⟨hP.1, ?_⟩
            simp only [holds_where_could_run, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
            exact ⟨m, hm, rfl, hP.2⟩
        simpa using this
  simp only [prop_what_is_overtaken_often_holds_devices]
  by_cases h1 : waits_for (and_then h starting) a r = true <;> by_cases h2 : was_overtaken_often (and_then h starting) a r = true <;>
    by_cases h3 : is_worker (and_then h starting) w = true <;> by_cases h4 : could_run (shape_of w) r = true <;>
    first
    | (have := key h1 h2 h3 h4; rw [Bool.or_eq_true] at this; rcases this with k | k <;> simp [CStyle.CCond.isTrue, h1, h2, h3, h4, k])
    | simp [CStyle.CCond.isTrue, h1, h2, h3, h4]

#property prop_only_what_is_overtaken_often_holds_devices by
  intro h a r
  have key : holds_some h a = true → waits_for h a r = true → was_overtaken_often h a r = true := fun hh hw => by
    obtain ⟨k, hk⟩ := (holds_some_iff h a).mp hh
    simpa [was_overtaken_often] using holds_often h hk ((waits_for_iff h a r).mp hw)
  simp only [prop_only_what_is_overtaken_often_holds_devices]
  by_cases h1 : holds_some h a = true <;> by_cases h2 : waits_for h a r = true <;> simp [CStyle.CCond.isTrue, h1, h2, key]

#property prop_an_action_is_overtaken_16_times_before_it_holds_devices by
  decide

#property prop_eight_older_actions_that_hold_devices_keep_one_from_holding_any by
  decide

#property prop_only_the_oldest_of_a_request_holds_devices by
  intro h a b r
  have key : holds_some h a = true → waits_for h a r = true → waits_for h b r = true → is_older b a = false := fun hh ha hb => by
    have hg := after_good h
    obtain ⟨k, l, hl, rfl, -⟩ := (holds_some_iff h _).mp hh
    obtain ⟨m, hm, h1, rfl⟩ := (waits_for_iff h _ r).mp ha
    obtain ⟨n, hn, h2, e⟩ := (waits_for_iff h b _).mp hb
    obtain rfl := apart_eq hg hl hm (first_mem l) h1
    have : n = l := by
      have hp := hg.asks
      generalize (after h).queue.lines = lines at hp hl hn
      induction hp with
      | nil => cases hl
      | cons h3 _ ih =>
        rcases List.mem_cons.mp hl with rfl | hl' <;> rcases List.mem_cons.mp hn with rfl | hn'
        · rfl
        · exact absurd e.symm (h3 n hn')
        · exact absurd e (h3 l hl')
        · exact ih hl' hn'
    subst this
    simpa [is_older] using first_le (hg.lines n hn) h2
  simp only [prop_only_the_oldest_of_a_request_holds_devices]
  by_cases h1 : holds_some h a = true <;> by_cases h2 : waits_for h a r = true <;> by_cases h3 : waits_for h b r = true <;>
    simp [CStyle.CCond.isTrue, h1, h2, h3, key]

#property prop_what_holds_devices_waits by
  intro h a
  have key : holds_some h a = true → waits h a = true := fun hh => by
    obtain ⟨k, hk⟩ := (holds_some_iff h a).mp hh
    obtain ⟨r, hr, -⟩ := holds_fit h hk
    exact (waits_iff h a).mpr ⟨r, hr⟩
  simp only [prop_what_holds_devices_waits]
  by_cases h1 : holds_some h a = true <;> simp [CStyle.CCond.isTrue, h1, key]

#property prop_what_is_held_would_do_if_it_were_free by
  intro h a k r
  have key : holds h a k = true → waits_for h a r = true → held_would_do h k r = true := fun hh hw => by
    have hk := (holds_iff h a k).mp hh
    obtain ⟨r', hr', w, hw', e, hc, hd⟩ := holds_fit h hk
    obtain ⟨l, hl, h1, rfl⟩ := (waits_for_iff h a r).mp hw
    obtain ⟨m, hm, h2, rfl⟩ := hr'
    obtain rfl := apart_eq (after_good h) hl hm h1 h2
    simp only [held_would_do, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
    exact ⟨w, hw', ⟨e, hc⟩, hd⟩
  simp only [prop_what_is_held_would_do_if_it_were_free]
  by_cases h1 : holds h a k = true <;> by_cases h2 : waits_for h a r = true <;> simp [CStyle.CCond.isTrue, h1, h2, key]

#property prop_younger_ones_do_not_get_what_is_held by
  intro h a r k s d
  have key : holds (and_then h starting) a k = true → waits_for (and_then h starting) a r = true → was_overtaken_often h a r = true →
      starts_next_as h s = true → is_older a (its_action s) = true → is_held_on_worker_of k s = true →
      is_device_of (its_worker s) d = true → is_held k d = true → is_given s d = false := fun hh hw ho hs hy he hd hk => by
    simp only [is_given, is_held, bne_iff_ne, ne_eq] at hk ⊢
    simpa using held_is_not_given h ((holds_iff _ a k).mp hh) ((waits_for_iff _ a r).mp hw) (by simpa [was_overtaken_often] using ho)
      (by simpa [starts_next_as] using hs) (of_decide_eq_true hy : a < s.action)
      (show k.worker = s.worker.id by simpa [is_held_on_worker_of] using he).symm d.toNat
      (device_lt.mp (of_decide_eq_true hd : d < s.worker.shape.n_devices)) hk
  simp only [prop_younger_ones_do_not_get_what_is_held]
  by_cases h1 : holds (and_then h starting) a k = true <;> by_cases h2 : waits_for (and_then h starting) a r = true <;>
    by_cases h3 : was_overtaken_often h a r = true <;> by_cases h4 : starts_next_as h s = true <;>
    by_cases h5 : is_older a (its_action s) = true <;> by_cases h6 : is_held_on_worker_of k s = true <;>
    by_cases h7 : is_device_of (its_worker s) d = true <;> by_cases h8 : is_held k d = true <;>
    simp [CStyle.CCond.isTrue, h1, h2, h3, h4, h5, h6, h7, h8, key]

/-! ## What is held becomes free -/

namespace Schedule.Means

/-- What the oldest that holds devices does with a `start`, in the words of the properties. -/
theorem oldest_then (h : queue_history) (a : Nat) (before : Hold) (hh : holds h a before = true) (ho : no_older_could_run h a = true) :
    starts_next h a = true ∨ ∃ now, holds (and_then h starting) a now = true ∧ 0 < busy_of (and_then h starting) now ∧
      (now = before ∧ busy_of (and_then h starting) now = busy_of h before ∨ busy_of (and_then h starting) now < busy_of h before) := by
  rcases oldest_waits_for_less h ((holds_iff h a before).mp hh) ((no_older_iff h a).mp ho) with ⟨s, hs, e⟩ | ⟨now, h1, h2⟩
  · refine .inl ?_
    simp only [starts_next, List.any_eq_true, beq_iff_eq]
    exact ⟨s, hs, e⟩
  · exact .inr ⟨now, (holds_iff _ a now).mpr h1, h2⟩

/-- An action holds one thing at most. -/
theorem holds_one (h : queue_history) (a : Nat) {k n : Hold} (hk : holds h a k = true) (hn : holds h a n = true) : k = n := by
  obtain ⟨l, hl, rfl, h1⟩ := (holds_iff h _ k).mp hk
  obtain ⟨m, hm, e, h2⟩ := (holds_iff h _ n).mp hn
  obtain rfl := apart_eq (after_good h) hl hm (first_mem l) (e ▸ first_mem m)
  exact Option.some.inj (h1.symm.trans h2)

end Schedule.Means

#property prop_the_oldest_starts_or_holds_devices_still by
  intro h a
  have key : holds_some h a = true → no_older_could_run h a = true →
      (starts_next h a || holds_some (and_then h starting) a) = true := fun hh ho => by
    obtain ⟨k, hk⟩ := (holds_some_iff h a).mp hh
    rw [Bool.or_eq_true]
    exact (oldest_then h a k ((holds_iff h a k).mpr hk) ho).imp id fun ⟨now, h1, _⟩ =>
      (holds_some_iff _ a).mpr ⟨now, (holds_iff _ a now).mp h1⟩
  simp only [prop_the_oldest_starts_or_holds_devices_still]
  by_cases h1 : holds_some h a = true <;> by_cases h2 : no_older_could_run h a = true <;>
    first
    | (have := key h1 h2; rw [Bool.or_eq_true] at this; rcases this with k | k <;> simp [CStyle.CCond.isTrue, h1, h2, k])
    | simp [CStyle.CCond.isTrue, h1, h2]

#property prop_the_oldest_waits_only_for_what_it_holds by
  intro h a now
  have key : holds_some h a = true → no_older_could_run h a = true → holds (and_then h starting) a now = true →
      Platform.is_less 0 (busy_of (and_then h starting) now) = true := fun hh ho hn => by
    obtain ⟨k, hk⟩ := (holds_some_iff h a).mp hh
    rcases oldest_then h a k ((holds_iff h a k).mpr hk) ho with hs | ⟨n, h1, h2, -⟩
    · obtain ⟨s, hs, e⟩ : ∃ s ∈ (after h).queue.start.2, s.action = a := by
        simpa [starts_next] using hs
      obtain ⟨r, hr, -⟩ := holds_fit _ ((holds_iff _ a now).mp hn)
      have := (what_waits (h ++ [.start]) hr).2.2 s (by rw [after_start]; simp [History.next, hs])
      exact absurd e this
    · obtain rfl := holds_one _ a h1 hn
      simpa [Platform.is_less] using h2
  simp only [prop_the_oldest_waits_only_for_what_it_holds]
  by_cases h1 : holds_some h a = true <;> by_cases h2 : no_older_could_run h a = true <;>
    by_cases h3 : holds (and_then h starting) a now = true <;> simp [CStyle.CCond.isTrue, h1, h2, h3, key]

#property prop_the_oldest_waits_for_no_more by
  intro h a before now
  have key : holds h a before = true → no_older_could_run h a = true → holds (and_then h starting) a now = true →
      (now = before ∧ busy_of (and_then h starting) now = busy_of h before) ∨
        busy_of (and_then h starting) now < busy_of h before := fun hh ho hn => by
    rcases oldest_then h a before hh ho with hs | ⟨n, h1, -, h2⟩
    · obtain ⟨s, hs, e⟩ : ∃ s ∈ (after h).queue.start.2, s.action = a := by
        simpa [starts_next] using hs
      obtain ⟨r, hr, -⟩ := holds_fit _ ((holds_iff _ a now).mp hn)
      have := (what_waits (h ++ [.start]) hr).2.2 s (by rw [after_start]; simp [History.next, hs])
      exact absurd e this
    · obtain rfl := holds_one _ a h1 hn
      exact h2
  simp only [prop_the_oldest_waits_for_no_more]
  by_cases h1 : holds h a before = true <;> by_cases h2 : no_older_could_run h a = true <;>
    by_cases h3 : holds (and_then h starting) a now = true <;> try (simp [CStyle.CCond.isTrue, h1, h2, h3]; done)
  rcases key h1 h2 h3 with ⟨e, k⟩ | k
  · subst e
    simp [CStyle.CCond.isTrue, h1, h2, h3, k, Platform.is_same_count]
  · simp [CStyle.CCond.isTrue, h1, h2, h3, Platform.is_less, k]

#property prop_what_is_held_stays_held by
  intro h e a k
  have key : holds h a k = true → is_starting e = false → is_leaving_of e a = false → is_losing_of e (worker_held k) = false →
      holds (and_then h e) a k = true := fun hh h1 h2 h3 => by
    obtain ⟨n1, n2, n3⟩ := events_ne h1 h2 h3
    exact (holds_iff _ a k).mpr (holds_until h e ((holds_iff h a k).mp hh) n1 n2 n3).1
  simp only [prop_what_is_held_stays_held]
  by_cases h1 : holds h a k = true <;> by_cases h2 : is_starting e = true <;> by_cases h3 : is_leaving_of e a = true <;>
    by_cases h4 : is_losing_of e (worker_held k) = true <;> simp_all [CStyle.CCond.isTrue]

#property prop_no_more_of_what_is_held_becomes_busy by
  intro h e a k
  have key : holds h a k = true → is_starting e = false → is_leaving_of e a = false → is_losing_of e (worker_held k) = false →
      Platform.is_at_most (busy_of (and_then h e) k) (busy_of h k) = true := fun hh h1 h2 h3 => by
    obtain ⟨n1, n2, n3⟩ := events_ne h1 h2 h3
    simp only [Platform.is_at_most, busy_of, and_then]
    exact decide_eq_true (holds_until h e ((holds_iff h a k).mp hh) n1 n2 n3).2.1
  simp only [prop_no_more_of_what_is_held_becomes_busy]
  by_cases h1 : holds h a k = true <;> by_cases h2 : is_starting e = true <;> by_cases h3 : is_leaving_of e a = true <;>
    by_cases h4 : is_losing_of e (worker_held k) = true <;> simp_all [CStyle.CCond.isTrue]

#property prop_less_of_what_is_held_is_busy_once_an_action_is_done by
  intro h a k s
  have key : holds h a k = true → runs_as h s = true → is_same_action (its_action s) a = false → is_held_on_worker_of k s = true →
      has_one_that_is_held s k = true → Platform.is_less (busy_of (and_then h (leaving (its_action s))) k) (busy_of h k) = true :=
    fun hh hr hn hw ho => by
      have ne : s.action ≠ a := by simpa [is_same_action, its_action] using hn
      have := (holds_until h (.leave s.action) ((holds_iff h a k).mp hh) (fun x => nomatch x)
        (fun x => ne (Event.leave.inj x)) (fun x => nomatch x)).2.2 s (by simpa [runs_as] using hr) rfl
        (show k.worker = s.worker.id by simpa [is_held_on_worker_of] using hw).symm ((has_one_iff s k).mp ho)
      simp only [Platform.is_less, busy_of, and_then, leaving, its_action]
      exact decide_eq_true this
  simp only [prop_less_of_what_is_held_is_busy_once_an_action_is_done]
  by_cases h1 : holds h a k = true <;> by_cases h2 : runs_as h s = true <;> by_cases h3 : is_same_action (its_action s) a = true <;>
    by_cases h4 : is_held_on_worker_of k s = true <;> by_cases h5 : has_one_that_is_held s k = true <;> simp_all [CStyle.CCond.isTrue]

#property prop_what_is_busy_is_held_and_not_free by
  intro h k w
  have key : is_worker h w = true → number_of w = worker_held k → Platform.is_same_count (busy_of h k) (held_and_not_free w k) = true :=
    fun hw e => by
      simpa [Platform.is_same_count, busy_of, held_and_not_free] using busy_says h ((is_worker_iff h w).mp hw) e
  simp only [prop_what_is_busy_is_held_and_not_free]
  by_cases h1 : is_worker h w = true <;> by_cases h2 : number_of w = worker_held k <;> simp_all [CStyle.CCond.isTrue]

/-! ## Where an action goes -/

#property prop_one_part_goes_where_groups_stay_whole by
  intro r able holds workers w gets v other
  have key : asks_for_one_part r = true → is_chosen r able holds workers w gets = true → is_among v workers = true →
      is_able able v = true → shape_valid (shape_of v) = true → would_do_where_open v holds r other = true →
      leaves_groups_whole v holds other = true → leaves_groups_whole w holds gets = true := fun h1 h2 h3 h4 h5 h6 h7 => by
    have hf : find r able holds none workers = some (w, gets) := by
      simp only [is_chosen, Option.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h2
      obtain ⟨p, hp, e1, e2⟩ := h2
      rw [hp, ← e1, ← e2]
    exact find_breaks_none (by simpa [asks_for_one_part] using h1) hf (by simpa [is_among] using h3) (by simpa [is_able] using h4)
      h6 h7 h5
  simp only [prop_one_part_goes_where_groups_stay_whole]
  by_cases h1 : asks_for_one_part r = true <;> by_cases h2 : is_chosen r able holds workers w gets = true <;>
    by_cases h3 : is_among v workers = true <;> by_cases h4 : is_able able v = true <;>
    by_cases h5 : shape_valid (shape_of v) = true <;> by_cases h6 : would_do_where_open v holds r other = true <;>
    by_cases h7 : leaves_groups_whole v holds other = true <;> simp [CStyle.CCond.isTrue, h1, h2, h3, h4, h5, h6, h7, key]

#property prop_a_device_is_open_if_it_is_free_and_not_held by
  intro w holds d
  have key : says_who_has_each_device w = true → is_device_of w d = true →
      is_open w holds d = (is_free w d && !is_held_by_one_of holds w d) := fun hs hd => by
    have := open_says (by simpa [says_who_has_each_device] using hs) holds (device_lt.mp (by simpa [is_device_of] using hd))
    rw [Bool.eq_iff_iff]
    simp only [is_open, is_free, is_held_by_one_of, this]
    simp
  simp only [prop_a_device_is_open_if_it_is_free_and_not_held]
  by_cases h1 : says_who_has_each_device w = true <;> by_cases h2 : is_device_of w d = true <;>
    simp [CStyle.CCond.isTrue, h1, h2, key]

#witness witness_nothing_is_let_in_without_workers

/-! ## The theorems that the properties replace

Each theorem that `spec.claims.Claims` had about the queue, as it was stated there, proved from the properties alone: from `holds` of
each, and from what the functions of the properties are by their definitions. None uses a lemma of `impl.proofs.Schedule` about the
queue. So the properties say no less. The eight older actions of `what_is_overtaken_often_holds_devices` are as that theorem is
since only those count that hold devices on workers which could run the action. -/

namespace Schedule.Replaced

/-- A number of a device is one of 32 bits. -/
theorem fits {n : UInt32} {d : Nat} (hd : d < n.toNat) : d.toUInt32.toNat = d ∧ d.toUInt32 < n := by
  have := n.toNat_lt
  have e : d.toUInt32.toNat = d := by simp [Nat.toUInt32, Nat.mod_eq_of_lt (show d < 4294967296 by omega)]
  exact ⟨e, UInt32.lt_iff_toNat_lt.mpr (by rw [e]; exact hd)⟩

/-- If each number is there once at most, then no two of a list have one number. -/
theorem pairwise_of_countP {α β : Type} [DecidableEq β] (f : α → β) : ∀ {l : List α}, (∀ b, l.countP (f · == b) ≤ 1) →
    l.Pairwise (f · ≠ f ·)
  | [], _ => .nil
  | x :: l, h => by
    have tail : ∀ b, l.countP (f · == b) ≤ 1 := fun b => by
      have := h b
      rw [List.countP_cons] at this
      omega
    refine .cons (fun y hy e => ?_) (pairwise_of_countP f tail)
    have h1 := h (f x)
    rw [List.countP_cons] at h1
    have : 0 < l.countP (f · == f x) := List.countP_pos_iff.mpr ⟨y, hy, by simpa using e.symm⟩
    simp only [beq_self_eq_true, if_true] at h1
    omega

theorem starts_get_what_they_asked_for (events : List Event) : ∀ s ∈ (after events).starts,
    (s.action, s.request) ∈ (after events).arrived ∧
    Placement.is_good s.worker.shape (allFree s.worker.shape) s.request s.gets = true := by
  intro s hs
  have hs : has_started_as events s = true := by simpa [has_started_as] using hs
  have h1 := prop_what_started_came_with_its_request.holds events s
  have h2 := prop_what_started_got_devices_that_do_for_it.holds events s
  simp [prop_what_started_came_with_its_request, CStyle.CCond.isTrue, hs, came_with, its_action, its_request] at h1
  simp [prop_what_started_got_devices_that_do_for_it, CStyle.CCond.isTrue, hs, gets_what_does] at h2
  exact ⟨h1, h2⟩

theorem only_what_is_wanted_waits (events : List Event) (action : Nat) (request : device_request)
    (h : (after events).waits action request) : (action, request) ∈ (after events).arrived ∧
    action ∉ (after events).left ∧ ∀ s ∈ (after events).starts, s.action ≠ action := by
  have hf := (waits_for_iff events action request).mpr h
  have hw := (waits_iff events action).mpr ⟨request, h⟩
  have h1 := prop_what_waits_came_with_its_request.holds events action request
  have h2 := prop_what_waits_has_neither_left_nor_started.holds events action
  simp [prop_what_waits_came_with_its_request, CStyle.CCond.isTrue, hf, came_with] at h1
  simp [prop_what_waits_has_neither_left_nor_started, CStyle.CCond.isTrue, hw, has_left, has_started] at h2
  exact ⟨h1, h2.1, h2.2⟩

theorem only_what_waits_starts (events : List Event) : ∀ s ∈ (after events).queue.start.2,
    (∃ request, (after events).waits s.action request) ∧ s.action ∉ (after events).left ∧
    (s.worker.id, s.worker.shape) ∈ (after events).joined ∧ s.worker.id ∉ (after events).lost := by
  intro s hs
  have hs : starts_next_as events s = true := by simpa [starts_next_as] using hs
  have h1 := prop_what_starts_waited_until_then.holds events s
  have h2 := prop_what_starts_has_a_worker_that_is_there.holds events s
  simp [prop_what_starts_waited_until_then, CStyle.CCond.isTrue, hs, its_action] at h1
  simp [prop_what_starts_has_a_worker_that_is_there, CStyle.CCond.isTrue, hs, joined_as, was_lost, its_worker] at h2
  obtain ⟨request, hr⟩ := (waits_iff events s.action).mp h1
  exact ⟨⟨request, hr⟩, (only_what_is_wanted_waits events _ _ hr).2.1, h2.1, h2.2⟩

theorem workers_are_those_that_joined (events : List Event) :
    (after events).queue.workers.map (fun w => (w.id, w.shape)) =
      (after events).joined.filter fun p => !(after events).lost.contains p.1 := by
  refine List.ext_getElem? fun i => ?_
  have := prop_the_workers_are_those_that_joined_and_were_not_lost.holds events i
  simpa [prop_the_workers_are_those_that_joined_and_were_not_lost, CStyle.CCond.isTrue, is_same_worker_or_none, worker_at,
    joined_and_stayed_at] using this

theorem nothing_starts_twice (events : List Event) :
    (after events).starts.Pairwise (·.action ≠ ·.action) ∧
    (after events).arrived.Pairwise (·.1 ≠ ·.1) := by
  refine ⟨pairwise_of_countP (fun s : Start => s.action) fun a => ?_,
    pairwise_of_countP (fun p : Nat × device_request => p.1) fun a => ?_⟩
  · have := prop_no_action_starts_twice.holds events a
    simp only [prop_no_action_starts_twice, CStyle.CCond.isTrue, is_once_at_most, times_started] at this
    exact of_decide_eq_true this
  · have := prop_no_two_actions_have_one_number.holds events a
    simp only [prop_no_two_actions_have_one_number, CStyle.CCond.isTrue, is_once_at_most, times_came] at this
    exact of_decide_eq_true this

theorem no_device_is_given_twice (events : List Event) (r s : Start)
    (hr : r ∈ (after events).running) (hs : s ∈ (after events).running)
    (hw : r.worker.id = s.worker.id) (d : Nat) (hd : d < r.worker.shape.n_devices.toNat)
    (h1 : r.gets[d]! ≠ 0) (h2 : s.gets[d]! ≠ 0) : r.action = s.action := by
  obtain ⟨e, lt⟩ := fits hd
  have := prop_no_device_is_for_two_actions_that_run.holds events r s d.toUInt32
  simpa [prop_no_device_is_for_two_actions_that_run, CStyle.CCond.isTrue, runs_as, hr, hs, is_on_one_worker, hw, is_device_of, is_given,
    its_worker, e, lt, h1, h2, is_same_action, its_action] using this

theorem no_action_is_forgotten (events : List Event) : ∀ p ∈ (after events).arrived,
    (after events).waits p.1 p.2 ∨ (∃ s ∈ (after events).starts, s.action = p.1) ∨
      p.1 ∈ (after events).left := by
  intro p hp
  have := prop_no_action_is_forgotten.holds events p.1 p.2
  simp only [prop_no_action_is_forgotten, CStyle.CCond.isTrue, came_with, List.contains_iff_mem.mpr hp] at this
  simp only [← waits_for_iff]
  cases hw : waits_for events p.1 p.2
  · cases hs : has_started events p.1
    · simp [hw, hs, has_left] at this
      exact .inr (.inr this)
    · exact .inr (.inl (by simpa [has_started] using hs))
  · exact .inl rfl

theorem nothing_waits_without_a_reason (events : List Event) (action : Nat)
    (request : device_request)
    (h : (after (events ++ [.start])).waits action request)
    (w : Worker) (hw : w ∈ (after (events ++ [.start])).queue.workers)
    (hr : request_valid request = true) (hs : shape_valid w.shape = true)
    (gets : Array UInt32) (ok : Placement.is_good w.shape w.free request gets = true) :
    ∃ older hold, older < action ∧ (after (events ++ [.start])).holds older hold ∧
      hold.worker = w.id ∧ ∃ d < w.shape.n_devices.toNat, gets[d]! ≠ 0 ∧ hold.gets[d]! ≠ 0 := by
  have h1 : waits_for (and_then events starting) action request = true := (waits_for_iff _ _ _).mpr h
  have h2 : is_worker (and_then events starting) w = true := (is_worker_iff _ w).mpr hw
  have h3 : would_do_now w request gets = true := ok
  have h4 : shape_valid (shape_of w) = true := hs
  have := prop_nothing_waits_without_a_reason.holds events action request w gets
  simp only [prop_nothing_waits_without_a_reason, CStyle.CCond.isTrue, h1, h2, h3, h4, hr] at this
  exact (older_holds_iff (events ++ [.start]) action w gets).mp (by simpa [and_then, starting] using this)

theorem what_is_overtaken_often_holds_devices (events : List Event) (action : Nat)
    (request : device_request) (h : (after (events ++ [.start])).waits action request)
    (often : MAX_OVERTAKEN ≤ (after (events ++ [.start])).starts.countP
      fun s => action < s.action && couldRun s.worker.shape request)
    (w : Worker) (hw : w ∈ (after (events ++ [.start])).queue.workers)
    (could : couldRun w.shape request = true) :
    (∃ first hold, first ≤ action ∧ (after (events ++ [.start])).waits first request ∧
      (after (events ++ [.start])).holds first hold) ∨
    ∃ olders : List Nat, olders.length = MAX_HOLDS ∧ olders.Pairwise (· ≠ ·) ∧
      ∀ o ∈ olders, o < action ∧ ∃ hold, (after (events ++ [.start])).holds o hold ∧
        ∃ v ∈ (after (events ++ [.start])).queue.workers, v.id = hold.worker ∧ couldRun v.shape request = true := by
  have h1 : waits_for (and_then events starting) action request = true := (waits_for_iff _ _ _).mpr h
  have h2 : was_overtaken_often (and_then events starting) action request = true := decide_eq_true often
  have h3 : is_worker (and_then events starting) w = true := (is_worker_iff _ w).mpr hw
  have h4 : could_run (shape_of w) request = true := could
  have := prop_what_is_overtaken_often_holds_devices.holds events action request w
  simp only [prop_what_is_overtaken_often_holds_devices, CStyle.CCond.isTrue, h1, h2, h3, h4] at this
  cases ho : oldest_of_its_request_holds (and_then events starting) action request
  · refine .inr ?_
    have many : many_older_hold_where_it_could_run (and_then events starting) action request = true := by simpa [ho] using this
    have many : MAX_HOLDS ≤ ((List.range action).filter fun o => holds_where_could_run (and_then events starting) o request).length := by
      rw [← List.countP_eq_length_filter]; exact of_decide_eq_true many
    refine ⟨((List.range action).filter fun o => holds_where_could_run (and_then events starting) o request).take MAX_HOLDS,
      by rw [List.length_take]; omega, ?_, fun o ho => ?_⟩
    · exact (List.pairwise_lt_range.imp (fun h => Nat.ne_of_lt h)).sublist ((List.take_sublist ..).trans List.filter_sublist)
    · obtain ⟨h5, h6⟩ := List.mem_filter.mp (List.mem_of_mem_take ho)
      simp only [holds_where_could_run, is_held_where_could_run, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
        Option.any_eq_true] at h6
      obtain ⟨l, hl, rfl, k, hk, v, hv, e, hc⟩ := h6
      exact ⟨List.mem_range.mp h5, k, ⟨l, hl, rfl, hk⟩, v, hv, e, hc⟩
  · refine .inl ?_
    simp only [oldest_of_its_request_holds, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq,
      Option.isSome_iff_exists] at ho
    obtain ⟨l, hl, ⟨rfl, hle⟩, k, hk⟩ := ho
    exact ⟨l.first, k, hle, ⟨l, hl, .head _, rfl⟩, l, hl, rfl, hk⟩

theorem only_what_is_overtaken_often_holds_devices (events : List Event) (action : Nat)
    (request : device_request) (hold : Hold) (h : (after events).holds action hold)
    (hw : (after events).waits action request) :
    MAX_OVERTAKEN ≤ (after events).starts.countP
      fun s => action < s.action && couldRun s.worker.shape request := by
  have h1 : holds_some events action = true := (holds_some_iff _ _).mpr ⟨hold, h⟩
  have h2 : waits_for events action request = true := (waits_for_iff _ _ _).mpr hw
  have := prop_only_what_is_overtaken_often_holds_devices.holds events action request
  simp only [prop_only_what_is_overtaken_often_holds_devices, CStyle.CCond.isTrue, h1, h2] at this
  exact of_decide_eq_true (show was_overtaken_often events action request = true by simpa using this)

theorem some_may_hold_devices : 0 < MAX_HOLDS := by
  have := prop_eight_older_actions_that_hold_devices_keep_one_from_holding_any.holds
  rcases Nat.eq_zero_or_pos MAX_HOLDS with e | e
  · simp [prop_eight_older_actions_that_hold_devices_keep_one_from_holding_any, CStyle.CCond.isTrue, most_older_holders, e] at this
  · exact e

theorem what_is_held_does (events : List Event) (action : Nat) (hold : Hold)
    (h : (after events).holds action hold) :
    ∃ request, (after events).waits action request ∧
      ∃ w ∈ (after events).queue.workers, w.id = hold.worker ∧
        couldRun w.shape request = true ∧
        Placement.is_good w.shape (allFree w.shape) request hold.gets = true := by
  have h1 : holds_some events action = true := (holds_some_iff _ _).mpr ⟨hold, h⟩
  have h2 : holds events action hold = true := (holds_iff _ _ _).mpr h
  have hw := prop_what_holds_devices_waits.holds events action
  simp only [prop_what_holds_devices_waits, CStyle.CCond.isTrue, h1] at hw
  obtain ⟨request, hr⟩ := (waits_iff events action).mp (by simpa using hw)
  have h3 : waits_for events action request = true := (waits_for_iff _ _ _).mpr hr
  have := prop_what_is_held_would_do_if_it_were_free.holds events action hold request
  simp only [prop_what_is_held_would_do_if_it_were_free, CStyle.CCond.isTrue, h2, h3] at this
  have : held_would_do events hold request = true := by simpa using this
  simp only [held_would_do, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at this
  obtain ⟨w, hw, ⟨e, hc⟩, hd⟩ := this
  exact ⟨request, hr, w, hw, e, hc, hd⟩

theorem younger_ones_do_not_get_what_is_held (events : List Event) (action : Nat)
    (request : device_request) (hold : Hold) (h : (after (events ++ [.start])).holds action hold)
    (hw : (after (events ++ [.start])).waits action request)
    (often : MAX_OVERTAKEN ≤ (after events).starts.countP
      fun s => action < s.action && couldRun s.worker.shape request)
    (s : Start) (hs : s ∈ (after events).queue.start.2) (younger : action < s.action)
    (same : s.worker.id = hold.worker) (d : Nat) (hd : d < s.worker.shape.n_devices.toNat)
    (held : hold.gets[d]! ≠ 0) : s.gets[d]! = 0 := by
  obtain ⟨e, lt⟩ := fits hd
  have h1 : holds (and_then events starting) action hold = true := (holds_iff _ _ _).mpr h
  have h2 : waits_for (and_then events starting) action request = true := (waits_for_iff _ _ _).mpr hw
  have h3 : was_overtaken_often events action request = true := decide_eq_true often
  have h4 : starts_next_as events s = true := by simpa [starts_next_as] using hs
  have h5 : is_older action (its_action s) = true := decide_eq_true younger
  have h6 : is_held_on_worker_of hold s = true := by simp [is_held_on_worker_of, same]
  have h7 : is_device_of (its_worker s) d.toUInt32 = true := decide_eq_true lt
  have h8 : is_held hold d.toUInt32 = true := by simpa [is_held, e] using held
  have := prop_younger_ones_do_not_get_what_is_held.holds events action request hold s d.toUInt32
  simp only [prop_younger_ones_do_not_get_what_is_held, CStyle.CCond.isTrue, h1, h2, h3, h4, h5, h6, h7, h8] at this
  simpa [is_given, e] using this

theorem the_oldest_starts_or_waits_for_no_more (events : List Event) (action : Nat) (hold : Hold)
    (h : (after events).holds action hold)
    (oldest : ∀ older request, older < action → (after events).waits older request →
      ∀ w ∈ (after events).queue.workers, couldRun w.shape request = false) :
    (∃ s ∈ (after events).queue.start.2, s.action = action) ∨
    ∃ now, (after (events ++ [.start])).holds action now ∧
      0 < now.busy (after (events ++ [.start])).queue.workers ∧
      (now = hold ∧ now.busy (after (events ++ [.start])).queue.workers =
          hold.busy (after events).queue.workers ∨
        now.busy (after (events ++ [.start])).queue.workers <
          hold.busy (after events).queue.workers) := by
  have h1 : holds_some events action = true := (holds_some_iff _ _).mpr ⟨hold, h⟩
  have h2 : holds events action hold = true := (holds_iff _ _ _).mpr h
  have h3 : no_older_could_run events action = true := (no_older_iff _ _).mpr oldest
  have p1 := prop_the_oldest_starts_or_holds_devices_still.holds events action
  simp only [prop_the_oldest_starts_or_holds_devices_still, CStyle.CCond.isTrue, h1, h3] at p1
  cases hs : starts_next events action
  · refine .inr ?_
    have : holds_some (and_then events starting) action = true := by simpa [hs] using p1
    obtain ⟨now, hn⟩ := (holds_some_iff _ _).mp this
    have h4 : holds (and_then events starting) action now = true := (holds_iff _ _ _).mpr hn
    have p2 := prop_the_oldest_waits_only_for_what_it_holds.holds events action now
    have p3 := prop_the_oldest_waits_for_no_more.holds events action hold now
    simp only [prop_the_oldest_waits_only_for_what_it_holds, CStyle.CCond.isTrue, h1, h3, h4] at p2
    simp only [prop_the_oldest_waits_for_no_more, CStyle.CCond.isTrue, h2, h3, h4] at p3
    refine ⟨now, hn, of_decide_eq_true (show Platform.is_less 0 (busy_of (and_then events starting) now) = true by simpa using p2), ?_⟩
    by_cases hl : Platform.is_less (busy_of (and_then events starting) now) (busy_of events hold) = true
    · exact .inr (of_decide_eq_true hl)
    · simp [hl, Platform.is_same_count] at p3
      exact .inl p3
  · refine .inl ?_
    simpa [starts_next] using hs

theorem what_is_held_becomes_free (events : List Event) (event : Event) (action : Nat) (hold : Hold)
    (h : (after events).holds action hold) (other : event ≠ .start) (stays : event ≠ .leave action)
    (there : event ≠ .lose hold.worker) :
    let before := hold.busy (after events).queue.workers
    let now := hold.busy (after (events ++ [event])).queue.workers
    (after (events ++ [event])).holds action hold ∧ now ≤ before ∧
      ∀ r ∈ (after events).running, event = .leave r.action → r.worker.id = hold.worker →
        (∃ d < r.worker.shape.n_devices.toNat, r.gets[d]! ≠ 0 ∧ hold.gets[d]! ≠ 0) → now < before := by
  have h1 : holds events action hold = true := (holds_iff _ _ _).mpr h
  have h2 : is_starting event = false := by cases event <;> simp_all [is_starting]
  have h3 : is_leaving_of event action = false := by cases event <;> simp_all [is_leaving_of]
  have h4 : is_losing_of event (worker_held hold) = false := by cases event <;> simp_all [is_losing_of, worker_held]
  have p1 := prop_what_is_held_stays_held.holds events event action hold
  have p2 := prop_no_more_of_what_is_held_becomes_busy.holds events event action hold
  simp only [prop_what_is_held_stays_held, CStyle.CCond.isTrue, h1, h2, h3, h4] at p1
  simp only [prop_no_more_of_what_is_held_becomes_busy, CStyle.CCond.isTrue, h1, h2, h3, h4] at p2
  refine ⟨(holds_iff (events ++ [event]) action hold).mp (by simpa [and_then] using p1),
    of_decide_eq_true (show Platform.is_at_most (busy_of (and_then events event) hold) (busy_of events hold) = true by simpa using p2),
    fun r hr e same some => ?_⟩
  subst e
  have h5 : runs_as events r = true := by simpa [runs_as] using hr
  have h6 : is_same_action (its_action r) action = false := by
    simpa [is_same_action, its_action] using fun e => stays (by rw [e])
  have h7 : is_held_on_worker_of hold r = true := by simp [is_held_on_worker_of, same]
  have h8 : has_one_that_is_held r hold = true := (has_one_iff r hold).mpr some
  have p3 := prop_less_of_what_is_held_is_busy_once_an_action_is_done.holds events action hold r
  simp only [prop_less_of_what_is_held_is_busy_once_an_action_is_done, CStyle.CCond.isTrue, h1, h5, h6, h7, h8] at p3
  exact of_decide_eq_true
    (show Platform.is_less (busy_of (and_then events (leaving (its_action r))) hold) (busy_of events hold) = true by simpa using p3)

theorem busy_says_how_many_are_not_free (events : List Event) (hold : Hold) (w : Worker)
    (hw : w ∈ (after events).queue.workers) (same : w.id = hold.worker) :
    hold.busy (after events).queue.workers = (List.range w.shape.n_devices.toNat).countP
      fun (d : Nat) => hold.gets[d]! != 0 && !w.free[d]! := by
  have h1 : is_worker events w = true := (is_worker_iff _ w).mpr hw
  have := prop_what_is_busy_is_held_and_not_free.holds events hold w
  simpa [prop_what_is_busy_is_held_and_not_free, CStyle.CCond.isTrue, h1, number_of, worker_held, same, Platform.is_same_count, busy_of,
    held_and_not_free] using this

theorem starts_say_what_was_free (events : List Event) (s : Start) (later earlier : List Start)
    (hs : (after events).queue.start.2 = later ++ s :: earlier)
    (d : Nat) (hd : d < s.worker.shape.n_devices.toNat) :
    s.worker.free[d]! = true ↔ ¬∃ r ∈ earlier ++ (after events).running,
      r.worker.id = s.worker.id ∧ r.gets[d]! ≠ 0 := by
  obtain ⟨e, lt⟩ := fits hd
  have h1 : starts_next_in_order events later s earlier = true := by simp [starts_next_in_order, hs]
  have h2 : is_device_of (its_worker s) d.toUInt32 = true := decide_eq_true lt
  have := prop_a_start_says_what_was_free_on_its_worker.holds events later s earlier d.toUInt32
  simp only [prop_a_start_says_what_was_free_on_its_worker, CStyle.CCond.isTrue, h1, h2] at this
  have : is_free (its_worker s) d.toUInt32 = !is_taken_before events earlier s d.toUInt32 := by simpa using this
  simp only [is_free, is_taken_before, its_worker, e] at this
  rw [this]
  simp only [Bool.not_eq_true', List.any_eq_false, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, not_and, Decidable.not_not,
    not_exists]

theorem the_oldest_goes_first (events : List Event) (s : Start)
    (hs : s ∈ (after events).queue.start.2) (action : Nat) (request : device_request)
    (older : action < s.action) (h : (after (events ++ [.start])).waits action request)
    (hr : request_valid request = true) (hw : shape_valid s.worker.shape = true)
    (gets : Array UInt32) (ok : Placement.is_good s.worker.shape s.worker.free request gets = true) :
    ∃ oldest hold, oldest < action ∧ (after (events ++ [.start])).holds oldest hold ∧
      hold.worker = s.worker.id ∧
      ∃ d < s.worker.shape.n_devices.toNat, gets[d]! ≠ 0 ∧ hold.gets[d]! ≠ 0 := by
  have h1 : starts_next_as events s = true := by simpa [starts_next_as] using hs
  have h2 : is_older action (its_action s) = true := decide_eq_true older
  have h3 : waits_for (and_then events starting) action request = true := (waits_for_iff _ _ _).mpr h
  have h4 : shape_valid (shape_of (its_worker s)) = true := hw
  have h5 : would_do_now (its_worker s) request gets = true := ok
  have := prop_the_oldest_goes_first.holds events s action request gets
  simp only [prop_the_oldest_goes_first, CStyle.CCond.isTrue, h1, h2, h3, h4, h5, hr] at this
  exact (older_holds_iff (events ++ [.start]) action s.worker gets).mp (by simpa [and_then, starting, its_worker] using this)

theorem one_part_goes_where_groups_stay_whole (request : device_request) (able : List Nat)
    (holds : List Hold) (workers : List Worker) (one : request.n_parts = 1)
    (w : Worker) (gets : Array UInt32) (h : find request able holds none workers = some (w, gets))
    (v : Worker) (hv : v ∈ workers) (ha : v.id ∈ able) (hs : shape_valid v.shape = true)
    (other : Array UInt32) (does : Placement.is_good v.shape (v.open holds) request other = true)
    (without : Placement.breaks_no_group v.shape (v.open holds) other = true) :
    Placement.breaks_no_group w.shape (w.open holds) gets = true := by
  have h1 : asks_for_one_part request = true := by simp [asks_for_one_part, one]
  have h2 : is_chosen request able holds workers w gets = true := by simp [is_chosen, h]
  have h3 : is_among v workers = true := by simpa [is_among] using hv
  have h4 : is_able able v = true := by simpa [is_able] using ha
  have h5 : shape_valid (shape_of v) = true := hs
  have h6 : would_do_where_open v holds request other = true := does
  have h7 : leaves_groups_whole v holds other = true := without
  have := prop_one_part_goes_where_groups_stay_whole.holds request able holds workers w gets v other
  simp only [prop_one_part_goes_where_groups_stay_whole, CStyle.CCond.isTrue, h1, h2, h3, h4, h5, h6, h7] at this
  simpa [leaves_groups_whole] using this

theorem open_devices_are_free_and_not_held (w : Worker) (holds : List Hold)
    (hw : w.holders.size = w.shape.n_devices.toNat) (d : Nat) (hd : d < w.shape.n_devices.toNat) :
    (w.open holds)[d]! = true ↔
      w.free[d]! = true ∧ ¬∃ h ∈ holds, h.worker = w.id ∧ h.gets[d]! ≠ 0 := by
  obtain ⟨e, lt⟩ := fits hd
  have h1 : says_who_has_each_device w = true := by simp [says_who_has_each_device, hw]
  have h2 : is_device_of w d.toUInt32 = true := decide_eq_true lt
  have := prop_a_device_is_open_if_it_is_free_and_not_held.holds w holds d.toUInt32
  simp only [prop_a_device_is_open_if_it_is_free_and_not_held, CStyle.CCond.isTrue, h1, h2] at this
  have : is_open w holds d.toUInt32 = (is_free w d.toUInt32 && !is_held_by_one_of holds w d.toUInt32) := by simpa using this
  simp only [is_open, is_free, is_held_by_one_of, e] at this
  rw [this]
  simp

theorem accepts_what_could_run (events : List Event) (request : device_request) :
    (after events).queue.accepts request = true ↔ request_valid request = true ∧
      ∃ w ∈ (after events).queue.workers, couldRun w.shape request = true := by
  have := prop_an_action_is_let_in_if_some_worker_could_run_it.holds events request
  simp only [prop_an_action_is_let_in_if_some_worker_could_run_it, CStyle.CCond.isTrue] at this
  have : is_let_in events request = (request_valid request && some_worker_could_run events request) := by simpa using this
  simp only [is_let_in] at this
  rw [this]
  simp [some_worker_could_run]

theorem couldRun_says_if_it_could (shape : worker_shape) (request : device_request)
    (hs : shape_valid shape = true) (hr : request_valid request = true) :
    couldRun shape request = true ↔
      ∃ gets : Array UInt32, Placement.is_good shape (allFree shape) request gets = true := by
  constructor
  · intro hc
    have h3 : could_run shape request = true := hc
    have := prop_a_worker_that_could_run_something_has_devices_for_it.holds shape request
    simp only [prop_a_worker_that_could_run_something_has_devices_for_it, CStyle.CCond.isTrue, hs, hr, h3] at this
    exact ⟨_, by simpa [would_do_with_nothing_to_do] using this⟩
  · rintro ⟨gets, hg⟩
    have h3 : would_do_with_nothing_to_do shape request gets = true := hg
    have := prop_a_worker_with_devices_for_something_could_run_it.holds shape request gets
    simp only [prop_a_worker_with_devices_for_something_could_run_it, CStyle.CCond.isTrue, hs, hr, h3] at this
    simpa [could_run] using this

theorem free_devices_are_nobodys (events : List Event) (w : Worker)
    (hw : w ∈ (after events).queue.workers)
    (d : Nat) (hd : d < w.shape.n_devices.toNat) :
    w.free[d]! = true ↔
      ¬∃ r ∈ (after events).running, r.worker.id = w.id ∧ r.gets[d]! ≠ 0 := by
  obtain ⟨e, lt⟩ := fits hd
  have h1 : is_worker events w = true := (is_worker_iff _ w).mpr hw
  have h2 : is_device_of w d.toUInt32 = true := decide_eq_true lt
  have := prop_a_device_is_free_if_no_action_that_runs_has_it.holds events w d.toUInt32
  simp only [prop_a_device_is_free_if_no_action_that_runs_has_it, CStyle.CCond.isTrue, h1, h2] at this
  have : is_free w d.toUInt32 = !is_taken_by_running events w d.toUInt32 := by simpa using this
  simp only [is_free, is_taken_by_running, e] at this
  rw [this]
  simp

end Schedule.Replaced
