module

public import spec.claims.Schedule
import all spec.claims.Schedule
import all spec.claims.Platform
import all impl.Schedule
import all spec.claims.Schedule.History
public import impl.proofs.Schedule
public import impl.proofs.Schedule.Keys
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

/-- What the properties call open is what the queue calls so, for each device of a worker. -/
theorem open_same (w : Worker) (holds : List Hold) {d : Nat} (hd : d < w.shape.n_devices.toNat) :
    (what_is_open w holds)[d]! = (w.open holds)[d]! := by
  have h1 : (what_is_open w holds)[d]! =
      (w.free[d]! && !holds.any fun k => k.worker == w.id && k.gets[d]! != 0) := by simp [what_is_open, hd]
  rw [h1]
  by_cases hz : d < w.holders.size
  · rw [Worker.open, once_eq w _ _ hz]
    have h2 : w.free[d]! = w.holders[d]!.isNone := by simp [Worker.free, hz]
    rw [h2, List.any_filter]
    cases w.holders[d]! <;> simp [Bool.and_comm]
  · have h2 : w.free[d]! = false := by simp [Worker.free, hz]
    have h3 : (w.open holds)[d]! = false := by simp [Worker.open, Worker.once, hz]
    rw [h2, h3]; rfl

theorem would_do_open (w : Worker) (holds : List Hold) (r : device_request) (gets : Array UInt32) :
    Placement.is_good w.shape (what_is_open w holds) r gets = Placement.is_good w.shape (w.open holds) r gets := by
  rw [Bool.eq_iff_iff]
  exact ⟨ok_mono fun d hd h => open_same w holds hd ▸ h, ok_mono fun d hd h => (open_same w holds hd).symm ▸ h⟩

theorem whole_open (w : Worker) (holds : List Hold) (gets : Array UInt32) :
    Placement.breaks_no_group w.shape (what_is_open w holds) gets = Placement.breaks_no_group w.shape (w.open holds) gets := by
  have same (g : Nat) : Placement.breaks_group w.shape (what_is_open w holds) gets g.toUInt32 =
      Placement.breaks_group w.shape (w.open holds) gets g.toUInt32 := by
    rw [Bool.eq_iff_iff, Placement.breaks_group_iff, Placement.breaks_group_iff]
    refine and_congr_left fun _ => forall_congr' fun d => forall_congr' fun hd => ?_
    rw [open_same w holds hd]
  rw [Bool.eq_iff_iff, Placement.breaks_none_iff, Placement.breaks_none_iff]
  exact forall_congr' fun g => forall_congr' fun _ => by rw [same g]

theorem room_open (w : Worker) (holds : List Hold) (r : device_request) :
    (Placement.place w.shape (what_is_open w holds) r).isSome = (Placement.place w.shape (w.open holds) r).isSome := by
  by_cases hs : shape_valid w.shape = true <;> by_cases hr : request_valid r = true
  · rw [Bool.eq_iff_iff]
    constructor <;> intro h <;> obtain ⟨g, hg⟩ := Option.isSome_iff_exists.mp h
    · exact (Placement.place_spec hs hr).2 ⟨g, would_do_open w holds r g ▸ (Placement.place_spec hs hr).1 g hg⟩
    · exact (Placement.place_spec hs hr).2 ⟨g, (would_do_open w holds r g).symm ▸ (Placement.place_spec hs hr).1 g hg⟩
  all_goals
    cases h1 : Placement.place w.shape (what_is_open w holds) r with
    | some g => have := place_valid h1; simp_all
    | none =>
      cases h2 : Placement.place w.shape (w.open holds) r with
      | some g => have := place_valid h2; simp_all
      | none => rfl

/-- How many of the devices that are held are busy is what the queue counts. -/
theorem busy_of_eq (h : queue_history) (k : Hold) : busy_of h k = k.busy (after h).queue.workers := by
  unfold busy_of
  cases hf : (after h).queue.workers.find? (·.id == k.worker) with
  | none => simp [Hold.busy, hf]
  | some w =>
    have hw := List.mem_of_find?_eq_some hf
    have e : w.id = k.worker := by simpa using List.find?_some hf
    simp only [held_and_not_free]
    exact (busy_says h hw e).symm

/-- With which key an action that waits says `exclusive` is the claim of its line. -/
theorem claim_of_line (h : queue_history) {l : Line} (hl : l ∈ (after h).queue.lines) {a : Nat} (ha : a ∈ l.waiting) :
    (∀ k, waits_exclusive_with h a k = true ↔ l.claim = some k) ∧ (waits_exclusive h a = true ↔ l.claim.isSome = true) := by
  have one {m : Line} (hm : m ∈ (after h).queue.lines) (hb : a ∈ m.waiting) : m = l := apart_eq (after_good h) hm hl hb ha
  constructor
  · intro k
    simp only [waits_exclusive_with, List.any_eq_true, Bool.and_eq_true, List.contains_iff_mem, beq_iff_eq]
    exact ⟨fun ⟨m, hm, hb, hc⟩ => one hm hb ▸ hc, fun hc => ⟨l, hl, ha, hc⟩⟩
  · simp only [waits_exclusive, List.any_eq_true, Bool.and_eq_true, List.contains_iff_mem]
    exact ⟨fun ⟨m, hm, hb, hc⟩ => one hm hb ▸ hc, fun hc => ⟨l, hl, ha, hc⟩⟩

/-- A worker that the queue has closed to a key is closed to it in the words of the properties: some action that came is before
the action there. The worker may be one as it was before something started there. -/
theorem closed_key_means (h : queue_history) {a : Nat} {key : Affinity.Key} {w : Worker}
    (hv : ∃ v ∈ (after h).queue.workers, v.id = w.id ∧ v.shape = w.shape)
    (ht : ∀ t ∈ w.tenants, ∃ r ∈ (after h).running, r.worker.id = w.id ∧ r.action = t.1 ∧ r.claim = some t.2)
    (hc : w.closed (after h).queue.lines a (some key) = true) : is_closed_to_key h a key w = true := by
  have hg := after_good h
  simp only [is_closed_to_key, List.any_eq_true]
  rcases (closed_iff ..).mp hc with ⟨t, h1, h2⟩ | ⟨b, h1, h2, h3, k, h4, h5⟩
  · obtain ⟨r, hr, e1, e2, e3⟩ := ht t h1
    refine ⟨_, (hg.does r (hg.ran r hr)).1, ?_⟩
    simp only [is_before_on, runs_exclusive_with_another_key_on, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, beq_iff_eq,
      Option.any_eq_true, bne_iff_ne, ne_eq]
    exact .inl ⟨r, hr, ⟨rfl, e1⟩, t.2, e3, h2⟩
  · refine ⟨_, (hg.lines b h1).asked _ (first_mem b), ?_⟩
    obtain ⟨v, hv, e1, e2⟩ := hv
    obtain ⟨u, hu, e3, h6⟩ := ((hg.lines b h1).able _).mp h3
    obtain rfl := unique_id hg.workers.ids hu hv (e3.trans e1.symm)
    simp only [is_before_on, waits_exclusive_with_another_key_for, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, List.contains_iff_mem, Option.any_eq_true, bne_iff_ne, ne_eq]
    exact .inr ⟨h2, b, h1, ⟨first_mem b, k, h4, h5⟩, e2 ▸ h6⟩

theorem closed_means (h : queue_history) {a : Nat} {w : Worker}
    (hv : ∃ v ∈ (after h).queue.workers, v.id = w.id ∧ v.shape = w.shape)
    (ht : ∀ t ∈ w.tenants, ∃ r ∈ (after h).running, r.worker.id = w.id ∧ r.action = t.1 ∧ r.claim = some t.2)
    (hc : ClosedTo (after h) a w) : is_closed_to h a w = true := by
  obtain ⟨l, hl, ha, hc⟩ := hc
  simp only [is_closed_to, List.any_eq_true, Bool.and_eq_true, List.contains_iff_mem, Option.any_eq_true]
  cases hk : l.claim with
  | none => rw [hk] at hc; cases hc
  | some key => exact ⟨l, hl, ha, key, hk, closed_key_means h hv ht (hk ▸ hc)⟩

/-- A worker that is there has as tenants what runs on it with a claim. -/
theorem worker_known (h : queue_history) {w : Worker} (hw : w ∈ (after h).queue.workers) :
    (∃ v ∈ (after h).queue.workers, v.id = w.id ∧ v.shape = w.shape) ∧
      ∀ t ∈ w.tenants, ∃ r ∈ (after h).running, r.worker.id = w.id ∧ r.action = t.1 ∧ r.claim = some t.2 :=
  ⟨⟨w, hw, rfl, rfl⟩, fun t ht => ((after_good h).workers.tenants w hw t).mp ht⟩

/-- The worker of what starts next is there after that, with the shape it has, and its tenants run then. -/
theorem start_known (h : queue_history) {s : Start} (hs : s ∈ (after h).queue.start.2) :
    (∃ v ∈ (after (h ++ [.start])).queue.workers, v.id = s.worker.id ∧ v.shape = s.worker.shape) ∧
      ∀ t ∈ s.worker.tenants, ∃ r ∈ (after (h ++ [.start])).running,
        r.worker.id = s.worker.id ∧ r.action = t.1 ∧ r.claim = some t.2 := by
  refine ⟨?_, start_tenants h hs⟩
  obtain ⟨-, hsame, h3⟩ := start_same (after h).queue
  have h4 := (h3 s hs).2
  have hq : (after (h ++ [.start])).queue = (after h).queue.start.1 := by rw [after_start]; rfl
  rw [← hsame, ← hq] at h4
  obtain ⟨v, hv, e⟩ := List.mem_map.mp h4
  exact ⟨v, hv, (Prod.mk.inj e).1, (Prod.mk.inj e).2⟩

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

#property prop_what_comes_later_has_a_larger_number by
  intro h r key a r2
  have h1 : came_with (and_then h (arriving r key)) (next_number h) r = true := by
    simp [came_with, and_then, arriving, next_number, after, History.next]
  have h2 : came_with h a r2 = true → is_older a (next_number h) = true := fun hc =>
    decide_eq_true ((after_good h).actions _ (by simpa [came_with] using hc))
  simp only [prop_what_comes_later_has_a_larger_number]
  by_cases h3 : came_with h a r2 = true <;> simp [CStyle.CCond.isTrue, h1, h3, h2]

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
  intro h w shape
  have key : is_there_with h w shape = (joined_with h w shape && !was_lost_number h w) := by
    have : (w, shape) ∈ (after h).queue.workers.map (fun v => (v.id, v.shape)) ↔
        (w, shape) ∈ (after h).joined.filter fun p => !(after h).lost.contains p.1 := by rw [(after_tied h).here]
    rw [Bool.eq_iff_iff]
    simp only [is_there_with, joined_with, was_lost_number, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem,
      Bool.not_eq_true', decide_eq_false_iff_not]
    simp only [List.mem_map, Prod.mk.injEq, List.mem_filter, List.contains_iff_mem, Bool.not_eq_true', decide_eq_false_iff_not] at this
    exact this
  simp [prop_the_workers_are_those_that_joined_and_were_not_lost, CStyle.CCond.isTrue, key]

#property prop_no_two_workers_have_one_number by
  intro h w
  have := countP_le_one (fun v : Worker => v.id) (after_good h).workers.ids w
  simp only [prop_no_two_workers_have_one_number, CStyle.CCond.isTrue, is_once_at_most, workers_numbered]
  exact decide_eq_true this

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
      shape_valid (shape_of w) = true → would_do_now w r gets = true →
      (older_holds_one_of (and_then h starting) a w gets || is_closed_to (and_then h starting) a w) = true :=
    fun hw hi hr hs hd => by
      rw [Bool.or_eq_true]
      have hm := (is_worker_iff _ w).mp hi
      refine (waits_for_a_reason h ((waits_for_iff _ a r).mp hw) hm hr hs hd).imp (older_holds_iff _ a w gets).mpr fun hc => ?_
      rw [and_then_start] at hm ⊢
      exact closed_means _ (worker_known _ hm).1 (worker_known _ hm).2 hc
  simp only [prop_nothing_waits_without_a_reason]
  by_cases h1 : waits_for (and_then h starting) a r = true <;> by_cases h2 : is_worker (and_then h starting) w = true <;>
    by_cases h3 : request_valid r = true <;> by_cases h4 : shape_valid (shape_of w) = true <;>
    by_cases h5 : would_do_now w r gets = true <;> simp [CStyle.CCond.isTrue, h1, h2, h3, h4, h5, key]

#property prop_the_oldest_goes_first by
  intro h s a r gets
  have key : starts_next_as h s = true → is_older a (its_action s) = true → waits_for (and_then h starting) a r = true →
      request_valid r = true → shape_valid (shape_of (its_worker s)) = true → would_do_now (its_worker s) r gets = true →
      (older_holds_one_of (and_then h starting) a (its_worker s) gets || is_closed_to (and_then h starting) a (its_worker s)) = true :=
    fun hs ho hw hr hv hd => by
      rw [Bool.or_eq_true]
      have hm : s ∈ (after h).queue.start.2 := by simpa [starts_next_as] using hs
      refine (oldest_first h hm (of_decide_eq_true ho : a < s.action) ((waits_for_iff _ a r).mp hw) hr hv hd).imp
        (older_holds_iff _ a _ gets).mpr fun hc => ?_
      rw [and_then_start]
      exact closed_means _ (start_known h hm).1 (start_known h hm).2 hc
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
      (oldest_of_its_line_holds (and_then h starting) a || many_older_hold_a_kind_it_asks_for (and_then h starting) a r ||
        is_closed_to (and_then h starting) a w) = true :=
    fun hw ho hi hc => by
      have hg := after_good (h ++ [.start])
      have hm := (is_worker_iff _ w).mp hi
      obtain ⟨l, hl, ha, rfl, hle, hold⟩ := overtaken_line h ((waits_for_iff _ a _).mp hw)
        (by simpa [was_overtaken_often, was_overtaken_often_with, and_then_start] using ho) hm hc
      rw [Bool.or_eq_true, Bool.or_eq_true]
      rcases hold with hold | many | closed
      · refine .inl (.inl ?_)
        simp only [oldest_of_its_line_holds, List.any_eq_true, Bool.and_eq_true, List.contains_iff_mem]
        exact ⟨l, hl, ha, hold⟩
      rotate_left
      · rw [and_then_start] at hm ⊢
        exact .inr (closed_means _ (worker_known _ hm).1 (worker_known _ hm).2 closed)
      · refine .inl (.inr ?_)
        simp only [many_older_hold_a_kind_it_asks_for, older_holders_of_a_kind_it_asks_for]
        refine decide_eq_true (Nat.le_trans many ?_)
        rw [rivalsOf_eq]
        -- The lines that count are among those that hold devices of a kind that it asks for, for an action that is older than `a`.
        let P : Line → Bool := fun m =>
          m.first < a && m.hold.any fun k => has_a_kind_asked_for_where_it_could_run (and_then h starting) k l.request
        have sub : ((after (h ++ [.start])).queue.lines.filter fun m =>
            m.first < l.first && m.hold.any (l.rival (after (h ++ [.start])).queue.workers)).length ≤
            ((after (h ++ [.start])).queue.lines.filter P).length := by
          rw [← List.countP_eq_length_filter, ← List.countP_eq_length_filter]
          refine List.countP_mono_left fun m _ hm => ?_
          simp only [P, Bool.and_eq_true, decide_eq_true_eq, Option.any_eq_true] at hm ⊢
          obtain ⟨hlt, k, hk, hable⟩ := hm
          refine ⟨Nat.lt_of_lt_of_le hlt hle, k, hk, ?_⟩
          simp only [Line.rival, Bool.and_eq_true, List.any_eq_true, beq_iff_eq, List.contains_iff_mem] at hable
          obtain ⟨hable, v, hv, e, hserves⟩ := hable
          rw [serves_eq] at hserves
          simp only [has_a_kind_asked_for_where_it_could_run, and_then_start, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
          exact ⟨v, hv, ⟨e, (hg.lines l hl).could hg.workers.ids v hv (e ▸ hable)⟩, hserves⟩
        refine Nat.le_trans sub ?_
        have firsts : (after (h ++ [.start])).queue.lines.Pairwise fun m n => m.first ≠ n.first :=
          hg.apart.imp fun {m n} hmn (e : m.first = n.first) => hmn _ (first_mem m) (e ▸ first_mem n)
        have := length_le_countP_range (fun o => holds_a_kind_asked_for_where_it_could_run (and_then h starting) o l.request) a
          (((after (h ++ [.start])).queue.lines.filter P).map (·.first))
          (List.pairwise_map.mpr (firsts.sublist List.filter_sublist)) fun o ho => by
            obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ho
            obtain ⟨hm, hP⟩ := List.mem_filter.mp hm
            simp only [P, Bool.and_eq_true, decide_eq_true_eq] at hP
            refine ⟨hP.1, ?_⟩
            simp only [holds_a_kind_asked_for_where_it_could_run, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
            exact ⟨m, hm, rfl, hP.2⟩
        simpa using this
  simp only [prop_what_is_overtaken_often_holds_devices]
  by_cases h1 : waits_for (and_then h starting) a r = true <;> by_cases h2 : was_overtaken_often (and_then h starting) a r = true <;>
    by_cases h3 : is_worker (and_then h starting) w = true <;> by_cases h4 : could_run (shape_of w) r = true <;>
    first
    | (have := key h1 h2 h3 h4; rw [Bool.or_eq_true, Bool.or_eq_true] at this
       rcases this with (k | k) | k <;> simp [CStyle.CCond.isTrue, h1, h2, h3, h4, k])
    | simp [CStyle.CCond.isTrue, h1, h2, h3, h4]

#property prop_only_what_is_overtaken_often_holds_devices by
  intro h a r
  have key : holds_some h a = true → waits_for h a r = true → was_overtaken_often h a r = true := fun hh hw => by
    obtain ⟨k, hk⟩ := (holds_some_iff h a).mp hh
    simpa [was_overtaken_often, was_overtaken_often_with] using holds_often h hk ((waits_for_iff h a r).mp hw)
  simp only [prop_only_what_is_overtaken_often_holds_devices]
  by_cases h1 : holds_some h a = true <;> by_cases h2 : waits_for h a r = true <;> simp [CStyle.CCond.isTrue, h1, h2, key]

#property prop_an_action_is_overtaken_16_times_before_it_holds_devices by
  decide

#property prop_one_older_action_that_holds_devices_keeps_none_from_it by
  decide

#property prop_only_the_oldest_of_a_request_holds_devices by
  intro h a b r k
  have key : holds_some h a = true → waits_for h a r = true → waits_for h b r = true →
      ((waits_exclusive_with h a k && waits_exclusive_with h b k) || (!waits_exclusive h a && !waits_exclusive h b)) = true →
      is_older b a = false := fun hh ha hb hc => by
    have hg := after_good h
    obtain ⟨_, l, hl, rfl, -⟩ := (holds_some_iff h _).mp hh
    obtain ⟨m, hm, h1, rfl⟩ := (waits_for_iff h _ r).mp ha
    obtain ⟨n, hn, h2, e⟩ := (waits_for_iff h b _).mp hb
    obtain rfl := apart_eq hg hl hm (first_mem l) h1
    obtain ⟨c1, c2⟩ := claim_of_line h hl h1
    obtain ⟨c3, c4⟩ := claim_of_line h hn h2
    have ec : n.claim = l.claim := by
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, c1, c2, c3, c4] at hc
      rcases hc with ⟨h3, h4⟩ | ⟨h3, h4⟩
      · rw [h3, h4]
      · cases hx : l.claim <;> cases hy : n.claim <;> simp_all
    have : n = l := by
      have hp := hg.asks
      generalize (after h).queue.lines = lines at hp hl hn
      induction hp with
      | nil => cases hl
      | cons h3 _ ih =>
        rcases List.mem_cons.mp hl with rfl | hl' <;> rcases List.mem_cons.mp hn with rfl | hn'
        · rfl
        · exact absurd ec ((h3 n hn').resolve_left (fun h => h e.symm) |> Ne.symm)
        · exact absurd ec ((h3 l hl').resolve_left (fun h => h e))
        · exact ih hl' hn'
    subst this
    simpa [is_older] using first_le (hg.lines n hn) h2
  simp only [prop_only_the_oldest_of_a_request_holds_devices]
  by_cases h1 : holds_some h a = true <;> by_cases h2 : waits_for h a r = true <;> by_cases h3 : waits_for h b r = true <;>
    try (simp [CStyle.CCond.isTrue, h1, h2, h3]; done)
  by_cases h4 : ((waits_exclusive_with h a k && waits_exclusive_with h b k) || (!waits_exclusive h a && !waits_exclusive h b)) = true
  · have := key h1 h2 h3 h4
    simp [CStyle.CCond.isTrue, h1, h2, h3, this]
  · have h5 : (waits_exclusive_with h a k && waits_exclusive_with h b k) = false := by
      cases hx : (waits_exclusive_with h a k && waits_exclusive_with h b k) <;> simp_all
    have h6 : (!waits_exclusive h a && !waits_exclusive h b) = false := by
      cases hx : (!waits_exclusive h a && !waits_exclusive h b) <;> simp_all
    simp [CStyle.CCond.isTrue, h1, h2, h3, h5, h6]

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
  intro h later s earlier a r k d
  have key : starts_next_in_order h later s earlier = true → holds (and_then h starting) a k = true →
      waits_for (and_then h starting) a r = true → was_overtaken_often_with h earlier a r = true →
      is_older a (its_action s) = true → is_held_on_worker_of k s = true →
      is_device_of (its_worker s) d = true → is_held k d = true → is_given s d = false := fun hs hh hw ho hy he hd hk => by
    simp only [is_given, is_held, bne_iff_ne, ne_eq] at hk ⊢
    simpa using held_is_not_given h ((holds_iff _ a k).mp hh) ((waits_for_iff _ a r).mp hw)
      (by simpa [starts_next_in_order] using hs) (by simpa [was_overtaken_often_with] using ho) (of_decide_eq_true hy : a < s.action)
      (show k.worker = s.worker.id by simpa [is_held_on_worker_of] using he).symm d.toNat
      (device_lt.mp (of_decide_eq_true hd : d < s.worker.shape.n_devices)) hk
  simp only [prop_younger_ones_do_not_get_what_is_held]
  by_cases h4 : starts_next_in_order h later s earlier = true <;> by_cases h1 : holds (and_then h starting) a k = true <;>
    by_cases h2 : waits_for (and_then h starting) a r = true <;> by_cases h3 : was_overtaken_often_with h earlier a r = true <;>
    by_cases h5 : is_older a (its_action s) = true <;> by_cases h6 : is_held_on_worker_of k s = true <;>
    by_cases h7 : is_device_of (its_worker s) d = true <;> by_cases h8 : is_held k d = true <;>
    simp [CStyle.CCond.isTrue, h1, h2, h3, h4, h5, h6, h7, h8, key]

/-! ## What is held becomes free -/

namespace Schedule.Means

/-- What the oldest that holds devices does with a `start`, in the words of the properties. -/
theorem oldest_then (h : queue_history) (a : Nat) (before : Hold) (hh : holds h a before = true) (ho : no_older_could_run h a = true) :
    starts_next h a = true ∨ ∃ now, holds (and_then h starting) a now = true ∧ 0 < busy_of (and_then h starting) now ∧
      (now = before ∧ busy_of (and_then h starting) now = busy_of h before ∨ busy_of (and_then h starting) now < busy_of h before) := by
  simp only [busy_of_eq]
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
    simp only [Platform.is_at_most, busy_of_eq, and_then]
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
      simp only [Platform.is_less, busy_of_eq, and_then, leaving, its_action]
      exact decide_eq_true this
  simp only [prop_less_of_what_is_held_is_busy_once_an_action_is_done]
  by_cases h1 : holds h a k = true <;> by_cases h2 : runs_as h s = true <;> by_cases h3 : is_same_action (its_action s) a = true <;>
    by_cases h4 : is_held_on_worker_of k s = true <;> by_cases h5 : has_one_that_is_held s k = true <;> simp_all [CStyle.CCond.isTrue]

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
    simp only [would_do_where_open, leaves_groups_whole, would_do_open, whole_open] at h6 h7 ⊢
    exact find_breaks_none (by simpa [asks_for_one_part] using h1) hf (by simpa [is_among] using h3) (by simpa [is_able] using h4)
      h6 h7 h5
  simp only [prop_one_part_goes_where_groups_stay_whole]
  by_cases h1 : asks_for_one_part r = true <;> by_cases h2 : is_chosen r able holds workers w gets = true <;>
    by_cases h3 : is_among v workers = true <;> by_cases h4 : is_able able v = true <;>
    by_cases h5 : shape_valid (shape_of v) = true <;> by_cases h6 : would_do_where_open v holds r other = true <;>
    by_cases h7 : leaves_groups_whole v holds other = true <;> simp [CStyle.CCond.isTrue, h1, h2, h3, h4, h5, h6, h7, key]

#witness witness_nothing_is_let_in_without_workers

/-! ## Where an action with a key goes -/

namespace Schedule.Means

theorem is_home_iff (h : queue_history) (k : Affinity.Key) (w : Nat) :
    is_home_of h k w = true ↔ (k, w) ∈ (after h).queue.homes := by
  simp only [is_home_of, beq_iff_eq]
  exact lookup_iff (after_keyed h).once k w

theorem has_key_iff (h : queue_history) (a : Nat) (k : Affinity.Key) :
    has_key h a k = true ↔ (after h).queue.keys[a]? = some k := by
  simp [has_key]

/-- What waits is what the queue may have a key for. -/
theorem waits_keyed (h : queue_history) (a : Nat) : waits h a = true ↔
    (∃ r, (a, r) ∈ (after h).arrived) ∧ a ∉ (after h).left ∧ ∀ s ∈ (after h).starts, s.action ≠ a := by
  rw [waits_iff]
  constructor
  · rintro ⟨r, hr⟩
    obtain ⟨h1, h2, h3⟩ := what_waits h hr
    exact ⟨⟨r, h1⟩, h2, h3⟩
  · rintro ⟨⟨r, h1⟩, h2, h3⟩
    rcases nothing_forgotten h _ h1 with hw | ⟨s, hs, e⟩ | hl
    · exact ⟨r, hw⟩
    · exact absurd e (h3 s hs)
    · exact absurd hl h2

end Schedule.Means

#property prop_no_home_is_remembered_at_first by
  intro k w
  simp [prop_no_home_is_remembered_at_first, CStyle.CCond.isTrue, is_home_of, no_events, after]

#property prop_an_action_that_waits_has_the_key_that_it_came_with by
  intro h a k
  have key : waits h a = true → has_key h a k = came_with_key h a k := fun hw => by
    obtain ⟨-, h2, h3⟩ := (waits_keyed h a).mp hw
    rw [Bool.eq_iff_iff, has_key_iff, (after_keyed h).keys a k]
    simp only [came_with_key, List.contains_iff_mem]
    exact ⟨fun x => x.1, fun x => ⟨x, h2, h3⟩⟩
  simp only [prop_an_action_that_waits_has_the_key_that_it_came_with]
  by_cases h1 : waits h a = true <;> simp [CStyle.CCond.isTrue, h1, key]

#property prop_only_an_action_that_waits_has_a_key by
  intro h a k
  have key : waits h a = false → has_key h a k = false := fun hw => by
    refine Bool.eq_false_iff.mpr fun hk => ?_
    obtain ⟨h1, h2, h3⟩ := ((after_keyed h).keys a k).mp ((has_key_iff h a k).mp hk)
    have := (waits_keyed h a).mpr ⟨(after_keyed h).came _ h1, h2, h3⟩
    rw [hw] at this; cases this
  simp only [prop_only_an_action_that_waits_has_a_key]
  by_cases h1 : waits h a = true <;> simp_all [CStyle.CCond.isTrue]

#property prop_an_action_is_sent_to_the_home_of_its_key by
  intro h a k w
  have key : has_key h a k = true → is_sent_home_to h a w = is_home_of h k w := fun hk => by
    simp [is_sent_home_to, is_home_of, Queue.home, (has_key_iff h a k).mp hk]
  simp only [prop_an_action_is_sent_to_the_home_of_its_key]
  by_cases h1 : has_key h a k = true <;> simp [CStyle.CCond.isTrue, h1, key]

#property prop_an_action_without_a_key_is_sent_to_no_home by
  intro h a w
  have key : has_some_key h a = false → is_sent_home_to h a w = false := fun hk => by
    have : (after h).queue.keys[a]? = none := by
      cases e : (after h).queue.keys[a]? with
      | none => rfl
      | some k => simp [has_some_key, e] at hk
    simp [is_sent_home_to, Queue.home, this]
  simp only [prop_an_action_without_a_key_is_sent_to_no_home]
  by_cases h1 : has_some_key h a = true <;> simp_all [CStyle.CCond.isTrue]

#property prop_few_homes_are_remembered by
  intro h
  have : Platform.is_at_most (homes_remembered h) most_homes = true :=
    decide_eq_true (after_keyed h).few
  simp [prop_few_homes_are_remembered, CStyle.CCond.isTrue, this]

#property prop_a_home_is_remembered_for_1000_keys by
  decide

#property prop_a_home_is_a_worker_that_is_there by
  intro h k w
  have key : is_home_of h k w = true → is_number_of_worker h w = true := fun hh => by
    obtain ⟨v, hv, e⟩ := (after_keyed h).there _ ((is_home_iff h k w).mp hh)
    simp only [is_number_of_worker, List.any_eq_true, beq_iff_eq]
    exact ⟨v, hv, e⟩
  simp only [prop_a_home_is_a_worker_that_is_there]
  by_cases h1 : is_home_of h k w = true <;> simp [CStyle.CCond.isTrue, h1, key]

#property prop_an_action_starts_at_the_home_of_its_key_if_it_has_room_there by
  intro h s k w gets
  have key : starts_next_as h s = true → has_key h (its_action s) k = true → is_home_of h k (number_of w) = true →
      is_worker (and_then h starting) w = true → shape_valid (shape_of w) = true → request_valid (its_request s) = true →
      would_do_but_for_older (and_then h starting) (its_action s) w (its_request s) gets = true →
      is_closed_to_start (and_then h starting) s w = false → is_on_worker s w = true :=
    fun hs hk hh hw hv hr ok hopen => by
      replace ok : Placement.is_good w.shape (w.open (holdsOf (after (h ++ [.start])).queue.lines s.action)) s.request gets = true := by
        have e : held_for_older (h ++ [.start]) s.action = holdsOf (after (h ++ [.start])).queue.lines s.action := rfl
        simpa only [would_do_but_for_older, would_do_where_open, would_do_open, e, and_then_start, its_action, its_request] using ok
      have hc : couldRun w.shape s.request = true :=
        (couldRun_iff hr hv).mpr ⟨gets, ok_mono (fun d hd _ => allFree_free _ hd) ok⟩
      rcases starts_at_home h (by simpa [starts_next_as] using hs) ((is_worker_iff _ w).mp hw)
        (by have hk' : (after h).queue.keys[s.action]? = some k := (has_key_iff h _ k).mp hk
            rw [Queue.home, hk']
            simpa [is_home_of, number_of] using hh) hc with e | none | closed
      · simpa [is_on_worker] using e
      · have : (Placement.place w.shape (w.open (holdsOf (after (h ++ [.start])).queue.lines s.action)) s.request).isSome = true :=
          (Placement.place_spec hv hr).2 ⟨gets, ok⟩
        rw [none] at this; cases this
      · have hm := (is_worker_iff _ w).mp hw
        rw [and_then_start] at hm hopen
        cases hk' : s.claim with
        | none => rw [hk'] at closed; cases closed
        | some key =>
          have := closed_key_means _ (worker_known _ hm).1 (worker_known _ hm).2 (hk' ▸ closed)
          simp [is_closed_to_start, hk', this] at hopen
  simp only [prop_an_action_starts_at_the_home_of_its_key_if_it_has_room_there]
  by_cases h1 : starts_next_as h s = true <;> by_cases h0 : has_key h (its_action s) k = true <;>
    by_cases h2 : is_home_of h k (number_of w) = true <;>
    by_cases h3 : is_worker (and_then h starting) w = true <;> by_cases h4 : shape_valid (shape_of w) = true <;>
    by_cases h5 : request_valid (its_request s) = true <;>
    by_cases h6 : would_do_but_for_older (and_then h starting) (its_action s) w (its_request s) gets = true <;>
    by_cases h7 : is_closed_to_start (and_then h starting) s w = true <;>
    simp [CStyle.CCond.isTrue, h1, h0, h2, h3, h4, h5, h6, h7, key]

#property prop_where_an_action_of_a_key_starts_is_its_home by
  intro h later s earlier k
  have key : starts_next_in_order h later s earlier = true → has_key h (its_action s) k = true → none_has_key h later k = true →
      are_fewer_than_homes later = true → is_home_of (and_then h starting) k (number_of (its_worker s)) = true :=
    fun hs hk hn hf => by
      have e : (after h).queue.start.2 = later ++ s :: earlier := by simpa [starts_next_in_order] using hs
      have := learned_last (after h).queue later s earlier ((has_key_iff h _ k).mp hk)
        (fun t ht => by simpa [none_has_key] using (List.all_eq_true.mp hn) t ht) (of_decide_eq_true hf)
      rw [← e] at this
      refine (is_home_iff _ k _).mpr ?_
      rw [and_then_start, after_start]
      exact List.mem_of_mem_take this
  simp only [prop_where_an_action_of_a_key_starts_is_its_home]
  by_cases h1 : starts_next_in_order h later s earlier = true <;> by_cases h2 : has_key h (its_action s) k = true <;>
    by_cases h3 : none_has_key h later k = true <;> by_cases h4 : are_fewer_than_homes later = true <;>
    simp [CStyle.CCond.isTrue, h1, h2, h3, h4, key]

#property prop_a_home_is_remembered_until_its_worker_goes by
  intro h e k w
  have key : is_home_of h k w = true → is_starting e = false → is_losing_of e w = false →
      is_home_of (and_then h e) k w = true := fun hh h1 h2 => by
    have hm := (is_home_iff h k w).mp hh
    refine (is_home_iff _ k w).mpr ?_
    have ha : after (and_then h e) = (after h).next e := by simp [and_then, after]
    rw [ha]
    cases e with
    | start => simp [is_starting] at h1
    | arrive request key => show (k, w) ∈ ((after h).queue.arrive request key).homes; rw [arrive_homes]; exact hm
    | leave action => exact hm
    | join shape => exact hm
    | lose worker =>
      have : worker ≠ w := by simpa [is_losing_of] using h2
      exact List.mem_filter.mpr ⟨hm, by simpa using Ne.symm this⟩
  simp only [prop_a_home_is_remembered_until_its_worker_goes]
  by_cases h1 : is_home_of h k w = true <;> by_cases h2 : is_starting e = true <;> by_cases h3 : is_losing_of e w = true <;>
    simp_all [CStyle.CCond.isTrue]

#property prop_a_start_leaves_the_homes_of_other_keys by
  intro h k w
  have key : is_home_of h k w = true → none_that_starts_has_key h k = true → has_room_for_all_that_start h = true →
      is_home_of (and_then h starting) k w = true := fun hh hn hr => by
    have hk := after_keyed h
    refine (is_home_iff _ k w).mpr ?_
    rw [and_then_start, after_start]
    exact learned_keeps (after h).queue _ hk.few hk.once ((is_home_iff h k w).mp hh)
      (fun s hs => by simpa [none_that_starts_has_key, none_has_key] using (List.all_eq_true.mp hn) s hs) (of_decide_eq_true hr)
  simp only [prop_a_start_leaves_the_homes_of_other_keys]
  by_cases h1 : is_home_of h k w = true <;> by_cases h2 : none_that_starts_has_key h k = true <;>
    by_cases h3 : has_room_for_all_that_start h = true <;> simp [CStyle.CCond.isTrue, h1, h2, h3, key]

#property prop_an_action_without_room_at_home_goes_where_one_without_a_key_does by
  intro r able holds home workers w gets
  have key : has_room_at_home r able holds home workers = false →
      choose r able holds home workers = find r able holds none workers := fun hn => by
    simp only [has_room_at_home, room_open] at hn
    unfold choose
    split
    · rfl
    · next v hv =>
      rw [hv] at hn
      cases hp : Placement.place v.shape (v.open holds) r with
      | none => rfl
      | some g => simp [hp] at hn
  simp only [prop_an_action_without_room_at_home_goes_where_one_without_a_key_does]
  by_cases h1 : has_room_at_home r able holds home workers = true
  · simp [CStyle.CCond.isTrue, h1]
  · simp [CStyle.CCond.isTrue, h1, is_chosen_with_home, is_chosen, key (by simpa using h1)]

/-! ## Actions that say `exclusive` -/

namespace Schedule.Means

/-- What "before" means, in the words of `impl.proofs.Schedule`. -/
theorem before_iff (h : queue_history) (b a : Nat) (k : Affinity.Key) (w : Worker) : is_before_on h b a k w = true ↔
    (∃ s ∈ (after h).running, s.action = b ∧ s.worker.id = w.id ∧ ∃ k', s.claim = some k' ∧ k' ≠ k) ∨
    (b < a ∧ ∃ l ∈ (after h).queue.lines, b ∈ l.waiting ∧ (∃ k', l.claim = some k' ∧ k' ≠ k) ∧
      couldRun w.shape l.request = true) := by
  simp only [is_before_on, runs_exclusive_with_another_key_on, waits_exclusive_with_another_key_for, Bool.or_eq_true,
    List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, List.contains_iff_mem, Option.any_eq_true, bne_iff_ne,
    ne_eq, and_assoc]

end Schedule.Means

#property prop_no_worker_is_closed_at_first by
  intro a k w
  simp [prop_no_worker_is_closed_at_first, is_closed_to_key, no_events, after, History.next]

#property prop_an_action_waits_as_exclusive_if_it_came_so by
  intro h a k
  have key : waits h a = true → waits_exclusive_with h a k = came_exclusive_with h a k := fun hw => by
    obtain ⟨r, l, hl, ha, -⟩ := (waits_iff h a).mp hw
    rw [Bool.eq_iff_iff, (claim_of_line h hl ha).1 k, (after_claimed h).lines l hl a ha k]
    simp [came_exclusive_with]
  simp only [prop_an_action_waits_as_exclusive_if_it_came_so]
  by_cases h1 : waits h a = true <;> simp [CStyle.CCond.isTrue, h1, key]

#property prop_what_started_is_exclusive_if_it_came_so by
  intro h s k
  have key : has_started_as h s = true → starts_exclusive_with s k = came_exclusive_with h (its_action s) k := fun hs => by
    rw [Bool.eq_iff_iff]
    have := (after_claimed h).starts s (by simpa [has_started_as] using hs) k
    simpa [starts_exclusive_with, came_exclusive_with, its_action] using this
  simp only [prop_what_started_is_exclusive_if_it_came_so]
  by_cases h1 : has_started_as h s = true <;> simp [CStyle.CCond.isTrue, h1, key]

#property prop_a_worker_runs_exclusive_actions_of_one_key by
  intro h r s k k2
  have key : runs_as h r = true → runs_as h s = true → is_on_one_worker r s = true → starts_exclusive_with r k = true →
      starts_exclusive_with s k2 = true → is_same_key k k2 = true := fun hr hs hw h1 h2 => by
    simpa [is_same_key] using one_key h (by simpa [runs_as] using hr) (by simpa [runs_as] using hs)
      (by simpa [is_on_one_worker] using hw) (by simpa [starts_exclusive_with] using h1) (by simpa [starts_exclusive_with] using h2)
  simp only [prop_a_worker_runs_exclusive_actions_of_one_key]
  by_cases h1 : runs_as h r = true <;> by_cases h2 : runs_as h s = true <;> by_cases h3 : is_on_one_worker r s = true <;>
    by_cases h4 : starts_exclusive_with r k = true <;> by_cases h5 : starts_exclusive_with s k2 = true <;>
    simp [CStyle.CCond.isTrue, h1, h2, h3, h4, h5, key]

#property prop_no_exclusive_action_starts_before_an_older_one_of_another_key by
  intro h s k a r k2
  have key : starts_next_as h s = true → starts_exclusive_with s k = true → is_older a (its_action s) = true →
      waits_for (and_then h starting) a r = true → waits_exclusive_with (and_then h starting) a k2 = true →
      is_same_key k k2 = false → could_run (shape_of (its_worker s)) r = false := fun hs hk ho hw hx hne => by
    obtain ⟨l, hl, ha, rfl⟩ := (waits_for_iff _ a r).mp hw
    rw [and_then_start] at hl hx
    exact keys_take_turns h (by simpa [starts_next_as] using hs) (by simpa [starts_exclusive_with] using hk) hl ha
      (of_decide_eq_true ho : a < s.action) (((claim_of_line _ hl ha).1 k2).mp hx)
      (fun e => by simp [is_same_key, e] at hne)
  simp only [prop_no_exclusive_action_starts_before_an_older_one_of_another_key]
  by_cases h1 : starts_next_as h s = true <;> by_cases h2 : starts_exclusive_with s k = true <;>
    by_cases h3 : is_older a (its_action s) = true <;> by_cases h4 : waits_for (and_then h starting) a r = true <;>
    by_cases h5 : waits_exclusive_with (and_then h starting) a k2 = true <;> by_cases h6 : is_same_key k k2 = true <;>
    simp_all [CStyle.CCond.isTrue]

#property prop_nobody_comes_before_an_exclusive_action_that_waits by
  intro h e a r k w b
  have key : waits_for h a r = true → waits_exclusive_with h a k = true → waits (and_then h e) a = true →
      is_worker (and_then h e) w = true → could_run (shape_of w) r = true → is_before_on (and_then h e) b a k w = true →
      is_before_on h b a k w = true := fun ha hk ha' hw hc hb => by
    obtain ⟨l, hl, ha1, rfl⟩ := (waits_for_iff h a r).mp ha
    have hak : (a, k) ∈ (after h).claimed := ((after_claimed h).lines l hl a ha1 k).mp (((claim_of_line h hl ha1).1 k).mp hk)
    obtain ⟨r', hr'⟩ := (waits_iff _ a).mp ha'
    have hm := (is_worker_iff _ w).mp hw
    simp only [and_then] at hr' hm hb
    rw [before_iff] at hb ⊢
    rcases hb with ⟨s, hs, h1, h2, k', h3, h4⟩ | ⟨hlt, l', hl', h1, ⟨k', h3, h4⟩, h5⟩
    · rcases (before_was_before h e ⟨l, hl, ha1, rfl⟩ hak hr' hm hc h4).1 s hs h1 h2 h3 with h6 | ⟨h6, m, hm', h7, h8, h9⟩
      · exact .inl ⟨s, h6, h1, h2, k', h3, h4⟩
      · exact .inr ⟨h6, m, hm', h7, ⟨k', h8, h4⟩, h9⟩
    · obtain ⟨m, hm', h7, h8, h9⟩ := (before_was_before h e ⟨l, hl, ha1, rfl⟩ hak hr' hm hc h4).2 l' hl' h1 hlt h3 h5
      exact .inr ⟨hlt, m, hm', h7, ⟨k', h8, h4⟩, h9⟩
  simp only [prop_nobody_comes_before_an_exclusive_action_that_waits]
  by_cases h1 : waits_for h a r = true <;> by_cases h2 : waits_exclusive_with h a k = true <;>
    by_cases h3 : waits (and_then h e) a = true <;> by_cases h4 : is_worker (and_then h e) w = true <;>
    by_cases h5 : could_run (shape_of w) r = true <;> by_cases h6 : is_before_on (and_then h e) b a k w = true <;>
    simp [CStyle.CCond.isTrue, h1, h2, h3, h4, h5, h6, key]

#property prop_what_is_done_is_before_nobody by
  intro h b a k w
  have key : is_before_on (and_then h (leaving b)) b a k w = false := by
    rw [Bool.eq_false_iff, Ne, before_iff]
    have hg := after_good h
    simp only [and_then, leaving, after_and, History.next]
    rintro (⟨s, hs, h1, -⟩ | ⟨-, l', hl', h1, -⟩)
    · simp [h1] at hs
    · obtain ⟨l, hl, e⟩ := List.mem_filterMap.mp hl'
      rw [(without_sub (hg.lines l hl) e).1] at h1
      simp at h1
  simp [prop_what_is_done_is_before_nobody, key]

namespace Schedule.Means

/-- A worker that is closed to a key in the words of the properties is one that the queue has closed to it. -/
theorem means_closed (h : queue_history) {a : Nat} {key : Affinity.Key} {w : Worker} (hw : w ∈ (after h).queue.workers)
    (hc : is_closed_to_key h a key w = true) : w.closed (after h).queue.lines a (some key) = true := by
  have hg := after_good h
  simp only [is_closed_to_key, List.any_eq_true] at hc
  obtain ⟨p, -, hp⟩ := hc
  rw [closed_iff]
  rcases (before_iff ..).mp hp with ⟨s, hs, h1, h2, k', h3, h4⟩ | ⟨hlt, l, hl, h1, ⟨k', h3, h4⟩, h5⟩
  · exact .inl ⟨(s.action, k'), (hg.workers.tenants w hw _).mpr ⟨s, hs, h2, rfl, h3⟩, h4⟩
  · exact .inr ⟨l, hl, Nat.lt_of_le_of_lt (first_le (hg.lines l hl) h1) hlt,
      ((hg.lines l hl).able _).mpr ⟨w, hw, rfl, h5⟩, k', h3, h4⟩

end Schedule.Means

#property prop_nothing_is_held_on_a_worker_that_is_closed by
  intro h a k w
  have key : holds h a k = true → is_worker h w = true → number_of w = worker_held k → is_closed_to h a w = false :=
    fun hh hw e => by
      have hm := (is_worker_iff h w).mp hw
      refine Bool.eq_false_iff.mpr fun hc => ?_
      simp only [is_closed_to, List.any_eq_true, Bool.and_eq_true, List.contains_iff_mem, Option.any_eq_true] at hc
      obtain ⟨l, hl, ha, key', hk', hx⟩ := hc
      have := held_is_open h ((holds_iff h a k).mp hh) hm e l hl ha
      rw [hk', means_closed h hm hx] at this
      cases this
  simp only [prop_nothing_is_held_on_a_worker_that_is_closed]
  by_cases h1 : holds h a k = true <;> by_cases h2 : is_worker h w = true <;> by_cases h3 : number_of w = worker_held k <;>
    simp_all [CStyle.CCond.isTrue]
