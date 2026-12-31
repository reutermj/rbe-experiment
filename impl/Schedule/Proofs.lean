module

public import impl.Schedule.History
public import impl.Placement.Model.Proofs
import all impl.Schedule
import all impl.Schedule.History
import all impl.Placement

/-! Proof that the queue of a platform keeps `Good`, whatever happens to it. -/

open CStyle.Ext.Api

public section

namespace Schedule

open Placement

/-! ## Placement -/

/-- A worker of a shape with nothing to do. -/
def allFree (shape : worker_shape) : Array Bool := Array.replicate shape.n_devices.toNat true

theorem ok_mono {shape : worker_shape} {free more : Array Bool} {request : device_request} {gets : Array UInt32}
    (hm : ∀ d < shape.n_devices.toNat, free[d]! = true → more[d]! = true)
    (h : placement_ok shape free request gets = true) : placement_ok shape more request gets = true := by
  rw [ok_iff, takes_only_free_ones_iff] at h ⊢
  exact ⟨fun d hd h0 => ⟨hm d hd (h.1 d hd h0).1, (h.1 d hd h0).2⟩, h.2⟩

theorem ok_free {shape : worker_shape} {free : Array Bool} {request : device_request} {gets : Array UInt32}
    (h : placement_ok shape free request gets = true) {d : Nat} (hd : d < shape.n_devices.toNat) (h0 : gets[d]! ≠ 0) :
    free[d]! = true := by
  rw [ok_iff, takes_only_free_ones_iff] at h
  exact (h.1 d hd h0).1

theorem place_valid {shape : worker_shape} {free : Array Bool} {request : device_request} {gets : Array UInt32}
    (h : place shape free request = some gets) : request_valid request = true ∧ shape_valid shape = true := by
  cases h1 : request_valid request <;> cases h2 : shape_valid shape <;> simp [place, h1, h2] at h ⊢

theorem allFree_free (shape : worker_shape) {d : Nat} (hd : d < shape.n_devices.toNat) : (allFree shape)[d]! = true := by
  simp [allFree, hd]

/-- With fewer devices free, nothing else fits. -/
theorem place_none_mono {shape : worker_shape} {free more : Array Bool} {request : device_request}
    (hm : ∀ d < shape.n_devices.toNat, free[d]! = true → more[d]! = true)
    (h : place shape more request = none) : place shape free request = none := by
  cases hp : place shape free request with
  | none => rfl
  | some gets =>
    obtain ⟨hr, hs⟩ := place_valid hp
    have := place_none hs hr h gets
    rw [ok_mono hm (place_gives _ _ _ _ hp)] at this
    cases this

theorem couldRun_iff {shape : worker_shape} {request : device_request} (hr : request_valid request = true)
    (hs : shape_valid shape = true) :
    couldRun shape request = true ↔ ∃ gets : Array UInt32, placement_ok shape (allFree shape) request gets = true := by
  simp only [couldRun]
  constructor
  · intro h
    obtain ⟨gets, h⟩ := Option.isSome_iff_exists.mp h
    exact ⟨gets, place_gives _ _ _ _ h⟩
  · intro h
    exact (place_spec hs hr).2 h

theorem couldRun_of_place {shape : worker_shape} {free : Array Bool} {request : device_request} {gets : Array UInt32}
    (h : place shape free request = some gets) : couldRun shape request = true := by
  obtain ⟨hr, hs⟩ := place_valid h
  exact (couldRun_iff hr hs).mpr ⟨gets, ok_mono (fun d hd _ => allFree_free shape hd) (place_gives _ _ _ _ h)⟩

/-! ## Lines -/

theorem of_waiting (l : Line) (rest back : List Nat) :
    match l.of rest back with
    | none => rest ++ back.reverse = []
    | some m => m.waiting = rest ++ back.reverse ∧ m.request = l.request ∧ m.able = l.able ∧
        m.overtakers = l.overtakers.filter (· > m.first) := by
  unfold Line.of
  cases rest with
  | cons a rest => simp [Line.waiting]
  | nil => cases h : back.reverse <;> simp [Line.waiting]

/-- What is so of a line, with the workers there are and what happened so far. -/
structure LineOk (workers : List Worker) (arrived : List (Nat × device_request)) (starts : List Start) (l : Line) :
    Prop where
  sorted : l.waiting.Pairwise (· < ·)
  asked : ∀ a ∈ l.waiting, (a, l.request) ∈ arrived
  able : ∀ id, id ∈ l.able ↔ ∃ w ∈ workers, w.id = id ∧ couldRun w.shape l.request = true
  few : l.overtakers.length ≤ MAX_OVERTAKEN
  younger : ∀ a ∈ l.overtakers, l.first < a
  known : ∀ a ∈ l.overtakers, ∃ s ∈ starts, s.action = a
  counted : ∀ a ∈ l.waiting, starts.countP (fun s => a < s.action && couldRun s.worker.shape l.request) =
    l.overtakers.countP (a < ·)

variable {workers : List Worker} {arrived : List (Nat × device_request)} {starts : List Start} {l m : Line}

/-- A line with some of its actions gone. -/
theorem LineOk.of (h : LineOk workers arrived starts l) {rest back : List Nat}
    (hs : (rest ++ back.reverse).Sublist l.waiting) (hm : l.of rest back = some m) : LineOk workers arrived starts m := by
  have hw := of_waiting l rest back
  rw [hm] at hw
  obtain ⟨h1, h2, h3, h4⟩ := hw
  have hsub : m.waiting.Sublist l.waiting := h1 ▸ hs
  refine ⟨h.sorted.sublist hsub, fun a ha => h2 ▸ h.asked a (hsub.subset ha), by rw [h2, h3]; exact h.able, ?_, ?_, ?_, ?_⟩
  · rw [h4]; exact Nat.le_trans (List.length_filter_le ..) h.few
  · intro a ha; rw [h4] at ha; simpa using (List.mem_filter.mp ha).2
  · intro a ha; rw [h4] at ha; exact h.known a (List.mem_filter.mp ha).1
  · intro a ha
    have h5 := h.counted a (hsub.subset ha)
    rw [h2, h4, List.countP_filter, h5]
    have : m.first ≤ a := by
      have hp := h.sorted.sublist hsub
      rcases List.mem_cons.mp ha with rfl | ha
      · exact Nat.le_refl _
      · exact Nat.le_of_lt (List.rel_of_pairwise_cons hp ha)
    exact List.countP_congr fun x _ => by simp; omega

theorem next_of (h : l.next = some m) : l.of l.rest l.back = some m := h

theorem LineOk.next (h : LineOk workers arrived starts l) (hm : l.next = some m) : LineOk workers arrived starts m :=
  h.of (List.sublist_cons_self ..) hm

theorem next_waiting (h : l.next = some m) : l.waiting = l.first :: m.waiting := by
  have hw := of_waiting l l.rest l.back
  rw [next_of h] at hw
  rw [hw.1]; rfl

theorem next_none (h : l.next = none) : l.waiting = [l.first] := by
  have hw := of_waiting l l.rest l.back
  rw [show l.of l.rest l.back = none from h] at hw
  simp only at hw
  simp [Line.waiting, hw]

theorem next_request (h : l.next = some m) : m.request = l.request := by
  have hw := of_waiting l l.rest l.back
  rw [next_of h] at hw
  exact hw.2.1

theorem without_waiting (action : Nat) (hs : l.waiting.Pairwise (· < ·)) :
    match l.without action with
    | none => l.waiting = [action]
    | some m => m.waiting = l.waiting.filter (· != action) ∧ m.request = l.request := by
  have hf : ∀ a ∈ l.rest ++ l.back.reverse, a ≠ l.first := fun a ha =>
    Nat.ne_of_gt (List.rel_of_pairwise_cons hs ha)
  unfold Line.without
  by_cases h : l.first = action
  · subst h
    simp only [beq_self_eq_true, if_true]
    cases hn : l.next with
    | none => exact next_none hn
    | some m =>
      refine ⟨?_, next_request hn⟩
      have h1 := next_waiting hn
      rw [h1, List.filter_cons_of_neg (by simp)]
      refine (List.filter_eq_self.mpr fun a ha => ?_).symm
      have : a ∈ l.rest ++ l.back.reverse := by
        have h2 : l.waiting = l.first :: (l.rest ++ l.back.reverse) := rfl
        rw [h1] at h2
        rw [← (List.cons.inj h2).2]; exact ha
      simpa using hf a this
  · simp [h, Line.waiting, List.filter_cons]

theorem LineOk.without (h : LineOk workers arrived starts l) {action : Nat} (hm : l.without action = some m) :
    LineOk workers arrived starts m := by
  by_cases hf : l.first = action
  · exact h.next (by simpa [Line.without, hf] using hm)
  · have hw := without_waiting action h.sorted
    rw [hm] at hw
    simp only [Line.without, beq_iff_eq, hf, if_false] at hm
    obtain rfl := Option.some.inj hm
    have hsub : ∀ a ∈ Line.waiting { l with rest := l.rest.filter (· != action), back := l.back.filter (· != action) }, a ∈ l.waiting :=
      fun a ha => (List.mem_filter.mp (hw.1 ▸ ha)).1
    exact ⟨hw.1 ▸ h.sorted.filter _, fun a ha => h.asked a (hsub a ha), h.able, h.few, h.younger, h.known,
      fun a ha => h.counted a (hsub a ha)⟩

/-! ## Workers -/

/-- What is so of the workers: the devices of an action are those that it got, and no other has them. -/
structure WorkersOk (workers : List Worker) (running : List Start) : Prop where
  ids : workers.Pairwise (·.id ≠ ·.id)
  size : ∀ w ∈ workers, w.holders.size = w.shape.n_devices.toNat
  holds : ∀ r ∈ running, ∃ w ∈ workers, w.id = r.worker.id ∧ w.shape = r.worker.shape ∧
    ∀ d < w.shape.n_devices.toNat, r.gets[d]! ≠ 0 → w.holders[d]! = some r.action
  held : ∀ w ∈ workers, ∀ d < w.shape.n_devices.toNat, ∀ a, w.holders[d]! = some a →
    ∃ r ∈ running, r.action = a ∧ r.worker.id = w.id ∧ r.gets[d]! ≠ 0

theorem free_iff (w : Worker) {d : Nat} (hd : d < w.holders.size) : w.free[d]! = true ↔ w.holders[d]! = none := by
  simp [Worker.free, hd]

theorem take_holders (w : Worker) (a : Nat) (gets : Array UInt32) {d : Nat} (hd : d < w.holders.size) :
    (w.take a gets).holders[d]! = if gets[d]! ≠ 0 then some a else w.holders[d]! := by
  simp [Worker.take, hd]

theorem release_holders (w : Worker) (a : Nat) {d : Nat} (hd : d < w.holders.size) :
    (w.release a).holders[d]! = if w.holders[d]! = some a then none else w.holders[d]! := by
  simp [Worker.release, hd]

theorem unique_id {workers : List Worker} (h : workers.Pairwise (·.id ≠ ·.id)) {v w : Worker} (hv : v ∈ workers)
    (hw : w ∈ workers) (e : v.id = w.id) : v = w := by
  induction h with
  | nil => cases hv
  | cons h1 _ ih =>
    rcases List.mem_cons.mp hv with rfl | h2 <;> rcases List.mem_cons.mp hw with rfl | h3
    · rfl
    · exact absurd e (h1 _ h3)
    · exact absurd e.symm (h1 _ h2)
    · exact ih h2 h3

theorem mem_started {s : Start} {v : Worker} : v ∈ started workers s ↔
    ∃ w ∈ workers, v = if w.id = s.worker.id then w.take s.action s.gets else w := by
  simp only [started, List.mem_map, beq_iff_eq]
  exact exists_congr fun w => and_congr_right fun _ => eq_comm

theorem started_same (w : Worker) (s : Start) :
    let v := if w.id = s.worker.id then w.take s.action s.gets else w
    v.id = w.id ∧ v.shape = w.shape ∧ v.holders.size = w.holders.size := by
  by_cases h : w.id = s.worker.id <;> simp [h, Worker.take]

theorem WorkersOk.start {running : List Start} (h : WorkersOk workers running) {s : Start} (hw : s.worker ∈ workers)
    (ok : placement_ok s.worker.shape s.worker.free s.request s.gets = true) :
    WorkersOk (started workers s) (s :: running) := by
  have free {d : Nat} (hd : d < s.worker.shape.n_devices.toNat) (h0 : s.gets[d]! ≠ 0) : s.worker.holders[d]! = none :=
    (free_iff _ (by rw [h.size _ hw]; exact hd)).mp (ok_free ok hd h0)
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine List.pairwise_map.mpr (h.ids.imp fun {v w} hvw => ?_)
    have h1 := (started_same v s).1
    have h2 := (started_same w s).1
    simp only [beq_iff_eq] at *
    rw [h1, h2]; exact hvw
  · intro v hv
    obtain ⟨w, hw, rfl⟩ := mem_started.mp hv
    obtain ⟨-, h2, h3⟩ := started_same w s
    rw [h2, h3]; exact h.size w hw
  · intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · refine ⟨r.worker.take r.action r.gets, mem_started.mpr ⟨_, hw, by simp⟩, rfl, rfl, fun d hd h0 => ?_⟩
      rw [take_holders _ _ _ (by rw [h.size _ hw]; exact hd), if_pos h0]
    · obtain ⟨w, hv, h1, h2, h3⟩ := h.holds r hr
      obtain ⟨e1, e2, -⟩ := started_same w s
      refine ⟨_, mem_started.mpr ⟨w, hv, rfl⟩, e1.trans h1, e2.trans h2, fun d hd h0 => ?_⟩
      rw [e2] at hd
      have h4 := h3 d hd h0
      by_cases e : w.id = s.worker.id
      · obtain rfl := unique_id h.ids hv hw e
        rw [if_pos rfl, take_holders _ _ _ (by rw [h.size _ hw]; exact hd)]
        by_cases h5 : s.gets[d]! = 0
        · simp [h5, h4]
        · rw [free hd h5] at h4; cases h4
      · rw [if_neg e]; exact h4
  · intro v hm d hd a ha
    obtain ⟨w, hv, rfl⟩ := mem_started.mp hm
    obtain ⟨e1, e2, -⟩ := started_same w s
    rw [e2] at hd
    rw [e1]
    have old (ha : w.holders[d]! = some a) : ∃ r ∈ s :: running, r.action = a ∧ r.worker.id = w.id ∧ r.gets[d]! ≠ 0 := by
      obtain ⟨r, hr, h1⟩ := h.held w hv d hd a ha
      exact ⟨r, .tail _ hr, h1⟩
    by_cases e : w.id = s.worker.id
    · rw [if_pos e, take_holders _ _ _ (by rw [h.size _ hv]; exact hd)] at ha
      by_cases h5 : s.gets[d]! = 0
      · exact old (by simpa [h5] using ha)
      · rw [if_pos h5] at ha
        exact ⟨s, .head _, Option.some.inj ha, e.symm, h5⟩
    · rw [if_neg e] at ha; exact old ha

theorem WorkersOk.leave {running : List Start} (h : WorkersOk workers running) (a : Nat) :
    WorkersOk (workers.map (·.release a)) (running.filter (·.action != a)) := by
  refine ⟨List.pairwise_map.mpr h.ids, ?_, ?_, ?_⟩
  · intro v hv
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
    simpa [Worker.release] using h.size w hw
  · intro r hr
    obtain ⟨hr, hne⟩ := List.mem_filter.mp hr
    obtain ⟨w, hw, h1, h2, h3⟩ := h.holds r hr
    refine ⟨w.release a, List.mem_map_of_mem hw, h1, h2, fun d hd h0 => ?_⟩
    rw [release_holders _ _ (by rw [h.size w hw]; exact hd), h3 d hd h0]
    simp_all
  · intro v hv d hd b hb
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
    rw [release_holders _ _ (by rw [h.size w hw]; exact hd)] at hb
    by_cases e : w.holders[d]! = some a
    · simp [e] at hb
    · rw [if_neg e] at hb
      obtain ⟨r, hr, h1, h2⟩ := h.held w hw d hd b hb
      exact ⟨r, List.mem_filter.mpr ⟨hr, by simp [h1]; rintro rfl; exact e hb⟩, h1, h2⟩

theorem WorkersOk.join {running : List Start} (h : WorkersOk workers running) {id : Nat} (hid : ∀ w ∈ workers, w.id < id)
    (shape : worker_shape) : WorkersOk (workers ++ [.new id shape]) running := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine List.pairwise_append.mpr ⟨h.ids, List.pairwise_singleton .., fun v hv w hw => ?_⟩
    obtain rfl := List.mem_singleton.mp hw
    exact Nat.ne_of_lt (hid v hv)
  · intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · exact h.size w hw
    · obtain rfl := List.mem_singleton.mp hw
      simp [Worker.new]
  · intro r hr
    obtain ⟨w, hw, h1⟩ := h.holds r hr
    exact ⟨w, List.mem_append_left _ hw, h1⟩
  · intro w hw d hd a ha
    rcases List.mem_append.mp hw with hw | hw
    · exact h.held w hw d hd a ha
    · obtain rfl := List.mem_singleton.mp hw
      have hd : d < shape.n_devices.toNat := hd
      simp [Worker.new, hd] at ha

theorem WorkersOk.lose {running : List Start} (h : WorkersOk workers running) (id : Nat) :
    WorkersOk (workers.filter (·.id != id)) (running.filter (·.worker.id != id)) := by
  refine ⟨h.ids.filter _, fun w hw => h.size w (List.mem_filter.mp hw).1, ?_, ?_⟩
  · intro r hr
    obtain ⟨hr, hne⟩ := List.mem_filter.mp hr
    obtain ⟨w, hw, h1, h2⟩ := h.holds r hr
    exact ⟨w, List.mem_filter.mpr ⟨hw, by rw [h1]; exact hne⟩, h1, h2⟩
  · intro w hw d hd a ha
    obtain ⟨hw, hne⟩ := List.mem_filter.mp hw
    obtain ⟨r, hr, h1, h2, h3⟩ := h.held w hw d hd a ha
    exact ⟨r, List.mem_filter.mpr ⟨hr, by rw [h2]; exact hne⟩, h1, h2, h3⟩

/-! ## The queue -/

/-- What is so of a queue at all times. -/
structure Good (q : Queue) (arrived : List (Nat × device_request)) (starts running : List Start) (left : List Nat) :
    Prop where
  workers : WorkersOk q.workers running
  lines : ∀ l ∈ q.lines, LineOk q.workers arrived starts l
  apart : q.lines.Pairwise fun l m => ∀ a ∈ l.waiting, a ∉ m.waiting
  asks : q.lines.Pairwise (·.request ≠ ·.request)
  fresh : ∀ l ∈ q.lines, ∀ a ∈ l.waiting, ∀ s ∈ starts, s.action ≠ a
  once : starts.Pairwise (·.action ≠ ·.action)
  does : ∀ s ∈ starts, (s.action, s.request) ∈ arrived ∧
    placement_ok s.worker.shape (allFree s.worker.shape) s.request s.gets = true
  ran : ∀ r ∈ running, r ∈ starts
  numbers : arrived.Pairwise (·.1 ≠ ·.1)
  actions : ∀ p ∈ arrived, p.1 < q.nextAction
  ids : ∀ w ∈ q.workers, w.id < q.nextWorker
  kept : ∀ p ∈ arrived, (∃ l ∈ q.lines, p.1 ∈ l.waiting ∧ l.request = p.2) ∨ (∃ s ∈ starts, s.action = p.1) ∨ p.1 ∈ left

variable {q : Queue} {running : List Start} {left : List Nat}

theorem Good.perm (h : Good q arrived starts running left) {lines : List Line} (hp : q.lines.Perm lines) :
    Good { q with lines } arrived starts running left := by
  refine { h with lines := ?_, apart := ?_, asks := ?_, fresh := ?_, kept := ?_ }
  · exact fun l hl => h.lines l (hp.mem_iff.mpr hl)
  · exact hp.pairwise h.apart fun h a h1 h2 => h a h2 h1
  · exact hp.pairwise h.asks Ne.symm
  · exact fun l hl => h.fresh l (hp.mem_iff.mpr hl)
  · intro p hm
    rcases h.kept p hm with ⟨l, hl, h1⟩ | h1
    · exact .inl ⟨l, hp.mem_iff.mp hl, h1⟩
    · exact .inr h1

theorem able_started {s : Start} (request : device_request) (id : Nat) :
    (∃ w ∈ started workers s, w.id = id ∧ couldRun w.shape request = true) ↔
      ∃ w ∈ workers, w.id = id ∧ couldRun w.shape request = true := by
  constructor
  · rintro ⟨v, hv, h1, h2⟩
    obtain ⟨w, hw, rfl⟩ := mem_started.mp hv
    obtain ⟨e1, e2, -⟩ := started_same w s
    exact ⟨w, hw, e1 ▸ h1, e2 ▸ h2⟩
  · rintro ⟨w, hw, h1, h2⟩
    obtain ⟨e1, e2, -⟩ := started_same w s
    exact ⟨_, mem_started.mpr ⟨w, hw, rfl⟩, e1.trans h1, by rw [e2]; exact h2⟩

/-- A line that a start does not overtake. -/
theorem LineOk.start (h : LineOk workers arrived starts l) {s : Start} (hs : ∀ a ∈ l.waiting, s.action < a) :
    LineOk (started workers s) arrived (s :: starts) l := by
  refine { h with
    able := fun id => (h.able id).trans (able_started ..).symm
    known := fun a ha => let ⟨t, ht, e⟩ := h.known a ha; ⟨t, .tail _ ht, e⟩
    counted := fun a ha => ?_ }
  rw [List.countP_cons_of_neg (by have := hs a ha; simp; omega)]
  exact h.counted a ha

/-- An older line, that a start may overtake. -/
theorem LineOk.overtaken (h : LineOk workers arrived starts l) (hi : workers.Pairwise (·.id ≠ ·.id)) {s : Start}
    (hw : s.worker ∈ workers) (hf : l.first < s.action) (hk : s.worker.id ∈ l.able → l.keeps = false) :
    LineOk (started workers s) arrived (s :: starts) (l.overtaken s.action s.worker.id) := by
  have able (id : Nat) := (h.able id).trans (able_started (s := s) l.request id).symm
  have hc : s.worker.id ∈ l.able ↔ couldRun s.worker.shape l.request = true := by
    rw [h.able]
    constructor
    · rintro ⟨w, hv, e, h1⟩; obtain rfl := unique_id hi hv hw e; exact h1
    · exact fun h1 => ⟨_, hw, rfl, h1⟩
  by_cases ho : s.worker.id ∈ l.able
  · have e : l.overtaken s.action s.worker.id = { l with overtakers := s.action :: l.overtakers } := by
      simp [Line.overtaken, ho]
    rw [e]
    refine ⟨h.sorted, h.asked, able, ?_, ?_, ?_, fun a ha => ?_⟩
    · have := hk ho
      simp [Line.keeps] at this
      simp; omega
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact hf
      · exact h.younger a ha
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨s, .head _, rfl⟩
      · obtain ⟨t, ht, e⟩ := h.known a ha; exact ⟨t, .tail _ ht, e⟩
    · have := h.counted a ha
      simp only [List.countP_cons, this, hc.mp ho, Bool.and_true]
  · have e : l.overtaken s.action s.worker.id = l := by simp [Line.overtaken, ho]
    rw [e]
    refine { h with
      able := able
      known := fun a ha => let ⟨t, ht, e⟩ := h.known a ha; ⟨t, .tail _ ht, e⟩
      counted := fun a ha => ?_ }
    have h1 : couldRun s.worker.shape l.request = false := Bool.eq_false_iff.mpr fun h => ho (hc.mpr h)
    rw [List.countP_cons_of_neg (by simp [h1])]
    exact h.counted a ha

theorem overtaken_same (l : Line) (a w : Nat) : (l.overtaken a w).waiting = l.waiting ∧
    (l.overtaken a w).first = l.first ∧ (l.overtaken a w).request = l.request ∧ (l.overtaken a w).able = l.able ∧
    (l.keeps = true → (l.overtaken a w).keeps = true) := by
  unfold Line.overtaken
  split
  · refine ⟨rfl, rfl, rfl, rfl, fun h => ?_⟩
    simp [Line.keeps] at h ⊢; omega
  · exact ⟨rfl, rfl, rfl, rfl, id⟩

theorem first_mem (l : Line) : l.first ∈ l.waiting := .head _

theorem first_le (h : LineOk workers arrived starts l) {a : Nat} (ha : a ∈ l.waiting) : l.first ≤ a := by
  rcases List.mem_cons.mp ha with rfl | ha
  · exact Nat.le_refl _
  · exact Nat.le_of_lt (List.rel_of_pairwise_cons h.sorted ha)

/-- One action starts: the first of `l`, whose line is older than `todo` and younger than `stuck`. -/
theorem Good.started {stuck todo : List Line} (hq : q.lines = stuck ++ l :: todo)
    (h : Good q arrived starts running left) {w : Worker} {gets : Array UInt32} (hw : w ∈ q.workers)
    (hp : place w.shape w.free l.request = some gets)
    (ho : ∀ m ∈ stuck, m.first < l.first ∧ (w.id ∈ m.able → m.keeps = false)) (ht : ∀ m ∈ todo, l.first < m.first) :
    let s : Start := { action := l.first, request := l.request, worker := w, gets }
    Good { q with lines := overtake stuck s ++ (l.next.toList ++ todo), workers := Schedule.started q.workers s }
      arrived (s :: starts) (s :: running) left := by
  intro s
  have hl : l ∈ q.lines := by rw [hq]; simp
  have hstuck {m : Line} (hm : m ∈ stuck) : m ∈ q.lines := by rw [hq]; simp [hm]
  have htodo {m : Line} (hm : m ∈ todo) : m ∈ q.lines := by rw [hq]; simp [hm]
  have ok := place_gives _ _ _ _ hp
  have hap := h.apart
  rw [hq] at hap
  obtain ⟨a1, a2, a3⟩ := List.pairwise_append.mp hap
  obtain ⟨a4, a5⟩ := List.pairwise_cons.mp a2
  have hn {m : Line} (hm : m ∈ l.next.toList) : l.next = some m := by simpa using hm
  have hn' {m : Line} (hm : m ∈ l.next.toList) {a : Nat} (ha : a ∈ m.waiting) : a ∈ l.waiting := by
    rw [next_waiting (hn hm)]; exact .tail _ ha
  -- What waits then did before, and is not what starts.
  have old : ∀ m ∈ stuck.map (·.overtaken l.first w.id) ++ (l.next.toList ++ todo), ∀ a ∈ m.waiting,
      (∃ m' ∈ q.lines, a ∈ m'.waiting) ∧ a ≠ l.first := by
    intro m hm a ha
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨m, hm', rfl⟩ := List.mem_map.mp hm
      rw [(overtaken_same ..).1] at ha
      exact ⟨⟨m, hstuck hm', ha⟩, fun e => a3 m hm' l (.head _) a ha (e ▸ first_mem l)⟩
    rcases List.mem_append.mp hm with hm | hm
    · have h1 := next_waiting (hn hm)
      refine ⟨⟨l, hl, hn' hm ha⟩, Nat.ne_of_gt ?_⟩
      have h2 := (h.lines l hl).sorted
      rw [h1] at h2
      exact List.rel_of_pairwise_cons h2 ha
    · exact ⟨⟨m, htodo hm, ha⟩, fun e => a4 m hm _ (first_mem l) (e ▸ ha)⟩
  refine ⟨h.workers.start hw ok, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h.numbers, h.actions, ?_, ?_⟩
  · intro m hm
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨m, hm', rfl⟩ := List.mem_map.mp hm
      exact (h.lines m (hstuck hm')).overtaken (s := s) h.workers.ids hw (ho m hm').1 (ho m hm').2
    rcases List.mem_append.mp hm with hm | hm
    · refine ((h.lines l hl).next (hn hm)).start fun a ha => ?_
      have h2 := (h.lines l hl).sorted
      rw [next_waiting (hn hm)] at h2
      exact List.rel_of_pairwise_cons h2 ha
    · exact (h.lines m (htodo hm)).start fun a ha => Nat.lt_of_lt_of_le (ht m hm) (first_le (h.lines m (htodo hm)) ha)
  · refine List.pairwise_append.mpr ⟨?_, List.pairwise_append.mpr ⟨?_, a5, ?_⟩, ?_⟩
    · refine List.pairwise_map.mpr (a1.imp fun {m n} hmn => ?_)
      simpa only [(overtaken_same ..).1] using hmn
    · cases l.next <;> simp
    · exact fun m hm n hn a ha => a4 n hn a (hn' hm ha)
    · intro m hm n hn a ha
      obtain ⟨m, hm', rfl⟩ := List.mem_map.mp hm
      rw [(overtaken_same ..).1] at ha
      rcases List.mem_append.mp hn with hn | hn
      · exact fun h1 => a3 m hm' l (.head _) a ha (hn' hn h1)
      · exact a3 m hm' n (.tail _ hn) a ha
  · have hr := h.asks
    rw [hq] at hr
    obtain ⟨b1, b2, b3⟩ := List.pairwise_append.mp hr
    obtain ⟨b4, b5⟩ := List.pairwise_cons.mp b2
    refine List.pairwise_append.mpr ⟨?_, List.pairwise_append.mpr ⟨?_, b5, ?_⟩, ?_⟩
    · refine List.pairwise_map.mpr (b1.imp fun {m n} hmn => ?_)
      simpa only [(overtaken_same ..).2.2.1] using hmn
    · cases l.next <;> simp
    · intro m hm n hm2; rw [next_request (hn hm)]; exact b4 n hm2
    · intro m hm n hn
      obtain ⟨m, hm', rfl⟩ := List.mem_map.mp hm
      rw [(overtaken_same ..).2.2.1]
      rcases List.mem_append.mp hn with hn | hn
      · rw [next_request (m := n) (l := l) (by simpa using hn)]; exact b3 m hm' l (.head _)
      · exact b3 m hm' n (.tail _ hn)
  · intro m hm a ha t ht'
    obtain ⟨⟨m', hm', ha'⟩, hne⟩ := old m hm a ha
    rcases List.mem_cons.mp ht' with rfl | ht'
    · exact hne.symm
    · exact h.fresh m' hm' a ha' t ht'
  · exact List.pairwise_cons.mpr ⟨fun t ht => (h.fresh l hl _ (first_mem l) t ht).symm, h.once⟩
  · intro t ht'
    rcases List.mem_cons.mp ht' with rfl | ht'
    · exact ⟨(h.lines l hl).asked _ (first_mem l), ok_mono (fun d hd _ => allFree_free _ hd) ok⟩
    · exact h.does t ht'
  · intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact .head _
    · exact .tail _ (h.ran r hr)
  · intro v hv
    obtain ⟨v, hv', rfl⟩ := mem_started.mp hv
    rw [(started_same v s).1]; exact h.ids v hv'
  · intro p hm
    rcases h.kept p hm with ⟨m, hm, h1, h2⟩ | ⟨t, ht', h1⟩ | h1
    · by_cases e : p.1 = l.first
      · exact .inr (.inl ⟨s, .head _, e.symm⟩)
      refine .inl ?_
      rw [hq] at hm
      rcases List.mem_append.mp hm with hm | hm
      · refine ⟨_, List.mem_append_left _ (List.mem_map_of_mem hm), ?_, ?_⟩
        · rw [(overtaken_same ..).1]; exact h1
        · rw [(overtaken_same ..).2.2.1]; exact h2
      rcases List.mem_cons.mp hm with rfl | hm
      · cases hn : m.next with
        | none =>
          rw [next_none hn] at h1
          exact absurd (List.mem_singleton.mp h1) e
        | some n =>
          rw [next_waiting hn] at h1
          refine ⟨n, by simp, ?_, (next_request hn).trans h2⟩
          rcases List.mem_cons.mp h1 with h1 | h1
          · exact absurd h1 e
          · exact h1
      · exact ⟨m, by simp [hm], h1, h2⟩
    · exact .inr (.inl ⟨t, .tail _ ht', h1⟩)
    · exact .inr (.inr h1)

/-! ## A round -/

theorem find_some {request : device_request} {able : List Nat} {kept : Nat → Bool} {w : Worker} {gets : Array UInt32}
    (h : find request able kept workers = some (w, gets)) :
    w ∈ workers ∧ w.id ∈ able ∧ kept w.id = false ∧ place w.shape w.free request = some gets := by
  induction workers with
  | nil => simp [find] at h
  | cons v workers ih =>
    have tail (h : find request able kept workers = some (w, gets)) := (ih h).imp_left (List.mem_cons_of_mem v)
    simp only [find] at h
    split at h
    · exact tail h
    · next hc =>
      split at h
      · next hp =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        simp only [Bool.or_eq_true, Bool.not_eq_true', not_or, Bool.not_eq_false, Bool.not_eq_true] at hc
        exact ⟨.head _, by simpa using hc.1, hc.2, hp⟩
      · exact tail h

theorem find_none {request : device_request} {able : List Nat} {kept : Nat → Bool}
    (h : find request able kept workers = none) :
    ∀ w ∈ workers, w.id ∈ able → kept w.id = true ∨ place w.shape w.free request = none := by
  induction workers with
  | nil => intro w hw; cases hw
  | cons v workers ih =>
    intro w hw ha
    simp only [find] at h
    split at h
    · next hc =>
      rcases List.mem_cons.mp hw with rfl | hw
      · simp [ha] at hc; exact .inl hc
      · exact ih h w hw ha
    · split at h
      · cases h
      · next hp =>
        rcases List.mem_cons.mp hw with rfl | hw
        · exact .inr hp
        · exact ih h w hw ha

/-- Why the first of each line waits: it fits nowhere, but where a worker is kept for an older one. -/
def Stuck (lines : List Line) (workers : List Worker) : Prop :=
  ∀ s ∈ lines, ∀ w ∈ workers, w.id ∈ s.able → place w.shape w.free s.request = none ∨
    ∃ b ∈ lines, b.first < s.first ∧ b.keeps = true ∧ w.id ∈ b.able

theorem Stuck.cons {stuck : List Line} (h : Stuck stuck workers) (ho : ∀ s ∈ stuck, s.first < l.first)
    (hf : find l.request l.able (kept stuck) workers = none) :
    Stuck (l :: stuck) workers := by
  intro s hs w hw ha
  rcases List.mem_cons.mp hs with rfl | hs
  · rcases find_none hf w hw ha with h1 | h1
    · obtain ⟨b, hb, h2⟩ := List.any_eq_true.mp h1
      simp only [Bool.and_eq_true, List.contains_iff_mem] at h2
      exact .inr ⟨b, .tail _ hb, ho b hb, h2⟩
    · exact .inl h1
  · rcases h s hs w hw ha with h1 | ⟨b, hb, h1⟩
    · exact .inl h1
    · exact .inr ⟨b, .tail _ hb, h1⟩

theorem Stuck.start {stuck : List Line} (h : Stuck stuck workers) (hz : ∀ w ∈ workers, w.holders.size = w.shape.n_devices.toNat)
    (s : Start) : Stuck (overtake stuck s) (started workers s) := by
  intro m hm v hv ha
  obtain ⟨m, hm', rfl⟩ := List.mem_map.mp hm
  obtain ⟨w, hw, rfl⟩ := mem_started.mp hv
  obtain ⟨e1, e2, e3⟩ := started_same w s
  obtain ⟨-, f1, f2, f3, -⟩ := overtaken_same m s.action s.worker.id
  rw [f3, e1] at ha
  rw [f2, f1, e1]
  rcases h m hm' w hw ha with h1 | ⟨b, hb, h1, h2, h3⟩
  · left
    rw [e2]
    refine place_none_mono (fun d hd hf => ?_) h1
    by_cases e : w.id = s.worker.id
    · rw [if_pos e, free_iff _ (by rw [if_pos e] at e3; rw [e3, hz w hw]; exact hd),
        take_holders _ _ _ (by rw [hz w hw]; exact hd)] at hf
      by_cases h5 : s.gets[d]! = 0
      · exact (free_iff _ (by rw [hz w hw]; exact hd)).mpr (by simpa [h5] using hf)
      · rw [if_pos h5] at hf; cases hf
    · rwa [if_neg e] at hf
  · obtain ⟨-, g1, -, g3, g4⟩ := overtaken_same b s.action s.worker.id
    exact .inr ⟨_, List.mem_map_of_mem hb, by rw [g1]; exact h1, g4 h2, by rw [g3]; exact h3⟩

theorem insert_perm (l : Line) (lines : List Line) : (insert l lines).Perm (l :: lines) := by
  induction lines with
  | nil => exact .refl _
  | cons m lines ih =>
    simp only [insert]
    split
    · exact .refl _
    · exact (ih.cons m).trans (.swap ..)

theorem insert_sorted {lines : List Line} (hs : lines.Pairwise (·.first < ·.first)) (hn : ∀ m ∈ lines, m.first ≠ l.first) :
    (insert l lines).Pairwise (·.first < ·.first) := by
  induction hs with
  | nil => exact List.pairwise_singleton ..
  | @cons m lines h1 h2 ih =>
    simp only [insert]
    split
    · next h =>
      refine List.pairwise_cons.mpr ⟨fun n hn => ?_, .cons h1 h2⟩
      rcases List.mem_cons.mp hn with rfl | hn
      · exact h
      · exact Nat.lt_trans h (h1 n hn)
    · next h =>
      refine List.pairwise_cons.mpr ⟨fun n hm => ?_, ih fun m hm => hn m (.tail _ hm)⟩
      rcases List.mem_cons.mp ((insert_perm l lines).mem_iff.mp hm) with rfl | hm
      · have := hn m (.head _); omega
      · exact h1 n hm

theorem sort_perm (lines : List Line) : (lines.foldr insert []).Perm lines := by
  induction lines with
  | nil => exact .refl _
  | cons l lines ih => exact (insert_perm l _).trans (ih.cons l)

theorem sort_sorted {lines : List Line} (h : lines.Pairwise fun l m => ∀ a ∈ l.waiting, a ∉ m.waiting) :
    (lines.foldr insert []).Pairwise (·.first < ·.first) := by
  induction h with
  | nil => exact .nil
  | @cons l lines h1 _ ih =>
    refine insert_sorted ih fun m hm e => ?_
    exact h1 m ((sort_perm lines).mem_iff.mp hm) l.first (first_mem l) (e ▸ first_mem m)

/-- What has started in a round went before nothing older that fitted there, but where the worker was kept for a line
that is older still. -/
def Order (now : List Start) (stuck lines : List Line) : Prop :=
  ∀ s ∈ now, ∀ m ∈ lines, ∀ a ∈ m.waiting, a < s.action → place s.worker.shape s.worker.free m.request = none ∨
    ∃ b ∈ stuck, b.first < a ∧ b.keeps = true ∧ s.worker.id ∈ b.able

theorem Order.mono {now : List Start} {stuck stuck' lines lines' : List Line} (h : Order now stuck lines)
    (hl : ∀ m ∈ lines', ∀ a ∈ m.waiting, ∃ m' ∈ lines, a ∈ m'.waiting ∧ m'.request = m.request)
    (hs : ∀ b ∈ stuck, ∃ b' ∈ stuck', b'.first = b.first ∧ (b.keeps = true → b'.keeps = true) ∧ b'.able = b.able) :
    Order now stuck' lines' := by
  intro s h1 m hm a ha hlt
  obtain ⟨m', hm', ha', e⟩ := hl m hm a ha
  rcases h s h1 m' hm' a ha' hlt with h2 | ⟨b, hb, h2, h3, h4⟩
  · exact .inl (e ▸ h2)
  · obtain ⟨b', hb', e1, e2, e3⟩ := hs b hb
    exact .inr ⟨b', hb', by rw [e1]; exact h2, e2 h3, by rw [e3]; exact h4⟩

/-- The same once the first of a line starts. -/
theorem Order.start {now : List Start} {stuck todo lines : List Line} (h : Order now stuck (stuck ++ l :: todo))
    (hk : Stuck stuck workers) {s : Start} (hw : s.worker ∈ workers) (e : s.action = l.first)
    (hok : ∀ m ∈ stuck ++ l :: todo, LineOk workers arrived starts m) (ht : ∀ m ∈ todo, l.first < m.first)
    (hl : lines.Perm (overtake stuck s ++ (l.next.toList ++ todo))) : Order (s :: now) (overtake stuck s) lines := by
  have same : ∀ m ∈ lines, ∀ a ∈ m.waiting, ∃ m' ∈ stuck ++ l :: todo, a ∈ m'.waiting ∧ m'.request = m.request := by
    intro m hm a ha
    rcases List.mem_append.mp (hl.mem_iff.mp hm) with hm | hm
    · obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hm
      obtain ⟨e1, -, e2, -⟩ := overtaken_same n s.action s.worker.id
      exact ⟨n, by simp [hn], e1 ▸ ha, e2.symm⟩
    rcases List.mem_append.mp hm with hm | hm
    · have hn : l.next = some m := by simpa using hm
      exact ⟨l, by simp, by rw [next_waiting hn]; exact .tail _ ha, (next_request hn).symm⟩
    · exact ⟨m, by simp [hm], ha, rfl⟩
  have keep : ∀ b ∈ stuck, ∃ b' ∈ overtake stuck s, b'.first = b.first ∧ (b.keeps = true → b'.keeps = true) ∧ b'.able = b.able :=
    fun b hb => by
      obtain ⟨-, e1, -, e2, e3⟩ := overtaken_same b s.action s.worker.id
      exact ⟨_, List.mem_map_of_mem hb, e1, e3, e2⟩
  refine List.forall_mem_cons.mpr ⟨fun m hm a ha hlt => ?_, h.mono same keep⟩
  obtain ⟨m', hm', ha', e2⟩ := same m hm a ha
  have hle := first_le (hok m' hm') ha'
  rw [← e2]
  rcases List.mem_append.mp hm' with hm1 | hm1
  · by_cases hab : s.worker.id ∈ m'.able
    · rcases hk m' hm1 s.worker hw hab with h1 | ⟨b, hb, h1, h2, h3⟩
      · exact .inl h1
      · obtain ⟨b', hb', e1, e2, e3⟩ := keep b hb
        exact .inr ⟨b', hb', by rw [e1]; omega, e2 h2, by rw [e3]; exact h3⟩
    · left
      cases hp : place s.worker.shape s.worker.free m'.request with
      | none => rfl
      | some gets => exact absurd (((hok m' hm').able _).mpr ⟨_, hw, rfl, couldRun_of_place hp⟩) hab
  · rcases List.mem_cons.mp hm1 with rfl | hm1
    · omega
    · have := ht m' hm1; omega

theorem WorkersOk.free {workers : List Worker} {running : List Start} (h : WorkersOk workers running) {w : Worker}
    (hw : w ∈ workers) {d : Nat} (hd : d < w.shape.n_devices.toNat) :
    w.free[d]! = true ↔ ¬∃ r ∈ running, r.worker.id = w.id ∧ r.gets[d]! ≠ 0 := by
  rw [free_iff w (by rw [h.size w hw]; exact hd)]
  constructor
  · rintro hn ⟨r, hr, e, h0⟩
    obtain ⟨v, hv, e1, -, h1⟩ := h.holds r hr
    obtain rfl := unique_id h.ids hv hw (e1.trans e)
    rw [h1 d hd h0] at hn; cases hn
  · intro hn
    cases hh : w.holders[d]! with
    | none => rfl
    | some a =>
      obtain ⟨r, hr, -, h1⟩ := h.held w hw d hd a hh
      exact absurd ⟨r, hr, h1⟩ hn

/-- The worker of each start, as it was then, is free but for what ran before the round and what started earlier in
it. -/
def Known (now running : List Start) : Prop :=
  ∀ later s earlier, now = later ++ s :: earlier → ∀ d < s.worker.shape.n_devices.toNat,
    (s.worker.free[d]! = true ↔ ¬∃ r ∈ earlier ++ running, r.worker.id = s.worker.id ∧ r.gets[d]! ≠ 0)

theorem Known.start {now running : List Start} (h : Known now running) {workers : List Worker}
    (hw : WorkersOk workers (now ++ running)) {s : Start} (hs : s.worker ∈ workers) : Known (s :: now) running := by
  intro later t earlier e d hd
  cases later with
  | nil => obtain ⟨rfl, rfl⟩ := List.cons.inj e; exact hw.free hs hd
  | cons _ later => exact h later t earlier (List.cons.inj e).2 d hd

theorem round_good (stuck : List Line) (workers : List Worker) (now : List Start) (todo : List Line)
    (h : Good { q with lines := stuck ++ todo, workers } arrived (now ++ starts) (now ++ running) left)
    (hs : todo.Pairwise (·.first < ·.first)) (ho : ∀ s ∈ stuck, ∀ t ∈ todo, s.first < t.first) (hk : Stuck stuck workers)
    (hz : Order now stuck (stuck ++ todo)) (hy : Known now running) :
    let r := round stuck workers now todo
    Good { q with lines := r.lines, workers := r.workers } arrived (r.starts ++ starts) (r.starts ++ running) left ∧
      Stuck r.lines r.workers ∧ Order r.starts r.lines r.lines ∧ Known r.starts running := by
  induction stuck, workers, now, todo using round.induct with
  | case1 stuck workers now => rw [round]; exact ⟨by simpa using h, hk, by simpa using hz, hy⟩
  | case2 stuck workers now l todo hf ih =>
    rw [round, hf]
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hs
    refine ih (h.perm List.perm_middle) h2 ?_ (hk.cons (fun s hs => ho s hs l (.head _)) hf)
      (hz.mono (fun m hm a ha => ⟨m, List.perm_middle.mem_iff.mpr hm, ha, rfl⟩) fun b hb => ⟨b, .tail _ hb, rfl, id, rfl⟩) hy
    intro s hs t ht
    rcases List.mem_cons.mp hs with rfl | hs
    · exact h1 t ht
    · exact ho s hs t (.tail _ ht)
  | case3 stuck workers now l todo w gets hf s hn ih =>
    rw [round, hf]
    simp only
    split
    case h_2 => simp_all
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hs
    obtain ⟨f1, f2, f3, f4⟩ := find_some hf
    have hg := h.started rfl f1 f4 (fun m hm => ⟨ho m hm l (.head _), fun ha => ?_⟩) h1
    · rw [hn] at hg
      refine ih hg h2 ?_ (hk.start h.workers.size s) (hz.start hk f1 rfl h.lines h1 (by rw [hn]; exact .refl _))
        (hy.start h.workers f1)
      intro s hs t ht
      obtain ⟨s, hs', rfl⟩ := List.mem_map.mp hs
      rw [(overtaken_same ..).2.1]; exact ho s hs' t (.tail _ ht)
    · have := List.any_eq_false.mp f3 m hm
      simpa [ha] using this
  | case4 stuck workers now l todo w gets hf s m hn ih =>
    rw [round, hf]
    simp only
    split
    case h_1 => simp_all
    next m' hn' =>
    obtain rfl : m = m' := Option.some.inj (hn.symm.trans hn')
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hs
    obtain ⟨f1, f2, f3, f4⟩ := find_some hf
    have hg := h.started rfl f1 f4 (fun m hm => ⟨ho m hm l (.head _), fun ha => ?_⟩) h1
    · rw [hn] at hg
      have hm : l.first < m.first := by
        have h3 := (h.lines l (by simp)).sorted
        rw [next_waiting hn] at h3
        exact List.rel_of_pairwise_cons h3 (first_mem m)
      have ha := (List.pairwise_append.mp hg.apart).2.1
      have hd : ∀ t ∈ todo, t.first ≠ m.first := fun t ht e =>
        (List.pairwise_cons.mp ha).1 t ht m.first (first_mem m) (e ▸ first_mem t)
      refine ih (hg.perm ((insert_perm m todo).symm.append_left _)) (insert_sorted h2 hd) ?_
        (hk.start h.workers.size s)
        (hz.start hk f1 rfl h.lines h1 (by rw [hn]; exact (insert_perm m todo).append_left _))
        (hy.start h.workers f1)
      intro s hs t ht
      obtain ⟨s, hs', rfl⟩ := List.mem_map.mp hs
      rw [(overtaken_same ..).2.1]
      have := ho s hs' l (.head _)
      rcases List.mem_cons.mp ((insert_perm m todo).mem_iff.mp ht) with rfl | ht
      · omega
      · exact ho s hs' t (.tail _ ht)
    · have := List.any_eq_false.mp f3 m hm
      simpa [ha] using this

theorem Stuck.reverse {lines : List Line} (h : Stuck lines workers) : Stuck lines.reverse workers := by
  intro s hs w hw ha
  rcases h s (List.mem_reverse.mp hs) w hw ha with h1 | ⟨b, hb, h1⟩
  · exact .inl h1
  · exact .inr ⟨b, List.mem_reverse.mpr hb, h1⟩

theorem Good.round (h : Good q arrived starts running left) :
    Good q.start.1 arrived (q.start.2 ++ starts) (q.start.2 ++ running) left ∧
      Stuck q.start.1.lines q.start.1.workers ∧ Order q.start.2 q.start.1.lines q.start.1.lines ∧
      Known q.start.2 running := by
  obtain ⟨h1, h2, h3, h4⟩ := round_good [] q.workers [] _ (h.perm (sort_perm q.lines).symm) (sort_sorted h.apart)
    (fun _ h => nomatch h) (fun _ h => nomatch h) (fun _ h => nomatch h)
    (fun later _ _ e => by cases later <;> cases e)
  exact ⟨h1.perm (List.reverse_perm _).symm, h2.reverse,
    h3.mono (fun m hm a ha => ⟨m, List.mem_reverse.mp hm, ha, rfl⟩) fun b hb => ⟨b, List.mem_reverse.mpr hb, rfl, id, rfl⟩, h4⟩

/-- What starts and what waits after a round waited before, and the workers are the same. -/
theorem round_same (stuck : List Line) (workers : List Worker) (now : List Start) (todo : List Line) :
    let r := round stuck workers now todo
    (∀ m ∈ r.lines, ∀ a ∈ m.waiting, ∃ l ∈ stuck ++ todo, a ∈ l.waiting) ∧
      r.workers.map (fun w => (w.id, w.shape)) = workers.map (fun w => (w.id, w.shape)) ∧
      ∀ s ∈ r.starts, s ∈ now ∨ ((∃ l ∈ stuck ++ todo, s.action ∈ l.waiting) ∧
        (s.worker.id, s.worker.shape) ∈ workers.map (fun w => (w.id, w.shape))) := by
  have shapes (workers : List Worker) (s : Start) :
      (started workers s).map (fun w => (w.id, w.shape)) = workers.map (fun w => (w.id, w.shape)) := by
    simp only [started, List.map_map]
    refine List.map_congr_left fun w _ => ?_
    simp only [Function.comp]
    split <;> rfl
  -- One start, and then the rest of the round.
  have step {stuck : List Line} {workers : List Worker} {now : List Start} {l : Line} {todo lines : List Line} {w : Worker}
      {s : Start} {r : Round} (hw : s.worker ∈ workers) (e : s.action = l.first)
      (hl : ∀ m ∈ lines, m ∈ l.next.toList ++ todo)
      (h : (∀ m ∈ r.lines, ∀ a ∈ m.waiting, ∃ l ∈ overtake stuck s ++ lines, a ∈ l.waiting) ∧
        r.workers.map (fun w => (w.id, w.shape)) = (started workers s).map (fun w => (w.id, w.shape)) ∧
        ∀ t ∈ r.starts, t ∈ s :: now ∨ ((∃ l ∈ overtake stuck s ++ lines, t.action ∈ l.waiting) ∧
          (t.worker.id, t.worker.shape) ∈ (started workers s).map (fun w => (w.id, w.shape)))) :
      (∀ m ∈ r.lines, ∀ a ∈ m.waiting, ∃ n ∈ stuck ++ l :: todo, a ∈ n.waiting) ∧
        r.workers.map (fun w => (w.id, w.shape)) = workers.map (fun w => (w.id, w.shape)) ∧
        ∀ t ∈ r.starts, t ∈ now ∨ ((∃ n ∈ stuck ++ l :: todo, t.action ∈ n.waiting) ∧
          (t.worker.id, t.worker.shape) ∈ workers.map (fun w => (w.id, w.shape))) := by
    have back (a : Nat) : (∃ m ∈ overtake stuck s ++ lines, a ∈ m.waiting) → ∃ m ∈ stuck ++ l :: todo, a ∈ m.waiting := by
      rintro ⟨m, hm, ha⟩
      rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hm
        exact ⟨n, by simp [hn], (overtaken_same ..).1 ▸ ha⟩
      rcases List.mem_append.mp (hl m hm) with hm | hm
      · exact ⟨l, by simp, by rw [next_waiting (by simpa using hm)]; exact .tail _ ha⟩
      · exact ⟨m, by simp [hm], ha⟩
    refine ⟨fun m hm a ha => back a (h.1 m hm a ha), h.2.1.trans (shapes ..), fun t ht => ?_⟩
    rcases h.2.2 t ht with h1 | ⟨h1, h2⟩
    · rcases List.mem_cons.mp h1 with rfl | h1
      · exact .inr ⟨⟨l, by simp, e ▸ first_mem l⟩, List.mem_map_of_mem (f := fun w => (w.id, w.shape)) hw⟩
      · exact .inl h1
    · exact .inr ⟨back _ h1, by rwa [shapes] at h2⟩
  induction stuck, workers, now, todo using round.induct with
  | case1 stuck workers now => rw [round]; exact ⟨fun m hm a ha => ⟨m, by simpa using hm, ha⟩, rfl, fun s hs => .inl hs⟩
  | case2 stuck workers now l todo hf ih =>
    rw [round, hf]
    have back (a : Nat) : (∃ m ∈ l :: stuck ++ todo, a ∈ m.waiting) → ∃ m ∈ stuck ++ l :: todo, a ∈ m.waiting :=
      fun ⟨m, hm, ha⟩ => ⟨m, List.perm_middle.mem_iff.mpr hm, ha⟩
    exact ⟨fun m hm a ha => back a (ih.1 m hm a ha), ih.2.1, fun s hs => (ih.2.2 s hs).imp_right fun h => ⟨back _ h.1, h.2⟩⟩
  | case3 stuck workers now l todo w gets hf s hn ih =>
    rw [round, hf]
    simp only
    split
    case h_2 => simp_all
    exact step (w := w) (find_some hf).1 rfl (fun m hm => List.mem_append_right _ hm) ih
  | case4 stuck workers now l todo w gets hf s m hn ih =>
    rw [round, hf]
    simp only
    split
    case h_1 => simp_all
    next m' hn' =>
    obtain rfl : m = m' := Option.some.inj (hn.symm.trans hn')
    refine step (w := w) (find_some hf).1 rfl (fun n hm => ?_) ih
    rw [hn]; exact (insert_perm m todo).mem_iff.mp hm

/-! ## What happens to a queue -/

theorem starts_known (h : Good q arrived starts running left) {s : Start} (hs : s ∈ starts) : s.action < q.nextAction :=
  h.actions _ (h.does s hs).1

theorem waiting_known (h : Good q arrived starts running left) (hl : l ∈ q.lines) {a : Nat} (ha : a ∈ l.waiting) :
    a < q.nextAction := h.actions _ ((h.lines l hl).asked a ha)

theorem count_new (h : Good q arrived starts running left) (request : device_request) {a : Nat} (ha : q.nextAction ≤ a) :
    starts.countP (fun s => a < s.action && couldRun s.worker.shape request) = 0 := by
  refine List.countP_eq_zero.mpr fun s hs h1 => ?_
  have := starts_known h hs
  simp at h1; omega

/-- A line with one more. -/
theorem LineOk.arrive (h : LineOk workers arrived starts l) {a : Nat} (hw : ∀ b ∈ l.waiting, b < a)
    (hs : ∀ s ∈ starts, s.action < a) : LineOk workers ((a, l.request) :: arrived) starts { l with back := a :: l.back } := by
  have e : Line.waiting { l with back := a :: l.back } = l.waiting ++ [a] := by simp [Line.waiting]
  refine ⟨?_, ?_, h.able, h.few, h.younger, h.known, ?_⟩
  · rw [e]
    refine List.pairwise_append.mpr ⟨h.sorted, List.pairwise_singleton .., fun b hb c hc => ?_⟩
    rw [List.mem_singleton.mp hc]; exact hw b hb
  · intro b hb
    rw [e] at hb
    rcases List.mem_append.mp hb with hb | hb
    · exact .tail _ (h.asked b hb)
    · rw [List.mem_singleton.mp hb]; exact .head _
  · intro b hb
    rw [e] at hb
    rcases List.mem_append.mp hb with hb | hb
    · exact h.counted b hb
    · rw [List.mem_singleton.mp hb, List.countP_eq_zero.mpr, List.countP_eq_zero.mpr]
      · intro x hx h1
        obtain ⟨s, h2, rfl⟩ := h.known x hx
        have := hs s h2
        simp at h1; omega
      · intro s h2 h1
        have := hs s h2
        simp at h1; omega

theorem LineOk.more (h : LineOk workers arrived starts l) (p : Nat × device_request) :
    LineOk workers (p :: arrived) starts l := { h with asked := fun a ha => .tail _ (h.asked a ha) }

theorem Good.arrive (h : Good q arrived starts running left) (request : device_request) :
    Good (q.arrive request) ((q.nextAction, request) :: arrived) starts running left := by
  have old : ∀ l ∈ q.lines, ∀ b ∈ l.waiting, b < q.nextAction := fun l hl b hb => waiting_known h hl hb
  have hs : ∀ s ∈ starts, s.action < q.nextAction := fun s hs => starts_known h hs
  have hn : ((q.nextAction, request) :: arrived).Pairwise (·.1 ≠ ·.1) :=
    .cons (fun p hp => Nat.ne_of_gt (h.actions p hp)) h.numbers
  have ha : ∀ p ∈ (q.nextAction, request) :: arrived, p.1 < q.nextAction + 1 := fun p hp => by
    rcases List.mem_cons.mp hp with rfl | hp
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (h.actions p hp)
  have hd : ∀ s ∈ starts, (s.action, s.request) ∈ (q.nextAction, request) :: arrived ∧
      placement_ok s.worker.shape (allFree s.worker.shape) s.request s.gets = true :=
    fun s hs => ⟨.tail _ (h.does s hs).1, (h.does s hs).2⟩
  simp only [Queue.arrive]
  split
  · next hc =>
    obtain ⟨m, hm, e⟩ := List.any_eq_true.mp hc
    have e : m.request = request := by simpa using e
    let add (l : Line) : Line := if l.request == request then { l with back := q.nextAction :: l.back } else l
    have req (l : Line) : (add l).request = l.request := by simp only [add]; split <;> rfl
    have wait (l : Line) (b : Nat) : b ∈ (add l).waiting ↔ b ∈ l.waiting ∨ (b = q.nextAction ∧ l.request = request) := by
      by_cases h1 : l.request = request <;> simp [add, h1, Line.waiting, or_assoc, or_comm, or_left_comm]
    refine ⟨h.workers, ?_, ?_, ?_, ?_, h.once, hd, h.ran, hn, ha, h.ids, ?_⟩
    · intro l hl
      obtain ⟨l, hl', rfl⟩ := List.mem_map.mp hl
      by_cases h1 : l.request = request
      · have := (h.lines l hl').arrive (old l hl') hs
        simpa [h1] using this
      · simpa [h1] using (h.lines l hl').more _
    · refine List.pairwise_map.mpr ((h.apart.and h.asks).imp_of_mem fun {l n} hl hn ⟨h1, h2⟩ b hb hb' => ?_)
      rcases (wait l b).mp hb with h3 | ⟨h3, h5⟩ <;> rcases (wait n b).mp hb' with h4 | ⟨h4, h6⟩
      · exact h1 b h3 h4
      · have := old l hl b h3; omega
      · have := old n hn b h4; omega
      · exact h2 (h5.trans h6.symm)
    · refine List.pairwise_map.mpr (h.asks.imp fun {l n} hln => ?_)
      have h1 := req l; have h2 := req n
      simp only [add] at h1 h2
      rw [h1, h2]; exact hln
    · intro l hl b hb s h1
      obtain ⟨l, hl', rfl⟩ := List.mem_map.mp hl
      rcases (wait l b).mp hb with h2 | ⟨h2, -⟩
      · exact h.fresh l hl' b h2 s h1
      · rw [h2]; exact Nat.ne_of_lt (hs s h1)
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact .inl ⟨add m, List.mem_map_of_mem hm, (wait ..).mpr (.inr ⟨rfl, e⟩), (req m).trans e⟩
      · rcases h.kept p hp with ⟨l, hl, h1, h2⟩ | h1
        · exact .inl ⟨add l, List.mem_map_of_mem hl, (wait ..).mpr (.inl h1), (req l).trans h2⟩
        · exact .inr h1
  · next hc =>
    have hc : ∀ l ∈ q.lines, l.request ≠ request := by simpa using hc
    refine Good.perm (q := { q with
      nextAction := q.nextAction + 1
      lines := { request, first := q.nextAction,
                 able := (q.workers.filter fun w => couldRun w.shape request).map (·.id) } :: q.lines }) ?_
      (List.perm_append_singleton _ _).symm
    refine ⟨h.workers, ?_, ?_, ?_, ?_, h.once, hd, h.ran, hn, ha, h.ids, ?_⟩
    · intro l hl
      rcases List.mem_cons.mp hl with rfl | hl
      · refine ⟨List.pairwise_singleton .., ?_, ?_, Nat.zero_le _, (fun _ h => nomatch h), (fun _ h => nomatch h), ?_⟩
        · intro b hb; rw [List.mem_singleton.mp hb]; exact .head _
        · intro id; simp [and_assoc, and_comm, and_left_comm]
        · intro b hb; rw [List.mem_singleton.mp hb]; exact count_new h _ (Nat.le_refl _)
      · exact (h.lines l hl).more _
    · refine .cons (fun l hl b hb hb' => ?_) h.apart
      rw [List.mem_singleton.mp hb] at hb'
      exact Nat.lt_irrefl _ (old l hl _ hb')
    · exact .cons (fun l hl => (hc l hl).symm) h.asks
    · intro l hl b hb s h1
      rcases List.mem_cons.mp hl with rfl | hl
      · rw [List.mem_singleton.mp hb]; exact Nat.ne_of_lt (hs s h1)
      · exact h.fresh l hl b hb s h1
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact .inl ⟨_, .head _, .head _, rfl⟩
      · exact (h.kept p hp).imp_left fun ⟨l, hl, h1⟩ => ⟨l, .tail _ hl, h1⟩

theorem without_sub (h : LineOk workers arrived starts l) {a : Nat} (hm : l.without a = some m) :
    m.waiting = l.waiting.filter (· != a) ∧ m.request = l.request := by
  have := without_waiting a h.sorted
  rwa [hm] at this

theorem Good.leave (h : Good q arrived starts running left) (a : Nat) :
    Good (q.leave a) arrived starts (running.filter (·.action != a)) (if a < q.nextAction then a :: left else left) := by
  have able {l : Line} {w : List Worker} (e : ∀ p : Nat → worker_shape → Prop, (∃ x ∈ w, p x.id x.shape) ↔ ∃ x ∈ q.workers, p x.id x.shape)
      (h : LineOk q.workers arrived starts l) : LineOk w arrived starts l :=
    { h with able := fun id => (h.able id).trans (e fun i s => i = id ∧ couldRun s l.request = true).symm }
  refine ⟨h.workers.leave a, ?_, ?_, ?_, ?_, h.once, h.does, fun r hr => h.ran r (List.mem_filter.mp hr).1, h.numbers,
    h.actions, ?_, ?_⟩
  · intro m hm
    obtain ⟨l, hl, e⟩ := List.mem_filterMap.mp hm
    refine able (fun p => ?_) ((h.lines l hl).without e)
    constructor
    · rintro ⟨v, hv, h1⟩
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
      exact ⟨w, hw, h1⟩
    · exact fun ⟨w, hw, h1⟩ => ⟨_, List.mem_map_of_mem hw, h1⟩
  · refine List.pairwise_filterMap.mpr (h.apart.imp_of_mem fun {l n} hl hn h1 m hm k hk b hb hb' => ?_)
    rw [(without_sub (h.lines l hl) hm).1] at hb
    rw [(without_sub (h.lines n hn) hk).1] at hb'
    exact h1 b (List.mem_filter.mp hb).1 (List.mem_filter.mp hb').1
  · refine List.pairwise_filterMap.mpr (h.asks.imp_of_mem fun {l n} hl hn h1 m hm k hk => ?_)
    rw [(without_sub (h.lines l hl) hm).2, (without_sub (h.lines n hn) hk).2]; exact h1
  · intro m hm b hb
    obtain ⟨l, hl, e⟩ := List.mem_filterMap.mp hm
    rw [(without_sub (h.lines l hl) e).1] at hb
    exact h.fresh l hl b (List.mem_filter.mp hb).1
  · intro w hw
    obtain ⟨w, hw', rfl⟩ := List.mem_map.mp hw
    exact h.ids w hw'
  · intro p hp
    by_cases e : p.1 = a
    · exact .inr (.inr (by rw [if_pos (e ▸ h.actions p hp), e]; exact .head _))
    rcases h.kept p hp with ⟨l, hl, h1, h2⟩ | h1 | h1
    · have hb : p.1 ∈ l.waiting.filter (· != a) := List.mem_filter.mpr ⟨h1, by simpa using e⟩
      cases hm : l.without a with
      | none =>
        have := without_waiting a (h.lines l hl).sorted
        rw [hm] at this
        simp only at this
        rw [this] at h1
        exact absurd (List.mem_singleton.mp h1) e
      | some m =>
        obtain ⟨h3, h4⟩ := without_sub (h.lines l hl) hm
        exact .inl ⟨m, List.mem_filterMap.mpr ⟨l, hl, hm⟩, h3 ▸ hb, h4.trans h2⟩
    · exact .inr (.inl h1)
    · exact .inr (.inr (by split <;> simp [h1]))

/-- Only the workers change, and with them which of them could run what each line asks for. -/
theorem Good.others (h : Good q arrived starts running left) {ran : List Start} {workers : List Worker} {next : Nat}
    {f : Line → Line} (hw : WorkersOk workers ran) (hr : ∀ r ∈ ran, r ∈ starts) (hi : ∀ w ∈ workers, w.id < next)
    (hf : ∀ l, ∃ able, f l = { l with able })
    (ha : ∀ l ∈ q.lines, ∀ id, id ∈ (f l).able ↔ ∃ w ∈ workers, w.id = id ∧ couldRun w.shape l.request = true) :
    Good { q with lines := q.lines.map f, workers, nextWorker := next } arrived starts ran left := by
  have same (l : Line) : (f l).waiting = l.waiting ∧ (f l).request = l.request := by
    obtain ⟨able, e⟩ := hf l; rw [e]; exact ⟨rfl, rfl⟩
  refine ⟨hw, ?_, ?_, ?_, ?_, h.once, h.does, hr, h.numbers, h.actions, hi, ?_⟩
  · intro m hm
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hm
    have h1 := ha l hl
    obtain ⟨able, e⟩ := hf l
    rw [e] at h1 ⊢
    exact { h.lines l hl with able := h1 }
  · exact List.pairwise_map.mpr (h.apart.imp fun {l n} h1 => by rw [(same l).1, (same n).1]; exact h1)
  · exact List.pairwise_map.mpr (h.asks.imp fun {l n} h1 => by rw [(same l).2, (same n).2]; exact h1)
  · intro m hm
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hm
    rw [(same l).1]; exact h.fresh l hl
  · intro p hp
    refine (h.kept p hp).imp_left fun ⟨l, hl, h1, h2⟩ => ⟨f l, List.mem_map_of_mem hl, ?_, ?_⟩
    · rw [(same l).1]; exact h1
    · rw [(same l).2]; exact h2

theorem Good.join (h : Good q arrived starts running left) (shape : worker_shape) :
    Good (q.join shape) arrived starts running left := by
  refine h.others (h.workers.join h.ids shape) h.ran ?_ (fun l => ?_) fun l hl id => ?_
  · intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · exact Nat.lt_succ_of_lt (h.ids w hw)
    · rw [List.mem_singleton.mp hw]; exact Nat.lt_succ_self _
  · split
    · exact ⟨_, rfl⟩
    · exact ⟨l.able, rfl⟩
  · have := (h.lines l hl).able id
    by_cases hc : couldRun shape l.request = true
    · simp only [hc, if_true, List.mem_cons, this, List.mem_append, List.mem_singleton, List.not_mem_nil, or_false]
      constructor
      · rintro (rfl | ⟨w, hw, h1⟩)
        · exact ⟨_, .inr rfl, rfl, hc⟩
        · exact ⟨w, .inl hw, h1⟩
      · rintro ⟨w, hw | rfl, h1, h2⟩
        · exact .inr ⟨w, hw, h1, h2⟩
        · exact .inl h1.symm
    · simp only [hc, Bool.false_eq_true, if_false, this, List.mem_append, List.mem_singleton]
      constructor
      · rintro ⟨w, hw, h1⟩; exact ⟨w, .inl hw, h1⟩
      · rintro ⟨w, hw | rfl, h1, h2⟩
        · exact ⟨w, hw, h1, h2⟩
        · exact absurd h2 hc

theorem Good.lose (h : Good q arrived starts running left) (id : Nat) :
    Good (q.lose id) arrived starts (running.filter (·.worker.id != id)) left := by
  refine h.others (h.workers.lose id) (fun r hr => h.ran r (List.mem_filter.mp hr).1)
    (fun w hw => h.ids w (List.mem_filter.mp hw).1) (fun l => ⟨_, rfl⟩) fun l hl i => ?_
  simp only [List.mem_filter, (h.lines l hl).able i, bne_iff_ne]
  constructor
  · rintro ⟨⟨w, hw, rfl, h2⟩, h3⟩; exact ⟨w, ⟨hw, h3⟩, rfl, h2⟩
  · rintro ⟨w, ⟨hw, h3⟩, rfl, h2⟩; exact ⟨⟨w, hw, rfl, h2⟩, h3⟩

theorem Good.next {h : History} (hg : Good h.queue h.arrived h.starts h.running h.left) (e : Event) :
    let h := h.next e
    Good h.queue h.arrived h.starts h.running h.left := by
  cases e with
  | arrive request => exact hg.arrive request
  | leave action => exact hg.leave action
  | join shape => exact hg.join shape
  | lose worker => exact hg.lose worker
  | start => exact hg.round.1

theorem after_good (events : List Event) :
    let h := after events
    Good h.queue h.arrived h.starts h.running h.left := by
  have go (events : List Event) : ∀ h : History, Good h.queue h.arrived h.starts h.running h.left →
      let h := events.foldl .next h
      Good h.queue h.arrived h.starts h.running h.left := by
    induction events with
    | nil => exact fun h hg => hg
    | cons e events ih => exact fun h hg => ih _ (hg.next e)
  refine go events {} ⟨⟨.nil, ?_, ?_, ?_⟩, ?_, .nil, .nil, ?_, .nil, ?_, ?_, .nil, ?_, ?_, ?_⟩ <;> intro _ h <;> cases h

/-- What ties a queue to what came of the events: who left does not wait, and the workers are those that joined and
were not lost. -/
structure Tied (h : History) : Prop where
  gone : ∀ l ∈ h.queue.lines, ∀ a ∈ l.waiting, a ∉ h.left
  left : ∀ a ∈ h.left, a < h.queue.nextAction
  here : h.queue.workers.map (fun w => (w.id, w.shape)) = h.joined.filter fun p => !h.lost.contains p.1
  joined : ∀ p ∈ h.joined, p.1 < h.queue.nextWorker
  lost : ∀ w ∈ h.lost, w < h.queue.nextWorker

theorem start_same (q : Queue) : (∀ m ∈ q.start.1.lines, ∀ a ∈ m.waiting, ∃ l ∈ q.lines, a ∈ l.waiting) ∧
    q.start.1.workers.map (fun w => (w.id, w.shape)) = q.workers.map (fun w => (w.id, w.shape)) ∧
    ∀ s ∈ q.start.2, (∃ l ∈ q.lines, s.action ∈ l.waiting) ∧
      (s.worker.id, s.worker.shape) ∈ q.workers.map (fun w => (w.id, w.shape)) := by
  obtain ⟨h1, h2, h3⟩ := round_same [] q.workers [] (q.lines.foldr insert [])
  have back (a : Nat) : (∃ l ∈ [] ++ q.lines.foldr insert [], a ∈ l.waiting) → ∃ l ∈ q.lines, a ∈ l.waiting :=
    fun ⟨l, hl, ha⟩ => ⟨l, (sort_perm q.lines).mem_iff.mp hl, ha⟩
  exact ⟨fun m hm a ha => back a (h1 m (List.mem_reverse.mp hm) a ha), h2, fun s hs =>
    (h3 s hs).elim (fun h => nomatch h) fun h => ⟨back _ h.1, h.2⟩⟩

theorem Tied.next {h : History} (ht : Tied h) (hg : Good h.queue h.arrived h.starts h.running h.left) (e : Event) :
    Tied (h.next e) := by
  cases e with
  | arrive request =>
    have hn : h.queue.nextAction ∉ h.left := fun hm => Nat.lt_irrefl _ (ht.left _ hm)
    refine ⟨fun l hl a ha => ?_, ?_, ?_, ?_, ?_⟩
    · -- Anything that waits did before, or has the new number.
      have : a = h.queue.nextAction ∨ ∃ l ∈ h.queue.lines, a ∈ l.waiting := by
        simp only [History.next, Queue.arrive] at hl
        split at hl
        · obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hl
          split at ha
          · simp only [Line.waiting, List.reverse_cons, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at ha
            rcases ha with ha | ha | ha | ha
            · exact .inr ⟨m, hm, by simp [Line.waiting, ha]⟩
            · exact .inr ⟨m, hm, by simp [Line.waiting, ha]⟩
            · exact .inr ⟨m, hm, by simp [Line.waiting] at ha ⊢; simp [ha]⟩
            · exact .inl ha
          · exact .inr ⟨m, hm, ha⟩
        · rcases List.mem_append.mp hl with hl | hl
          · exact .inr ⟨l, hl, ha⟩
          · rw [List.mem_singleton.mp hl] at ha
            exact .inl (List.mem_singleton.mp ha)
      rcases this with rfl | ⟨m, hm, ha⟩
      · exact hn
      · exact ht.gone m hm a ha
    · have e : (h.queue.arrive request).nextAction = h.queue.nextAction + 1 := by simp only [Queue.arrive]; split <;> rfl
      intro a ha
      show a < (h.queue.arrive request).nextAction
      rw [e]; exact Nat.lt_succ_of_lt (ht.left a ha)
    · have e : (h.queue.arrive request).workers = h.queue.workers := by simp only [Queue.arrive]; split <;> rfl
      show (h.queue.arrive request).workers.map _ = _
      rw [e]; exact ht.here
    · have e : (h.queue.arrive request).nextWorker = h.queue.nextWorker := by simp only [Queue.arrive]; split <;> rfl
      intro p hp
      show p.1 < (h.queue.arrive request).nextWorker
      rw [e]; exact ht.joined p hp
    · have e : (h.queue.arrive request).nextWorker = h.queue.nextWorker := by simp only [Queue.arrive]; split <;> rfl
      intro w hw
      show w < (h.queue.arrive request).nextWorker
      rw [e]; exact ht.lost w hw
  | leave action =>
    refine ⟨fun m hm a ha => ?_, fun a ha => ?_, ?_, ht.joined, ht.lost⟩
    · obtain ⟨l, hl, e⟩ := List.mem_filterMap.mp hm
      rw [(without_sub (hg.lines l hl) e).1] at ha
      obtain ⟨h1, h2⟩ := List.mem_filter.mp ha
      have h2 : a ≠ action := by simpa using h2
      have h3 := ht.gone l hl a h1
      simp only [History.next]; split <;> simp [h2, h3]
    · simp only [History.next] at ha
      split at ha
      · rcases List.mem_cons.mp ha with rfl | ha
        · assumption
        · exact ht.left a ha
      · exact ht.left a ha
    · show (h.queue.workers.map (·.release action)).map _ = _
      rw [List.map_map]; exact ht.here
  | join shape =>
    refine ⟨fun m hm a ha => ?_, ht.left, ?_, fun p hp => ?_, fun w hw => Nat.lt_succ_of_lt (ht.lost w hw)⟩
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hm
      refine ht.gone l hl a ?_
      split at ha <;> exact ha
    · have hn : h.queue.nextWorker ∉ h.lost := fun hm => Nat.lt_irrefl _ (ht.lost _ hm)
      simp only [History.next, Queue.join, List.map_append, List.filter_append, ht.here]
      simp [hn, Worker.new]
    · rcases List.mem_append.mp hp with hp | hp
      · exact Nat.lt_succ_of_lt (ht.joined p hp)
      · rw [List.mem_singleton.mp hp]; exact Nat.lt_succ_self _
  | lose worker =>
    refine ⟨fun m hm a ha => ?_, ht.left, ?_, ht.joined, fun w hw => ?_⟩
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hm
      exact ht.gone l hl a ha
    · have e : (h.queue.workers.filter (·.id != worker)).map (fun w => (w.id, w.shape)) =
          (h.queue.workers.map (fun w => (w.id, w.shape))).filter (·.1 != worker) := by
        rw [List.filter_map]; rfl
      show (h.queue.workers.filter (·.id != worker)).map _ = _
      rw [e, ht.here, List.filter_filter]
      refine List.filter_congr fun p hp => ?_
      have hp := ht.joined p hp
      simp only [History.next]
      split
      · by_cases h1 : p.1 = worker <;> simp [h1]
      · have h1 : p.1 ≠ worker := by omega
        simp [h1]
    · simp only [History.next] at hw
      split at hw
      · rcases List.mem_cons.mp hw with rfl | hw
        · assumption
        · exact ht.lost w hw
      · exact ht.lost w hw
  | start =>
    obtain ⟨h1, h2, -⟩ := start_same h.queue
    refine ⟨fun m hm a ha => ?_, ht.left, h2.trans ht.here, ht.joined, ht.lost⟩
    obtain ⟨l, hl, ha⟩ := h1 m hm a ha
    exact ht.gone l hl a ha

theorem after_tied (events : List Event) : Tied (after events) := by
  have go (events : List Event) : ∀ h : History, Good h.queue h.arrived h.starts h.running h.left → Tied h →
      Tied (events.foldl .next h) := by
    induction events with
    | nil => exact fun h _ ht => ht
    | cons e events ih => exact fun h hg ht => ih _ (hg.next e) (ht.next hg e)
  refine go events {} (after_good []) ⟨?_, ?_, rfl, ?_, ?_⟩ <;> intro _ h <;> cases h

/-! ## What `impl.Claims` says -/

theorem left_do_not_wait (events : List Event) {action : Nat} {request : device_request}
    (h : (after events).waits action request) : action ∉ (after events).left := by
  obtain ⟨l, hl, ha, -⟩ := h
  exact (after_tied events).gone l hl action ha

theorem starts_are_there (events : List Event) : ∀ s ∈ (after events).queue.start.2,
    (∃ request, (after events).waits s.action request) ∧ (s.worker.id, s.worker.shape) ∈ (after events).joined ∧
      s.worker.id ∉ (after events).lost := by
  intro s hs
  obtain ⟨⟨l, hl, ha⟩, h1⟩ := (start_same _).2.2 s hs
  rw [(after_tied events).here] at h1
  obtain ⟨h1, h2⟩ := List.mem_filter.mp h1
  exact ⟨⟨_, l, hl, ha, rfl⟩, h1, by simpa using h2⟩

theorem accepts_iff (q : Queue) (request : device_request) : q.accepts request = true ↔ request_valid request = true ∧
    (q.workers = [] ∨ ∃ w ∈ q.workers, couldRun w.shape request = true) := by
  simp [Queue.accepts]

theorem oldest_first (events : List Event) {s : Start} (hs : s ∈ (after events).queue.start.2) {action : Nat}
    {request : device_request} (hlt : action < s.action) (h : (after (events ++ [.start])).waits action request) :
    place s.worker.shape s.worker.free request = none ∨
    ∃ older asks, older < action ∧ (after (events ++ [.start])).waits older asks ∧
      couldRun s.worker.shape asks = true ∧
      (after (events ++ [.start])).starts.countP (fun s => older < s.action && couldRun s.worker.shape asks) = MAX_OVERTAKEN := by
  have hg := after_good (events ++ [.start])
  have e : after (events ++ [.start]) = (after events).next .start := by simp [after]
  obtain ⟨l, hl, ha, rfl⟩ := h
  have ho := (after_good events).round.2.2.1 s hs l (by rw [e] at hl; exact hl) action ha hlt
  refine ho.imp_right fun ⟨b, hb, h1, h2, h3⟩ => ?_
  have hb : b ∈ (after (events ++ [.start])).queue.lines := by rw [e]; exact hb
  have hob := hg.lines b hb
  refine ⟨b.first, b.request, h1, ⟨b, hb, first_mem b, rfl⟩, ?_, ?_⟩
  · obtain ⟨v, hv, e1, h4⟩ := (hob.able _).mp h3
    obtain ⟨w, hw, f1, f2, -⟩ := hg.workers.holds s (by rw [e]; exact List.mem_append_left _ hs)
    obtain rfl := unique_id hg.workers.ids hv hw (e1.trans f1.symm)
    rwa [f2] at h4
  · rw [hob.counted _ (first_mem b), List.countP_eq_length.mpr fun a ha => by simpa using hob.younger a ha]
    have := hob.few
    simp [Line.keeps] at h2; omega

theorem starts_do (events : List Event) : ∀ s ∈ (after events).starts, (s.action, s.request) ∈ (after events).arrived ∧
    placement_ok s.worker.shape (allFree s.worker.shape) s.request s.gets = true := (after_good events).does

theorem starts_once (events : List Event) : (after events).starts.Pairwise (·.action ≠ ·.action) := (after_good events).once

theorem numbers_differ (events : List Event) : (after events).arrived.Pairwise (·.1 ≠ ·.1) := (after_good events).numbers

theorem no_device_twice (events : List Event) {r s : Start} (hr : r ∈ (after events).running)
    (hs : s ∈ (after events).running) (hw : r.worker.id = s.worker.id) {d : Nat} (hd : d < r.worker.shape.n_devices.toNat)
    (h1 : r.gets[d]! ≠ 0) (h2 : s.gets[d]! ≠ 0) : r.action = s.action := by
  have h := (after_good events).workers
  obtain ⟨v, hv, e1, e2, e3⟩ := h.holds r hr
  obtain ⟨w, hw', f1, f2, f3⟩ := h.holds s hs
  obtain rfl := unique_id h.ids hv hw' (by rw [e1, f1, hw])
  have := (e3 d (by rw [e2]; exact hd) h1).symm.trans (f3 d (by rw [e2]; exact hd) h2)
  exact Option.some.inj this

theorem nothing_forgotten (events : List Event) : ∀ p ∈ (after events).arrived,
    (after events).waits p.1 p.2 ∨ (∃ s ∈ (after events).starts, s.action = p.1) ∨ p.1 ∈ (after events).left :=
  (after_good events).kept

theorem overtaken_few (events : List Event) {action : Nat} {request : device_request}
    (h : (after events).waits action request) :
    (after events).starts.countP (fun s => action < s.action && couldRun s.worker.shape request) ≤ MAX_OVERTAKEN := by
  obtain ⟨l, hl, ha, rfl⟩ := h
  have hg := (after_good events).lines l hl
  rw [hg.counted action ha]
  exact Nat.le_trans List.countP_le_length hg.few

theorem waits_for_a_reason (events : List Event) {action : Nat} {request : device_request}
    (h : (after (events ++ [.start])).waits action request) {w : Worker} (hw : w ∈ (after (events ++ [.start])).queue.workers)
    {gets : Array UInt32} (hp : place w.shape w.free request = some gets) :
    ∃ older asks, older < action ∧ (after (events ++ [.start])).waits older asks ∧ couldRun w.shape asks = true ∧
      (after (events ++ [.start])).starts.countP (fun s => older < s.action && couldRun s.worker.shape asks) = MAX_OVERTAKEN := by
  have hg := after_good (events ++ [.start])
  have hk : Stuck (after (events ++ [.start])).queue.lines (after (events ++ [.start])).queue.workers := by
    have e : after (events ++ [.start]) = (after events).next .start := by simp [after]
    rw [e]; exact (after_good events).round.2.1
  obtain ⟨l, hl, ha, rfl⟩ := h
  have hok := hg.lines l hl
  rcases hk l hl w hw ((hok.able w.id).mpr ⟨w, hw, rfl, couldRun_of_place hp⟩) with h1 | ⟨b, hb, h1, h2, h3⟩
  · rw [hp] at h1; cases h1
  · have hob := hg.lines b hb
    refine ⟨b.first, b.request, Nat.lt_of_lt_of_le h1 (first_le hok ha), ⟨b, hb, first_mem b, rfl⟩, ?_, ?_⟩
    · obtain ⟨v, hv, e, h4⟩ := (hob.able w.id).mp h3
      rwa [unique_id hg.workers.ids hv hw e] at h4
    · rw [hob.counted _ (first_mem b), List.countP_eq_length.mpr fun a ha => by simpa using hob.younger a ha]
      have := hob.few
      simp [Line.keeps] at h2; omega

theorem free_iff_nobodys (events : List Event) {w : Worker} (hw : w ∈ (after events).queue.workers) {d : Nat}
    (hd : d < w.shape.n_devices.toNat) :
    w.free[d]! = true ↔ ¬∃ r ∈ (after events).running, r.worker.id = w.id ∧ r.gets[d]! ≠ 0 :=
  (after_good events).workers.free hw hd

theorem starts_know_what_is_free (events : List Event) {s : Start} {later earlier : List Start}
    (hs : (after events).queue.start.2 = later ++ s :: earlier) {d : Nat} (hd : d < s.worker.shape.n_devices.toNat) :
    s.worker.free[d]! = true ↔
      ¬∃ r ∈ earlier ++ (after events).running, r.worker.id = s.worker.id ∧ r.gets[d]! ≠ 0 :=
  (after_good events).round.2.2.2 later s earlier hs d hd

theorem what_waits (events : List Event) {action : Nat} {request : device_request}
    (h : (after events).waits action request) : (action, request) ∈ (after events).arrived ∧
      action ∉ (after events).left ∧ ∀ s ∈ (after events).starts, s.action ≠ action := by
  have hl := left_do_not_wait events h
  obtain ⟨l, hm, ha, rfl⟩ := h
  exact ⟨((after_good events).lines l hm).asked action ha, hl, (after_good events).fresh l hm action ha⟩

end Schedule
