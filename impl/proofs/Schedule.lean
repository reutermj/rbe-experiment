module

public import spec.claims.Schedule.History
public import impl.proofs.Placement.Model
import all impl.Schedule
import all spec.claims.Schedule.History
import all impl.Placement

/-! Proof that the queue of a platform keeps `Good`, whatever happens to it. -/

open CStyle.Ext.Api

public section

namespace Schedule

open Placement

/-! ## Placement -/

theorem ok_mono {shape : worker_shape} {free more : Array Bool} {request : device_request} {gets : Array UInt32}
    (hm : ∀ d < shape.n_devices.toNat, free[d]! = true → more[d]! = true)
    (h : Placement.is_good shape free request gets = true) : Placement.is_good shape more request gets = true := by
  rw [ok_iff, takes_only_free_ones_iff] at h ⊢
  exact ⟨fun d hd h0 => ⟨hm d hd (h.1 d hd h0).1, (h.1 d hd h0).2⟩, h.2⟩

theorem ok_free {shape : worker_shape} {free : Array Bool} {request : device_request} {gets : Array UInt32}
    (h : Placement.is_good shape free request gets = true) {d : Nat} (hd : d < shape.n_devices.toNat) (h0 : gets[d]! ≠ 0) :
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
    couldRun shape request = true ↔ ∃ gets : Array UInt32, Placement.is_good shape (allFree shape) request gets = true := by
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
        m.overtakers = l.overtakers.filter (· > m.first) ∧ m.hold = none := by
  unfold Line.of
  cases rest with
  | cons a rest => simp [Line.waiting]
  | nil => cases h : back.reverse <;> simp [Line.waiting]

/-- Devices that a request could have on a worker of a shape, if nothing else had them. -/
def Suits (shape : worker_shape) (request : device_request) (gets : Array UInt32) : Prop :=
  couldRun shape request = true ∧ Placement.is_good shape (allFree shape) request gets = true

/-- The same for what is held. -/
def Fits (workers : List Worker) (request : device_request) (h : Hold) : Prop :=
  ∃ w ∈ workers, w.id = h.worker ∧ Suits w.shape request h.gets

theorem Fits.mono {workers workers' : List Worker} {request : device_request} {h : Hold} (hf : Fits workers request h)
    (hw : ∀ w ∈ workers, w.id = h.worker → ∃ w' ∈ workers', w'.id = w.id ∧ w'.shape = w.shape) : Fits workers' request h := by
  obtain ⟨w, h1, h2, h3⟩ := hf
  obtain ⟨w', h4, h5, h6⟩ := hw w h1 h2
  exact ⟨w', h4, h5.trans h2, by rw [h6]; exact h3⟩

/-- What is so of a line, with the workers there are and what happened so far. -/
structure LineOk (workers : List Worker) (arrived : List (Nat × device_request)) (starts : List Start) (l : Line) :
    Prop where
  sorted : l.waiting.Pairwise (· < ·)
  asked : ∀ a ∈ l.waiting, (a, l.request) ∈ arrived
  able : ∀ id, id ∈ l.able ↔ ∃ w ∈ workers, w.id = id ∧ couldRun w.shape l.request = true
  few : l.overtakers.length ≤ MAX_OVERTAKEN
  down : l.overtakers.Pairwise (· ≥ ·)
  younger : ∀ a ∈ l.overtakers, l.first < a
  known : ∀ a ∈ l.overtakers, ∃ s ∈ starts, s.action = a
  counted : ∀ a ∈ l.waiting, l.overtakers.countP (a < ·) =
    min MAX_OVERTAKEN (starts.countP fun s => a < s.action && couldRun s.worker.shape l.request)
  fits : ∀ h, l.hold = some h → Fits workers l.request h
  often : ∀ h, l.hold = some h → l.keeps = true

variable {workers : List Worker} {arrived : List (Nat × device_request)} {starts : List Start} {l m : Line}

/-- A line with some of its actions gone. -/
theorem LineOk.of (h : LineOk workers arrived starts l) {rest back : List Nat}
    (hs : (rest ++ back.reverse).Sublist l.waiting) (hm : l.of rest back = some m) : LineOk workers arrived starts m := by
  have hw := of_waiting l rest back
  rw [hm] at hw
  obtain ⟨h1, h2, h3, h4, h0⟩ := hw
  have hsub : m.waiting.Sublist l.waiting := h1 ▸ hs
  refine ⟨h.sorted.sublist hsub, fun a ha => h2 ▸ h.asked a (hsub.subset ha), by rw [h2, h3]; exact h.able, ?_, ?_, ?_, ?_, ?_,
    fun _ h1 => (by rw [h0] at h1; cases h1), fun _ h1 => by rw [h0] at h1; cases h1⟩
  · rw [h4]; exact Nat.le_trans (List.length_filter_le ..) h.few
  · rw [h4]; exact h.down.filter _
  · intro a ha; rw [h4] at ha; simpa using (List.mem_filter.mp ha).2
  · intro a ha; rw [h4] at ha; exact h.known a (List.mem_filter.mp ha).1
  · intro a ha
    have h5 := h.counted a (hsub.subset ha)
    rw [h2, h4, List.countP_filter, ← h5]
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

theorem next_claim (h : l.next = some m) : m.claim = l.claim := by
  simp only [Line.next, Line.of] at h
  repeat' first | (obtain rfl := Option.some.inj h; rfl) | split at h | cases h

theorem without_claim {action : Nat} (h : l.without action = some m) : m.claim = l.claim := by
  simp only [Line.without] at h
  split at h
  · exact next_claim h
  · obtain rfl := Option.some.inj h; rfl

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
    exact ⟨hw.1 ▸ h.sorted.filter _, fun a ha => h.asked a (hsub a ha), h.able, h.few, h.down, h.younger, h.known,
      fun a ha => h.counted a (hsub a ha), h.fits, h.often⟩

/-! ## Workers -/

/-- What is so of the workers: the devices of an action are those that it got, and no other has them. -/
structure WorkersOk (workers : List Worker) (running : List Start) : Prop where
  ids : workers.Pairwise (·.id ≠ ·.id)
  size : ∀ w ∈ workers, w.holders.size = w.shape.n_devices.toNat
  holds : ∀ r ∈ running, ∃ w ∈ workers, w.id = r.worker.id ∧ w.shape = r.worker.shape ∧
    ∀ d < w.shape.n_devices.toNat, r.gets[d]! ≠ 0 → w.holders[d]! = some r.action
  held : ∀ w ∈ workers, ∀ d < w.shape.n_devices.toNat, ∀ a, w.holders[d]! = some a →
    ∃ r ∈ running, r.action = a ∧ r.worker.id = w.id ∧ r.gets[d]! ≠ 0
  /-- The tenants of a worker are the actions with a claim that run there. -/
  tenants : ∀ w ∈ workers, ∀ t, t ∈ w.tenants ↔ ∃ r ∈ running, r.worker.id = w.id ∧ r.action = t.1 ∧ r.claim = some t.2
  /-- And all of them have one key. -/
  one : ∀ w ∈ workers, ∀ t ∈ w.tenants, ∀ u ∈ w.tenants, t.2 = u.2

theorem free_iff (w : Worker) {d : Nat} (hd : d < w.holders.size) : w.free[d]! = true ↔ w.holders[d]! = none := by
  simp [Worker.free, hd]

theorem take_holders (w : Worker) (a : Nat) (gets : Array UInt32) (claim : Option Affinity.Key) {d : Nat} (hd : d < w.holders.size) :
    (w.take a gets claim).holders[d]! = if gets[d]! ≠ 0 then some a else w.holders[d]! := by
  simp [Worker.take, hd]

theorem take_tenants (w : Worker) (a : Nat) (gets : Array UInt32) (claim : Option Affinity.Key) (t : Nat × Affinity.Key) :
    t ∈ (w.take a gets claim).tenants ↔ claim = some t.2 ∧ t.1 = a ∨ t ∈ w.tenants := by
  cases claim with
  | none => simp [Worker.take]
  | some key =>
    simp only [Worker.take, List.mem_cons, Option.some.injEq]
    exact or_congr_left ⟨fun h => by simp [h], fun h => Prod.ext h.2 h.1.symm⟩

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
    ∃ w ∈ workers, v = if w.id = s.worker.id then w.take s.action s.gets s.claim else w := by
  simp only [started, List.mem_map, beq_iff_eq]
  exact exists_congr fun w => and_congr_right fun _ => eq_comm

theorem started_same (w : Worker) (s : Start) :
    let v := if w.id = s.worker.id then w.take s.action s.gets s.claim else w
    v.id = w.id ∧ v.shape = w.shape ∧ v.holders.size = w.holders.size := by
  by_cases h : w.id = s.worker.id <;> simp [h, Worker.take]

/-- Who is a tenant stays one when something starts. -/
theorem started_tenants (w : Worker) (s : Start) {t : Nat × Affinity.Key} (ht : t ∈ w.tenants) :
    t ∈ (if w.id = s.worker.id then w.take s.action s.gets s.claim else w).tenants := by
  by_cases h : w.id = s.worker.id
  · rw [if_pos h, take_tenants]; exact .inr ht
  · rw [if_neg h]; exact ht

theorem WorkersOk.start {running : List Start} (h : WorkersOk workers running) {s : Start} (hw : s.worker ∈ workers)
    (ok : Placement.is_good s.worker.shape s.worker.free s.request s.gets = true)
    (hc : ∀ key, s.claim = some key → ∀ t ∈ s.worker.tenants, t.2 = key) :
    WorkersOk (started workers s) (s :: running) := by
  have free {d : Nat} (hd : d < s.worker.shape.n_devices.toNat) (h0 : s.gets[d]! ≠ 0) : s.worker.holders[d]! = none :=
    (free_iff _ (by rw [h.size _ hw]; exact hd)).mp (ok_free ok hd h0)
  have tenants {w : Worker} (hv : w ∈ workers) (t : Nat × Affinity.Key) :
      t ∈ (if w.id = s.worker.id then w.take s.action s.gets s.claim else w).tenants ↔
        ∃ r ∈ s :: running, r.worker.id = w.id ∧ r.action = t.1 ∧ r.claim = some t.2 := by
    simp only [List.mem_cons, exists_eq_or_imp]
    by_cases e : w.id = s.worker.id
    · rw [if_pos e, take_tenants, h.tenants w hv t]
      exact or_congr_left ⟨fun ⟨h1, h2⟩ => ⟨e.symm, h2.symm, h1⟩, fun ⟨_, h2, h1⟩ => ⟨h1, h2.symm⟩⟩
    · rw [if_neg e, h.tenants w hv t]
      exact ⟨.inr, fun h => h.resolve_left fun h => e h.1.symm⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left 4
  · intro v hv' t
    obtain ⟨w, hv, rfl⟩ := mem_started.mp hv'
    rw [(started_same w s).1]
    exact tenants hv t
  · intro v hv' t ht u hu
    obtain ⟨w, hv, rfl⟩ := mem_started.mp hv'
    by_cases e : w.id = s.worker.id
    · obtain rfl := unique_id h.ids hv hw e
      rw [if_pos rfl, take_tenants] at ht hu
      rcases ht with ⟨h1, -⟩ | ht <;> rcases hu with ⟨h2, -⟩ | hu
      · exact Option.some.inj (h1.symm.trans h2)
      · exact (hc _ h1 u hu).symm
      · exact hc _ h2 t ht
      · exact h.one _ hv t ht u hu
    · rw [if_neg e] at ht hu; exact h.one w hv t ht u hu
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
    · refine ⟨r.worker.take r.action r.gets r.claim, mem_started.mpr ⟨_, hw, by simp⟩, rfl, rfl, fun d hd h0 => ?_⟩
      rw [take_holders _ _ _ _ (by rw [h.size _ hw]; exact hd), if_pos h0]
    · obtain ⟨w, hv, h1, h2, h3⟩ := h.holds r hr
      obtain ⟨e1, e2, -⟩ := started_same w s
      refine ⟨_, mem_started.mpr ⟨w, hv, rfl⟩, e1.trans h1, e2.trans h2, fun d hd h0 => ?_⟩
      rw [e2] at hd
      have h4 := h3 d hd h0
      by_cases e : w.id = s.worker.id
      · obtain rfl := unique_id h.ids hv hw e
        rw [if_pos rfl, take_holders _ _ _ _ (by rw [h.size _ hw]; exact hd)]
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
    · rw [if_pos e, take_holders _ _ _ _ (by rw [h.size _ hv]; exact hd)] at ha
      by_cases h5 : s.gets[d]! = 0
      · exact old (by simpa [h5] using ha)
      · rw [if_pos h5] at ha
        exact ⟨s, .head _, Option.some.inj ha, e.symm, h5⟩
    · rw [if_neg e] at ha; exact old ha

theorem WorkersOk.leave {running : List Start} (h : WorkersOk workers running) (a : Nat) :
    WorkersOk (workers.map (·.release a)) (running.filter (·.action != a)) := by
  refine ⟨List.pairwise_map.mpr h.ids, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left 3
  · intro v hv t
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
    simp only [Worker.release, List.mem_filter, h.tenants w hw t, bne_iff_ne, ne_eq, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨r, hr, h1, h2, h3⟩, hne⟩
      exact ⟨r, ⟨hr, by rw [h2]; exact hne⟩, h1, h2, h3⟩
    · rintro ⟨r, ⟨hr, hne⟩, h1, h2, h3⟩
      exact ⟨⟨r, hr, h1, h2, h3⟩, by rw [← h2]; exact hne⟩
  · intro v hv t ht u hu
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hv
    exact h.one w hw t (List.mem_filter.mp ht).1 u (List.mem_filter.mp hu).1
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
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  rotate_left 4
  · intro w hw t
    rcases List.mem_append.mp hw with hw | hw
    · exact h.tenants w hw t
    · obtain rfl := List.mem_singleton.mp hw
      simp only [Worker.new, List.not_mem_nil, false_iff]
      rintro ⟨r, hr, e, -⟩
      obtain ⟨v, hv, h1, -⟩ := h.holds r hr
      exact Nat.lt_irrefl _ (show id < id from (h1.trans e) ▸ hid v hv)
  · intro w hw t ht u hu
    rcases List.mem_append.mp hw with hw | hw
    · exact h.one w hw t ht u hu
    · obtain rfl := List.mem_singleton.mp hw
      cases ht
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
  refine ⟨h.ids.filter _, fun w hw => h.size w (List.mem_filter.mp hw).1, ?_, ?_, ?_,
    fun w hw => h.one w (List.mem_filter.mp hw).1⟩
  rotate_left 2
  · intro w hw t
    obtain ⟨hw, hne⟩ := List.mem_filter.mp hw
    rw [h.tenants w hw t]
    constructor
    · rintro ⟨r, hr, h1, h2⟩
      exact ⟨r, List.mem_filter.mpr ⟨hr, by rw [h1]; exact hne⟩, h1, h2⟩
    · rintro ⟨r, hr, h1⟩
      exact ⟨r, (List.mem_filter.mp hr).1, h1⟩
  · intro r hr
    obtain ⟨hr, hne⟩ := List.mem_filter.mp hr
    obtain ⟨w, hw, h1, h2⟩ := h.holds r hr
    exact ⟨w, List.mem_filter.mpr ⟨hw, by rw [h1]; exact hne⟩, h1, h2⟩
  · intro w hw d hd a ha
    obtain ⟨hw, hne⟩ := List.mem_filter.mp hw
    obtain ⟨r, hr, h1, h2, h3⟩ := h.held w hw d hd a ha
    exact ⟨r, List.mem_filter.mpr ⟨hr, by rw [h2]; exact hne⟩, h1, h2, h3⟩

/-! ## What is held -/

theorem once_eq (w : Worker) (holds : List Hold) (gone : Nat → Nat → Bool) {d : Nat} (hd : d < w.holders.size) :
    (w.once holds gone)[d]! = ((match w.holders[d]! with | none => true | some a => gone d a) &&
      !(holds.filter (·.worker == w.id)).any (·.gets[d]! != 0)) := by
  simp [Worker.once, hd]
  rfl

theorem open_iff (w : Worker) (holds : List Hold) {d : Nat} (hd : d < w.holders.size) :
    (w.open holds)[d]! = true ↔ w.holders[d]! = none ∧ ∀ h ∈ holds, h.worker = w.id → h.gets[d]! = 0 := by
  rw [Worker.open, once_eq w _ _ hd]
  cases w.holders[d]! <;> simp

/-- If more is held, or taken, less is open. -/
theorem place_open_mono {v w : Worker} {less more : List Hold} {request : device_request} (hi : w.id = v.id)
    (hs : w.shape = v.shape) (hv : v.holders.size = v.shape.n_devices.toNat) (hw : w.holders.size = w.shape.n_devices.toNat)
    (hf : ∀ d < v.holders.size, w.holders[d]! = none → v.holders[d]! = none) (hh : ∀ h ∈ less, h ∈ more)
    (h : place v.shape (v.open less) request = none) : place w.shape (w.open more) request = none := by
  rw [hs]
  refine place_none_mono (fun d hd h1 => ?_) h
  obtain ⟨h2, h3⟩ := (open_iff w more (by rw [hw, hs]; exact hd)).mp h1
  exact (open_iff v less (by rw [hv]; exact hd)).mpr ⟨hf d (by rw [hv]; exact hd) h2, fun h h4 h5 => h3 h (hh h h4) (h5.trans hi.symm)⟩

theorem fits_of_place {w : Worker} {free : Array Bool} {request : device_request} {gets : Array UInt32}
    (h : place w.shape free request = some gets) : Suits w.shape request gets :=
  ⟨couldRun_of_place h, ok_mono (fun _ hd _ => allFree_free _ hd) (place_gives _ _ _ _ h)⟩

theorem spare_fits (w : Worker) (holds : List Hold) (request : device_request) (actions : List Nat) (gets : Array UInt32)
    (h : Suits w.shape request gets) :
    Suits w.shape request (w.spare holds request actions gets) := by
  induction actions generalizing gets with
  | nil => exact h
  | cons a actions ih =>
    rw [Worker.spare]
    simp only
    split
    · next hp => exact ih _ (fits_of_place hp)
    · exact ih _ h

theorem soon_right (w : Worker) (holds : List Hold) (request : device_request) :
    (∀ gets, w.soon holds request = some gets → Suits w.shape request gets) ∧
      ((place w.shape (w.once holds fun _ _ => true) request).isSome → (w.soon holds request).isSome) := by
  unfold Worker.soon
  simp only
  generalize List.filter _ _ = groups
  have h0 : ∀ gets, place w.shape (w.once holds fun _ _ => true) request = some gets →
      Suits w.shape request gets := fun _ h => fits_of_place h
  generalize place w.shape (w.once holds fun _ _ => true) request = all at h0
  induction groups generalizing all with
  | nil => exact ⟨h0, id⟩
  | cons g groups ih =>
    rw [List.foldl_cons]
    have key : (∀ gets, (match all, place w.shape (w.once holds fun d _ => in_group w.shape d.toUInt32 g.toUInt32) request with
        | some b, some gets => if w.busy gets < w.busy b then some gets else all
        | none, some gets => some gets
        | _, none => all) = some gets → Suits w.shape request gets) ∧
        (all.isSome → (match all, place w.shape (w.once holds fun d _ => in_group w.shape d.toUInt32 g.toUInt32) request with
        | some b, some gets => if w.busy gets < w.busy b then some gets else all
        | none, some gets => some gets
        | _, none => all).isSome) := by
      cases hp : place w.shape (w.once holds fun d _ => in_group w.shape d.toUInt32 g.toUInt32) request with
      | none => cases all <;> exact ⟨h0, id⟩
      | some new =>
        have hn := fits_of_place hp
        cases all with
        | none => exact ⟨fun _ h => Option.some.inj h ▸ hn, fun h => nomatch h⟩
        | some b =>
          simp only
          split
          · exact ⟨fun _ h => Option.some.inj h ▸ hn, fun _ => rfl⟩
          · exact ⟨h0, id⟩
    exact ⟨(ih _ key.1).1, fun h => (ih _ key.1).2 (key.2 h)⟩

theorem aim_right (request : device_request) (holds : List Hold) (workers : List Worker) :
    (∀ h, aim request holds workers = some h → Fits workers request h) ∧
      ((∃ w ∈ workers, (w.soon holds request).isSome) → (aim request holds workers).isSome) := by
  let step (best : Option (Worker × Array UInt32)) (w : Worker) : Option (Worker × Array UInt32) :=
    match best, w.soon holds request with
    | some b, some gets => if w.busy gets < b.1.busy b.2 then some (w, gets) else best
    | none, some gets => some (w, gets)
    | _, none => best
  have key : ∀ (ws : List Worker) (best : Option (Worker × Array UInt32)), (∀ w ∈ ws, w ∈ workers) →
      (∀ b, best = some b → b.1 ∈ workers ∧ Suits b.1.shape request b.2) →
      (∀ b, ws.foldl step best = some b → b.1 ∈ workers ∧ Suits b.1.shape request b.2) ∧
        (best.isSome ∨ (∃ w ∈ ws, (w.soon holds request).isSome) → (ws.foldl step best).isSome) := by
    intro ws
    induction ws with
    | nil => intro best _ h; exact ⟨h, fun h => h.elim id fun ⟨_, h, _⟩ => nomatch h⟩
    | cons w ws ih =>
      intro best hw h
      have hw1 := hw w (.head _)
      have hs := (soon_right w holds request).1
      have h1 : (∀ b, step best w = some b → b.1 ∈ workers ∧ Suits b.1.shape request b.2) ∧
          (best.isSome ∨ (w.soon holds request).isSome → (step best w).isSome) := by
        simp only [step]
        cases hp : w.soon holds request with
        | none => cases best <;> exact ⟨h, fun h => h.elim id fun h => nomatch h⟩
        | some new =>
          have hn := hs _ hp
          cases best with
          | none => exact ⟨fun _ h => Option.some.inj h ▸ ⟨hw1, hn⟩, fun _ => rfl⟩
          | some b =>
            simp only
            split
            · exact ⟨fun _ h => Option.some.inj h ▸ ⟨hw1, hn⟩, fun _ => rfl⟩
            · exact ⟨h, fun _ => rfl⟩
      obtain ⟨i1, i2⟩ := ih _ (fun v hv => hw v (.tail _ hv)) h1.1
      refine ⟨i1, fun h => i2 ?_⟩
      rcases h with h | ⟨v, hv, h⟩
      · exact .inl (h1.2 (.inl h))
      · rcases List.mem_cons.mp hv with rfl | hv
        · exact .inl (h1.2 (.inr h))
        · exact .inr ⟨v, hv, h⟩
  obtain ⟨k1, k2⟩ := key workers none (fun _ h => h) (fun _ h => nomatch h)
  have e : aim request holds workers = (workers.foldl step none).map fun (w, gets) =>
      { worker := w.id, gets := w.spare holds request (w.users gets) gets } := rfl
  rw [e]
  constructor
  · intro h hh
    obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hh
    obtain ⟨h1, h2⟩ := k1 b hb
    exact ⟨b.1, h1, rfl, spare_fits _ _ _ _ _ h2⟩
  · intro h
    simpa using k2 (.inr h)

theorem soon_some {w : Worker} (hw : w.holders.size = w.shape.n_devices.toNat) {request : device_request}
    (h : couldRun w.shape request = true) : (w.soon [] request).isSome := by
  refine (soon_right w [] request).2 ?_
  obtain ⟨gets, hg⟩ := Option.isSome_iff_exists.mp h
  cases hp : place w.shape (w.once [] fun _ _ => true) request with
  | some _ => rfl
  | none =>
    rw [place_none_mono (fun d hd _ => ?_) hp] at hg
    · cases hg
    · rw [once_eq w _ _ (by rw [hw]; exact hd)]
      cases w.holders[d]! <;> simp

theorem mem_targets {holds : List Hold} {w : Worker} (h : w ∈ l.targets holds workers) : w ∈ workers ∧ w.id ∈ l.able := by
  simp only [Line.targets, List.partition_eq_filter_filter] at h
  have h := List.mem_of_mem_take h
  simp only [Line.workers, List.mem_append, List.mem_filter, List.contains_iff_mem] at h
  rcases h with h | h <;> exact h.1

theorem targets_some {holds : List Hold} {w : Worker} (hw : w ∈ workers) (ha : w.id ∈ l.able) :
    ∃ v, v ∈ l.targets holds workers := by
  refine List.exists_mem_of_ne_nil _ fun h => ?_
  simp only [Line.targets, List.partition_eq_filter_filter] at h
  rcases List.take_eq_nil_iff.mp h with h | h
  · cases h
  · have hm : w ∈ l.workers workers := List.mem_filter.mpr ⟨hw, by simpa using ha⟩
    obtain ⟨h1, h2⟩ := List.append_eq_nil_iff.mp h
    by_cases hc : holds.any (·.worker == w.id) = true
    · exact List.filter_eq_nil_iff.mp h2 w hm hc
    · exact List.filter_eq_nil_iff.mp h1 w hm (by simpa using hc)

/-- What changes once a line may hold something: that alone. -/
structure Aimed (holds : List Hold) (workers takers : List Worker) (l m : Line) : Prop where
  same : ∃ hold, m = { l with hold }
  fits : (∀ h, l.hold = some h → Fits workers l.request h) → ∀ h, m.hold = some h → Fits workers l.request h
  sure : l.keeps = true → m.hold = none → (∀ w ∈ takers, w.id ∉ l.able) ∨ MAX_HOLDS ≤ (l.rivals holds workers).length
  able : ∀ h, m.hold = some h →
    l.hold ≠ none ∨ l.keeps = true ∧ (∃ w ∈ takers, w.id ∈ l.able) ∧ (l.rivals holds workers).length < MAX_HOLDS

/-- What is so of the sizes and numbers of workers. -/
structure Sized (workers : List Worker) : Prop where
  ids : workers.Pairwise (·.id ≠ ·.id)
  size : ∀ w ∈ workers, w.holders.size = w.shape.n_devices.toNat

theorem aimed_right {takers : List Worker} (hsub : ∀ w ∈ takers, w ∈ workers)
    (hz : ∀ w ∈ workers, w.holders.size = w.shape.n_devices.toNat)
    (ha : ∀ w ∈ workers, w.id ∈ l.able → couldRun w.shape l.request = true) (holds : List Hold) :
    Aimed holds workers takers l (l.aimed holds workers takers) ∧ ∀ h, l.hold = some h → (l.aimed holds workers takers).hold = some h := by
  unfold Line.aimed
  split
  · next hc =>
    refine ⟨⟨⟨l.hold, rfl⟩, id, fun hk hn => ?_, fun _ h => .inl (by simp [h])⟩, fun _ h => h⟩
    simp [hk, hn] at hc
    exact .inr hc
  · next hc =>
    have hn : l.hold = none := by
      cases h : l.hold <;> simp [h] at hc ⊢
    simp [hn] at hc
    simp only
    have fits : ∀ h, (aim l.request holds (l.targets holds takers) <|> aim l.request [] (l.targets holds takers)) = some h →
        Fits (l.targets holds takers) l.request h := by
      intro h hh
      cases h1 : aim l.request holds (l.targets holds takers) with
      | none => simp only [h1] at hh; exact (aim_right ..).1 h hh
      | some k => simp only [h1] at hh; exact (aim_right ..).1 h (h1.trans hh)
    refine ⟨⟨⟨_, rfl⟩, fun _ h hh => ?_, fun _ hh => .inl fun w hw hb => ?_, fun h hh => ?_⟩, fun h hh => by rw [hn] at hh; cases hh⟩
    · exact (fits h hh).mono fun w hw _ => ⟨w, hsub w (mem_targets hw).1, rfl, rfl⟩
    · obtain ⟨v, hv⟩ := targets_some (holds := holds) hw hb
      obtain ⟨h1, h2⟩ := mem_targets hv
      have := (aim_right l.request [] (l.targets holds takers)).2 ⟨v, hv, soon_some (hz v (hsub v h1)) (ha v (hsub v h1) h2)⟩
      cases h3 : aim l.request holds (l.targets holds takers) with
      | none =>
        have hh : aim l.request [] (l.targets holds takers) = none := by simp only [h3] at hh; exact hh
        rw [hh] at this; cases this
      | some k => simp only [h3] at hh; cases hh
    · obtain ⟨w, hw, -⟩ := fits h hh
      exact .inr ⟨hc.1, ⟨w, mem_targets hw⟩, hc.2⟩

theorem settled_right {takers : List Worker} (hsub : ∀ w ∈ takers, w ∈ workers)
    (hz : ∀ w ∈ workers, w.holders.size = w.shape.n_devices.toNat)
    (ha : ∀ w ∈ workers, w.id ∈ l.able → couldRun w.shape l.request = true) (holds : List Hold) (freed : List Nat) :
    Aimed holds workers takers l (l.settled holds freed workers takers) ∧ ∀ h, l.hold = some h →
      ∃ h', (l.settled holds freed workers takers).hold = some h' ∧ (h' = h ∨ h'.busy workers < h.busy workers) := by
  unfold Line.settled
  split
  · next hn => exact ⟨(aimed_right hsub hz ha holds).1, fun h hh => by rw [hn] at hh; cases hh⟩
  · next h hh =>
    have stay : Aimed holds workers takers l l ∧ ∀ h, l.hold = some h →
        ∃ h', l.hold = some h' ∧ (h' = h ∨ h'.busy workers < h.busy workers) :=
      ⟨⟨⟨l.hold, rfl⟩, id, fun _ hn => (by rw [hh] at hn; cases hn), fun _ h => .inl (by simp [h])⟩,
        fun h hh => ⟨h, hh, .inl rfl⟩⟩
    simp only
    split
    · exact stay
    · split
      · next better hb =>
        split
        · next hlt =>
          refine ⟨⟨⟨_, rfl⟩, fun _ h1 h2 => ?_, fun _ hn => (nomatch hn), fun _ _ => .inl (by simp [hh])⟩,
            fun h1 h2 => ⟨better, rfl, ?_⟩⟩
          · obtain rfl := Option.some.inj h2
            exact ((aim_right ..).1 _ hb).mono fun w hw _ =>
              ⟨w, hsub w (List.mem_filter.mp (List.mem_filter.mp hw).1).1, rfl, rfl⟩
          · rw [hh] at h2; obtain rfl := Option.some.inj h2; exact .inr hlt
        · exact stay
      · exact stay

/-- What a line comes to hold is what it held, or devices of a worker that takes it. -/
theorem aimed_where (l : Line) (holds : List Hold) (workers takers : List Worker) {k : Hold}
    (h : (l.aimed holds workers takers).hold = some k) :
    l.hold = some k ∨ ∃ w ∈ takers, w.id = k.worker := by
  unfold Line.aimed at h
  split at h
  · exact .inl h
  · right
    have fits : Fits (l.targets holds takers) l.request k := by
      cases h1 : aim l.request holds (l.targets holds takers) with
      | none => simp only [h1] at h; exact (aim_right ..).1 k h
      | some k' => simp only [h1] at h; exact (aim_right ..).1 k (h1.trans h)
    obtain ⟨w, hw, e, -⟩ := fits
    exact ⟨w, (mem_targets hw).1, e⟩

theorem settled_where (l : Line) (holds : List Hold) (freed : List Nat) (workers takers : List Worker) {k : Hold}
    (h : (l.settled holds freed workers takers).hold = some k) : l.hold = some k ∨ ∃ w ∈ takers, w.id = k.worker := by
  unfold Line.settled at h
  split at h
  · exact aimed_where l holds workers takers h
  · next h0 hh =>
    simp only at h
    split at h
    · exact .inl h
    · split at h
      · next better hb =>
        split at h
        · obtain rfl := Option.some.inj h
          obtain ⟨w, hw, e, -⟩ := (aim_right ..).1 _ hb
          exact .inr ⟨w, (List.mem_filter.mp (List.mem_filter.mp hw).1).1, e⟩
        · exact .inl h
      · exact .inl h

variable {holds : List Hold}

theorem LineOk.aimed {takers : List Worker} (h : LineOk workers arrived starts l) (ha : Aimed holds workers takers l m) :
    LineOk workers arrived starts m := by
  obtain ⟨⟨hold, rfl⟩, h1, -, h2⟩ := ha
  refine { h with fits := h1 h.fits, often := fun k hk => ?_ }
  rcases h2 k hk with h3 | h3
  · obtain ⟨k', hk'⟩ := Option.ne_none_iff_exists'.mp h3
    exact h.often k' hk'
  · exact h3.1

theorem Aimed.eq {takers : List Worker} (ha : Aimed holds workers takers l m) :
    m.waiting = l.waiting ∧ m.first = l.first ∧ m.request = l.request ∧
    m.able = l.able ∧ m.keeps = l.keeps := by
  obtain ⟨⟨hold, rfl⟩, -, -, -⟩ := ha
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem LineOk.could (h : LineOk workers arrived starts l) (hi : workers.Pairwise (·.id ≠ ·.id)) :
    ∀ w ∈ workers, w.id ∈ l.able → couldRun w.shape l.request = true := fun w hw ha => by
  obtain ⟨v, hv, e, h1⟩ := (h.able _).mp ha
  rwa [unique_id hi hv hw e] at h1

/-! ## Workers that are closed -/

theorem closed_iff (w : Worker) (lines : List Line) (a : Nat) (key : Affinity.Key) : w.closed lines a (some key) = true ↔
    (∃ t ∈ w.tenants, t.2 ≠ key) ∨ ∃ b ∈ lines, b.first < a ∧ w.id ∈ b.able ∧ ∃ k, b.claim = some k ∧ k ≠ key := by
  simp only [Worker.closed, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq,
    List.contains_iff_mem, Option.any_eq_true, and_assoc]
  refine or_congr_right (exists_congr fun b => and_congr_right fun _ => and_congr_right fun _ => ?_)
  exact ⟨fun ⟨⟨k, h1, h2⟩, h3⟩ => ⟨h3, k, h1, h2⟩, fun ⟨h3, k, h1, h2⟩ => ⟨⟨k, h1, h2⟩, h3⟩⟩

/-- Each line of `less` is among `more`, with its first, its claim and the workers that are able. -/
def Among (less more : List Line) : Prop := ∀ b ∈ less, ∃ b' ∈ more, b'.first = b.first ∧ b'.claim = b.claim ∧ b'.able = b.able

theorem Among.cons (stuck : List Line) (l : Line) : Among stuck (l :: stuck) := fun b hb => ⟨b, .tail _ hb, rfl, rfl, rfl⟩

/-- A worker stays closed with more tenants, more lines, and for a younger action. -/
theorem closed_mono {v w : Worker} {less more : List Line} (ht : ∀ t ∈ w.tenants, t ∈ v.tenants) (hi : v.id = w.id)
    (hm : Among less more) {a b : Nat} (hab : a ≤ b) {claim : Option Affinity.Key} (h : w.closed less a claim = true) :
    v.closed more b claim = true := by
  cases claim with
  | none => cases h
  | some key =>
    rw [closed_iff] at h ⊢
    rcases h with ⟨t, h1, h2⟩ | ⟨c, h1, h2, h3, h4⟩
    · exact .inl ⟨t, ht t h1, h2⟩
    · obtain ⟨c', g1, g2, g3, g4⟩ := hm c h1
      exact .inr ⟨c', g1, by omega, by rw [g4, hi]; exact h3, by rw [g3]; exact h4⟩

theorem open_mono {v w : Worker} {less more : List Line} (ht : ∀ t ∈ w.tenants, t ∈ v.tenants) (hi : v.id = w.id)
    (hm : Among less more) {a b : Nat} (hab : a ≤ b) {claim : Option Affinity.Key} (h : v.closed more b claim = false) :
    w.closed less a claim = false :=
  Bool.eq_false_iff.mpr fun hc => Bool.eq_false_iff.mp h (closed_mono ht hi hm hab hc)

theorem mem_takers {stuck : List Line} {w : Worker} :
    w ∈ l.takers stuck workers ↔ w ∈ workers ∧ w.closed stuck l.first l.claim = false := by
  unfold Line.takers
  cases h : l.claim with
  | none => simp [Worker.closed]
  | some key =>
    simp only [List.mem_filter, Bool.not_eq_true']
    refine and_congr_right fun _ => ?_
    rw [Bool.eq_false_iff, Bool.eq_false_iff, Ne, Ne, closed_iff]
    simp only [Bool.or_eq_true, List.any_eq_true, bne_iff_ne, ne_eq, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq,
      Option.any_eq_true, List.contains_iff_mem]
    refine not_congr (or_congr_right ?_)
    exact ⟨fun ⟨b, ⟨h1, h2, h3⟩, h4⟩ => ⟨b, h1, h2, h4, h3⟩, fun ⟨b, h1, h2, h4, h3⟩ => ⟨b, ⟨h1, h2, h3⟩, h4⟩⟩

/-- A worker that is not closed to a claim has tenants of that key alone. -/
theorem open_tenants {w : Worker} {lines : List Line} {a : Nat} {claim : Option Affinity.Key} (h : w.closed lines a claim = false) :
    ∀ key, claim = some key → ∀ t ∈ w.tenants, t.2 = key := by
  rintro key rfl t ht
  refine Decidable.byContradiction fun hne => ?_
  rw [(closed_iff w lines a key).mpr (.inl ⟨t, ht, hne⟩)] at h
  cases h

/-- No line holds devices of a worker that is closed to it. -/
def Unshut (lines : List Line) (workers : List Worker) : Prop :=
  ∀ b ∈ lines, ∀ k, b.hold = some k → ∀ w ∈ workers, w.id = k.worker → w.closed lines b.first b.claim = false

/-- That stays so with other lines and workers, if what is held was held before, by a line with that first and claim, on a worker
with no fewer tenants, and each line that is older than one which holds devices was there before, no younger, with that claim and
for no fewer of those workers. -/
theorem Unshut.of {lines lines' : List Line} {workers workers' : List Worker} (h : Unshut lines workers)
    (hl : ∀ b' ∈ lines', ∀ k, b'.hold = some k → ∃ b ∈ lines, b.hold = some k ∧ b.first = b'.first ∧ b.claim = b'.claim)
    (hw : ∀ w' ∈ workers', ∀ b' ∈ lines', ∀ k, b'.hold = some k → w'.id = k.worker →
      ∃ w ∈ workers, w.id = w'.id ∧ ∀ t ∈ w'.tenants, t ∈ w.tenants)
    (hc : ∀ c' ∈ lines', ∀ b' ∈ lines', c'.first < b'.first → b'.hold.isSome = true →
      ∃ c ∈ lines, c.first ≤ c'.first ∧ c.claim = c'.claim ∧ ∀ w ∈ workers, w.id ∈ c'.able → w.id ∈ c.able) :
    Unshut lines' workers' := by
  intro b' hb' k hk w' hw' e
  obtain ⟨b, hb, h1, h2, h3⟩ := hl b' hb' k hk
  obtain ⟨w, hw0, h4, h5⟩ := hw w' hw' b' hb' k hk e
  have hopen := h b hb k h1 w hw0 (h4.trans e)
  cases hkey : b'.claim with
  | none => rfl
  | some key =>
    rw [h3, hkey] at hopen
    refine Bool.eq_false_iff.mpr fun hx => ?_
    rw [(closed_iff ..).mpr] at hopen
    · cases hopen
    · rcases (closed_iff ..).mp hx with ⟨t, g1, g2⟩ | ⟨c', g1, g2, g3, g4⟩
      · exact .inl ⟨t, h5 t g1, g2⟩
      · obtain ⟨c, f1, f2, f3, f4⟩ := hc c' g1 b' hb' g2 (by rw [hk]; rfl)
        exact .inr ⟨c, f1, by omega, f4 w hw0 (h4 ▸ g3), by rw [f3]; exact g4⟩

/-! ## The queue -/

/-- What is so of a queue at all times. -/
structure Good (q : Queue) (arrived : List (Nat × device_request)) (starts running : List Start) (left : List Nat) :
    Prop where
  workers : WorkersOk q.workers running
  lines : ∀ l ∈ q.lines, LineOk q.workers arrived starts l
  apart : q.lines.Pairwise fun l m => ∀ a ∈ l.waiting, a ∉ m.waiting
  asks : q.lines.Pairwise fun l m => l.request ≠ m.request ∨ l.claim ≠ m.claim
  fresh : ∀ l ∈ q.lines, ∀ a ∈ l.waiting, ∀ s ∈ starts, s.action ≠ a
  once : starts.Pairwise (·.action ≠ ·.action)
  does : ∀ s ∈ starts, (s.action, s.request) ∈ arrived ∧
    Placement.is_good s.worker.shape (allFree s.worker.shape) s.request s.gets = true
  ran : ∀ r ∈ running, r ∈ starts
  numbers : arrived.Pairwise (·.1 ≠ ·.1)
  actions : ∀ p ∈ arrived, p.1 < q.nextAction
  ids : ∀ w ∈ q.workers, w.id < q.nextWorker
  kept : ∀ p ∈ arrived, (∃ l ∈ q.lines, p.1 ∈ l.waiting ∧ l.request = p.2) ∨ (∃ s ∈ starts, s.action = p.1) ∨ p.1 ∈ left
  unshut : Unshut q.lines q.workers

variable {q : Queue} {running : List Start} {left : List Nat}

theorem Good.perm (h : Good q arrived starts running left) {lines : List Line} (hp : q.lines.Perm lines) :
    Good { q with lines } arrived starts running left := by
  refine { h with lines := ?_, apart := ?_, asks := ?_, fresh := ?_, kept := ?_, unshut := ?_ }
  rotate_right
  · exact h.unshut.of (fun b hb k hk => ⟨b, hp.mem_iff.mpr hb, hk, rfl, rfl⟩) (fun w hw _ _ _ _ _ => ⟨w, hw, rfl, fun _ h => h⟩)
      fun c hc _ _ _ _ => ⟨c, hp.mem_iff.mpr hc, Nat.le_refl _, rfl, fun _ _ h => h⟩
  · exact fun l hl => h.lines l (hp.mem_iff.mpr hl)
  · exact hp.pairwise h.apart fun h a h1 h2 => h a h2 h1
  · exact hp.pairwise h.asks fun h => h.imp Ne.symm Ne.symm
  · exact fun l hl => h.fresh l (hp.mem_iff.mpr hl)
  · intro p hm
    rcases h.kept p hm with ⟨l, hl, h1⟩ | h1
    · exact .inl ⟨l, hp.mem_iff.mp hl, h1⟩
    · exact .inr h1

/-- What is so of a queue is so of one with the same lines, workers and numbers: keys and homes have no part in it. -/
theorem Good.of_same {q' : Queue} (h : Good q' arrived starts running left) (e1 : q.lines = q'.lines) (e2 : q.workers = q'.workers)
    (e3 : q.nextAction = q'.nextAction) (e4 : q.nextWorker = q'.nextWorker) : Good q arrived starts running left := by
  cases q; cases q'
  simp only at e1 e2 e3 e4
  subst e1 e2 e3 e4
  exact { h with }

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

theorem Fits.started {request : device_request} {h : Hold} (hf : Fits workers request h) (s : Start) :
    Fits (started workers s) request h :=
  hf.mono fun w hw _ => ⟨_, mem_started.mpr ⟨w, hw, rfl⟩, (started_same w s).1, (started_same w s).2.1⟩

/-- A line that a start does not overtake. -/
theorem LineOk.start (h : LineOk workers arrived starts l) {s : Start} (hs : ∀ a ∈ l.waiting, s.action < a) :
    LineOk (started workers s) arrived (s :: starts) l := by
  refine { h with
    able := fun id => (h.able id).trans (able_started ..).symm
    known := fun a ha => let ⟨t, ht, e⟩ := h.known a ha; ⟨t, .tail _ ht, e⟩
    counted := fun a ha => ?_
    fits := fun k hk => (h.fits k hk).started s }
  rw [List.countP_cons_of_neg (by have := hs a ha; simp; omega)]
  exact h.counted a ha

theorem insertDown_perm (n : Nat) (ns : List Nat) : (insertDown n ns).Perm (n :: ns) := by
  induction ns with
  | nil => exact .refl _
  | cons m ns ih =>
    simp only [insertDown]
    split
    · exact .refl _
    · exact (ih.cons m).trans (.swap ..)

theorem insertDown_down {n : Nat} {ns : List Nat} (h : ns.Pairwise (· ≥ ·)) : (insertDown n ns).Pairwise (· ≥ ·) := by
  induction h with
  | nil => exact List.pairwise_singleton ..
  | @cons m ns h1 h2 ih =>
    simp only [insertDown]
    split
    · next h =>
      refine .cons (fun k hk => ?_) (.cons h1 h2)
      rcases List.mem_cons.mp hk with rfl | hk
      · exact h
      · exact Nat.le_trans (h1 k hk) h
    · refine .cons (fun k hk => ?_) ih
      rcases List.mem_cons.mp ((insertDown_perm n ns).mem_iff.mp hk) with rfl | hk
      · exact Nat.le_of_not_le (by assumption)
      · exact h1 k hk

theorem countP_take {ns : List Nat} (h : ns.Pairwise (· ≥ ·)) (n a : Nat) :
    (ns.take n).countP (a < ·) = min n (ns.countP (a < ·)) := by
  induction h generalizing n with
  | nil => simp
  | @cons m ns h1 _ ih =>
    cases n with
    | zero => simp
    | succ n =>
      rw [List.take_succ_cons, List.countP_cons, List.countP_cons, ih]
      by_cases hm : a < m
      · simp [hm]
      · have : ns.countP (a < ·) = 0 := List.countP_eq_zero.mpr fun k hk hk' => by
          have := h1 k hk; simp at hk'; omega
        simp [hm, this]

theorem insertDown_length (n : Nat) (ns : List Nat) : (insertDown n ns).length = ns.length + 1 :=
  (insertDown_perm n ns).length_eq

theorem overtaken_same (l : Line) (a w : Nat) : (l.overtaken a w).waiting = l.waiting ∧
    (l.overtaken a w).first = l.first ∧ (l.overtaken a w).request = l.request ∧ (l.overtaken a w).able = l.able ∧
    (l.keeps = true → (l.overtaken a w).keeps = true) ∧ (l.overtaken a w).hold = l.hold := by
  unfold Line.overtaken
  split
  · refine ⟨rfl, rfl, rfl, rfl, fun h => ?_, rfl⟩
    simp [Line.keeps, insertDown_length] at h ⊢; omega
  · exact ⟨rfl, rfl, rfl, rfl, id, rfl⟩

/-- An older line, that a start may overtake. -/
theorem LineOk.overtaken (h : LineOk workers arrived starts l) (hi : workers.Pairwise (·.id ≠ ·.id)) {s : Start}
    (hw : s.worker ∈ workers) (hf : l.first < s.action) :
    LineOk (started workers s) arrived (s :: starts) (l.overtaken s.action s.worker.id) := by
  have able (id : Nat) := (h.able id).trans (able_started (s := s) l.request id).symm
  have hc : s.worker.id ∈ l.able ↔ couldRun s.worker.shape l.request = true := by
    rw [h.able]
    constructor
    · rintro ⟨w, hv, e, h1⟩; obtain rfl := unique_id hi hv hw e; exact h1
    · exact fun h1 => ⟨_, hw, rfl, h1⟩
  by_cases ho : s.worker.id ∈ l.able
  · have e : l.overtaken s.action s.worker.id =
        { l with overtakers := (insertDown s.action l.overtakers).take MAX_OVERTAKEN } := by simp [Line.overtaken, ho]
    rw [e]
    have hp := insertDown_perm s.action l.overtakers
    have hd := insertDown_down (n := s.action) h.down
    refine ⟨h.sorted, h.asked, able, List.length_take_le .., hd.sublist (List.take_sublist ..), ?_, ?_, fun a ha => ?_,
      fun k hk => (h.fits k hk).started s, fun k hk => ?_⟩
    · intro a ha
      rcases List.mem_cons.mp (hp.mem_iff.mp (List.mem_of_mem_take ha)) with rfl | ha
      · exact hf
      · exact h.younger a ha
    · intro a ha
      rcases List.mem_cons.mp (hp.mem_iff.mp (List.mem_of_mem_take ha)) with rfl | ha
      · exact ⟨s, .head _, rfl⟩
      · obtain ⟨t, ht, e⟩ := h.known a ha; exact ⟨t, .tail _ ht, e⟩
    · simp only
      rw [countP_take hd, hp.countP_eq]
      simp only [List.countP_cons, h.counted a ha, hc.mp ho, Bool.and_true]
      split <;> omega
    · have := h.often k hk
      simp [Line.keeps, insertDown_length] at this ⊢; omega
  · have e : l.overtaken s.action s.worker.id = l := by simp [Line.overtaken, ho]
    rw [e]
    refine { h with
      able := able
      known := fun a ha => let ⟨t, ht, e⟩ := h.known a ha; ⟨t, .tail _ ht, e⟩
      counted := fun a ha => ?_
      fits := fun k hk => (h.fits k hk).started s }
    have h1 : couldRun s.worker.shape l.request = false := Bool.eq_false_iff.mpr fun h => ho (hc.mpr h)
    rw [List.countP_cons_of_neg (by simp [h1])]
    exact h.counted a ha

theorem Sized.started (h : Sized workers) (s : Start) : Sized (started workers s) := by
  constructor
  · refine List.pairwise_map.mpr (h.ids.imp fun {v w} hvw => ?_)
    have h1 := (started_same v s).1
    have h2 := (started_same w s).1
    simp only [beq_iff_eq] at *
    rw [h1, h2]; exact hvw
  · intro v hv
    obtain ⟨w, hw, rfl⟩ := mem_started.mp hv
    obtain ⟨-, h2, h3⟩ := started_same w s
    rw [h2, h3]; exact h.size w hw

theorem WorkersOk.sized {running : List Start} (h : WorkersOk workers running) : Sized workers := ⟨h.ids, h.size⟩

/-- What an older line is then. It keeps what it holds. -/
theorem passed_same (stuck : List Line) (l : Line) (workers : List Worker) (s : Start) :
    (l.passed stuck workers s).waiting = l.waiting ∧ (l.passed stuck workers s).first = l.first ∧
      (l.passed stuck workers s).request = l.request ∧ (l.passed stuck workers s).able = l.able ∧
      (l.keeps = true → (l.passed stuck workers s).keeps = true) ∧
      ∀ h, l.hold = some h → (l.passed stuck workers s).hold = some h := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := overtaken_same l s.action s.worker.id
  unfold Line.passed Line.aimed
  split
  · exact ⟨h1, h2, h3, h4, h5, fun h hh => h6.trans hh⟩
  · next hc =>
    refine ⟨h1, h2, h3, h4, h5, fun h hh => ?_⟩
    rw [h6, hh] at hc; simp at hc

/-- The workers that take a line are some of the workers. -/
theorem takers_sub (l : Line) (stuck : List Line) (workers : List Worker) : ∀ w ∈ l.takers stuck workers, w ∈ workers := by
  unfold Line.takers
  split
  · exact fun _ h => h
  · exact fun _ h => (List.mem_filter.mp h).1

theorem aimed_claim (l : Line) (holds : List Hold) (workers takers : List Worker) : (l.aimed holds workers takers).claim = l.claim := by
  unfold Line.aimed; split <;> rfl

theorem passed_claim (stuck : List Line) (l : Line) (workers : List Worker) (s : Start) :
    (l.passed stuck workers s).claim = l.claim := by
  rw [Line.passed, aimed_claim]; unfold Line.overtaken; split <;> rfl

theorem settled_claim (l : Line) (holds : List Hold) (freed : List Nat) (workers takers : List Worker) :
    (l.settled holds freed workers takers).claim = l.claim := by
  unfold Line.settled
  repeat' first | rfl | exact aimed_claim .. | split | (dsimp only; split)

theorem passed_where (older : List Line) (l : Line) (workers : List Worker) (s : Start) {k : Hold}
    (h : (l.passed older workers s).hold = some k) : l.hold = some k ∨ ∃ w ∈ l.takers older workers, w.id = k.worker := by
  rw [Line.passed] at h
  exact (aimed_where _ _ _ _ h).imp_left fun h => (overtaken_same l s.action s.worker.id).2.2.2.2.2 ▸ h

theorem without_hold {action : Nat} (h : l.without action = some m) {k : Hold} (hk : m.hold = some k) :
    l.hold = some k ∧ m.first = l.first := by
  simp only [Line.without] at h
  split at h
  · have := of_waiting l l.rest l.back
    rw [show l.of l.rest l.back = some m from h] at this
    rw [this.2.2.2.2] at hk; cases hk
  · obtain rfl := Option.some.inj h; exact ⟨hk, rfl⟩

theorem without_able {action : Nat} (h : l.without action = some m) : m.able = l.able := by
  simp only [Line.without] at h
  split at h
  · have := of_waiting l l.rest l.back
    rw [show l.of l.rest l.back = some m from h] at this
    exact this.2.2.1
  · obtain rfl := Option.some.inj h; rfl

/-- How many of the devices that are held for older ones are on workers that `p` takes. -/
def rivalsOf (p : Hold → Bool) (lines : List Line) (a : Nat) : Nat := ((holdsOf lines a).filter p).length

theorem rivalsOf_cons (p : Hold → Bool) (l : Line) (lines : List Line) (a : Nat) :
    rivalsOf p (l :: lines) a = rivalsOf p lines a + if l.first < a ∧ l.hold.any p = true then 1 else 0 := by
  simp only [rivalsOf, holdsOf, List.filterMap_cons]
  by_cases h1 : l.first < a
  · cases h2 : l.hold with
    | none => simp [h1]
    | some h => by_cases h3 : p h = true <;> simp [h1, h3, List.filter_cons]
  · simp [h1]

theorem holdsOf_cons (p : Hold → Bool) (l : Line) (lines : List Line) (a : Nat) :
    rivalsOf p lines a ≤ rivalsOf p (l :: lines) a := by
  rw [rivalsOf_cons]; omega

theorem rivals_length (l : Line) (workers : List Worker) (lines : List Line) (a : Nat) :
    (l.rivals (holdsOf lines a) workers).length = rivalsOf (l.rival workers) lines a := by
  simp only [Line.rivals, rivalsOf]

/-- Lines that ask for the same, and that the same workers could run, have the same holds in their way. -/
theorem rival_able {l m : Line} (e : m.able = l.able) (r : m.request = l.request) (workers : List Worker) :
    m.rival workers = l.rival workers := by
  funext h; simp only [Line.rival, e, r]

theorem rivals_able {l m : Line} (e : m.able = l.able) (r : m.request = l.request) (holds : List Hold) (workers : List Worker) :
    m.rivals holds workers = l.rivals holds workers := by
  simp only [Line.rivals, rival_able e r]

/-- Looking at each number below a bound is looking at each of that list. -/
theorem any_range (n : Nat) (f : Nat → Bool) : (Nat.any n fun d _ => f d) = (List.range n).any f := by
  induction n with
  | zero => simp
  | succ n ih => simp only [Nat.any_succ, ih, List.range_succ, List.any_append, List.any_cons, List.any_nil, Bool.or_false]

/-- What `serves` says, with the devices and the parts as lists. -/
theorem serves_eq (w : Worker) (request : device_request) (gets : Array UInt32) : w.serves request gets =
    (List.range w.shape.n_devices.toNat).any fun d => gets[d]! != 0 &&
      (List.range request.n_parts.toNat).any fun p => part_asks request.parts[p]! w.shape.kinds[d]! != 0 := by
  simp only [Worker.serves, asksFor, any_range]

/-- What is in the way of a line is so by the numbers of the workers and what they have, which a start leaves as it is. -/
theorem rival_started (l : Line) (workers : List Worker) (s : Start) : l.rival (started workers s) = l.rival workers := by
  funext h
  simp only [Line.rival, started, List.any_map]
  congr 2
  funext w
  have h1 := (started_same w s).1
  have h2 : (if w.id = s.worker.id then w.take s.action s.gets s.claim else w).serves l.request h.gets = w.serves l.request h.gets := by
    by_cases e : w.id = s.worker.id
    · rw [if_pos e]; rfl
    · rw [if_neg e]
  simp only [Function.comp_apply, beq_iff_eq]
  rw [h1, h2]

theorem overtake_of {lines : List Line} (workers : List Worker) (s : Start) (hl : l ∈ lines) :
    ∃ older, l.passed older workers s ∈ overtake lines workers s := by
  induction lines with
  | nil => cases hl
  | cons n older ih =>
    rcases List.mem_cons.mp hl with rfl | hl
    · exact ⟨_, .head _⟩
    · obtain ⟨o, h⟩ := ih hl; exact ⟨o, .tail _ h⟩

/-- Where a line that was overtaken comes from. No fewer devices are held for older ones. The lines that it is aimed with are among
those after it, and have each that is older than it. -/
theorem overtake_from {lines : List Line} {workers : List Worker} {s : Start} (hm : m ∈ overtake lines workers s) :
    ∃ l ∈ lines, ∃ older, m = l.passed older workers s ∧
      (∀ p, rivalsOf p older l.first ≤ rivalsOf p (overtake lines workers s) l.first) ∧
      (lines.Pairwise (·.first > ·.first) → ∀ p, rivalsOf p lines l.first ≤ rivalsOf p older l.first) ∧
      (∀ c ∈ older, c ∈ overtake lines workers s) ∧
      (lines.Pairwise (·.first > ·.first) → ∀ c ∈ lines, c.first < l.first →
        ∃ c' ∈ older, c'.first = c.first ∧ c'.claim = c.claim ∧ c'.able = c.able) := by
  induction lines with
  | nil => cases hm
  | cons n older ih =>
    have more (p : Hold → Bool) (a : Nat) : rivalsOf p older a ≤ rivalsOf p (overtake older workers s) a := by
      clear ih hm
      induction older with
      | nil => exact Nat.le_refl _
      | cons k older ih =>
        obtain ⟨-, h1, -, -, -, h2⟩ := passed_same (overtake older workers s) k workers s
        simp only [overtake, rivalsOf_cons, h1]
        have : (k.first < a ∧ k.hold.any p = true) → (k.first < a ∧ (k.passed (overtake older workers s) workers s).hold.any p = true) := by
          rintro ⟨h3, h4⟩
          cases h5 : k.hold with
          | none => simp [h5] at h4
          | some h => rw [h2 h h5]; rw [h5] at h4; exact ⟨h3, h4⟩
        split <;> split <;> first | omega | (exfalso; exact ‹¬_› (this ‹_›))
    simp only [overtake] at hm ⊢
    rcases List.mem_cons.mp hm with rfl | hm
    · refine ⟨n, .head _, _, rfl, fun p => holdsOf_cons .., fun _ p => ?_, fun c hc => .tail _ hc, fun _ c hc hlt => ?_⟩
      · have : rivalsOf p (n :: older) n.first = rivalsOf p older n.first := by simp [rivalsOf_cons]
        rw [this]; exact more p _
      · rcases List.mem_cons.mp hc with rfl | hc
        · exact absurd hlt (Nat.lt_irrefl _)
        · obtain ⟨o, ho⟩ := overtake_of workers s hc
          obtain ⟨-, h1, -, h2, -⟩ := passed_same o c workers s
          exact ⟨_, ho, h1, passed_claim .., h2⟩
    · obtain ⟨l, hl, o, h1, h2, h3, h6, h7⟩ := ih hm
      refine ⟨l, .tail _ hl, o, h1, fun p => Nat.le_trans (h2 p) (holdsOf_cons ..), fun hs p => ?_,
        fun c hc => .tail _ (h6 c hc), fun hs c hc hlt => ?_⟩
      · obtain ⟨h4, h5⟩ := List.pairwise_cons.mp hs
        have : rivalsOf p (n :: older) l.first = rivalsOf p older l.first := by
          have := h4 l hl
          simp [rivalsOf_cons, Nat.not_lt.mpr (Nat.le_of_lt this)]
        rw [this]; exact h3 h5 p
      · obtain ⟨h4, h5⟩ := List.pairwise_cons.mp hs
        rcases List.mem_cons.mp hc with rfl | hc
        · have := h4 l hl; omega
        · exact h7 h5 c hc hlt

theorem overtake_pairwise {R : Line → Line → Prop} {workers : List Worker} {s : Start}
    (hR : ∀ l m o o', R l m → R (l.passed o workers s) (m.passed o' workers s)) {lines : List Line} (h : lines.Pairwise R) :
    (overtake lines workers s).Pairwise R := by
  induction h with
  | nil => exact .nil
  | cons h1 _ ih =>
    refine .cons (fun m hm => ?_) ih
    obtain ⟨l, hl, o, rfl, -⟩ := overtake_from hm
    exact hR _ _ _ _ (h1 l hl)

theorem LineOk.passed (h : LineOk workers arrived starts l) (hi : Sized workers) {s : Start} (hw : s.worker ∈ workers)
    (hf : l.first < s.action) (stuck : List Line) :
    LineOk (started workers s) arrived (s :: starts) (l.passed stuck (started workers s) s) ∧
      Aimed (holdsOf stuck l.first) (started workers s) (l.takers stuck (started workers s))
        (l.overtaken s.action s.worker.id) (l.passed stuck (started workers s) s) := by
  have h1 := h.overtaken hi.ids hw hf
  have h2 := (aimed_right (takers_sub l stuck _) (hi.started s).size (h1.could (hi.started s).ids) (holdsOf stuck l.first)).1
  exact ⟨h1.aimed h2, h2⟩

theorem first_mem (l : Line) : l.first ∈ l.waiting := .head _

theorem first_le (h : LineOk workers arrived starts l) {a : Nat} (ha : a ∈ l.waiting) : l.first ≤ a := by
  rcases List.mem_cons.mp ha with rfl | ha
  · exact Nat.le_refl _
  · exact Nat.le_of_lt (List.rel_of_pairwise_cons h.sorted ha)

/-- One action starts: the first of `l`, whose line is older than `todo` and younger than `stuck`. -/
theorem Good.started {stuck todo : List Line} (hq : q.lines = stuck ++ l :: todo)
    (h : Good q arrived starts running left) {w : Worker} {gets : Array UInt32} (hw : w ∈ q.workers)
    {holds : List Hold} (hp : place w.shape (w.open holds) l.request = some gets)
    (ha : w.id ∈ l.able) (hcl : w.closed stuck l.first l.claim = false) (hd : stuck.Pairwise (·.first > ·.first))
    (ho : ∀ m ∈ stuck, m.first < l.first) (ht : ∀ m ∈ todo, l.first < m.first) :
    let s : Start := { action := l.first, request := l.request, claim := l.claim, worker := w, gets }
    Good { q with
        lines := overtake stuck (Schedule.started q.workers s) s ++ (l.next.toList ++ todo)
        workers := Schedule.started q.workers s }
      arrived (s :: starts) (s :: running) left := by
  intro s
  have hl : l ∈ q.lines := by rw [hq]; simp
  have hstuck {m : Line} (hm : m ∈ stuck) : m ∈ q.lines := by rw [hq]; simp [hm]
  have htodo {m : Line} (hm : m ∈ todo) : m ∈ q.lines := by rw [hq]; simp [hm]
  have ok : Placement.is_good w.shape w.free l.request gets = true := by
    refine ok_mono (fun d hd h1 => ?_) (place_gives _ _ _ _ hp)
    have hd : d < w.holders.size := by rw [h.workers.size w hw]; exact hd
    exact (free_iff w hd).mpr ((open_iff w holds hd).mp h1).1
  have hap := h.apart
  rw [hq] at hap
  obtain ⟨a1, a2, a3⟩ := List.pairwise_append.mp hap
  obtain ⟨a4, a5⟩ := List.pairwise_cons.mp a2
  have hn {m : Line} (hm : m ∈ l.next.toList) : l.next = some m := by simpa using hm
  have hn' {m : Line} (hm : m ∈ l.next.toList) {a : Nat} (ha : a ∈ m.waiting) : a ∈ l.waiting := by
    rw [next_waiting (hn hm)]; exact .tail _ ha
  -- What waits then did before, and is not what starts.
  have old : ∀ m ∈ overtake stuck (Schedule.started q.workers s) s ++ (l.next.toList ++ todo), ∀ a ∈ m.waiting,
      (∃ m' ∈ q.lines, a ∈ m'.waiting) ∧ a ≠ l.first := by
    intro m hm a ha
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨m, hm', older, rfl, -⟩ := overtake_from hm
      rw [(passed_same ..).1] at ha
      exact ⟨⟨m, hstuck hm', ha⟩, fun e => a3 m hm' l (.head _) a ha (e ▸ first_mem l)⟩
    rcases List.mem_append.mp hm with hm | hm
    · have h1 := next_waiting (hn hm)
      refine ⟨⟨l, hl, hn' hm ha⟩, Nat.ne_of_gt ?_⟩
      have h2 := (h.lines l hl).sorted
      rw [h1] at h2
      exact List.rel_of_pairwise_cons h2 ha
    · exact ⟨⟨m, htodo hm, ha⟩, fun e => a4 m hm _ (first_mem l) (e ▸ ha)⟩
  refine ⟨h.workers.start hw ok (open_tenants hcl), ?_, ?_, ?_, ?_, ?_, ?_, ?_, h.numbers, h.actions, ?_, ?_, ?_⟩
  rotate_right
  · -- Nothing is held on a worker that is closed: what closes a worker after the start closed it before, or is what starts.
    intro b hb k hk v hv e
    obtain ⟨w1, hw1, rfl⟩ := mem_started.mp hv
    have e1 := (started_same w1 s).1
    rw [e1] at e
    cases hkey : b.claim with
    | none => rfl
    | some key =>
    refine Bool.eq_false_iff.mpr fun hx => ?_
    have back : ∀ c ∈ overtake stuck (Schedule.started q.workers s) s ++ (l.next.toList ++ todo),
        ∃ c0 ∈ q.lines, c0.first ≤ c.first ∧ c0.claim = c.claim ∧ c0.able = c.able := by
      intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · obtain ⟨c0, hc0, older, rfl, -⟩ := overtake_from hc
        obtain ⟨-, g1, -, g2, -⟩ := passed_same older c0 (Schedule.started q.workers s) s
        exact ⟨c0, hstuck hc0, Nat.le_of_eq g1.symm, (passed_claim ..).symm, g2.symm⟩
      rcases List.mem_append.mp hc with hc | hc
      · have h2 := (h.lines l hl).sorted
        rw [next_waiting (hn hc)] at h2
        have hw := of_waiting l l.rest l.back
        rw [next_of (hn hc)] at hw
        exact ⟨l, hl, Nat.le_of_lt (List.rel_of_pairwise_cons h2 (first_mem c)), (next_claim (hn hc)).symm, hw.2.2.1.symm⟩
      · exact ⟨c, htodo hc, Nat.le_refl _, rfl, rfl⟩
    -- With a hold that was there, on a worker that was not closed then.
    have was {b0 : Line} (hb0 : b0 ∈ q.lines) (hk0 : b0.hold = some k) (hf : b0.first = b.first) (hcl0 : b0.claim = some key)
        (hnew : w1 = w → ∀ key', l.claim = some key' → key' ≠ key → False) : False := by
      have hopen := h.unshut b0 hb0 k hk0 w1 hw1 e
      rw [hcl0, (closed_iff ..).mpr] at hopen
      · cases hopen
      · rcases (closed_iff ..).mp hx with ⟨t, g1, g2⟩ | ⟨c, g1, g2, g3, g4⟩
        · by_cases ew : w1.id = s.worker.id
          · rw [if_pos ew, take_tenants] at g1
            rcases g1 with ⟨g3, -⟩ | g1
            · exact (hnew (unique_id h.workers.ids hw1 hw ew) t.2 g3 g2).elim
            · exact .inl ⟨t, g1, g2⟩
          · rw [if_neg ew] at g1; exact .inl ⟨t, g1, g2⟩
        · obtain ⟨c0, f1, f2, f3, f4⟩ := back c g1
          rw [e1] at g3
          exact .inr ⟨c0, f1, by omega, by rw [f4]; exact g3, by rw [f3]; exact g4⟩
    rcases List.mem_append.mp hb with hb1 | hb1
    · obtain ⟨b0, hb0, older, rfl, -, -, -, hold⟩ := overtake_from hb1
      replace hold := hold hd
      obtain ⟨-, f1, -, f2, -⟩ := passed_same older b0 (Schedule.started q.workers s) s
      rw [passed_claim] at hkey
      rcases passed_where older b0 _ s hk with hk0 | ⟨v', hv', ev⟩
      · refine was (hstuck hb0) hk0 f1.symm hkey fun ew key' hl' hne => ?_
        subst ew
        obtain ⟨w', hw', e', hcr, -⟩ := (h.lines b0 (hstuck hb0)).fits k hk0
        obtain rfl := unique_id h.workers.ids hw' hw1 (e'.trans e.symm)
        rw [hl', (closed_iff ..).mpr (.inr ⟨b0, hb0, ho b0 hb0,
          ((h.lines b0 (hstuck hb0)).able _).mpr ⟨w', hw1, rfl, hcr⟩, key, hkey, fun e => hne e.symm⟩)] at hcl
        cases hcl
      · -- A hold that is new is on a worker that takes the line, with the older lines as they are now.
        obtain ⟨hv'', hopen⟩ := mem_takers.mp hv'
        obtain rfl := unique_id (h.workers.sized.started s).ids hv'' hv (ev.trans (e.symm.trans e1.symm))
        rw [hkey, (closed_iff ..).mpr] at hopen
        · cases hopen
        · rw [f1] at hx
          rcases (closed_iff ..).mp hx with hx | ⟨c, g1, g2, g3, g4⟩
          · exact .inl hx
          · rcases List.mem_append.mp g1 with g1 | g1
            · obtain ⟨c0, hc0, older', rfl, -⟩ := overtake_from g1
              obtain ⟨-, j1, -, j2, -⟩ := passed_same older' c0 (Schedule.started q.workers s) s
              obtain ⟨c', i1, i2, i3, i4⟩ := hold c0 hc0 (j1 ▸ g2)
              exact .inr ⟨c', i1, by omega, by rw [i4, ← j2]; exact g3, by rw [i3, ← passed_claim older' c0 _ s]; exact g4⟩
            · have hlt := ho b0 hb0
              rcases List.mem_append.mp g1 with g1 | g1
              · have h2 := (h.lines l hl).sorted
                rw [next_waiting (hn g1)] at h2
                have := List.rel_of_pairwise_cons h2 (first_mem c)
                omega
              · have := ht c g1; omega
    rcases List.mem_append.mp hb1 with hb2 | hb2
    · have hw := of_waiting l l.rest l.back
      rw [next_of (hn hb2)] at hw
      rw [hw.2.2.2.2] at hk; cases hk
    · refine was (htodo hb2) hk rfl hkey fun ew key' hl' hne => ?_
      subst ew
      have hopen := h.unshut b (htodo hb2) k hk w1 hw1 e
      rw [hkey, (closed_iff ..).mpr (.inr ⟨l, hl, ht b hb2, ha, key', hl', hne⟩)] at hopen
      cases hopen
  · intro m hm
    rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨m, hm', older, rfl, -⟩ := overtake_from hm
      exact ((h.lines m (hstuck hm')).passed (s := s) h.workers.sized hw (ho m hm') older).1
    rcases List.mem_append.mp hm with hm | hm
    · refine ((h.lines l hl).next (hn hm)).start fun a ha => ?_
      have h2 := (h.lines l hl).sorted
      rw [next_waiting (hn hm)] at h2
      exact List.rel_of_pairwise_cons h2 ha
    · exact (h.lines m (htodo hm)).start fun a ha => Nat.lt_of_lt_of_le (ht m hm) (first_le (h.lines m (htodo hm)) ha)
  · refine List.pairwise_append.mpr ⟨?_, List.pairwise_append.mpr ⟨?_, a5, ?_⟩, ?_⟩
    · refine overtake_pairwise (fun m n o o' hmn => ?_) a1
      simpa only [(passed_same ..).1] using hmn
    · cases l.next <;> simp
    · exact fun m hm n hn a ha => a4 n hn a (hn' hm ha)
    · intro m hm n hn a ha
      obtain ⟨m, hm', older, rfl, -⟩ := overtake_from hm
      rw [(passed_same ..).1] at ha
      rcases List.mem_append.mp hn with hn | hn
      · exact fun h1 => a3 m hm' l (.head _) a ha (hn' hn h1)
      · exact a3 m hm' n (.tail _ hn) a ha
  · have hr := h.asks
    rw [hq] at hr
    obtain ⟨b1, b2, b3⟩ := List.pairwise_append.mp hr
    obtain ⟨b4, b5⟩ := List.pairwise_cons.mp b2
    refine List.pairwise_append.mpr ⟨?_, List.pairwise_append.mpr ⟨?_, b5, ?_⟩, ?_⟩
    · refine overtake_pairwise (fun m n o o' hmn => ?_) b1
      simpa only [(passed_same ..).2.2.1, passed_claim] using hmn
    · cases l.next <;> simp
    · intro m hm n hm2; rw [next_request (hn hm), next_claim (hn hm)]; exact b4 n hm2
    · intro m hm n hn
      obtain ⟨m, hm', older, rfl, -⟩ := overtake_from hm
      rw [(passed_same ..).2.2.1, passed_claim]
      rcases List.mem_append.mp hn with hn | hn
      · rw [next_request (m := n) (l := l) (by simpa using hn), next_claim (m := n) (l := l) (by simpa using hn)]
        exact b3 m hm' l (.head _)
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
      · obtain ⟨older, ho⟩ := overtake_of (Schedule.started q.workers s) s hm
        refine ⟨_, List.mem_append_left _ ho, ?_, ?_⟩
        · rw [(passed_same ..).1]; exact h1
        · rw [(passed_same ..).2.2.1]; exact h2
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

/-- Not searching a worker that is skipped changes nothing: `place` finds nothing among what is open there. -/
theorem skipped_none {w : Worker} {request : device_request} (hc : w.skipped request = true) (holds : List Hold) :
    place w.shape (w.open holds) request = none := by
  simp only [Worker.skipped, Bool.and_eq_true, bne_iff_ne, ne_eq, Worker.full, Array.all_eq_true] at hc
  obtain ⟨hfull, h0⟩ := hc
  cases hp : place w.shape (w.open holds) request with
  | none => rfl
  | some gets =>
    obtain ⟨hr, -⟩ := place_valid hp
    have hn : 0 < request.n_parts.toNat := Nat.pos_of_ne_zero fun e => h0 (UInt32.toNat_inj.mp e)
    obtain ⟨i, hi, hcount⟩ := part_valid_spec ((request_valid_spec hr).2 0 hn)
    obtain ⟨d, -, hd, -⟩ := good_needs (place_gives _ _ _ _ hp) hn hi hcount
    by_cases hz : d < w.holders.size
    · have := (open_iff w holds hz).mp hd
      have hs := hfull d hz
      simp only [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hz, Option.getD_some] at this
      rw [this.1] at hs; cases hs
    · have : (w.open holds)[d]! = false := by simp [Worker.open, Worker.once, hz]
      rw [this] at hd; cases hd

theorem find_some {request : device_request} {able : List Nat} {holds : List Hold} {w : Worker} {gets : Array UInt32}
    {best : Option (Worker × Array UInt32)} (h : find request able holds best workers = some (w, gets)) :
    best = some (w, gets) ∨ w ∈ workers ∧ w.id ∈ able ∧ place w.shape (w.open holds) request = some gets := by
  induction workers generalizing best with
  | nil => exact .inl h
  | cons v workers ih =>
    have tail {best} (h : find request able holds best workers = some (w, gets)) :=
      (ih h).imp_right fun h => h.imp_left (List.mem_cons_of_mem v)
    simp only [find] at h
    split at h
    · exact tail h
    · next hc =>
      split at h
      · exact tail h
      · next hp =>
        have here {g : Array UInt32} (hp : place v.shape (v.open holds) request = some g) (e : (v, g) = (w, gets)) :
            w ∈ v :: workers ∧ w.id ∈ able ∧ place w.shape (w.open holds) request = some gets := by
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
          exact ⟨.head _, by simpa using (Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr hc)).2, hp⟩
        split at h
        · exact .inr (here hp (Option.some.inj h))
        · rcases tail h with h1 | h1
          · cases best with
            | none => exact .inr (here hp (Option.some.inj h1))
            | some b => exact .inl h1
          · exact .inr h1

theorem find_none {request : device_request} {able : List Nat} {holds : List Hold} {best : Option (Worker × Array UInt32)}
    (h : find request able holds best workers = none) :
    best = none ∧ ∀ w ∈ workers, w.id ∈ able → place w.shape (w.open holds) request = none := by
  induction workers generalizing best with
  | nil => exact ⟨h, fun _ h => nomatch h⟩
  | cons v workers ih =>
    simp only [find] at h
    split at h
    · next hc =>
      refine ⟨(ih h).1, fun w hw ha => ?_⟩
      rcases List.mem_cons.mp hw with rfl | hw
      · exact skipped_none (by simpa [ha] using hc) holds
      · exact (ih h).2 w hw ha
    · split at h
      · next hp =>
        refine ⟨(ih h).1, fun w hw ha => ?_⟩
        rcases List.mem_cons.mp hw with rfl | hw
        · exact hp
        · exact (ih h).2 w hw ha
      · split at h
        · cases h
        · have := (ih h).1
          cases best <;> cases this

/-- What is chosen is a worker that is able, with devices that are open there: as what `find` finds. -/
theorem choose_some {request : device_request} {able : List Nat} {holds : List Hold} {home : Option Nat} {w : Worker}
    {gets : Array UInt32} (h : choose request able holds home workers = some (w, gets)) :
    w ∈ workers ∧ w.id ∈ able ∧ place w.shape (w.open holds) request = some gets := by
  unfold choose at h
  split at h
  · exact (find_some h).resolve_left (fun h => nomatch h)
  · next v hv =>
    split at h
    · exact (find_some h).resolve_left (fun h => nomatch h)
    · next g hp =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      obtain ⟨id, -, hf⟩ := Option.bind_eq_some_iff.mp hv
      have := List.find?_some hf
      simp only [Bool.and_eq_true, List.contains_iff_mem] at this
      exact ⟨List.mem_of_find?_eq_some hf, this.2, hp⟩

/-- Nothing is chosen only if no worker that is able has room: a home never keeps an action from starting. -/
theorem choose_none {request : device_request} {able : List Nat} {holds : List Hold} {home : Option Nat}
    (h : choose request able holds home workers = none) :
    ∀ w ∈ workers, w.id ∈ able → place w.shape (w.open holds) request = none := by
  unfold choose at h
  split at h
  · exact (find_none h).2
  · split at h
    · exact (find_none h).2
    · cases h

/-- Where the first of a line starts is a worker that is able and not closed to it, with devices that are open there. -/
theorem placed_some {home : Nat → Option Nat} {stuck : List Line} {w : Worker} {gets : Array UInt32}
    (h : l.place home stuck workers = some (w, gets)) :
    w ∈ workers ∧ w.id ∈ l.able ∧ place w.shape (w.open (holdsOf stuck l.first)) l.request = some gets ∧
      w.closed stuck l.first l.claim = false := by
  obtain ⟨h1, h2, h3⟩ := choose_some h
  exact ⟨(mem_takers.mp h1).1, h2, h3, (mem_takers.mp h1).2⟩

/-- It starts nowhere only if no worker that is able and not closed to it has room. -/
theorem placed_none {home : Nat → Option Nat} {stuck : List Line} (h : l.place home stuck workers = none) :
    ∀ w ∈ workers, w.id ∈ l.able → w.closed stuck l.first l.claim = false →
      place w.shape (w.open (holdsOf stuck l.first)) l.request = none :=
  fun w hw ha hc => choose_none h w (mem_takers.mpr ⟨hw, hc⟩) ha

/-- If one of the workers can do without breaking a whole group, then that is what is found. -/
theorem find_whole {request : device_request} {able : List Nat} {holds : List Hold} {best : Option (Worker × Array UInt32)}
    {w v : Worker} {gets new : Array UInt32} (h : find request able holds best workers = some (w, gets)) (hv : v ∈ workers)
    (ha : v.id ∈ able) (hp : place v.shape (v.open holds) request = some new)
    (hl : leavesWhole v.shape (v.open holds) request new = true) : leavesWhole w.shape (w.open holds) request gets = true := by
  induction workers generalizing best with
  | nil => cases hv
  | cons u workers ih =>
    simp only [find] at h
    split at h
    · next hc =>
      rcases List.mem_cons.mp hv with rfl | hv
      · rw [skipped_none (by simpa [ha] using hc) holds] at hp; cases hp
      · exact ih h hv
    · split at h
      · next hn =>
        rcases List.mem_cons.mp hv with rfl | hv
        · rw [hp] at hn; cases hn
        · exact ih h hv
      · next g hg =>
        split at h
        · next hw => obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h); exact hw
        · next hw =>
          rcases List.mem_cons.mp hv with rfl | hv
          · rw [hp] at hg; obtain rfl := Option.some.inj hg; exact absurd hl hw
          · exact ih h hv

/-- Lines that hold all that others do. -/
def More (less more : List Line) : Prop :=
  ∀ b ∈ less, ∀ h, b.hold = some h → ∃ b' ∈ more, b'.first = b.first ∧ b'.hold = some h

theorem mem_holdsOf {lines : List Line} {a : Nat} {h : Hold} :
    h ∈ holdsOf lines a ↔ ∃ b ∈ lines, b.first < a ∧ b.hold = some h := by
  simp only [holdsOf, List.mem_filterMap]
  refine exists_congr fun b => and_congr_right fun _ => ?_
  split <;> simp [*]

theorem More.holdsOf {less more : List Line} (hm : More less more) {a b : Nat} (hab : a ≤ b) :
    ∀ h ∈ holdsOf less a, h ∈ Schedule.holdsOf more b := by
  intro h hh
  obtain ⟨l, hl, h1, h2⟩ := mem_holdsOf.mp hh
  obtain ⟨m, hm, h3, h4⟩ := hm l hl h h2
  exact mem_holdsOf.mpr ⟨m, hm, by omega, h4⟩

theorem More.passed (stuck : List Line) (workers : List Worker) (s : Start) : More stuck (overtake stuck workers s) :=
  fun b hb h hh => by
    obtain ⟨older, hm⟩ := overtake_of workers s hb
    obtain ⟨-, h1, -, -, -, h2⟩ := passed_same older b workers s
    exact ⟨_, hm, h1, h2 h hh⟩

theorem More.cons (stuck : List Line) (l : Line) : More stuck (l :: stuck) := fun b hb h hh => ⟨b, .tail _ hb, rfl, hh⟩

/-- Less is open on a worker once something started there. -/
theorem open_started (hz : Sized workers) {w : Worker} (hw : w ∈ workers) (s : Start) {less more : List Hold}
    (hh : ∀ h ∈ less, h ∈ more) {request : device_request} (h : place w.shape (w.open less) request = none) :
    let v := if w.id = s.worker.id then w.take s.action s.gets s.claim else w
    place v.shape (v.open more) request = none := by
  intro v
  obtain ⟨e1, e2, e3⟩ := started_same w s
  refine place_open_mono e1 e2 (hz.size w hw) (by rw [e3, e2]; exact hz.size w hw) (fun d hd hn => ?_) hh h
  by_cases e : w.id = s.worker.id
  · simp only [v, if_pos e, take_holders _ _ _ _ hd] at hn
    by_cases h5 : s.gets[d]! = 0
    · simpa [h5] using hn
    · rw [if_pos h5] at hn; cases hn
  · simpa only [v, if_neg e] using hn

/-- Why the first of each line waits: it fits nowhere, without what older ones hold. -/
def Stuck (lines : List Line) (workers : List Worker) : Prop :=
  ∀ s ∈ lines, ∀ w ∈ workers, w.id ∈ s.able → w.closed lines s.first s.claim = false →
    place w.shape (w.open (holdsOf lines s.first)) s.request = none

theorem Among.passed (stuck : List Line) (workers : List Worker) (s : Start) : Among stuck (overtake stuck workers s) :=
  fun b hb => by
    obtain ⟨older, hm⟩ := overtake_of workers s hb
    obtain ⟨-, h1, -, h2, -⟩ := passed_same older b workers s
    exact ⟨_, hm, h1, passed_claim .., h2⟩

theorem Stuck.cons {stuck : List Line} {takers : List Worker} (h : Stuck stuck workers) (hz : Sized workers)
    (ha : Aimed holds workers takers l m)
    (ec : m.claim = l.claim) {home : Nat → Option Nat} (hf : l.place home stuck workers = none) : Stuck (m :: stuck) workers := by
  obtain ⟨-, e1, e2, e3, -⟩ := ha.eq
  intro s hs w hw hsa hc
  have more {b : Line} (h : place w.shape (w.open (holdsOf stuck b.first)) b.request = none) :
      place w.shape (w.open (holdsOf (m :: stuck) b.first)) b.request = none :=
    place_open_mono rfl rfl (hz.size w hw) (hz.size w hw) (fun _ _ h => h) ((More.cons stuck m).holdsOf (Nat.le_refl _)) h
  have hc' := open_mono (fun _ h => h) rfl (Among.cons stuck m) (Nat.le_refl _) hc
  rcases List.mem_cons.mp hs with rfl | hs
  · have := more (placed_none hf w hw (e3 ▸ hsa) (by rw [← e1, ← ec]; exact hc'))
    rwa [← e1, ← e2] at this
  · exact more (h s hs w hw hsa hc')

theorem Stuck.start {stuck : List Line} (h : Stuck stuck workers) (hz : Sized workers) (s : Start) :
    Stuck (overtake stuck (started workers s) s) (started workers s) := by
  intro m hm v hv ha hc
  obtain ⟨m, hm', older, rfl, -⟩ := overtake_from hm
  obtain ⟨w, hw, rfl⟩ := mem_started.mp hv
  obtain ⟨-, f1, f2, f3, -⟩ := passed_same older m (started workers s) s
  rw [f3, (started_same w s).1] at ha
  rw [f1, passed_claim] at hc
  rw [f2, f1]
  exact open_started hz hw s (More.holdsOf (More.passed stuck (started workers s) s) (Nat.le_refl _))
    (h m hm' w hw ha (open_mono (fun _ => started_tenants w s) (started_same w s).1 (Among.passed stuck (started workers s) s)
      (Nat.le_refl _) hc))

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

/-- What has started in a round went before nothing older that fitted there without what is held for lines that are older still. -/
def Order (now : List Start) (stuck lines : List Line) : Prop :=
  ∀ s ∈ now, ∀ m ∈ lines, ∀ a ∈ m.waiting, a < s.action → s.worker.closed stuck a m.claim = false →
    place s.worker.shape (s.worker.open (holdsOf stuck a)) m.request = none

theorem Order.mono {now : List Start} {stuck stuck' lines lines' : List Line} (h : Order now stuck lines)
    (hz : ∀ s ∈ now, s.worker.holders.size = s.worker.shape.n_devices.toNat)
    (hl : ∀ m ∈ lines', ∀ a ∈ m.waiting, ∃ m' ∈ lines, a ∈ m'.waiting ∧ m'.request = m.request ∧ m'.claim = m.claim)
    (hs : More stuck stuck') (hk : Among stuck stuck') : Order now stuck' lines' := by
  intro s h1 m hm a ha hlt hc
  obtain ⟨m', hm', ha', e, ec⟩ := hl m hm a ha
  exact place_open_mono rfl rfl (hz s h1) (hz s h1) (fun _ _ h => h) (hs.holdsOf (Nat.le_refl _))
    (e ▸ h s h1 m' hm' a ha' hlt (open_mono (fun _ h => h) rfl hk (Nat.le_refl _) (ec ▸ hc)))

/-- The same once the first of a line starts. -/
theorem Order.start {now : List Start} {stuck todo lines : List Line} (h : Order now stuck (stuck ++ l :: todo))
    (hnow : ∀ s ∈ now, s.worker.holders.size = s.worker.shape.n_devices.toNat)
    (hk : Stuck stuck workers) (hz : Sized workers) {s : Start} (hw : s.worker ∈ workers) (e : s.action = l.first)
    (hok : ∀ m ∈ stuck ++ l :: todo, LineOk workers arrived starts m) (ht : ∀ m ∈ todo, l.first < m.first)
    (hl : lines.Perm (overtake stuck (started workers s) s ++ (l.next.toList ++ todo))) :
    Order (s :: now) (overtake stuck (started workers s) s) lines := by
  have same : ∀ m ∈ lines, ∀ a ∈ m.waiting,
      ∃ m' ∈ stuck ++ l :: todo, a ∈ m'.waiting ∧ m'.request = m.request ∧ m'.claim = m.claim := by
    intro m hm a ha
    rcases List.mem_append.mp (hl.mem_iff.mp hm) with hm | hm
    · obtain ⟨n, hn, older, rfl, -⟩ := overtake_from hm
      obtain ⟨e1, -, e2, -⟩ := passed_same older n (started workers s) s
      exact ⟨n, by simp [hn], e1 ▸ ha, e2.symm, (passed_claim ..).symm⟩
    rcases List.mem_append.mp hm with hm | hm
    · have hn : l.next = some m := by simpa using hm
      exact ⟨l, by simp, by rw [next_waiting hn]; exact .tail _ ha, (next_request hn).symm, (next_claim hn).symm⟩
    · exact ⟨m, by simp [hm], ha, rfl, rfl⟩
  have keep := More.passed stuck (started workers s) s
  have among := Among.passed stuck (started workers s) s
  refine List.forall_mem_cons.mpr ⟨fun m hm a ha hlt hc => ?_, h.mono hnow same keep among⟩
  obtain ⟨m', hm', ha', e2, ec⟩ := same m hm a ha
  have hle := first_le (hok m' hm') ha'
  rw [← e2]
  rw [← ec] at hc
  rcases List.mem_append.mp hm' with hm1 | hm1
  · have hs := hz.size _ hw
    cases hp : place s.worker.shape (s.worker.open (holdsOf (overtake stuck (started workers s) s) a)) m'.request with
    | none => rfl
    | some gets =>
      have h1 := hk m' hm1 s.worker hw (((hok m' hm').able _).mpr ⟨_, hw, rfl, couldRun_of_place hp⟩)
        (open_mono (fun _ h => h) rfl among hle hc)
      rw [place_open_mono rfl rfl hs hs (fun _ _ h => h) (keep.holdsOf hle) h1] at hp
      cases hp
  · rcases List.mem_cons.mp hm1 with rfl | hm1
    · omega
    · have := ht m' hm1; omega

/-- Who was overtaken too often holds something, if any worker could run it that is not closed to it, or many older ones do on workers
that could. -/
def Held (lines : List Line) (workers : List Worker) : Prop :=
  ∀ b ∈ lines, b.keeps = true → b.hold = none →
    (∀ w ∈ workers, w.id ∈ b.able → w.closed lines b.first b.claim = true) ∨
      MAX_HOLDS ≤ (b.rivals (holdsOf lines b.first) workers).length

/-- What started in a round got nothing that is held for an older one, if that was overtaken too often before: by what started before the
round, which is `starts`, and `earlier` in it. -/
def Clear (now starts : List Start) (lines : List Line) : Prop :=
  ∀ b ∈ lines, ∀ h, b.hold = some h → ∀ later s earlier, now = later ++ s :: earlier →
    MAX_OVERTAKEN ≤ (earlier ++ starts).countP (fun s => b.first < s.action && couldRun s.worker.shape b.request) →
    b.first < s.action → s.worker.id = h.worker →
      ∀ d < s.worker.shape.n_devices.toNat, h.gets[d]! ≠ 0 → s.gets[d]! = 0

theorem LineOk.keeps_iff (h : LineOk workers arrived starts l) : l.keeps = true ↔
    MAX_OVERTAKEN ≤ starts.countP fun s => l.first < s.action && couldRun s.worker.shape l.request := by
  have h1 := h.counted _ (first_mem l)
  rw [List.countP_eq_length.mpr fun a ha => by simpa using h.younger a ha] at h1
  simp only [Line.keeps, decide_eq_true_eq]; omega

/-- What is given is not held. -/
theorem not_held {w : Worker} {holds : List Hold} {request : device_request} {gets : Array UInt32}
    (hz : w.holders.size = w.shape.n_devices.toNat) (hp : place w.shape (w.open holds) request = some gets) {h : Hold}
    (hh : h ∈ holds) (e : w.id = h.worker) {d : Nat} (hd : d < w.shape.n_devices.toNat) (h0 : h.gets[d]! ≠ 0) :
    gets[d]! = 0 := by
  refine Decidable.byContradiction fun h1 => h0 ?_
  exact ((open_iff w holds (by rw [hz]; exact hd)).mp (ok_free (place_gives _ _ _ _ hp) hd h1)).2 h hh e.symm

theorem Held.start {stuck : List Line} (hz : Sized workers) {s : Start} (hw : s.worker ∈ workers)
    (hok : ∀ m ∈ stuck, LineOk workers arrived starts m) (hf : ∀ m ∈ stuck, m.first < s.action) :
    Held (overtake stuck (started workers s) s) (started workers s) := by
  intro b hb hk hn
  obtain ⟨b, hb', older, rfl, hle, -, hsub, -⟩ := overtake_from hb
  have h1 := ((hok b hb').passed hz hw (hf b hb') older).2
  obtain ⟨-, -, -, h2, h3⟩ := h1.eq
  obtain ⟨-, e1, e2, e3, -⟩ := passed_same older b (started workers s) s
  obtain ⟨-, -, f2, f3, -⟩ := overtaken_same b s.action s.worker.id
  rw [e1, rivals_able e3 e2, rivals_length, passed_claim]
  refine (h1.sure (h3 ▸ hk) hn).imp (fun h w hw' ha => ?_) fun h => Nat.le_trans ?_ (hle _)
  · -- A worker that does not take it is closed to it, by lines that are there still.
    refine Decidable.byContradiction fun hc => h w (mem_takers.mpr ⟨hw', ?_⟩) (by rw [f3, ← e3]; exact ha)
    refine Bool.eq_false_iff.mpr fun hx => hc ?_
    exact closed_mono (fun _ h => h) rfl (fun c hc => ⟨c, hsub c hc, rfl, rfl, rfl⟩) (Nat.le_refl _) hx
  · rw [rivals_able f3 f2, rivals_length] at h
    exact h

theorem Clear.start {now old : List Start} {stuck : List Line} (h : Clear now old stuck) (hh : Held stuck workers)
    (hz : Sized workers) {s : Start} (hw : s.worker ∈ workers)
    (hp : place s.worker.shape (s.worker.open (holdsOf stuck s.action)) s.request = some s.gets)
    (hok : ∀ m ∈ stuck, LineOk workers arrived (now ++ old) m) (hf : ∀ m ∈ stuck, m.first < s.action)
    (hd : stuck.Pairwise (·.first > ·.first)) :
    Clear (s :: now) old (overtake stuck (started workers s) s) := by
  intro b hb k hk later t earlier hsplit hc hlt e d hd' h0
  obtain ⟨b, hb', older, rfl, -, hle, -, hold⟩ := overtake_from hb
  replace hle := hle hd
  replace hold := hold hd
  obtain ⟨-, e1, e2, e3, -, e5⟩ := passed_same older b (started workers s) s
  rw [e1, e2] at hc
  rw [e1] at hlt
  -- What started before `t` is among what started before `s`.
  have hsub : (earlier ++ old).Sublist (now ++ old) := by
    cases later with
    | nil => obtain ⟨-, rfl⟩ := List.cons.inj hsplit; exact .refl _
    | cons _ later =>
      obtain ⟨-, rfl⟩ := List.cons.inj hsplit
      exact (((List.sublist_cons_self t earlier).trans (List.sublist_append_right later _)).append_right old)
  have hkeeps := (hok b hb').keeps_iff.mpr (Nat.le_trans hc hsub.countP_le)
  cases hh0 : b.hold with
  | none =>
    have h1 := ((hok b hb').passed hz hw (hf b hb') older).2
    obtain ⟨-, -, f2, f3, -, f4⟩ := overtaken_same b s.action s.worker.id
    rcases h1.able k hk with h2 | ⟨-, ⟨v, hv, h2⟩, h3⟩
    · exact absurd (f4.trans hh0) h2
    · obtain ⟨hv, hopen⟩ := mem_takers.mp hv
      obtain ⟨w, hw', rfl⟩ := mem_started.mp hv
      rw [f3, (started_same w s).1] at h2
      rcases hh b hb' hkeeps hh0 with h4 | h4
      · -- It was closed to it before, by tenants and older lines that are there still.
        have hx := h4 w hw' h2
        cases hkey : b.claim with
        | none => rw [hkey] at hx; cases hx
        | some key =>
          rw [hkey] at hx hopen
          rw [(closed_iff ..).mpr] at hopen
          · cases hopen
          · rcases (closed_iff ..).mp hx with ⟨t, h5, h6⟩ | ⟨c, h5, h6, h7, h8⟩
            · exact .inl ⟨t, started_tenants w s h5, h6⟩
            · obtain ⟨c', g1, g2, g3, g4⟩ := hold c h5 h6
              exact .inr ⟨c', g1, by omega, by rw [g4, (started_same w s).1]; exact h7, by rw [g3]; exact h8⟩
      · rw [rivals_able f3 f2, rivals_length, rival_started] at h3
        rw [rivals_length] at h4
        have := hle (b.rival workers)
        omega
  | some k' =>
    have := e5 k' hh0
    rw [hk] at this; obtain rfl := Option.some.inj this
    cases later with
    | nil =>
      obtain ⟨rfl, -⟩ := List.cons.inj hsplit
      exact not_held (hz.size _ hw) hp (mem_holdsOf.mpr ⟨b, hb', hf b hb', hh0⟩) e hd' h0
    | cons _ later => exact h b hb' k hh0 later t earlier (List.cons.inj hsplit).2 hc hlt e d hd' h0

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

/-- The worker of each start, as it was then, is free but for what ran before the round and what started earlier in it. -/
def Known (now running : List Start) : Prop :=
  ∀ later s earlier, now = later ++ s :: earlier →
    (∀ d < s.worker.shape.n_devices.toNat,
      (s.worker.free[d]! = true ↔ ¬∃ r ∈ earlier ++ running, r.worker.id = s.worker.id ∧ r.gets[d]! ≠ 0)) ∧
    ∀ t ∈ s.worker.tenants, ∃ r ∈ earlier ++ running, r.worker.id = s.worker.id ∧ r.action = t.1 ∧ r.claim = some t.2

theorem Known.start {now running : List Start} (h : Known now running) {workers : List Worker}
    (hw : WorkersOk workers (now ++ running)) {s : Start} (hs : s.worker ∈ workers) : Known (s :: now) running := by
  intro later t earlier e
  cases later with
  | nil => obtain ⟨rfl, rfl⟩ := List.cons.inj e; exact ⟨fun d hd => hw.free hs hd, fun t ht => (hw.tenants _ hs t).mp ht⟩
  | cons _ later => exact h later t earlier (List.cons.inj e).2

/-- No start with a claim is on a worker that is able to run an older line which waits with a claim of another key. -/
def Turns (now : List Start) (lines : List Line) : Prop :=
  ∀ s ∈ now, ∀ key, s.claim = some key → ∀ b ∈ lines, b.first < s.action → ∀ k, b.claim = some k → k ≠ key →
    s.worker.id ∉ b.able

theorem Turns.start {now : List Start} {stuck : List Line} (h : Turns now stuck) {s : Start}
    (hc : s.worker.closed stuck s.action s.claim = false) (workers : List Worker) :
    Turns (s :: now) (overtake stuck workers s) := by
  intro t ht key hk b hb hlt k hbk hne
  obtain ⟨b, hb', older, rfl, -⟩ := overtake_from hb
  obtain ⟨-, e1, -, e2, -⟩ := passed_same older b workers s
  rw [e1] at hlt
  rw [passed_claim] at hbk
  rw [e2]
  rcases List.mem_cons.mp ht with rfl | ht
  · intro ha
    rw [hk, (closed_iff ..).mpr (.inr ⟨b, hb', hlt, ha, k, hbk, hne⟩)] at hc
    cases hc
  · exact h t ht key hk b hb' hlt k hbk hne

/-- Another line for one with the same actions. -/
theorem Good.replace {lines : List Line} (h : Good { q with lines := l :: lines } arrived starts running left)
    (hm : LineOk q.workers arrived starts m) (e1 : m.waiting = l.waiting) (e2 : m.request = l.request) (e3 : m.claim = l.claim)
    (e4 : m.first = l.first) (e5 : m.able = l.able)
    (hh : ∀ k, m.hold = some k → ∀ w ∈ q.workers, w.id = k.worker → w.closed (l :: lines) l.first l.claim = false) :
    Good { q with lines := m :: lines } arrived starts running left := by
  have among : Among (m :: lines) (l :: lines) := fun c hc => by
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨l, .head _, e4.symm, e3.symm, e5.symm⟩
    · exact ⟨c, .tail _ hc, rfl, rfl, rfl⟩
  refine { h with lines := ?_, apart := ?_, asks := ?_, fresh := ?_, kept := ?_, unshut := ?_ }
  rotate_right
  · intro b hb k hk w hw e
    refine Bool.eq_false_iff.mpr fun hx => ?_
    have hx' := closed_mono (v := w) (fun _ h => h) rfl among (Nat.le_refl _) hx
    rcases List.mem_cons.mp hb with rfl | hb
    · rw [e4, e3, hh k hk w hw e] at hx'; cases hx'
    · rw [h.unshut b (.tail _ hb) k hk w hw e] at hx'; cases hx'
  · exact List.forall_mem_cons.mpr ⟨hm, fun n hn => h.lines n (.tail _ hn)⟩
  · obtain ⟨h1, h2⟩ := List.pairwise_cons.mp h.apart
    exact .cons (fun n hn => by rw [e1]; exact h1 n hn) h2
  · obtain ⟨h1, h2⟩ := List.pairwise_cons.mp h.asks
    exact .cons (fun n hn => by rw [e2, e3]; exact h1 n hn) h2
  · exact List.forall_mem_cons.mpr ⟨by rw [e1]; exact h.fresh l (.head _), fun n hn => h.fresh n (.tail _ hn)⟩
  · intro p hp
    refine (h.kept p hp).imp_left fun ⟨n, hn, h1, h2⟩ => ?_
    rcases List.mem_cons.mp hn with rfl | hn
    · exact ⟨m, .head _, by rw [e1]; exact h1, e2.trans h2⟩
    · exact ⟨n, .tail _ hn, h1, h2⟩

theorem round_sizes (freed : List Nat) (home : Nat → Option Nat) (stuck : List Line) (workers : List Worker)
    (now : List Start) (todo : List Line)
    (hz : Sized workers) (hn : ∀ s ∈ now, s.worker.holders.size = s.worker.shape.n_devices.toNat) :
    ∀ s ∈ (round freed home stuck workers now todo).starts, s.worker.holders.size = s.worker.shape.n_devices.toNat := by
  induction stuck, workers, now, todo using round.induct (freed := freed) (home := home) with
  | case1 stuck workers now => rw [round]; exact hn
  | case2 stuck workers now l todo holds hf ih =>
    rw [round]; simp only [show l.place home stuck workers = none from hf]; exact ih hz hn
  | case3 stuck workers now l todo w gets hf s hn' ih =>
    rw [round]
    simp only [show l.place home stuck workers = some (w, gets) from hf]
    split
    case h_2 => simp_all
    exact ih (hz.started _) (List.forall_mem_cons.mpr ⟨hz.size w (placed_some hf).1, hn⟩)
  | case4 stuck workers now l todo w gets hf s m hn' ih =>
    rw [round]
    simp only [show l.place home stuck workers = some (w, gets) from hf]
    split
    case h_1 => simp_all
    next m' hn2 =>
    obtain rfl : m = m' := Option.some.inj (hn'.symm.trans hn2)
    exact ih (hz.started _) (List.forall_mem_cons.mpr ⟨hz.size w (placed_some hf).1, hn⟩)

theorem round_good (freed : List Nat) (home : Nat → Option Nat) (stuck : List Line) (workers : List Worker)
    (now : List Start) (todo : List Line)
    (h : Good { q with lines := stuck ++ todo, workers } arrived (now ++ starts) (now ++ running) left)
    (hs : todo.Pairwise (·.first < ·.first)) (ho : ∀ s ∈ stuck, ∀ t ∈ todo, s.first < t.first) (hk : Stuck stuck workers)
    (hz : Order now stuck (stuck ++ todo)) (hy : Known now running) (hh : Held stuck workers) (hc : Clear now starts stuck)
    (hd : stuck.Pairwise (·.first > ·.first)) (hb : ∀ s ∈ now, ∀ t ∈ todo, s.action < t.first)
    (hn : ∀ s ∈ now, s.worker.holders.size = s.worker.shape.n_devices.toNat) (hu : Turns now stuck) :
    let r := round freed home stuck workers now todo
    Good { q with lines := r.lines, workers := r.workers } arrived (r.starts ++ starts) (r.starts ++ running) left ∧
      Stuck r.lines r.workers ∧ Order r.starts r.lines r.lines ∧ Known r.starts running ∧ Held r.lines r.workers ∧
      Clear r.starts starts r.lines ∧ Turns r.starts r.lines := by
  -- One start: all but what is so of what is still to do.
  have step {stuck : List Line} {workers : List Worker} {now : List Start} {l : Line} {todo lines : List Line} {w : Worker}
      {gets : Array UInt32} (h : Good { q with lines := stuck ++ l :: todo, workers } arrived (now ++ starts) (now ++ running) left)
      (hs : (l :: todo).Pairwise (·.first < ·.first)) (ho : ∀ s ∈ stuck, ∀ t ∈ l :: todo, s.first < t.first)
      (hk : Stuck stuck workers) (hz : Order now stuck (stuck ++ l :: todo)) (hy : Known now running)
      (hh : Held stuck workers) (hc : Clear now starts stuck) (hd : stuck.Pairwise (·.first > ·.first))
      (hn : ∀ s ∈ now, s.worker.holders.size = s.worker.shape.n_devices.toNat) (hu : Turns now stuck)
      (hf : l.place home stuck workers = some (w, gets))
      (hl : lines.Perm (l.next.toList ++ todo)) :
      let s : Start := { action := l.first, request := l.request, claim := l.claim, worker := w, gets }
      let stuck' := overtake stuck (started workers s) s
      Good { q with lines := stuck' ++ lines, workers := started workers s } arrived (s :: now ++ starts)
          (s :: now ++ running) left ∧
        Stuck stuck' (started workers s) ∧ Order (s :: now) stuck' (stuck' ++ lines) ∧ Known (s :: now) running ∧
        Held stuck' (started workers s) ∧ Clear (s :: now) starts stuck' ∧
        stuck'.Pairwise (·.first > ·.first) ∧ w.holders.size = w.shape.n_devices.toNat ∧ Turns (s :: now) stuck' := by
    intro s stuck'
    obtain ⟨f1, -, f4, f5⟩ := placed_some hf
    have h1 := (List.pairwise_cons.mp hs).1
    have hsz := h.workers.sized
    have hok : ∀ m ∈ stuck, LineOk workers arrived (now ++ starts) m := fun m hm => h.lines m (by simp [hm])
    have hlt : ∀ m ∈ stuck, m.first < l.first := fun m hm => ho m hm l (.head _)
    obtain ⟨-, f2, -⟩ := placed_some hf
    exact ⟨(h.started rfl f1 f4 f2 f5 hd hlt h1).perm (hl.symm.append_left _), hk.start hsz s,
      hz.start hn hk hsz f1 rfl h.lines h1 (hl.append_left _), hy.start h.workers f1,
      Held.start hsz f1 hok hlt, hc.start hh hsz f1 f4 hok hlt hd,
      overtake_pairwise (fun m n o o' h => by simpa only [(passed_same ..).2.1] using h) hd, hsz.size w f1,
      hu.start f5 _⟩
  induction stuck, workers, now, todo using round.induct (freed := freed) (home := home) with
  | case1 stuck workers now =>
    rw [round]; exact ⟨by simpa using h, hk, by simpa using hz, hy, hh, hc, hu⟩
  | case2 stuck workers now l todo holds hf ih =>
    rw [round]
    simp only [show l.place home stuck workers = none from hf]
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hs
    have hsz := h.workers.sized
    have hl := h.lines l (by simp)
    have ha := (settled_right (takers_sub l stuck workers) hsz.size (hl.could hsz.ids) (holdsOf stuck l.first) freed).1
    obtain ⟨e0, e1, e2, e3, e4⟩ := ha.eq
    have hg := h.perm (List.perm_middle (a := l) (l₁ := stuck) (l₂ := todo))
    have hlt : ∀ s ∈ stuck, s.first < l.first := fun s hs => ho s hs l (.head _)
    have ec := settled_claim l (holdsOf stuck l.first) freed workers (l.takers stuck workers)
    have hheld : ∀ k, (l.settled (holdsOf stuck l.first) freed workers (l.takers stuck workers)).hold = some k →
        ∀ w ∈ workers, w.id = k.worker → w.closed (l :: (stuck ++ todo)) l.first l.claim = false := by
      intro k hk' w hw e
      rcases settled_where _ _ _ _ _ hk' with hk0 | ⟨v, hv, ev⟩
      · exact hg.unshut l (.head _) k hk0 w hw e
      · -- Those that are older than it are the ones that wait already.
        obtain ⟨hv', hopen⟩ := mem_takers.mp hv
        obtain rfl := unique_id hsz.ids hv' hw (ev.trans e.symm)
        cases hkey : l.claim with
        | none => rfl
        | some key =>
          rw [hkey] at hopen
          refine Bool.eq_false_iff.mpr fun hx => ?_
          rw [(closed_iff ..).mpr] at hopen
          · cases hopen
          · rcases (closed_iff ..).mp hx with hx | ⟨c, g1, g2, g3, g4⟩
            · exact .inl hx
            · rcases List.mem_cons.mp g1 with rfl | g1
              · exact absurd g2 (Nat.lt_irrefl _)
              · rcases List.mem_append.mp g1 with g1 | g1
                · exact .inr ⟨c, g1, g2, g3, g4⟩
                · have := h1 c g1; omega
    refine ih (hg.replace (hl.aimed ha) e0 e2 ec e1 e3 hheld) h2 ?_ (hk.cons hsz ha ec hf)
      (hz.mono hn (fun m hm a ha' => ?_) (More.cons _ _) (Among.cons _ _)) hy ?_ ?_
      (.cons (fun s hs => by rw [e1]; exact hlt s hs) hd) (fun s hs t ht => hb s hs t (.tail _ ht)) hn ?_
    rotate_right
    · intro s hs key hk' b hb' hlt'
      rcases List.mem_cons.mp hb' with rfl | hb'
      · have := hb s hs l (.head _); rw [e1] at hlt'; omega
      · exact hu s hs key hk' b hb' hlt'
    · intro s hs t ht
      rcases List.mem_cons.mp hs with rfl | hs
      · rw [e1]; exact h1 t ht
      · exact ho s hs t (.tail _ ht)
    · rcases List.mem_cons.mp hm with rfl | hm
      · exact ⟨l, by simp, e0 ▸ ha', e2.symm, ec.symm⟩
      · exact ⟨m, List.perm_middle.mem_iff.mpr (.tail _ hm), ha', rfl, rfl⟩
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · intro hk hn
        rw [e3, e1, rivals_able e3 e2, rivals_length, ec]
        refine (ha.sure (e4 ▸ hk) hn).imp (fun h w hw ha' => ?_)
          fun h => Nat.le_trans (by rw [rivals_length] at h; exact h) (holdsOf_cons ..)
        refine Decidable.byContradiction fun hc => h w (mem_takers.mpr ⟨hw, ?_⟩) ha'
        exact Bool.eq_false_iff.mpr fun hx => hc (closed_mono (fun _ h => h) rfl (Among.cons stuck _) (Nat.le_refl _) hx)
      · exact fun hk hn => (hh b hb hk hn).imp
          (fun h w hw ha' => closed_mono (fun _ h => h) rfl (Among.cons stuck _) (Nat.le_refl _) (h w hw ha'))
          fun h => by rw [rivals_length] at h ⊢; exact Nat.le_trans h (holdsOf_cons ..)
    · intro b hb' k hk later s earlier hsplit hc' hlt
      rcases List.mem_cons.mp hb' with rfl | hb'
      · have := hb s (hsplit ▸ List.mem_append_right _ (.head _)) l (.head _); rw [e1] at hlt; omega
      · exact hc b hb' k hk later s earlier hsplit hc' hlt
  | case3 stuck workers now l todo w gets hf s hn' ih =>
    rw [round]
    simp only [show l.place home stuck workers = some (w, gets) from hf]
    split
    case h_2 => simp_all
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hs
    obtain ⟨g1, g2, g3, g4, g5, g6, g8, g7, g9⟩ := step (lines := todo) h hs ho hk hz hy hh hc hd hn hu hf
      (by rw [hn']; exact .refl _)
    refine ih g1 h2 ?_ g2 g3 g4 g5 g6 g8 ?_ ?_ g9
    · intro s hs t ht
      obtain ⟨s, hs', older, rfl, -⟩ := overtake_from hs
      rw [(passed_same ..).2.1]; exact ho s hs' t (.tail _ ht)
    · intro s hs t ht
      rcases List.mem_cons.mp hs with rfl | hs
      · exact h1 t ht
      · exact hb s hs t (.tail _ ht)
    · exact List.forall_mem_cons.mpr ⟨g7, hn⟩
  | case4 stuck workers now l todo w gets hf s m hn' ih =>
    rw [round]
    simp only [show l.place home stuck workers = some (w, gets) from hf]
    split
    case h_1 => simp_all
    next m' hn2 =>
    obtain rfl : m = m' := Option.some.inj (hn'.symm.trans hn2)
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hs
    have hp := insert_perm m todo
    obtain ⟨g1, g2, g3, g4, g5, g6, g8, g7, g9⟩ := step (lines := insert m todo) h hs ho hk hz hy hh hc hd hn hu hf
      (by rw [hn']; exact hp)
    have hm : l.first < m.first := by
      have h3 := (h.lines l (by simp)).sorted
      rw [next_waiting hn'] at h3
      exact List.rel_of_pairwise_cons h3 (first_mem m)
    have hne : ∀ t ∈ todo, t.first ≠ m.first := fun t ht e =>
      (List.pairwise_cons.mp ((g1.perm (hp.append_left _)).apart |> List.pairwise_append.mp).2.1).1 t ht m.first (first_mem m)
        (e ▸ first_mem t)
    refine ih g1 (insert_sorted h2 hne) ?_ g2 g3 g4 g5 g6 g8 ?_ (List.forall_mem_cons.mpr ⟨g7, hn⟩) g9
    · intro s hs t ht
      obtain ⟨s, hs', older, rfl, -⟩ := overtake_from hs
      rw [(passed_same ..).2.1]
      have := ho s hs' l (.head _)
      rcases List.mem_cons.mp (hp.mem_iff.mp ht) with rfl | ht
      · omega
      · exact ho s hs' t (.tail _ ht)
    · intro s hs t ht
      rcases List.mem_cons.mp (hp.mem_iff.mp ht) with rfl | ht <;> rcases List.mem_cons.mp hs with rfl | hs
      · exact hm
      · have := hb s hs l (.head _); omega
      · exact h1 t ht
      · exact hb s hs t (.tail _ ht)

theorem Stuck.reverse {lines : List Line} (h : Stuck lines workers) (hz : Sized workers) : Stuck lines.reverse workers := by
  intro s hs w hw ha hc
  have hm : More lines lines.reverse := fun b hb h hh => ⟨b, List.mem_reverse.mpr hb, rfl, hh⟩
  have hk : Among lines lines.reverse := fun b hb => ⟨b, List.mem_reverse.mpr hb, rfl, rfl, rfl⟩
  exact place_open_mono rfl rfl (hz.size w hw) (hz.size w hw) (fun _ _ h => h) (hm.holdsOf (Nat.le_refl _))
    (h s (List.mem_reverse.mp hs) w hw ha (open_mono (fun _ h => h) rfl hk (Nat.le_refl _) hc))

/-- What is so after a round. -/
structure Rounded (now starts running : List Start) (q : Queue) : Prop where
  stuck : Stuck q.lines q.workers
  order : Order now q.lines q.lines
  known : Known now running
  held : Held q.lines q.workers
  clear : Clear now starts q.lines
  turns : Turns now q.lines

theorem Good.round (h : Good q arrived starts running left) :
    Good q.start.1 arrived (q.start.2 ++ starts) (q.start.2 ++ running) left ∧
      Rounded q.start.2 starts running q.start.1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := round_good q.freed q.home [] q.workers [] _ (h.perm (sort_perm q.lines).symm)
    (sort_sorted h.apart) (fun _ h => nomatch h) (fun _ h => nomatch h) (fun _ h => nomatch h)
    (fun later _ _ e => by cases later <;> cases e) (fun _ h => nomatch h) (fun _ h => nomatch h) .nil (fun _ h => nomatch h)
    (fun _ h => nomatch h) (fun _ h => nomatch h)
  have hz : ∀ s ∈ q.start.2, s.worker.holders.size = s.worker.shape.n_devices.toNat :=
    round_sizes q.freed q.home [] q.workers [] _ h.workers.sized (fun _ h => nomatch h)
  refine ⟨{ h1.perm (List.reverse_perm _).symm with }, h2.reverse h1.workers.sized, ?_, h4,
    fun b hb hk hn => (h5 b (List.mem_reverse.mp hb) hk hn).imp (fun h w hw ha => closed_mono (fun _ h => h) rfl
      (fun c hc => ⟨c, List.mem_reverse.mpr hc, rfl, rfl, rfl⟩) (Nat.le_refl _) (h w hw ha)) fun h => ?_,
    fun b hb => h6 b (List.mem_reverse.mp hb),
    fun s hs key hk b hb => h7 s hs key hk b (List.mem_reverse.mp hb)⟩
  · exact h3.mono hz (fun m hm a ha => ⟨m, List.mem_reverse.mp hm, ha, rfl, rfl⟩)
      (fun b hb h hh => ⟨b, List.mem_reverse.mpr hb, rfl, hh⟩) fun b hb => ⟨b, List.mem_reverse.mpr hb, rfl, rfl, rfl⟩
  · exact Nat.le_trans h (Nat.le_of_eq (by simp [holdsOf, Queue.start, List.filterMap_reverse, Line.rivals, List.filter_reverse]))

theorem settled_waiting (l : Line) (holds : List Hold) (freed : List Nat) (workers takers : List Worker) :
    (l.settled holds freed workers takers).waiting = l.waiting := by
  unfold Line.settled Line.aimed
  repeat' first | rfl | split | (dsimp only; split)

/-- What starts and what waits after a round waited before, and the workers are the same. -/
theorem round_same (freed : List Nat) (home : Nat → Option Nat) (stuck : List Line) (workers : List Worker)
    (now : List Start) (todo : List Line) :
    let r := round freed home stuck workers now todo
    (∀ m ∈ r.lines, ∀ a ∈ m.waiting, ∃ l ∈ stuck ++ todo, a ∈ l.waiting ∧ l.claim = m.claim) ∧
      r.workers.map (fun w => (w.id, w.shape)) = workers.map (fun w => (w.id, w.shape)) ∧
      ∀ s ∈ r.starts, s ∈ now ∨ ((∃ l ∈ stuck ++ todo, s.action ∈ l.waiting ∧ l.claim = s.claim) ∧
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
      (ec : s.claim = l.claim)
      (h : (∀ m ∈ r.lines, ∀ a ∈ m.waiting,
          ∃ l ∈ overtake stuck (started workers s) s ++ lines, a ∈ l.waiting ∧ l.claim = m.claim) ∧
        r.workers.map (fun w => (w.id, w.shape)) = (started workers s).map (fun w => (w.id, w.shape)) ∧
        ∀ t ∈ r.starts, t ∈ s :: now ∨
          ((∃ l ∈ overtake stuck (started workers s) s ++ lines, t.action ∈ l.waiting ∧ l.claim = t.claim) ∧
          (t.worker.id, t.worker.shape) ∈ (started workers s).map (fun w => (w.id, w.shape)))) :
      (∀ m ∈ r.lines, ∀ a ∈ m.waiting, ∃ n ∈ stuck ++ l :: todo, a ∈ n.waiting ∧ n.claim = m.claim) ∧
        r.workers.map (fun w => (w.id, w.shape)) = workers.map (fun w => (w.id, w.shape)) ∧
        ∀ t ∈ r.starts, t ∈ now ∨ ((∃ n ∈ stuck ++ l :: todo, t.action ∈ n.waiting ∧ n.claim = t.claim) ∧
          (t.worker.id, t.worker.shape) ∈ workers.map (fun w => (w.id, w.shape))) := by
    have back (a : Nat) (c : Option Affinity.Key) :
        (∃ m ∈ overtake stuck (started workers s) s ++ lines, a ∈ m.waiting ∧ m.claim = c) →
        ∃ m ∈ stuck ++ l :: todo, a ∈ m.waiting ∧ m.claim = c := by
      rintro ⟨m, hm, ha, hc⟩
      rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨n, hn, older, rfl, -⟩ := overtake_from hm
        exact ⟨n, by simp [hn], (passed_same ..).1 ▸ ha, (passed_claim ..).symm.trans hc⟩
      rcases List.mem_append.mp (hl m hm) with hm | hm
      · have hn : l.next = some m := by simpa using hm
        exact ⟨l, by simp, by rw [next_waiting hn]; exact .tail _ ha, (next_claim hn).symm.trans hc⟩
      · exact ⟨m, by simp [hm], ha, hc⟩
    refine ⟨fun m hm a ha => back a _ (h.1 m hm a ha), h.2.1.trans (shapes ..), fun t ht => ?_⟩
    rcases h.2.2 t ht with h1 | ⟨h1, h2⟩
    · rcases List.mem_cons.mp h1 with rfl | h1
      · exact .inr ⟨⟨l, by simp, e ▸ first_mem l, ec.symm⟩, List.mem_map_of_mem (f := fun w => (w.id, w.shape)) hw⟩
      · exact .inl h1
    · exact .inr ⟨back _ _ h1, by rwa [shapes] at h2⟩
  induction stuck, workers, now, todo using round.induct (freed := freed) (home := home) with
  | case1 stuck workers now => rw [round]; exact ⟨fun m hm a ha => ⟨m, by simpa using hm, ha, rfl⟩, rfl, fun s hs => .inl hs⟩
  | case2 stuck workers now l todo holds hf ih =>
    rw [round]
    simp only [show l.place home stuck workers = none from hf]
    have back (a : Nat) (c : Option Affinity.Key) :
        (∃ m ∈ l.settled (holdsOf stuck l.first) freed workers (l.takers stuck workers) :: stuck ++ todo, a ∈ m.waiting ∧ m.claim = c) →
        ∃ m ∈ stuck ++ l :: todo, a ∈ m.waiting ∧ m.claim = c :=
      fun ⟨m, hm, ha, hc⟩ => by
        rcases List.mem_cons.mp hm with rfl | hm
        · exact ⟨l, by simp, settled_waiting .. ▸ ha, (settled_claim ..).symm.trans hc⟩
        · exact ⟨m, List.perm_middle.mem_iff.mpr (.tail _ hm), ha, hc⟩
    exact ⟨fun m hm a ha => back a _ (ih.1 m hm a ha), ih.2.1,
      fun s hs => (ih.2.2 s hs).imp_right fun h => ⟨back _ _ h.1, h.2⟩⟩
  | case3 stuck workers now l todo w gets hf s hn ih =>
    rw [round]
    simp only [show l.place home stuck workers = some (w, gets) from hf]
    split
    case h_2 => simp_all
    exact step (w := w) (placed_some hf).1 rfl (fun m hm => List.mem_append_right _ hm) rfl ih
  | case4 stuck workers now l todo w gets hf s m hn ih =>
    rw [round]
    simp only [show l.place home stuck workers = some (w, gets) from hf]
    split
    case h_1 => simp_all
    next m' hn' =>
    obtain rfl : m = m' := Option.some.inj (hn.symm.trans hn')
    refine step (w := w) (placed_some hf).1 rfl (fun n hm => ?_) rfl ih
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
  refine ⟨?_, ?_, h.able, h.few, h.down, h.younger, h.known, ?_, h.fits, h.often⟩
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
    · rw [List.mem_singleton.mp hb, List.countP_eq_zero.mpr, List.countP_eq_zero.mpr, Nat.min_zero]
      rotate_left
      · intro x hx h1
        obtain ⟨s, h2, rfl⟩ := h.known x hx
        have := hs s h2
        simp at h1; omega
      · intro s h2 h1
        have := hs s h2
        simp at h1; omega

theorem LineOk.more (h : LineOk workers arrived starts l) (p : Nat × device_request) :
    LineOk workers (p :: arrived) starts l := { h with asked := fun a ha => .tail _ (h.asked a ha) }

theorem Good.arrive (h : Good q arrived starts running left) (request : device_request) (said : Option Affinity.Said) :
    Good (q.arrive request said) ((q.nextAction, request) :: arrived) starts running left := by
  have old : ∀ l ∈ q.lines, ∀ b ∈ l.waiting, b < q.nextAction := fun l hl b hb => waiting_known h hl hb
  have hs : ∀ s ∈ starts, s.action < q.nextAction := fun s hs => starts_known h hs
  have hn : ((q.nextAction, request) :: arrived).Pairwise (·.1 ≠ ·.1) :=
    .cons (fun p hp => Nat.ne_of_gt (h.actions p hp)) h.numbers
  have ha : ∀ p ∈ (q.nextAction, request) :: arrived, p.1 < q.nextAction + 1 := fun p hp => by
    rcases List.mem_cons.mp hp with rfl | hp
    · exact Nat.lt_succ_self _
    · exact Nat.lt_succ_of_lt (h.actions p hp)
  have hd : ∀ s ∈ starts, (s.action, s.request) ∈ (q.nextAction, request) :: arrived ∧
      Placement.is_good s.worker.shape (allFree s.worker.shape) s.request s.gets = true :=
    fun s hs => ⟨.tail _ (h.does s hs).1, (h.does s hs).2⟩
  simp only [Queue.arrive]
  generalize Affinity.claimOf said = claim
  split
  · next hc =>
    obtain ⟨m, hm, e⟩ := List.any_eq_true.mp hc
    have e : m.request = request ∧ m.claim = claim := by simpa using e
    let add (l : Line) : Line :=
      if l.request == request && l.claim == claim then { l with back := q.nextAction :: l.back } else l
    have req (l : Line) : (add l).request = l.request ∧ (add l).claim = l.claim := by simp only [add]; split <;> exact ⟨rfl, rfl⟩
    have wait (l : Line) (b : Nat) :
        b ∈ (add l).waiting ↔ b ∈ l.waiting ∨ (b = q.nextAction ∧ l.request = request ∧ l.claim = claim) := by
      by_cases h1 : l.request = request <;> by_cases h2 : l.claim = claim <;>
        simp [add, h1, h2, Line.waiting, or_assoc, or_comm, or_left_comm]
    have rest (l : Line) : (add l).hold = l.hold ∧ (add l).first = l.first ∧ (add l).able = l.able := by
      simp only [add]; split <;> exact ⟨rfl, rfl, rfl⟩
    refine ⟨h.workers, ?_, ?_, ?_, ?_, h.once, hd, h.ran, hn, ha, h.ids, ?_, ?_⟩
    rotate_right
    · refine h.unshut.of (fun b hb k hk => ?_) (fun w hw _ _ _ _ _ => ⟨w, hw, rfl, fun _ h => h⟩) fun c hc _ _ _ _ => ?_
      · obtain ⟨b, hb', rfl⟩ := List.mem_map.mp hb
        exact ⟨b, hb', (rest b).1 ▸ hk, (rest b).2.1.symm, (req b).2.symm⟩
      · obtain ⟨c, hc', rfl⟩ := List.mem_map.mp hc
        exact ⟨c, hc', Nat.le_of_eq (rest c).2.1.symm, (req c).2.symm, fun _ _ h => (rest c).2.2 ▸ h⟩
    · intro l hl
      obtain ⟨l, hl', rfl⟩ := List.mem_map.mp hl
      by_cases h1 : l.request = request ∧ l.claim = claim
      · have := (h.lines l hl').arrive (old l hl') hs
        simpa [h1.1, h1.2] using this
      · have h2 : (l.request == request && l.claim == claim) = false := by simpa using h1
        simpa [h2] using (h.lines l hl').more _
    · refine List.pairwise_map.mpr ((h.apart.and h.asks).imp_of_mem fun {l n} hl hn ⟨h1, h2⟩ b hb hb' => ?_)
      rcases (wait l b).mp hb with h3 | ⟨h3, h5⟩ <;> rcases (wait n b).mp hb' with h4 | ⟨h4, h6⟩
      · exact h1 b h3 h4
      · have := old l hl b h3; omega
      · have := old n hn b h4; omega
      · exact h2.elim (fun h => h (h5.1.trans h6.1.symm)) fun h => h (h5.2.trans h6.2.symm)
    · refine List.pairwise_map.mpr (h.asks.imp fun {l n} hln => ?_)
      have h1 := req l; have h2 := req n
      simp only [add] at h1 h2
      rw [h1.1, h2.1, h1.2, h2.2]; exact hln
    · intro l hl b hb s h1
      obtain ⟨l, hl', rfl⟩ := List.mem_map.mp hl
      rcases (wait l b).mp hb with h2 | ⟨h2, -⟩
      · exact h.fresh l hl' b h2 s h1
      · rw [h2]; exact Nat.ne_of_lt (hs s h1)
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact .inl ⟨add m, List.mem_map_of_mem hm, (wait ..).mpr (.inr ⟨rfl, e⟩), (req m).1.trans e.1⟩
      · rcases h.kept p hp with ⟨l, hl, h1, h2⟩ | h1
        · exact .inl ⟨add l, List.mem_map_of_mem hl, (wait ..).mpr (.inl h1), (req l).1.trans h2⟩
        · exact .inr h1
  · next hc =>
    have hc : ∀ l ∈ q.lines, l.request = request → l.claim ≠ claim := by simpa using hc
    refine Good.perm (q := { q with
      nextAction := q.nextAction + 1
      keys := match said with
        | some said => q.keys.insert q.nextAction said.key
        | none => q.keys
      lines := { request, claim, first := q.nextAction,
                 able := (q.workers.filter fun w => couldRun w.shape request).map (·.id) } :: q.lines }) ?_
      (List.perm_append_singleton _ _).symm
    refine ⟨h.workers, ?_, ?_, ?_, ?_, h.once, hd, h.ran, hn, ha, h.ids, ?_, ?_⟩
    rotate_right
    · refine h.unshut.of (fun b hb k hk => ?_) (fun w hw _ _ _ _ _ => ⟨w, hw, rfl, fun _ h => h⟩) fun c hc b hb hlt hh => ?_
      · rcases List.mem_cons.mp hb with rfl | hb
        · cases hk
        · exact ⟨b, hb, hk, rfl, rfl⟩
      · rcases List.mem_cons.mp hc with rfl | hc
        · rcases List.mem_cons.mp hb with rfl | hb
          · cases hh
          · have := old b hb _ (first_mem b)
            simp only at hlt; omega
        · exact ⟨c, hc, Nat.le_refl _, rfl, fun _ _ h => h⟩
    · intro l hl
      rcases List.mem_cons.mp hl with rfl | hl
      · refine ⟨List.pairwise_singleton .., ?_, ?_, Nat.zero_le _, .nil, (fun _ h => nomatch h), (fun _ h => nomatch h), ?_,
          (fun _ h => nomatch h), fun _ h => nomatch h⟩
        · intro b hb; rw [List.mem_singleton.mp hb]; exact .head _
        · intro id; simp [and_assoc, and_comm, and_left_comm]
        · intro b hb; rw [List.mem_singleton.mp hb, count_new h _ (Nat.le_refl _), Nat.min_zero]; rfl
      · exact (h.lines l hl).more _
    · refine .cons (fun l hl b hb hb' => ?_) h.apart
      rw [List.mem_singleton.mp hb] at hb'
      exact Nat.lt_irrefl _ (old l hl _ hb')
    · refine .cons (fun l hl => ?_) h.asks
      by_cases h1 : l.request = request
      · exact .inr fun h2 => hc l hl h1 h2.symm
      · exact .inl fun h2 => h1 h2.symm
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
    Good (q.leave a) arrived starts (running.filter (·.action != a)) (if arrived.any (·.1 == a) then a :: left else left) := by
  have able {l : Line} {w : List Worker} (e : ∀ p : Nat → worker_shape → Prop, (∃ x ∈ w, p x.id x.shape) ↔ ∃ x ∈ q.workers, p x.id x.shape)
      (h : LineOk q.workers arrived starts l) : LineOk w arrived starts l :=
    { h with
      able := fun id => (h.able id).trans (e fun i s => i = id ∧ couldRun s l.request = true).symm
      fits := fun k hk => (e fun i s => i = k.worker ∧ Suits s l.request k.gets).mpr (h.fits k hk) }
  refine ⟨h.workers.leave a, ?_, ?_, ?_, ?_, h.once, h.does, fun r hr => h.ran r (List.mem_filter.mp hr).1, h.numbers,
    h.actions, ?_, ?_, ?_⟩
  rotate_right
  · refine h.unshut.of (fun b hb k hk => ?_) (fun w hw _ _ _ _ _ => ?_) fun c hc _ _ _ _ => ?_
    · obtain ⟨b0, hb0, e⟩ := List.mem_filterMap.mp hb
      exact ⟨b0, hb0, (without_hold e hk).1, (without_hold e hk).2.symm, (without_claim e).symm⟩
    · obtain ⟨w0, hw0, rfl⟩ := List.mem_map.mp hw
      exact ⟨w0, hw0, rfl, fun t ht => (List.mem_filter.mp ht).1⟩
    · obtain ⟨c0, hc0, e⟩ := List.mem_filterMap.mp hc
      refine ⟨c0, hc0, ?_, (without_claim e).symm, fun _ _ h => without_able e ▸ h⟩
      have h1 := (without_waiting a (h.lines c0 hc0).sorted)
      rw [e] at h1
      exact first_le (h.lines c0 hc0) ((List.mem_filter.mp (h1.1 ▸ first_mem c)).1)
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
    rw [(without_sub (h.lines l hl) hm).2, (without_sub (h.lines n hn) hk).2, without_claim hm, without_claim hk]; exact h1
  · intro m hm b hb
    obtain ⟨l, hl, e⟩ := List.mem_filterMap.mp hm
    rw [(without_sub (h.lines l hl) e).1] at hb
    exact h.fresh l hl b (List.mem_filter.mp hb).1
  · intro w hw
    obtain ⟨w, hw', rfl⟩ := List.mem_map.mp hw
    exact h.ids w hw'
  · intro p hp
    by_cases e : p.1 = a
    · exact .inr (.inr (by rw [if_pos (List.any_eq_true.mpr ⟨p, hp, by simpa using e⟩), e]; exact .head _))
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
    (hf : ∀ l, ∃ able hold, f l = { l with able, hold })
    (ha : ∀ l ∈ q.lines, ∀ id, id ∈ (f l).able ↔ ∃ w ∈ workers, w.id = id ∧ couldRun w.shape l.request = true)
    (hk : ∀ l ∈ q.lines, ∀ k, (f l).hold = some k → Fits workers l.request k ∧ l.hold ≠ none)
    (hho : ∀ l ∈ q.lines, ∀ k, (f l).hold = some k → l.hold = some k)
    (hten : ∀ w ∈ workers, ∀ w0 ∈ q.workers, w.id = w0.id → w = w0) (freed : List Nat) :
    Good { q with lines := q.lines.map f, workers, freed, nextWorker := next } arrived starts ran left := by
  have first (l : Line) : (f l).first = l.first := by
    obtain ⟨able, hold, e⟩ := hf l; rw [e]
  have same (l : Line) : (f l).waiting = l.waiting ∧ (f l).request = l.request ∧ (f l).claim = l.claim := by
    obtain ⟨able, hold, e⟩ := hf l; rw [e]; exact ⟨rfl, rfl, rfl⟩
  refine ⟨hw, ?_, ?_, ?_, ?_, h.once, h.does, hr, h.numbers, h.actions, hi, ?_, ?_⟩
  rotate_right
  · refine h.unshut.of (fun b hb k hk' => ?_) (fun w hw' b hb k hk' e => ?_) fun c hc _ _ _ _ => ?_
    · obtain ⟨b0, hb0, rfl⟩ := List.mem_map.mp hb
      exact ⟨b0, hb0, hho b0 hb0 k hk', (first b0).symm, (same b0).2.2.symm⟩
    · obtain ⟨b0, hb0, rfl⟩ := List.mem_map.mp hb
      obtain ⟨w0, hw0, e0, -⟩ := (h.lines b0 hb0).fits k (hho b0 hb0 k hk')
      obtain rfl := hten w hw' w0 hw0 (e.trans e0.symm)
      exact ⟨w, hw0, rfl, fun _ h => h⟩
    · obtain ⟨c0, hc0, rfl⟩ := List.mem_map.mp hc
      refine ⟨c0, hc0, Nat.le_of_eq (first c0).symm, (same c0).2.2.symm, fun w hw0 hin => ?_⟩
      obtain ⟨w2, hw2, e2, hcr⟩ := (ha c0 hc0 w.id).mp hin
      obtain rfl := hten w2 hw2 w hw0 e2
      exact ((h.lines c0 hc0).able _).mpr ⟨w2, hw0, rfl, hcr⟩
  · intro m hm
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hm
    have h1 := ha l hl
    have h2 := hk l hl
    obtain ⟨able, hold, e⟩ := hf l
    rw [e] at h1 h2 ⊢
    exact { h.lines l hl with
      able := h1
      fits := fun k hk => (h2 k hk).1
      often := fun k hk => by
        obtain ⟨k', hk'⟩ := Option.ne_none_iff_exists'.mp (h2 k hk).2
        exact (h.lines l hl).often k' hk' }
  · exact List.pairwise_map.mpr (h.apart.imp fun {l n} h1 => by rw [(same l).1, (same n).1]; exact h1)
  · exact List.pairwise_map.mpr (h.asks.imp fun {l n} h1 => by
      rw [(same l).2.1, (same n).2.1, (same l).2.2, (same n).2.2]; exact h1)
  · intro m hm
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hm
    rw [(same l).1]; exact h.fresh l hl
  · intro p hp
    refine (h.kept p hp).imp_left fun ⟨l, hl, h1, h2⟩ => ⟨f l, List.mem_map_of_mem hl, ?_, ?_⟩
    · rw [(same l).1]; exact h1
    · rw [(same l).2.1]; exact h2

theorem Good.join (h : Good q arrived starts running left) (shape : worker_shape) :
    Good (q.join shape) arrived starts running left := by
  refine h.others (h.workers.join h.ids shape) h.ran ?_ (fun l => ?_) (fun l hl id => ?_) (fun l hl k hk => ?_)
    (fun l hl k hk => by split at hk <;> exact hk) (fun w hw w0 hw0 e => ?_) _
  rotate_right
  · rcases List.mem_append.mp hw with hw | hw
    · exact unique_id h.workers.ids hw hw0 e
    · rw [List.mem_singleton.mp hw] at e
      exact absurd e (Nat.ne_of_gt (h.ids w0 hw0))
  · intro w hw
    rcases List.mem_append.mp hw with hw | hw
    · exact Nat.lt_succ_of_lt (h.ids w hw)
    · rw [List.mem_singleton.mp hw]; exact Nat.lt_succ_self _
  · split
    · exact ⟨_, l.hold, rfl⟩
    · exact ⟨l.able, l.hold, rfl⟩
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
  · have hk : l.hold = some k := by split at hk <;> exact hk
    exact ⟨((h.lines l hl).fits k hk).mono fun w hw _ => ⟨w, List.mem_append_left _ hw, rfl, rfl⟩, by simp [hk]⟩

theorem Good.lose (h : Good q arrived starts running left) (id : Nat) :
    Good (q.lose id) arrived starts (running.filter (·.worker.id != id)) left := by
  refine Good.of_same (q' := { q.lose id with homes := q.homes }) ?_ rfl rfl rfl rfl
  refine h.others (h.workers.lose id) (fun r hr => h.ran r (List.mem_filter.mp hr).1)
    (fun w hw => h.ids w (List.mem_filter.mp hw).1) (fun l => ⟨_, _, rfl⟩) (fun l hl i => ?_) (fun l hl k hk => ?_)
    (fun l hl k hk => (Option.filter_eq_some_iff.mp hk).1)
    (fun w hw w0 hw0 e => unique_id h.workers.ids (List.mem_filter.mp hw).1 hw0 e) q.freed
  · simp only [List.mem_filter, (h.lines l hl).able i, bne_iff_ne]
    constructor
    · rintro ⟨⟨w, hw, rfl, h2⟩, h3⟩; exact ⟨w, ⟨hw, h3⟩, rfl, h2⟩
    · rintro ⟨w, ⟨hw, h3⟩, rfl, h2⟩; exact ⟨⟨w, hw, rfl, h2⟩, h3⟩
  · obtain ⟨h1, h2⟩ := Option.filter_eq_some_iff.mp hk
    exact ⟨((h.lines l hl).fits k h1).mono fun w hw e => ⟨w, List.mem_filter.mpr ⟨hw, by rw [e]; exact h2⟩, rfl, rfl⟩,
      by simp [h1]⟩

theorem Good.next {h : History} (hg : Good h.queue h.arrived h.starts h.running h.left) (e : Event) :
    let h := h.next e
    Good h.queue h.arrived h.starts h.running h.left := by
  cases e with
  | arrive request key => exact hg.arrive request key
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
  refine go events {} ⟨⟨.nil, ?_, ?_, ?_, ?_, ?_⟩, ?_, .nil, .nil, ?_, .nil, ?_, ?_, .nil, ?_, ?_, ?_, ?_⟩ <;> intro _ h <;> cases h

/-- What ties a queue to what came of the events: who left does not wait, and the workers are those that joined and were not lost. -/
structure Tied (h : History) : Prop where
  gone : ∀ l ∈ h.queue.lines, ∀ a ∈ l.waiting, a ∉ h.left
  left : ∀ a ∈ h.left, a < h.queue.nextAction
  here : h.queue.workers.map (fun w => (w.id, w.shape)) = h.joined.filter fun p => !h.lost.contains p.1
  joined : ∀ p ∈ h.joined, p.1 < h.queue.nextWorker
  lost : ∀ w ∈ h.lost, w < h.queue.nextWorker

/-- What waits after a `start` waited before, with the same claim, and what starts waited with the claim that it starts with. -/
theorem start_claims (q : Queue) : (∀ m ∈ q.start.1.lines, ∀ a ∈ m.waiting, ∃ l ∈ q.lines, a ∈ l.waiting ∧ l.claim = m.claim) ∧
    ∀ s ∈ q.start.2, ∃ l ∈ q.lines, s.action ∈ l.waiting ∧ l.claim = s.claim := by
  obtain ⟨h1, -, h3⟩ := round_same q.freed q.home [] q.workers [] (q.lines.foldr insert [])
  have back (a : Nat) (c : Option Affinity.Key) :
      (∃ l ∈ [] ++ q.lines.foldr insert [], a ∈ l.waiting ∧ l.claim = c) → ∃ l ∈ q.lines, a ∈ l.waiting ∧ l.claim = c :=
    fun ⟨l, hl, ha⟩ => ⟨l, (sort_perm q.lines).mem_iff.mp hl, ha⟩
  exact ⟨fun m hm a ha => back a _ (h1 m (List.mem_reverse.mp hm) a ha), fun s hs =>
    (h3 s hs).elim (fun h => nomatch h) fun h => back _ _ h.1⟩

theorem start_same (q : Queue) : (∀ m ∈ q.start.1.lines, ∀ a ∈ m.waiting, ∃ l ∈ q.lines, a ∈ l.waiting) ∧
    q.start.1.workers.map (fun w => (w.id, w.shape)) = q.workers.map (fun w => (w.id, w.shape)) ∧
    ∀ s ∈ q.start.2, (∃ l ∈ q.lines, s.action ∈ l.waiting) ∧
      (s.worker.id, s.worker.shape) ∈ q.workers.map (fun w => (w.id, w.shape)) := by
  obtain ⟨-, h2, h3⟩ := round_same q.freed q.home [] q.workers [] (q.lines.foldr insert [])
  obtain ⟨g1, g2⟩ := start_claims q
  exact ⟨fun m hm a ha => let ⟨l, hl, h, _⟩ := g1 m hm a ha; ⟨l, hl, h⟩, h2, fun s hs =>
    ⟨let ⟨l, hl, h, _⟩ := g2 s hs; ⟨l, hl, h⟩, (h3 s hs).elim (fun h => nomatch h) fun h => h.2⟩⟩

theorem Tied.next {h : History} (ht : Tied h) (hg : Good h.queue h.arrived h.starts h.running h.left) (e : Event) :
    Tied (h.next e) := by
  cases e with
  | arrive request key =>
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
    · have e : (h.queue.arrive request key).nextAction = h.queue.nextAction + 1 := by simp only [Queue.arrive]; split <;> rfl
      intro a ha
      show a < (h.queue.arrive request key).nextAction
      rw [e]; exact Nat.lt_succ_of_lt (ht.left a ha)
    · have e : (h.queue.arrive request key).workers = h.queue.workers := by simp only [Queue.arrive]; split <;> rfl
      show (h.queue.arrive request key).workers.map _ = _
      rw [e]; exact ht.here
    · have e : (h.queue.arrive request key).nextWorker = h.queue.nextWorker := by simp only [Queue.arrive]; split <;> rfl
      intro p hp
      show p.1 < (h.queue.arrive request key).nextWorker
      rw [e]; exact ht.joined p hp
    · have e : (h.queue.arrive request key).nextWorker = h.queue.nextWorker := by simp only [Queue.arrive]; split <;> rfl
      intro w hw
      show w < (h.queue.arrive request key).nextWorker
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
      · next hany =>
        rcases List.mem_cons.mp ha with rfl | ha
        · obtain ⟨p, hp, e⟩ := List.any_eq_true.mp hany
          exact (beq_iff_eq.mp e) ▸ hg.actions p hp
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
      simp only [History.next]
      split
      · by_cases h1 : p.1 = worker <;> simp [h1]
      · next hany =>
        have h1 : p.1 ≠ worker := fun e => hany (List.any_eq_true.mpr ⟨p, ‹p ∈ h.joined›, by simpa using e⟩)
        simp [h1]
    · simp only [History.next] at hw
      split at hw
      · next hany =>
        rcases List.mem_cons.mp hw with rfl | hw
        · obtain ⟨p, hp, e⟩ := List.any_eq_true.mp hany
          exact (beq_iff_eq.mp e) ▸ ht.joined p hp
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

/-! ## What `spec.claims.Schedule` says -/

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
    ∃ w ∈ q.workers, couldRun w.shape request = true := by
  simp [Queue.accepts]

theorem ok_narrow {shape : worker_shape} {free less : Array Bool} {request : device_request} {gets : Array UInt32}
    (h : Placement.is_good shape free request gets = true) (hl : ∀ d < shape.n_devices.toNat, gets[d]! ≠ 0 → less[d]! = true) :
    Placement.is_good shape less request gets = true := by
  rw [ok_iff, takes_only_free_ones_iff] at h ⊢
  exact ⟨fun d hd h0 => ⟨hl d hd h0, (h.1 d hd h0).2⟩, h.2⟩

/-- If something does with what is free, and nothing does without what is held, then it takes some that is held. -/
theorem takes_held {w : Worker} (hz : w.holders.size = w.shape.n_devices.toNat) {holds : List Hold} {request : device_request}
    (hr : request_valid request = true) (hs : shape_valid w.shape = true) (hn : place w.shape (w.open holds) request = none)
    {gets : Array UInt32} (ok : Placement.is_good w.shape w.free request gets = true) :
    ∃ h ∈ holds, h.worker = w.id ∧ ∃ d < w.shape.n_devices.toNat, gets[d]! ≠ 0 ∧ h.gets[d]! ≠ 0 := by
  refine Decidable.byContradiction fun hne => ?_
  have h1 := place_none hs hr hn gets
  rw [ok_narrow ok fun d hd h0 => ?_] at h1
  · cases h1
  · have hd' : d < w.holders.size := by rw [hz]; exact hd
    refine (open_iff w holds hd').mpr ⟨(free_iff w hd').mp (ok_free ok hd h0), fun h hh e => ?_⟩
    exact Decidable.byContradiction fun h2 => hne ⟨h, hh, e, d, hd, h0, h2⟩

theorem after_start (events : List Event) : after (events ++ [.start]) = (after events).next .start := by simp [after]

theorem after_rounded (events : List Event) :
    Rounded (after events).queue.start.2 (after events).starts (after events).running (after (events ++ [.start])).queue := by
  rw [after_start]; exact (after_good events).round.2

theorem start_sized (events : List Event) : ∀ s ∈ (after events).queue.start.2,
    s.worker.holders.size = s.worker.shape.n_devices.toNat :=
  round_sizes _ _ [] _ [] _ (after_good events).workers.sized (fun _ h => nomatch h)

/-- Whether a worker is closed to an action that waits: to what it says of a key, with the lines that there are. -/
def ClosedTo (h : History) (action : Nat) (w : Worker) : Prop :=
  ∃ l ∈ h.queue.lines, action ∈ l.waiting ∧ w.closed h.queue.lines action l.claim = true

theorem oldest_first (events : List Event) {s : Start} (hs : s ∈ (after events).queue.start.2) {action : Nat}
    {request : device_request} (hlt : action < s.action) (h : (after (events ++ [.start])).waits action request)
    (hr : request_valid request = true) (hw : shape_valid s.worker.shape = true) {gets : Array UInt32}
    (ok : Placement.is_good s.worker.shape s.worker.free request gets = true) :
    (∃ older hold, older < action ∧ (after (events ++ [.start])).holds older hold ∧ hold.worker = s.worker.id ∧
      ∃ d < s.worker.shape.n_devices.toNat, gets[d]! ≠ 0 ∧ hold.gets[d]! ≠ 0) ∨
    ClosedTo (after (events ++ [.start])) action s.worker := by
  obtain ⟨l, hl, ha, rfl⟩ := h
  by_cases hc : s.worker.closed (after (events ++ [.start])).queue.lines action l.claim = true
  · exact .inr ⟨l, hl, ha, hc⟩
  have ho := (after_rounded events).order s hs l hl action ha hlt (Bool.eq_false_iff.mpr hc)
  obtain ⟨k, hk, h1⟩ := takes_held (start_sized events s hs) hr hw ho ok
  obtain ⟨b, hb, h2, h3⟩ := mem_holdsOf.mp hk
  exact .inl ⟨b.first, k, h2, ⟨b, hb, rfl, h3⟩, h1⟩

theorem starts_do (events : List Event) : ∀ s ∈ (after events).starts, (s.action, s.request) ∈ (after events).arrived ∧
    Placement.is_good s.worker.shape (allFree s.worker.shape) s.request s.gets = true := (after_good events).does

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

theorem waits_for_a_reason (events : List Event) {action : Nat} {request : device_request}
    (h : (after (events ++ [.start])).waits action request) {w : Worker} (hw : w ∈ (after (events ++ [.start])).queue.workers)
    (hr : request_valid request = true) (hs : shape_valid w.shape = true) {gets : Array UInt32}
    (ok : Placement.is_good w.shape w.free request gets = true) :
    (∃ older hold, older < action ∧ (after (events ++ [.start])).holds older hold ∧ hold.worker = w.id ∧
      ∃ d < w.shape.n_devices.toNat, gets[d]! ≠ 0 ∧ hold.gets[d]! ≠ 0) ∨
    ClosedTo (after (events ++ [.start])) action w := by
  have hg := after_good (events ++ [.start])
  obtain ⟨l, hl, ha, rfl⟩ := h
  have hle := first_le (hg.lines l hl) ha
  by_cases hx : w.closed (after (events ++ [.start])).queue.lines l.first l.claim = true
  · exact .inr ⟨l, hl, ha, closed_mono (fun _ h => h) rfl (fun b hb => ⟨b, hb, rfl, rfl, rfl⟩) hle hx⟩
  have hc := (couldRun_iff hr hs).mpr ⟨gets, ok_mono (fun _ hd _ => allFree_free _ hd) ok⟩
  have hn := (after_rounded events).stuck l hl w hw (((hg.lines l hl).able _).mpr ⟨w, hw, rfl, hc⟩) (Bool.eq_false_iff.mpr hx)
  obtain ⟨k, hk, h1⟩ := takes_held (hg.workers.size w hw) hr hs hn ok
  obtain ⟨b, hb, h2, h3⟩ := mem_holdsOf.mp hk
  exact .inl ⟨b.first, k, Nat.lt_of_lt_of_le h2 hle, ⟨b, hb, rfl, h3⟩, h1⟩

theorem apart_eq (h : Good q arrived starts running left) (hl : l ∈ q.lines) (hm : m ∈ q.lines) {a : Nat}
    (h1 : a ∈ l.waiting) (h2 : a ∈ m.waiting) : l = m := by
  have := h.apart
  generalize q.lines = lines at this hl hm
  induction this with
  | nil => cases hl
  | cons h3 _ ih =>
    rcases List.mem_cons.mp hl with rfl | hl' <;> rcases List.mem_cons.mp hm with rfl | hm'
    · rfl
    · exact absurd h2 (h3 m hm' a h1)
    · exact absurd h1 (h3 l hl' a h2)
    · exact ih hl' hm'

/-- To take an action from a worker that has nothing of it changes nothing. -/
theorem release_none {w : Worker} {a : Nat} (hh : some a ∉ w.holders) (ht : ∀ t ∈ w.tenants, t.1 ≠ a) : w.release a = w := by
  have h1 : (w.holders.map fun h => if h == some a then none else h) = w.holders := by
    refine (Array.map_congr_left fun x hx => ?_).trans (Array.map_id' _)
    rw [if_neg]; intro e; exact hh (eq_of_beq e ▸ hx)
  have h2 : w.tenants.filter (·.1 != a) = w.tenants := List.filter_eq_self.mpr fun t h => by simpa using ht t h
  simp only [Worker.release, h1, h2]

/-- An action that waits has nothing of any worker. -/
theorem Good.nothing (h : Good q arrived starts running left) (hl : l ∈ q.lines) {a : Nat} (ha : a ∈ l.waiting) {w : Worker}
    (hw : w ∈ q.workers) : some a ∉ w.holders ∧ ∀ t ∈ w.tenants, t.1 ≠ a := by
  constructor
  · intro hm
    obtain ⟨d, hd, e⟩ := Array.mem_iff_getElem.mp hm
    obtain ⟨r, hr, e, -⟩ := h.workers.held w hw d (h.workers.size w hw ▸ hd) a (by rw [getElem!_pos w.holders d hd, e])
    exact h.fresh l hl a ha r (h.ran r hr) e
  · intro t ht e
    obtain ⟨r, hr, -, h1, -⟩ := (h.workers.tenants w hw t).mp ht
    exact h.fresh l hl a ha r (h.ran r hr) (h1.trans e)

/-- A line without some actions, one after the other. -/
def Line.withoutAll (l : Line) (actions : List Nat) : Option Line := actions.foldl (fun l a => l.bind (·.without a)) (some l)

theorem without_gone : ∀ actions : List Nat, actions.foldl (fun (l : Option Line) a => l.bind (·.without a)) none = none
  | [] => rfl
  | _ :: actions => without_gone actions

/-- What becomes of the queue when some actions leave, one after the other, that have nothing of any worker. -/
theorem leave_all : ∀ (actions : List Nat) (q : Queue),
    (∀ a ∈ actions, ∀ w ∈ q.workers, some a ∉ w.holders ∧ ∀ t ∈ w.tenants, t.1 ≠ a) →
    actions.foldl .leave q = { q with lines := q.lines.filterMap (·.withoutAll actions), keys := actions.foldl (·.erase ·) q.keys }
  | [], q, _ => by simp [Line.withoutAll]
  | a :: actions, q, h => by
    have h1 : q.workers.map (·.release a) = q.workers :=
      (List.map_congr_left fun w hw => release_none (h a (.head _) w hw).1 (h a (.head _) w hw).2).trans (List.map_id' _)
    have h2 : q.workers.filter (·.holders.contains (some a)) = [] :=
      List.filter_eq_nil_iff.mpr fun w hw hc => (h a (.head _) w hw).1 (Array.contains_iff_mem.mp hc)
    have h3 : q.leave a = { q with lines := q.lines.filterMap (·.without a), keys := q.keys.erase a } := by
      simp only [Queue.leave, h1, h2, List.map_nil, List.nil_append]
    rw [List.foldl_cons, h3]
    refine (leave_all actions { q with lines := q.lines.filterMap (·.without a), keys := q.keys.erase a }
      fun b hb => h b (.tail _ hb)).trans ?_
    simp only [List.filterMap_filterMap, List.foldl_cons]
    congr 2
    funext l
    simp only [Line.withoutAll, List.foldl_cons, Option.bind_some]
    cases l.without a with
    | none => exact (without_gone actions).symm
    | some m => rfl

/-- A line that has none of some actions is the same without them. -/
theorem withoutAll_same {l : Line} : ∀ {actions : List Nat}, (∀ a ∈ actions, a ∉ l.waiting) → l.withoutAll actions = some l
  | [], _ => rfl
  | a :: actions, h => by
    have ha := h a (.head _)
    have h1 : l.without a = some l := by
      have ne {b : Nat} (hb : b ∈ l.waiting) : (b != a) = true := bne_iff_ne.mpr fun e => ha (e ▸ hb)
      have hf : ¬(l.first == a) = true := by simpa using ne (first_mem l)
      have hr : l.rest.filter (· != a) = l.rest :=
        List.filter_eq_self.mpr fun b hb => ne (.tail _ (List.mem_append_left _ hb))
      have hb : l.back.filter (· != a) = l.back :=
        List.filter_eq_self.mpr fun b hb => ne (.tail _ (List.mem_append_right _ (List.mem_reverse.mpr hb)))
      rw [Line.without, if_neg hf, hr, hb]
    have h2 := withoutAll_same (l := l) fun b hb => h b (.tail _ hb)
    simpa only [Line.withoutAll, List.foldl_cons, Option.bind_some, h1] using h2

/-- What waits in a line without some actions is none of these, and waited in it before. -/
theorem withoutAll_waiting : ∀ {actions : List Nat} {l m : Line}, l.waiting.Pairwise (· < ·) → l.withoutAll actions = some m →
    ∀ a ∈ m.waiting, a ∈ l.waiting ∧ a ∉ actions
  | [], l, m, _, h, a, ha => by obtain rfl : l = m := Option.some.inj h; exact ⟨ha, nofun⟩
  | b :: actions, l, m, hs, h, a, ha => by
    have hw := without_waiting b hs
    simp only [Line.withoutAll, List.foldl_cons, Option.bind_some] at h
    cases hb : l.without b with
    | none =>
      rw [hb, without_gone] at h; cases h
    | some n =>
      rw [hb] at h hw
      obtain ⟨h1, h2⟩ := withoutAll_waiting (hw.1 ▸ hs.filter _) h a ha
      obtain ⟨h3, h4⟩ := List.mem_filter.mp (hw.1 ▸ h1)
      exact ⟨h3, fun hc => (List.mem_cons.mp hc).elim (fun e => by simp [e] at h4) h2⟩

/-- Who leaves with whole lines: all that wait in them. -/
theorem remove_actions (q : Queue) (which : Line → Bool) : (q.remove which).1 = (q.lines.filter which).flatMap (·.waiting) := by
  simp [Queue.remove, List.partition_eq_filter_filter]

/-- Each of them is there once. -/
theorem Good.remove_once (h : Good q arrived starts running left) (which : Line → Bool) : (q.remove which).1.Nodup := by
  rw [remove_actions, List.Nodup, List.pairwise_flatMap]
  refine ⟨fun l hl => (h.lines l (List.mem_filter.mp hl).1).sorted.imp Nat.ne_of_lt, ?_⟩
  exact (h.apart.filter _).imp fun h1 a ha b hb => by rintro rfl; exact h1 a ha hb

/-- To take whole lines out at once is to have each of their actions leave, one after the other. -/
theorem Good.remove (h : Good q arrived starts running left) (which : Line → Bool) :
    (q.remove which).2 = (q.remove which).1.foldl .leave q := by
  have from_line {a : Nat} (ha : a ∈ (q.remove which).1) : ∃ l ∈ q.lines, which l = true ∧ a ∈ l.waiting := by
    rw [remove_actions] at ha
    obtain ⟨l, hl, ha⟩ := List.mem_flatMap.mp ha
    exact ⟨l, (List.mem_filter.mp hl).1, (List.mem_filter.mp hl).2, ha⟩
  have lines : q.lines.filterMap (·.withoutAll (q.remove which).1) = q.lines.filter (!which ·) := by
    have all {f g : Line → Option Line} (e : ∀ l ∈ q.lines, f l = g l) : q.lines.filterMap f = q.lines.filterMap g := by
      have := congrArg (List.filterMap id) (List.map_congr_left e)
      simpa only [List.filterMap_map, Function.id_comp] using this
    rw [← List.filterMap_eq_filter]
    refine all fun l hl => ?_
    cases hc : which l with
    | false =>
      simp only [Option.guard, hc, Bool.not_false, if_true]
      refine withoutAll_same fun a ha hw => ?_
      obtain ⟨m, hm, h1, h2⟩ := from_line ha
      rw [apart_eq h hm hl h2 hw, hc] at h1; cases h1
    | true =>
      simp only [Option.guard, hc, Bool.not_true, Bool.false_eq_true, if_false]
      refine Option.eq_none_iff_forall_ne_some.mpr fun m hm => ?_
      obtain ⟨h1, h2⟩ := withoutAll_waiting (h.lines l hl).sorted hm _ (first_mem m)
      exact h2 (by rw [remove_actions]; exact List.mem_flatMap.mpr ⟨l, List.mem_filter.mpr ⟨hl, hc⟩, h1⟩)
  rw [leave_all _ q fun a ha w hw => let ⟨_, hl, _, h1⟩ := from_line ha; h.nothing hl h1 hw, lines]
  simp [Queue.remove, List.partition_eq_filter_filter, Function.comp_def]

/-- Who was overtaken too often is in a line that holds something, or as many older lines hold devices that are in its way as keep it
from that. -/
theorem overtaken_line (events : List Event) {action : Nat} {request : device_request}
    (h : (after (events ++ [.start])).waits action request)
    (often : MAX_OVERTAKEN ≤ (after (events ++ [.start])).starts.countP
      fun s => action < s.action && couldRun s.worker.shape request)
    {w : Worker} (hw : w ∈ (after (events ++ [.start])).queue.workers) (hc : couldRun w.shape request = true) :
    ∃ l ∈ (after (events ++ [.start])).queue.lines, action ∈ l.waiting ∧ l.request = request ∧ l.first ≤ action ∧
      (l.hold.isSome = true ∨
        MAX_HOLDS ≤ rivalsOf (l.rival (after (events ++ [.start])).queue.workers) (after (events ++ [.start])).queue.lines l.first ∨
        ClosedTo (after (events ++ [.start])) action w) := by
  have hg := after_good (events ++ [.start])
  obtain ⟨l, hl, ha, rfl⟩ := h
  have hle := first_le (hg.lines l hl) ha
  have hk := (hg.lines l hl).keeps_iff.mpr (Nat.le_trans often (List.countP_mono_left fun s _ h => by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢; exact ⟨by omega, h.2⟩))
  refine ⟨l, hl, ha, rfl, hle, ?_⟩
  cases hh : l.hold with
  | some k => exact .inl rfl
  | none =>
    rcases (after_rounded events).held l hl hk hh with h1 | h1
    · exact .inr (.inr ⟨l, hl, ha, closed_mono (fun _ h => h) rfl (fun c hc => ⟨c, hc, rfl, rfl, rfl⟩) hle
        (h1 w hw (((hg.lines l hl).able _).mpr ⟨w, hw, rfl, hc⟩))⟩)
    · rw [rivals_length] at h1; exact .inr (.inl h1)

theorem holds_often (events : List Event) {action : Nat} {request : device_request} {hold : Hold}
    (h : (after events).holds action hold) (hw : (after events).waits action request) :
    MAX_OVERTAKEN ≤ (after events).starts.countP fun s => action < s.action && couldRun s.worker.shape request := by
  obtain ⟨l, hl, rfl, hk⟩ := h
  obtain ⟨m, hm, ha, rfl⟩ := hw
  obtain rfl := apart_eq (after_good _) hl hm (first_mem l) ha
  have h1 := (after_good events).lines l hl
  exact h1.keeps_iff.mp (h1.often hold hk)

theorem holds_fit (events : List Event) {action : Nat} {hold : Hold} (h : (after events).holds action hold) :
    ∃ request, (after events).waits action request ∧ ∃ w ∈ (after events).queue.workers, w.id = hold.worker ∧
      couldRun w.shape request = true ∧ Placement.is_good w.shape (allFree w.shape) request hold.gets = true := by
  obtain ⟨l, hl, rfl, hk⟩ := h
  obtain ⟨w, hw, e, h1⟩ := ((after_good events).lines l hl).fits hold hk
  exact ⟨_, ⟨l, hl, first_mem l, rfl⟩, w, hw, e, h1⟩

theorem held_is_not_given (events : List Event) {action : Nat} {request : device_request} {hold : Hold}
    (h : (after (events ++ [.start])).holds action hold) (hw : (after (events ++ [.start])).waits action request)
    {later earlier : List Start} {s : Start} (hs : (after events).queue.start.2 = later ++ s :: earlier)
    (often : MAX_OVERTAKEN ≤ (earlier ++ (after events).starts).countP fun s => action < s.action && couldRun s.worker.shape request)
    (hlt : action < s.action) (e : s.worker.id = hold.worker) :
    ∀ d < s.worker.shape.n_devices.toNat, hold.gets[d]! ≠ 0 → s.gets[d]! = 0 := by
  obtain ⟨l, hl, rfl, hk⟩ := h
  obtain ⟨m, hm, ha, rfl⟩ := hw
  obtain rfl := apart_eq (after_good _) hl hm (first_mem l) ha
  exact (after_rounded events).clear l hl hold hk later s earlier hs often hlt e

/-! ## What is held becomes free -/

theorem busy_eq (hi : workers.Pairwise (·.id ≠ ·.id)) {w : Worker} (hw : w ∈ workers) {h : Hold} (e : w.id = h.worker) :
    h.busy workers = w.busy h.gets := by
  unfold Hold.busy
  cases hf : workers.find? (·.id == h.worker) with
  | none => exact absurd e (by simpa using List.find?_eq_none.mp hf w hw)
  | some v =>
    have h1 := List.find?_some hf
    rw [unique_id hi (List.mem_of_find?_eq_some hf) hw ((beq_iff_eq.mp h1).trans e.symm)]

theorem busy_says (events : List Event) {h : Hold} {w : Worker} (hw : w ∈ (after events).queue.workers) (e : w.id = h.worker) :
    h.busy (after events).queue.workers =
      (List.range w.shape.n_devices.toNat).countP fun (d : Nat) => h.gets[d]! != 0 && !w.free[d]! := by
  have hg := (after_good events).workers
  rw [busy_eq hg.ids hw e, Worker.busy]
  refine List.countP_congr fun d hd => ?_
  have h1 := free_iff w (d := d) (by rw [hg.size w hw]; exact List.mem_range.mp hd)
  cases h2 : w.holders[d]! <;> cases h3 : w.free[d]! <;> simp_all

theorem busy_started (hz : Sized workers) {s : Start} {h : Hold} (hh : ∃ w ∈ workers, w.id = h.worker) (hs : s.worker ∈ workers)
    (hn : s.worker.id = h.worker → ∀ d < s.worker.shape.n_devices.toNat, h.gets[d]! ≠ 0 → s.gets[d]! = 0) :
    h.busy (started workers s) = h.busy workers := by
  obtain ⟨w, hw, e⟩ := hh
  obtain ⟨e1, e2, -⟩ := started_same w s
  rw [busy_eq hz.ids hw e, busy_eq (hz.started s).ids (mem_started.mpr ⟨w, hw, rfl⟩) (e1.trans e), Worker.busy, Worker.busy, e2]
  refine List.countP_congr fun d hd => ?_
  have hd := List.mem_range.mp hd
  by_cases h1 : w.id = s.worker.id
  · obtain rfl := unique_id hz.ids hw hs h1
    by_cases h0 : h.gets[d]! = 0
    · simp [h0]
    · rw [if_pos rfl, take_holders _ _ _ _ (by rw [hz.size _ hw]; exact hd), hn e d hd h0]; simp
  · rw [if_neg h1]

theorem round_starts (freed : List Nat) (home : Nat → Option Nat) (stuck : List Line) (workers : List Worker)
    (now : List Start) (todo : List Line) :
    ∀ s ∈ now, s ∈ (round freed home stuck workers now todo).starts := by
  induction stuck, workers, now, todo using round.induct (freed := freed) (home := home) with
  | case1 => rw [round]; exact fun _ h => h
  | case2 stuck workers now l todo holds hf ih =>
    rw [round]
    simp only [show l.place home stuck workers = none from hf]
    exact ih
  | case3 stuck workers now l todo w gets hf s hn' ih =>
    rw [round]
    simp only [show l.place home stuck workers = some (w, gets) from hf]
    split
    case h_2 => simp_all
    exact fun t ht => ih t (.tail _ ht)
  | case4 stuck workers now l todo w gets hf s m hn' ih =>
    rw [round]
    simp only [show l.place home stuck workers = some (w, gets) from hf]
    split
    case h_1 => simp_all
    next m' hn2 =>
    obtain rfl : m = m' := Option.some.inj (hn'.symm.trans hn2)
    exact fun t ht => ih t (.tail _ ht)

/-- In the rest of a round, an older line keeps what it holds, and no more of that becomes busy. -/
theorem round_keeps (freed : List Nat) (home : Nat → Option Nat) (stuck : List Line) (workers : List Worker)
    (now : List Start) (todo : List Line)
    (hz : Sized workers) {b : Line} (hb : b ∈ stuck) {k : Hold} (hk : b.hold = some k) (hw : ∃ w ∈ workers, w.id = k.worker)
    (ht : ∀ t ∈ todo, ∀ a ∈ t.waiting, b.first < a) :
    let r := round freed home stuck workers now todo
    ∃ b' ∈ r.lines, b'.first = b.first ∧ b'.hold = some k ∧ k.busy r.workers = k.busy workers := by
  have there {workers : List Worker} (hw : ∃ w ∈ workers, w.id = k.worker) (s : Start) :
      ∃ w ∈ started workers s, w.id = k.worker := by
    obtain ⟨w, hw, e⟩ := hw
    exact ⟨_, mem_started.mpr ⟨w, hw, rfl⟩, (started_same w s).1.trans e⟩
  have same {workers : List Worker} {stuck : List Line} {l : Line} {w : Worker} {gets : Array UInt32} (hz : Sized workers)
      {b : Line} (hb : b ∈ stuck) (hk : b.hold = some k) (hw : ∃ w ∈ workers, w.id = k.worker) (hlt : b.first < l.first)
      (hf : l.place home stuck workers = some (w, gets)) :
      k.busy (started workers { action := l.first, request := l.request, claim := l.claim, worker := w, gets }) = k.busy workers := by
    obtain ⟨f1, -, f2, -⟩ := placed_some hf
    exact busy_started hz hw f1 fun e d hd h0 =>
      not_held (hz.size w f1) f2 (mem_holdsOf.mpr ⟨b, hb, hlt, hk⟩) e hd h0
  induction stuck, workers, now, todo using round.induct (freed := freed) (home := home) generalizing b with
  | case1 => rw [round]; exact ⟨b, hb, rfl, hk, rfl⟩
  | case2 stuck workers now l todo holds hf ih =>
    rw [round]
    simp only [show l.place home stuck workers = none from hf]
    exact ih hz (.tail _ hb) hk hw fun t h => ht t (.tail _ h)
  | case3 stuck workers now l todo w gets hf s hn' ih =>
    rw [round]
    simp only [show l.place home stuck workers = some (w, gets) from hf]
    split
    case h_2 => simp_all
    obtain ⟨older, hb'⟩ := overtake_of (started workers s) s hb
    obtain ⟨-, e1, -, -, -, e2⟩ := passed_same older b (started workers s) s
    obtain ⟨b', h1, h2, h3, h4⟩ := ih (hz.started s) hb' (e2 k hk) (there hw s)
      fun t h => by rw [e1]; exact ht t (.tail _ h)
    exact ⟨b', h1, h2.trans e1, h3, h4.trans (same hz hb hk hw (ht l (.head _) _ (first_mem l)) hf)⟩
  | case4 stuck workers now l todo w gets hf s m hn' ih =>
    rw [round]
    simp only [show l.place home stuck workers = some (w, gets) from hf]
    split
    case h_1 => simp_all
    next m' hn2 =>
    obtain rfl : m = m' := Option.some.inj (hn'.symm.trans hn2)
    obtain ⟨older, hb'⟩ := overtake_of (started workers s) s hb
    obtain ⟨-, e1, -, -, -, e2⟩ := passed_same older b (started workers s) s
    obtain ⟨b', h1, h2, h3, h4⟩ := ih (hz.started s) hb' (e2 k hk) (there hw s) fun t h => by
      rw [e1]
      rcases List.mem_cons.mp ((insert_perm m todo).mem_iff.mp h) with rfl | h
      · exact fun a ha => ht l (.head _) a (by rw [next_waiting hn']; exact .tail _ ha)
      · exact ht t (.tail _ h)
    exact ⟨b', h1, h2.trans e1, h3, h4.trans (same hz hb hk hw (ht l (.head _) _ (first_mem l)) hf)⟩

/-- Lines that no worker could run change nothing for those after them. -/
theorem round_skips (freed : List Nat) (home : Nat → Option Nat) {workers : List Worker} (hz : Sized workers)
    (now : List Start) (pre rest : List Line)
    {stuck : List Line} (hs : ∀ b ∈ stuck, b.hold = none) (hp : ∀ l ∈ pre, l.hold = none ∧ ∀ w ∈ workers, w.id ∉ l.able) :
    ∃ stuck', (∀ b ∈ stuck', b.hold = none) ∧
      round freed home stuck workers now (pre ++ rest) = round freed home stuck' workers now rest := by
  induction pre generalizing stuck with
  | nil => exact ⟨stuck, hs, rfl⟩
  | cons l pre ih =>
    obtain ⟨⟨h1, h2⟩, h3⟩ := List.forall_mem_cons.mp hp
    have hf : l.place home stuck workers = none := by
      cases hf : l.place home stuck workers with
      | none => rfl
      | some x =>
        obtain ⟨hw, ha, -⟩ := placed_some (w := x.1) (gets := x.2) hf
        exact absurd ha (h2 _ hw)
    have ha := (settled_right (takers_sub l stuck workers) hz.size (fun w hw h => absurd h (h2 w hw))
      (holdsOf stuck l.first) freed).1
    rw [List.cons_append, round]
    simp only [show l.place home stuck workers = none from hf]
    refine ih (List.forall_mem_cons.mpr ⟨?_, hs⟩) h3
    refine Option.eq_none_iff_forall_ne_some.mpr fun k hk => ?_
    rcases ha.able k hk with h | ⟨-, ⟨w, hw, h⟩, -⟩
    · exact h h1
    · exact h2 w (takers_sub l stuck workers w hw) h

theorem one_request {arrived : List (Nat × device_request)} (h : arrived.Pairwise (·.1 ≠ ·.1)) {p r : Nat × device_request}
    (hp : p ∈ arrived) (hr : r ∈ arrived) (e : p.1 = r.1) : p = r := by
  induction h with
  | nil => cases hp
  | cons h1 _ ih =>
    rcases List.mem_cons.mp hp with rfl | hp' <;> rcases List.mem_cons.mp hr with rfl | hr'
    · rfl
    · exact absurd e (h1 _ hr')
    · exact absurd e.symm (h1 _ hp')
    · exact ih hp' hr'

theorem oldest_waits_for_less (events : List Event) {action : Nat} {hold : Hold} (h : (after events).holds action hold)
    (oldest : ∀ older request, older < action → (after events).waits older request →
      ∀ w ∈ (after events).queue.workers, couldRun w.shape request = false) :
    (∃ s ∈ (after events).queue.start.2, s.action = action) ∨
    ∃ now, (after (events ++ [.start])).holds action now ∧ 0 < now.busy (after (events ++ [.start])).queue.workers ∧
      (now = hold ∧ now.busy (after (events ++ [.start])).queue.workers = hold.busy (after events).queue.workers ∨
        now.busy (after (events ++ [.start])).queue.workers < hold.busy (after events).queue.workers) := by
  have hg := after_good events
  have hg' := after_good (events ++ [.start])
  have hr := after_rounded events
  obtain ⟨hback, hsame, -⟩ := start_same (after events).queue
  have hq : (after (events ++ [.start])).queue = (after events).queue.start.1 := by rw [after_start]; rfl
  have harr : (after (events ++ [.start])).arrived = (after events).arrived := by rw [after_start]; rfl
  obtain ⟨l, hl, rfl, hk⟩ := h
  have hz := hg.workers.sized
  have hok := hg.lines l hl
  have hp := sort_perm (after events).queue.lines
  have hs := sort_sorted hg.apart
  have e : (after events).queue.start.2 = (round (after events).queue.freed (after events).queue.home [] (after events).queue.workers []
        ((after events).queue.lines.foldr insert [])).starts ∧
      (after events).queue.start.1.lines = (round (after events).queue.freed (after events).queue.home [] (after events).queue.workers []
        ((after events).queue.lines.foldr insert [])).lines.reverse ∧
      (after events).queue.start.1.workers = (round (after events).queue.freed (after events).queue.home []
        (after events).queue.workers [] ((after events).queue.lines.foldr insert [])).workers := ⟨rfl, rfl, rfl⟩
  have key : (∃ s ∈ (after events).queue.start.2, s.action = l.first) ∨ ∃ now,
      (∃ b ∈ (after events).queue.start.1.lines, b.first = l.first ∧ b.hold = some now) ∧
      (now = hold ∧ now.busy (after events).queue.start.1.workers = hold.busy (after events).queue.workers ∨
        now.busy (after events).queue.start.1.workers < hold.busy (after events).queue.workers) := by
    rw [e.1, e.2.1, e.2.2]
    generalize (after events).queue.lines.foldr insert [] = sorted at hp hs
    obtain ⟨pre, todo, rfl⟩ := List.append_of_mem (hp.mem_iff.mpr hl)
    obtain ⟨-, s1, s2⟩ := List.pairwise_append.mp hs
    replace s1 := (List.pairwise_cons.mp s1).1
    -- No worker could run those before it, and so they hold nothing.
    obtain ⟨stuck, h0, h1⟩ := round_skips (after events).queue.freed (after events).queue.home hz [] pre (l :: todo)
      (stuck := []) (fun _ h => nomatch h)
      fun p hm => by
        have hm' := hp.mem_iff.mp (List.mem_append_left _ hm)
        have h1 := oldest p.first p.request (s2 p hm l (.head _)) ⟨p, hm', first_mem p, rfl⟩
        refine ⟨Option.eq_none_iff_forall_ne_some.mpr fun k hk => ?_, fun w hw ha => ?_⟩
        · obtain ⟨w, hw, -, h2, -⟩ := (hg.lines p hm').fits k hk
          exact absurd h2 (by rw [h1 w hw]; exact Bool.false_ne_true)
        · exact absurd ((hg.lines p hm').could hz.ids w hw ha) (by rw [h1 w hw]; exact Bool.false_ne_true)
    simp only [h1]
    rw [round]
    cases hf : l.place (after events).queue.home stuck (after events).queue.workers with
    | some x =>
      obtain ⟨w, gets⟩ := x
      left
      simp only [show l.place (after events).queue.home stuck (after events).queue.workers = some (w, gets) from hf]
      split <;>
        exact ⟨{ action := l.first, request := l.request, claim := l.claim, worker := w, gets },
          round_starts _ _ _ _ _ _ _ (.head _), rfl⟩
    | none =>
      right
      simp only [show l.place (after events).queue.home stuck (after events).queue.workers = none from hf]
      obtain ⟨ha, hm⟩ := settled_right (takers_sub l stuck _) hz.size (hok.could hz.ids) (holdsOf stuck l.first)
        (after events).queue.freed
      obtain ⟨now, h1, h2⟩ := hm hold hk
      obtain ⟨-, e1, -⟩ := ha.eq
      obtain ⟨w, hw, h3, -⟩ := ha.fits hok.fits now h1
      obtain ⟨b, h4, h5, h6, h7⟩ := round_keeps (after events).queue.freed (after events).queue.home
        (l.settled (holdsOf stuck l.first) (after events).queue.freed (after events).queue.workers
          (l.takers stuck (after events).queue.workers) :: stuck)
        (after events).queue.workers [] todo hz (.head _) h1 ⟨w, hw, h3⟩ fun t ht a ha => by
          rw [e1]
          have ht' := hp.mem_iff.mp (List.mem_append_right _ (.tail _ ht))
          exact Nat.lt_of_lt_of_le (s1 t ht) (first_le (hg.lines t ht') ha)
      refine ⟨now, ⟨b, List.mem_reverse.mpr h4, h5.trans e1, h6⟩, ?_⟩
      rw [h7]
      exact h2.imp_left fun h => ⟨h, by rw [h]⟩
  rcases key with h | ⟨now, ⟨b, hb, h1, h2⟩, h3⟩
  · exact .inl h
  right
  rw [← hq] at hb h3
  have hb' := hg'.lines b hb
  obtain ⟨w, hw, h4, h5, h6⟩ := hb'.fits now h2
  refine ⟨now, ⟨b, hb, h1, h2⟩, Nat.pos_of_ne_zero fun h0 => ?_, h3⟩
  -- With none of it busy, it would have started: its worker is not closed to it.
  have hn := hr.stuck b hb w hw ((hb'.able _).mpr ⟨w, hw, rfl, h5⟩) (hg'.unshut b hb now h2 w hw h4)
  obtain ⟨gets, hgets⟩ := Option.isSome_iff_exists.mp h5
  obtain ⟨v1, v2⟩ := place_valid hgets
  have hsz := hg'.workers.size w hw
  rw [busy_eq hg'.workers.ids hw h4] at h0
  have hfree : Placement.is_good w.shape w.free b.request now.gets = true := ok_narrow h6 fun d hd h => by
    refine (free_iff w (by rw [hsz]; exact hd)).mpr ?_
    have := List.countP_eq_zero.mp h0 d (List.mem_range.mpr hd)
    simpa [h] using this
  obtain ⟨k, hk', -⟩ := takes_held hsz v1 v2 hn hfree
  obtain ⟨c, hc, h7, h9⟩ := mem_holdsOf.mp hk'
  -- What an older one holds is on a worker that could run it, and no worker could.
  have hc' := hg'.lines c hc
  obtain ⟨v, hv, -, h10, -⟩ := hc'.fits k h9
  rw [hq] at hc hv
  obtain ⟨m, hm, h8⟩ := hback c hc c.first (first_mem c)
  have h11 : (c.first, m.request) = (c.first, c.request) :=
    one_request hg.numbers ((hg.lines m hm).asked _ h8) (harr ▸ hc'.asked _ (first_mem c)) rfl
  have h12 := (Prod.mk.inj h11).2
  have h13 : (v.id, v.shape) ∈ (after events).queue.workers.map (fun w => (w.id, w.shape)) :=
    hsame ▸ List.mem_map_of_mem hv
  obtain ⟨u, hu, h14⟩ := List.mem_map.mp h13
  have h15 := oldest c.first m.request (by omega) ⟨m, hm, h8, rfl⟩ u hu
  rw [(Prod.mk.inj h14).2, h12, h10] at h15
  cases h15

theorem release_busy {w : Worker} (hw : w.holders.size = w.shape.n_devices.toNat) (a : Nat) (gets : Array UInt32) :
    (w.release a).busy gets ≤ w.busy gets ∧ ((∃ d < w.shape.n_devices.toNat, gets[d]! ≠ 0 ∧ w.holders[d]! = some a) →
      (w.release a).busy gets < w.busy gets) := by
  have h1 (d : Nat) (hd : d < w.shape.n_devices.toNat) := release_holders w a (d := d) (by rw [hw]; exact hd)
  have le : ∀ ds : List Nat, (∀ d ∈ ds, d < w.shape.n_devices.toNat) →
      ds.countP (fun d => gets[d]! != 0 && (w.release a).holders[d]!.isSome) ≤ ds.countP fun d => gets[d]! != 0 && w.holders[d]!.isSome :=
    fun ds hds => List.countP_mono_left fun d hd h => by
      rw [h1 d (hds d hd)] at h
      split at h
      · simp at h
      · exact h
  refine ⟨le _ fun d hd => List.mem_range.mp hd, fun ⟨d, hd, h0, ha⟩ => ?_⟩
  have key : ∀ ds : List Nat, (∀ d ∈ ds, d < w.shape.n_devices.toNat) → d ∈ ds →
      ds.countP (fun d => gets[d]! != 0 && (w.release a).holders[d]!.isSome) <
        ds.countP fun d => gets[d]! != 0 && w.holders[d]!.isSome := by
    intro ds
    induction ds with
    | nil => intro _ h; cases h
    | cons e ds ih =>
      intro hds hm
      have hds' := fun x hx => hds x (.tail _ hx)
      rw [List.countP_cons, List.countP_cons]
      rcases List.mem_cons.mp hm with rfl | hm
      · have := le ds hds'
        rw [h1 d hd, if_pos ha, ha]
        simp [h0]; omega
      · have h2 := ih hds' hm
        have h3 := le [e] fun x hx => by rw [List.mem_singleton.mp hx]; exact hds e (.head _)
        simp only [List.countP_cons, List.countP_nil] at h3
        omega
  exact key _ (fun d hd => List.mem_range.mp hd) (List.mem_range.mpr hd)

theorem holds_until (events : List Event) (e : Event) {action : Nat} {hold : Hold} (h : (after events).holds action hold)
    (h1 : e ≠ .start) (h2 : e ≠ .leave action) (h3 : e ≠ .lose hold.worker) :
    (after (events ++ [e])).holds action hold ∧
      hold.busy (after (events ++ [e])).queue.workers ≤ hold.busy (after events).queue.workers ∧
      ∀ r ∈ (after events).running, e = .leave r.action → r.worker.id = hold.worker →
        (∃ d < r.worker.shape.n_devices.toNat, r.gets[d]! ≠ 0 ∧ hold.gets[d]! ≠ 0) →
        hold.busy (after (events ++ [e])).queue.workers < hold.busy (after events).queue.workers := by
  have hg := after_good events
  have hg' := after_good (events ++ [e])
  have ha : after (events ++ [e]) = (after events).next e := by simp [after]
  rw [ha] at hg' ⊢
  obtain ⟨l, hl, rfl, hk⟩ := h
  obtain ⟨w, hw, hid, -⟩ := (hg.lines l hl).fits hold hk
  have hb := busy_eq hg.workers.ids hw hid
  cases e with
  | start => exact absurd rfl h1
  | arrive request key =>
    have hws : ((after events).queue.arrive request key).workers = (after events).queue.workers := by
      simp only [Queue.arrive]; split <;> rfl
    refine ⟨?_, Nat.le_of_eq (congrArg _ hws), fun _ _ h => nomatch h⟩
    simp only [History.holds, History.next, Queue.arrive]
    split
    · refine ⟨_, List.mem_map_of_mem hl, ?_, ?_⟩ <;> split <;> first | rfl | exact hk
    · exact ⟨l, List.mem_append_left _ hl, rfl, hk⟩
  | leave b =>
    have hne : l.first ≠ b := fun e => h2 (by rw [e])
    have hr := release_busy (hg.workers.size w hw) b hold.gets
    have hb' := busy_eq (w := w.release b) (h := hold) hg'.workers.ids (List.mem_map_of_mem hw) hid
    refine ⟨⟨{ l with rest := l.rest.filter (· != b), back := l.back.filter (· != b) }, ?_, rfl, hk⟩, ?_, ?_⟩
    · exact List.mem_filterMap.mpr ⟨l, hl, by simp [Line.without, hne]⟩
    · exact hb ▸ hb' ▸ hr.1
    · intro r hr1 he hrw ⟨d, hd, hd1, hd2⟩
      obtain rfl : b = r.action := by cases he; rfl
      obtain ⟨v, hv, e1, e2, e3⟩ := hg.workers.holds r hr1
      obtain rfl := unique_id hg.workers.ids hv hw (e1.trans (hrw.trans hid.symm))
      rw [← e2] at hd
      exact hb ▸ hb' ▸ hr.2 ⟨d, hd, hd2, e3 d hd hd1⟩
  | join shape =>
    have hb' := busy_eq (h := hold) hg'.workers.ids (List.mem_append_left _ hw) hid
    refine ⟨⟨_, List.mem_map_of_mem hl, ?_, ?_⟩, Nat.le_of_eq (hb'.trans hb.symm), fun _ _ h => nomatch h⟩ <;>
      split <;> first | rfl | exact hk
  | lose i =>
    have hne : hold.worker ≠ i := fun e => h3 (by rw [e])
    have hb' := busy_eq (h := hold) hg'.workers.ids (List.mem_filter.mpr ⟨hw, by simpa [hid] using hne⟩) hid
    refine ⟨⟨_, List.mem_map_of_mem hl, rfl, ?_⟩, Nat.le_of_eq (hb'.trans hb.symm), fun _ _ h => nomatch h⟩
    simp [hk, hne]

theorem free_iff_nobodys (events : List Event) {w : Worker} (hw : w ∈ (after events).queue.workers) {d : Nat}
    (hd : d < w.shape.n_devices.toNat) :
    w.free[d]! = true ↔ ¬∃ r ∈ (after events).running, r.worker.id = w.id ∧ r.gets[d]! ≠ 0 :=
  (after_good events).workers.free hw hd

theorem starts_know_what_is_free (events : List Event) {s : Start} {later earlier : List Start}
    (hs : (after events).queue.start.2 = later ++ s :: earlier) {d : Nat} (hd : d < s.worker.shape.n_devices.toNat) :
    s.worker.free[d]! = true ↔
      ¬∃ r ∈ earlier ++ (after events).running, r.worker.id = s.worker.id ∧ r.gets[d]! ≠ 0 :=
  ((after_good events).round.2.known later s earlier hs).1 d hd

/-- The tenants of the worker of a start, as it was then, run after the round, with a claim of their key. -/
theorem start_tenants (events : List Event) {s : Start} (hs : s ∈ (after events).queue.start.2) :
    ∀ t ∈ s.worker.tenants, ∃ r ∈ (after (events ++ [.start])).running,
      r.worker.id = s.worker.id ∧ r.action = t.1 ∧ r.claim = some t.2 := by
  intro t ht
  obtain ⟨later, earlier, e⟩ := List.append_of_mem hs
  obtain ⟨r, hr, h1⟩ := ((after_good events).round.2.known later s earlier e).2 t ht
  refine ⟨r, ?_, h1⟩
  rw [after_start]
  show r ∈ (after events).queue.start.2 ++ (after events).running
  rw [e]
  rcases List.mem_append.mp hr with hr | hr
  · exact List.mem_append_left _ (List.mem_append_right _ (.tail _ hr))
  · exact List.mem_append_right _ hr

/-- Two actions with a claim that run on one worker have a claim of one key. -/
theorem one_key (events : List Event) {r s : Start} (hr : r ∈ (after events).running) (hs : s ∈ (after events).running)
    (e : r.worker.id = s.worker.id) {k k' : Affinity.Key} (h1 : r.claim = some k) (h2 : s.claim = some k') : k = k' := by
  have hg := (after_good events).workers
  obtain ⟨w, hw, h3, -⟩ := hg.holds r hr
  exact hg.one w hw (r.action, k) ((hg.tenants w hw _).mpr ⟨r, hr, h3.symm, rfl, h1⟩)
    (s.action, k') ((hg.tenants w hw _).mpr ⟨s, hs, (h3.trans e).symm, rfl, h2⟩)

/-- No action with a claim starts on a worker that could run an older one which waits with a claim of another key. -/
theorem keys_take_turns (events : List Event) {s : Start} (hs : s ∈ (after events).queue.start.2) {key : Affinity.Key}
    (hk : s.claim = some key) {l : Line} (hl : l ∈ (after (events ++ [.start])).queue.lines) {action : Nat}
    (ha : action ∈ l.waiting) (hlt : action < s.action) {k : Affinity.Key} (hc : l.claim = some k) (hne : k ≠ key) :
    couldRun s.worker.shape l.request = false := by
  have hg := after_good (events ++ [.start])
  have hle := first_le (hg.lines l hl) ha
  have h1 := (after_rounded events).turns s hs key hk l hl (by omega) k hc hne
  refine Bool.eq_false_iff.mpr fun h2 => h1 (((hg.lines l hl).able _).mpr ?_)
  obtain ⟨-, hsame, -⟩ := start_same (after events).queue
  obtain ⟨h3, h4⟩ := (start_same (after events).queue).2.2 s hs
  have hq : (after (events ++ [.start])).queue = (after events).queue.start.1 := by rw [after_start]; rfl
  rw [← hsame, ← hq] at h4
  obtain ⟨w, hw, e⟩ := List.mem_map.mp h4
  exact ⟨w, hw, (Prod.mk.inj e).1, by rw [(Prod.mk.inj e).2]; exact h2⟩

theorem what_waits (events : List Event) {action : Nat} {request : device_request}
    (h : (after events).waits action request) : (action, request) ∈ (after events).arrived ∧
      action ∉ (after events).left ∧ ∀ s ∈ (after events).starts, s.action ≠ action := by
  have hl := left_do_not_wait events h
  obtain ⟨l, hm, ha, rfl⟩ := h
  exact ⟨((after_good events).lines l hm).asked action ha, hl, (after_good events).fresh l hm action ha⟩

/-! ## Which worker -/

theorem find_breaks_none {request : device_request} {able : List Nat} {holds : List Hold} {workers : List Worker}
    (one : request.n_parts = 1) {w : Worker} {gets : Array UInt32} (h : find request able holds none workers = some (w, gets))
    {v : Worker} (hv : v ∈ workers) (ha : v.id ∈ able) {other : Array UInt32}
    (does : Placement.is_good v.shape (v.open holds) request other = true)
    (without : Placement.breaks_no_group v.shape (v.open holds) other = true) (hs : shape_valid v.shape = true) :
    Placement.breaks_no_group w.shape (w.open holds) gets = true := by
  obtain ⟨-, -, h1⟩ := (find_some h).resolve_left (fun h => nomatch h)
  obtain ⟨hr, hw⟩ := place_valid h1
  obtain ⟨new, hp⟩ := Option.isSome_iff_exists.mp ((place_spec hs hr).2 ⟨other, does⟩)
  exact (leavesWhole_iff hw gets).mp
    (find_whole h hv ha hp ((leavesWhole_iff hs new).mpr (place_breaks_none hs hr one hp does without)))

/-- What an action holds is on no worker that is closed to it. -/
theorem held_is_open (events : List Event) {action : Nat} {hold : Hold} (h : (after events).holds action hold) {w : Worker}
    (hw : w ∈ (after events).queue.workers) (e : w.id = hold.worker) :
    ∀ l ∈ (after events).queue.lines, action ∈ l.waiting → w.closed (after events).queue.lines action l.claim = false := by
  obtain ⟨b, hb, rfl, hk⟩ := h
  intro l hl ha
  obtain rfl := apart_eq (after_good events) hl hb ha (first_mem b)
  exact (after_good events).unshut l hl hold hk w hw e

end Schedule
