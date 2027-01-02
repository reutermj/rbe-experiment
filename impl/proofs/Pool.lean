module

public import spec.claims.Pool.History
public import impl.proofs.Platform
public import impl.proofs.Schedule
public import impl.proofs.Schedule.Keys
public import Std.Data.TreeMap.Lemmas
import all impl.Schedule
import all spec.claims.Schedule.History
import all spec.claims.Progress.Rules

/-! Proof that the actions and workers of a platform keep `Good`, whatever steps are taken. -/

open CStyle.Ext.Api

public section

/-! ## The queue, by its history alone -/

namespace Schedule

theorem after_next (events : List Event) (e : Event) : after (events ++ [e]) = (after events).next e := by simp [after]

/-- What waits came, and has neither started nor left. -/
theorem waits_iff (events : List Event) (n : Nat) : (∃ r, (after events).waits n r) ↔
    (∃ r, (n, r) ∈ (after events).arrived) ∧ (∀ s ∈ (after events).starts, s.action ≠ n) ∧ n ∉ (after events).left := by
  constructor
  · rintro ⟨r, h⟩
    obtain ⟨h1, h2, h3⟩ := what_waits events h
    exact ⟨⟨r, h1⟩, h3, h2⟩
  · rintro ⟨⟨r, h1⟩, h2, h3⟩
    rcases nothing_forgotten events _ h1 with h | ⟨s, hs, e⟩ | h
    · exact ⟨r, h⟩
    · exact absurd e (h2 s hs)
    · exact absurd h h3

theorem arrived_before (events : List Event) : ∀ p ∈ (after events).arrived, p.1 < (after events).queue.nextAction :=
  (after_good events).actions

theorem started_before (events : List Event) : ∀ s ∈ (after events).starts, s.action < (after events).queue.nextAction :=
  fun s hs => arrived_before events _ ((after_good events).does s hs).1

/-- What started did so on a worker that had joined. -/
theorem started_here (events : List Event) :
    ∀ s ∈ (after events).starts, s.worker.id < (after events).queue.nextWorker := by
  have go : ∀ (l : List Event) (before : List Event),
      (∀ s ∈ (after before).starts, s.worker.id < (after before).queue.nextWorker) →
      ∀ s ∈ (after (before ++ l)).starts, s.worker.id < (after (before ++ l)).queue.nextWorker := by
    intro l
    induction l with
    | nil => intro b h; simpa using h
    | cons e l ih =>
      intro b h
      have := ih (b ++ [e]) (by
        rw [after_next]
        cases e with
        | arrive r key =>
          have : (((after b).next (.arrive r key)).queue).nextWorker = (after b).queue.nextWorker := by
            simp only [History.next, Queue.arrive]; split <;> rfl
          rw [this]; exact h
        | leave a => exact h
        | join shape => exact fun s hs => Nat.lt_succ_of_lt (h s hs)
        | lose k => exact h
        | start =>
          intro s hs
          rcases List.mem_append.mp hs with hs | hs
          · exact (after_tied b).joined _ (starts_are_there b s hs).2.1
          · exact h s hs)
      simpa using this
  simpa using go events [] (fun _ h => nomatch h)

theorem left_before (events : List Event) : ∀ a ∈ (after events).left, a < (after events).queue.nextAction :=
  (after_tied events).left

theorem ran (events : List Event) : ∀ r ∈ (after events).running, r ∈ (after events).starts := (after_good events).ran

/-- The number of a worker that is there. -/
def History.here (h : History) (k : Nat) : Prop := ∃ w ∈ h.queue.workers, w.id = k

theorem running_here (events : List Event) : ∀ r ∈ (after events).running, (after events).here r.worker.id := fun r hr =>
  let ⟨w, hw, e, _⟩ := (after_good events).workers.holds r hr; ⟨w, hw, e⟩

theorem here_before (events : List Event) {k : Nat} (h : (after events).here k) : k < (after events).queue.nextWorker := by
  obtain ⟨w, hw, rfl⟩ := h; exact (after_good events).ids w hw

theorem here_start (h : History) (k : Nat) : (h.next .start).here k ↔ h.here k := by
  have := congrArg (fun l => k ∈ l.map Prod.fst) (start_same h.queue).2.1
  simp only [List.map_map, List.mem_map, Function.comp, eq_iff_iff] at this
  exact this

theorem here_leave (h : History) (a k : Nat) : (h.next (.leave a)).here k ↔ h.here k := by
  simp only [History.here, History.next, Queue.leave, List.mem_map]
  constructor
  · rintro ⟨_, ⟨w, hw, rfl⟩, e⟩; exact ⟨w, hw, e⟩
  · rintro ⟨w, hw, e⟩; exact ⟨_, ⟨w, hw, rfl⟩, e⟩

theorem here_arrive (h : History) (r : device_request) (key : Option Affinity.Said) (k : Nat) :
    (h.next (.arrive r key)).here k ↔ h.here k := by
  have : (h.queue.arrive r key).workers = h.queue.workers := by simp only [Queue.arrive]; split <;> rfl
  simp only [History.here, History.next, this]

theorem here_join (h : History) (shape : worker_shape) (k : Nat) :
    (h.next (.join shape)).here k ↔ h.here k ∨ k = h.queue.nextWorker := by
  simp only [History.here, History.next, Queue.join, List.mem_append, List.mem_singleton]
  constructor
  · rintro ⟨w, hw | rfl, e⟩
    · exact .inl ⟨w, hw, e⟩
    · exact .inr e.symm
  · rintro (⟨w, hw, e⟩ | rfl)
    · exact ⟨w, .inl hw, e⟩
    · exact ⟨_, .inr rfl, rfl⟩

theorem here_lose (h : History) (l k : Nat) : (h.next (.lose l)).here k ↔ h.here k ∧ k ≠ l := by
  simp only [History.here, History.next, Queue.lose, List.mem_filter, bne_iff_ne]
  constructor
  · rintro ⟨w, ⟨hw, h1⟩, rfl⟩; exact ⟨⟨w, hw, rfl⟩, h1⟩
  · rintro ⟨⟨w, hw, rfl⟩, h1⟩; exact ⟨w, ⟨hw, h1⟩, rfl⟩

theorem leave_same (q : Queue) (a : Nat) :
    (q.leave a).workers.map (fun w => (w.id, w.shape)) = q.workers.map (fun w => (w.id, w.shape)) := by
  simp only [Queue.leave, List.map_map]; rfl

/-! What waits after each event. -/

theorem waits_start (events : List Event) (n : Nat) : (∃ r, (after events).waits n r) ↔
    (∃ r, ((after events).next .start).waits n r) ∨ ∃ s ∈ (after events).queue.start.2, s.action = n := by
  have h1 := waits_iff events n
  have h2 := waits_iff (events ++ [.start]) n
  have h3 := starts_are_there events
  rw [after_next] at h2
  rw [h2]
  simp only [History.next, List.mem_append]
  constructor
  · intro h
    obtain ⟨a, b, c⟩ := h1.mp h
    by_cases hs : ∃ s ∈ (after events).queue.start.2, s.action = n
    · exact .inr hs
    · exact .inl ⟨a, fun s hm e => hm.elim (fun hm => hs ⟨s, hm, e⟩) fun hm => b s hm e, c⟩
  · rintro (⟨a, b, c⟩ | ⟨s, hs, rfl⟩)
    · exact h1.mpr ⟨a, fun s hs => b s (.inr hs), c⟩
    · exact (h3 s hs).1

theorem waits_arrive (events : List Event) (r : device_request) (key : Option Affinity.Said) (n : Nat) :
    (∃ q, ((after events).next (.arrive r key)).waits n q) ↔
      (∃ q, (after events).waits n q) ∨ n = (after events).queue.nextAction := by
  have h2 := waits_iff (events ++ [.arrive r key]) n
  rw [after_next] at h2
  rw [h2, waits_iff events n]
  simp only [History.next, List.mem_cons, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨q, h | h⟩, h1⟩
    · exact .inr h.1
    · exact .inl ⟨⟨q, h⟩, h1⟩
  · rintro (⟨⟨q, h⟩, h1⟩ | rfl)
    · exact ⟨⟨q, .inr h⟩, h1⟩
    · exact ⟨⟨r, .inl ⟨rfl, rfl⟩⟩, fun s hs => Nat.ne_of_lt (started_before events s hs),
        fun h => Nat.lt_irrefl _ (left_before events _ h)⟩

theorem waits_leave (events : List Event) (a n : Nat) :
    (∃ q, ((after events).next (.leave a)).waits n q) ↔ (∃ q, (after events).waits n q) ∧ n ≠ a := by
  have h2 := waits_iff (events ++ [.leave a]) n
  rw [after_next] at h2
  rw [h2, waits_iff events n]
  simp only [History.next]
  constructor
  · rintro ⟨⟨q, h⟩, h1, h3⟩
    have : (after events).arrived.any (·.1 == n) = true := List.any_eq_true.mpr ⟨_, h, by simp⟩
    refine ⟨⟨⟨q, h⟩, h1, fun hm => h3 (by split <;> simp [hm])⟩, ?_⟩
    rintro rfl
    exact h3 (by simp [this])
  · rintro ⟨⟨h, h1, h3⟩, h4⟩
    exact ⟨h, h1, by split <;> simp [h3, h4]⟩

theorem waits_join (events : List Event) (shape : worker_shape) (n : Nat) :
    (∃ q, ((after events).next (.join shape)).waits n q) ↔ ∃ q, (after events).waits n q := by
  have h2 := waits_iff (events ++ [.join shape]) n
  rw [after_next] at h2
  exact h2.trans (waits_iff events n).symm

theorem waits_lose (events : List Event) (k n : Nat) :
    (∃ q, ((after events).next (.lose k)).waits n q) ↔ ∃ q, (after events).waits n q := by
  have h2 := waits_iff (events ++ [.lose k]) n
  rw [after_next] at h2
  exact h2.trans (waits_iff events n).symm

end Schedule

namespace Pool.Steps

open Schedule (Start History)

theorem same_of_first {α : Type} {l : List (Nat × α)} (h : l.Pairwise (·.1 ≠ ·.1)) {b c : Nat × α} (hb : b ∈ l)
    (hc : c ∈ l) (he : b.1 = c.1) : b = c := by
  induction h with
  | nil => cases hb
  | cons h1 _ ih =>
    rcases List.mem_cons.mp hb with rfl | hb' <;> rcases List.mem_cons.mp hc with rfl | hc'
    · rfl
    · exact absurd he (h1 _ hc')
    · exact absurd he.symm (h1 _ hb')
    · exact ih hb' hc'

variable {J W : Type}

/-! ## What is so between the parts of steps -/

/-- What came of the steps so far, and of the queue. -/
structure Past (J : Type) where
  h : History := {}
  /-- What had happened to the queue before the step. -/
  base : List Schedule.Event := []
  /-- The jobs that were answered before this step. -/
  before : List Nat := []
  arrived : List (Nat × J × Platform.Wanted) := []
  failed : List Nat := []
  left : List Nat := []
  joined : List (Nat × List Platform.Item) := []
  lost : List ByteArray := []
  /-- The answers that the step may give for reasons of its own. -/
  why : Nat × J × Execution.Performed → Prop := fun _ => False

/-- The jobs that a step has answered so far. -/
def State.answers (s : State J W) : List Nat := (s.out.filterMap Effect.answered).map (·.1)

/-- What is so while a step is taken. `todo` has what starts and is not given to its worker yet, and `loose` the jobs that are nowhere.
After a step there are none of either. -/
structure Good (s : State J W) (g : Past J) (todo : List Start) (loose : List Nat) : Prop where
  past : ∃ events, g.h = Schedule.after events
  grows : ∃ more, g.h = Schedule.after (g.base ++ more)
  queue : s.queue = g.h.queue
  known : ∀ id, id < s.nextJob ↔ (∃ j : Job J, s.jobs[id]? = some j) ∨ id ∈ s.answers ++ g.before
  once : (s.answers ++ g.before).Nodup
  still : ∀ (id : Nat) (j : Job J), s.jobs[id]? = some j → id ∉ s.answers ++ g.before ∧ (id, j.to, j.wanted) ∈ g.arrived ∧
    j.lost = g.failed.count id
  told : ∀ e ∈ s.out.filterMap Effect.answered, ∃ wanted, (e.1, e.2.1, wanted) ∈ g.arrived
  few : ∀ id, g.failed.count id ≤ MAX_LOST_WORKERS.toNat
  fewer : ∀ (id : Nat) (j : Job J), s.jobs[id]? = some j → id ∉ loose → j.lost < MAX_LOST_WORKERS.toNat
  wanted : ∀ (id : Nat) (j : Job J), s.jobs[id]? = some j → j.number ≠ none → j.unwanted = false
  left : ∀ id ∈ g.left, id < s.nextJob ∧ ∀ j : Job J, s.jobs[id]? = some j → j.unwanted = true
  waits : ∀ n id, s.waiting[n]? = some id ↔ ∃ j : Job J, s.jobs[id]? = some j ∧ j.number = some n
  inQueue : ∀ n, (∃ id, s.waiting[n]? = some id) ↔ (∃ r, g.h.waits n r) ∨ ∃ t ∈ todo, t.action = n
  works : ∀ k p w, s.Has k p w → ∃ j : Job J, s.jobs[w.job]? = some j ∧ j.number = none
  apart : ∀ k k' p q v w, s.Has k p v → s.Has k' q w → v.job = w.job ∨ v.start.action = w.start.action →
    k = k' ∧ p = q ∧ v = w
  inboxes : ∀ (k : Nat) (m : Member W), s.members[k]? = some m → (m.inbox.map (·.job)).Nodup
  placed : ∀ (id : Nat) (j : Job J), s.jobs[id]? = some j → j.number = none → id ∈ loose ∨ ∃ k p w, s.Has k p w ∧ w.job = id
  nowhere : ∀ id ∈ loose, (∃ j : Job J, s.jobs[id]? = some j ∧ j.number = none) ∧ ∀ k p w, s.Has k p w → w.job ≠ id
  looseOnce : loose.Nodup
  started : ∀ k p w, s.Has k p w → w.start ∈ g.h.starts ∧ w.start.worker.id = k
  running : ∀ k p w, s.Has k p w → (∃ m, s.members[k]? = some m) → w.start ∈ g.h.running
  taken : ∀ r ∈ g.h.running, r ∈ todo ∨ ∃ k p w, s.Has k p w ∧ w.start = r
  todoRuns : ∀ t ∈ todo, t ∈ g.h.running ∧ ∀ k p w, s.Has k p w → w.start.action ≠ t.action
  todoOnce : todo.Pairwise (·.action ≠ ·.action)
  members : ∀ k, (∃ m, s.members[k]? = some m) ↔ g.h.here k
  busy : ∀ (k : Nat) (m : Member W), s.members[k]? = some m → m.idle ≠ [] → m.inbox = []
  idleOnce : ∀ (k : Nat) (m : Member W), s.members[k]? = some m → (m.idle.map (·.1)).Nodup
  idle : ∀ (k : Nat) (m : Member W), s.members[k]? = some m → 
    ∀ i ∈ m.idle, ∃ l : Line, s.lines[i.1]? = some l ∧ l.worker = k ∧ l.work = none
  lines : ∀ (n : Nat) (l : Line), s.lines[n]? = some l → n < s.nextLine
  memberNames : ∀ (k : Nat) (m : Member W), s.members[k]? = some m →
    ∃ items, (k, items) ∈ g.joined ∧ m.devices = Platform.deviceNames items
  lineNames : ∀ (n : Nat) (l : Line), s.lines[n]? = some l →
    ∃ items, (l.worker, items) ∈ g.joined ∧ l.devices = Platform.deviceNames items
  joinedOnce : g.joined.Pairwise (·.1 ≠ ·.1)
  joinedBefore : ∀ p ∈ g.joined, p.1 < g.h.queue.nextWorker
  failedBefore : ∀ id ∈ g.failed, id < s.nextJob
  arrivedBefore : ∀ p ∈ g.arrived, p.1 < s.nextJob
  arrivedOnce : g.arrived.Pairwise (·.1 ≠ ·.1)
  names : s.names.Good
  asks : ∀ (id : Nat) (j : Job J), s.jobs[id]? = some j → j.wanted.asked.request s.names = .ok (j.request, s.names)
  shapes : ∀ p ∈ s.queue.workers.map (fun w => (w.id, w.shape)),
    ∃ items, (p.1, items) ∈ g.joined ∧ Platform.shapeOf items s.names = .ok (p.2, s.names)
  entry : ∀ (id : Nat) (j : Job J), s.jobs[id]? = some j → ∀ n, j.number = some n → (n, j.request) ∈ g.h.arrived
  keyed : ∀ (id : Nat) (j : Job J), s.jobs[id]? = some j → ∀ n, j.number = some n →
    ∀ k, ((n, k) ∈ g.h.keyed ↔ keyOf j.wanted = some k) ∧ ((n, k) ∈ g.h.claimed ↔ Affinity.claimOf j.wanted.said = some k)
  workEntry : ∀ k p w, s.Has k p w → ∀ j : Job J, s.jobs[w.job]? = some j → w.start.request = j.request ∧
    ∀ k, ((w.start.action, k) ∈ g.h.keyed ↔ keyOf j.wanted = some k) ∧
      ((w.start.action, k) ∈ g.h.claimed ↔ Affinity.claimOf j.wanted.said = some k)
  leftOnly : ∀ (id : Nat) (j : Job J), s.jobs[id]? = some j → j.unwanted = true → id ∈ g.left
  reason : ∀ e ∈ s.out.filterMap Effect.answered, (e.2.2 = abandoned ∧ e.1 ∈ g.left) ∨
    (g.failed.count e.1 = MAX_LOST_WORKERS.toNat ∧ e.2.2 = tooManyLost MAX_LOST_WORKERS.toNat) ∨ g.why e
  tokens : ∀ (k k' : Nat) (m m' : Member W), s.members[k]? = some m → s.members[k']? = some m' → m.token = m'.token → k = k'
  gone : s.gone = g.lost.take maxGone
  wentNames : ∀ x ∈ s.went, ∃ (k : Nat) (items : List Platform.Item), (k, items) ∈ g.joined ∧
    Platform.shapeOf items s.names = .ok (x.1, s.names)
  fresh : ∀ (k : Nat) (m : Member W), s.members[k]? = some m → m.token ∉ s.gone

theorem grown {h : History} {base : List Schedule.Event} (hg : ∃ more, h = Schedule.after (base ++ more))
    (e : Schedule.Event) : ∃ more, h.next e = Schedule.after (base ++ more) :=
  let ⟨more, hm⟩ := hg; ⟨more ++ [e], by rw [← List.append_assoc, Schedule.after_next, ← hm]⟩

variable {s : State J W} {g : Past J} {todo : List Start} {loose : List Nat}

/-! ## Parts of steps -/

/-- What starts is to be given to its worker. -/
theorem Good.begin (h : Good s g [] loose) :
    Good { s with queue := s.queue.start.1 } { g with h := g.h.next .start } s.queue.start.2.reverse loose := by
  obtain ⟨events, e⟩ := h.past
  have hq := h.queue
  have hw := Schedule.waits_start events
  have hs := Schedule.starts_are_there events
  have ho : (g.h.queue.start.2 ++ g.h.starts).Pairwise (·.action ≠ ·.action) := by
    have := Schedule.starts_once (events ++ [.start])
    rwa [Schedule.after_next, ← e] at this
  rw [← e, ← hq] at hw hs
  rw [← hq] at ho
  have hh (k) := Schedule.here_start g.h k
  obtain ⟨o1, o2, o3⟩ := List.pairwise_append.mp ho
  exact { h with
    past := ⟨events ++ [.start], by rw [Schedule.after_next, e]⟩
    grows := grown h.grows (.start)
    queue := by simp only [History.next, hq]
    inQueue := fun n => by
      rw [h.inQueue n, hw n]; simp
    started := fun k p w hp => ⟨List.mem_append_right _ (h.started k p w hp).1, (h.started k p w hp).2⟩
    running := fun k p w hp hm => List.mem_append_right _ (h.running k p w hp hm)
    taken := fun r hr => by
      rcases List.mem_append.mp hr with hr | hr
      · exact .inl (List.mem_reverse.mpr (hq ▸ hr))
      · exact .inr ((h.taken r hr).resolve_left (by simp))
    todoRuns := fun t ht => by
      have ht := List.mem_reverse.mp ht
      exact ⟨List.mem_append_left _ (hq ▸ ht), fun k p w hp => (o3 t ht _ (h.started k p w hp).1).symm⟩
    todoOnce := List.pairwise_reverse.mpr (o1.imp Ne.symm)
    members := fun k => (h.members k).trans (hh k).symm
    shapes := by rw [(Schedule.start_same s.queue).2.1]; exact h.shapes }

theorem Good.start_running (h : Good s g todo loose) {r : Start} (hr : r ∈ g.h.running) :
    ∃ m, s.members[r.worker.id]? = some m := by
  obtain ⟨events, e⟩ := h.past
  exact (h.members _).mpr (e ▸ Schedule.running_here events r (e ▸ hr))

theorem Good.start_started (h : Good s g todo loose) {r : Start} (hr : r ∈ g.h.running) : r ∈ g.h.starts := by
  obtain ⟨events, e⟩ := h.past
  exact e ▸ Schedule.ran events r (e ▸ hr)

/-- Which actions came with which keys once another one comes, and which said `exclusive`. -/
theorem arrive_keyed (h : History) (request : device_request) (wanted : Platform.Wanted) (n : Nat) (k : Affinity.Key) :
    (n, k) ∈ (h.next (.arrive request wanted.said)).keyed ↔ (n, k) ∈ h.keyed ∨ n = h.queue.nextAction ∧ keyOf wanted = some k := by
  simp only [History.next, keyOf]
  cases wanted.said with
  | none => simp
  | some k0 => simp [eq_comm, or_comm]

theorem arrive_claimed (h : History) (request : device_request) (wanted : Platform.Wanted) (n : Nat) (k : Affinity.Key) :
    (n, k) ∈ (h.next (.arrive request wanted.said)).claimed ↔
      (n, k) ∈ h.claimed ∨ n = h.queue.nextAction ∧ Affinity.claimOf wanted.said = some k := by
  simp only [History.next]
  split
  · next heq => simp [heq, Affinity.claimOf, eq_comm, or_comm]
  · next hk =>
    have : Affinity.claimOf wanted.said = none := by
      unfold Affinity.claimOf; split
      · next heq => exact absurd heq (hk _)
      · rfl
    simp [this]

/-- One start is given to its worker. -/
theorem Good.give {t : Start} (h : Good s g (t :: todo) loose) : Good (s.give t) g todo loose := by
  obtain ⟨hr, hn⟩ := h.todoRuns t (.head _)
  obtain ⟨m, hm⟩ := h.start_running hr
  have hst := h.start_started hr
  obtain ⟨id, hid⟩ := (h.inQueue t.action).mpr (.inr ⟨t, .head _, rfl⟩)
  obtain ⟨j, hj, hjn⟩ := (h.waits _ _).mp hid
  have hnew : ∀ k p w, s.Has k p w → w.job ≠ id := fun k p w hp e => by
    obtain ⟨j', h1, h2⟩ := h.works k p w hp
    grind
  obtain ⟨t1, t2⟩ := List.pairwise_cons.mp h.todoOnce
  have hjob (i : Nat) (x : Job J) : (s.jobs.modify id ({ · with number := none }))[i]? = some x ↔
      (i ≠ id ∧ s.jobs[i]? = some x) ∨ i = id ∧ x = { j with number := none } := by grind
  -- What is new of the state, however the worker gets it.
  have key (s' : State J W) (p' : Place) (h1 : s'.jobs = s.jobs.modify id ({ · with number := none }))
      (h2 : s'.waiting = s.waiting.erase t.action) (h3 : s'.queue = s.queue) (h4 : s'.nextJob = s.nextJob)
      (h5 : s'.nextLine = s.nextLine) (h10 : s'.names = s.names) (h11 : s'.gone = s.gone) (h13 : s'.went = s.went)
      (h12 : ∀ (k : Nat) (m : Member W), s'.members[k]? = some m → ∃ n, s.members[k]? = some n ∧ n.token = m.token)
      (h6 : s'.out.filterMap Effect.answered = s.out.filterMap Effect.answered)
      (h7 : ∀ k : Nat, (∃ m, s'.members[k]? = some m) ↔ ∃ m, s.members[k]? = some m)
      (has : ∀ k p w, s'.Has k p w ↔ s.Has k p w ∨ k = t.worker.id ∧ p = p' ∧ w = ⟨id, t⟩)
      (hp' : ∀ k w, ¬ s.Has k p' w ∨ p' = .inbox)
      (h8 : ∀ (k : Nat) (m : Member W), s'.members[k]? = some m → (m.inbox.map (·.job)).Nodup ∧
        (m.idle ≠ [] → m.inbox = []) ∧ (m.idle.map (·.1)).Nodup ∧
        (∀ i ∈ m.idle, ∃ l : Line, s'.lines[i.1]? = some l ∧ l.worker = k ∧ l.work = none) ∧
        ∃ items, (k, items) ∈ g.joined ∧ m.devices = Platform.deviceNames items)
      (h9 : ∀ (n : Nat) (l : Line), s'.lines[n]? = some l → n < s.nextLine ∧
        ∃ items, (l.worker, items) ∈ g.joined ∧ l.devices = Platform.deviceNames items) :
      Good s' g todo loose := by
    have ha : s'.answers = s.answers := by simp only [State.answers, h6]
    exact {
      past := h.past, grows := h.grows, queue := h3 ▸ h.queue
      known := fun i => by
        have := h.known i
        rw [h4, ha, this, h1]; simp only [hjob]; grind
      once := ha ▸ h.once
      still := fun i x hx => by
        rw [h1, hjob] at hx; rw [ha]
        rcases hx with ⟨-, hx⟩ | ⟨rfl, rfl⟩
        · exact h.still i x hx
        · exact h.still i j hj
      told := h6 ▸ h.told, few := h.few
      fewer := fun i x hx hl => by
        rw [h1, hjob] at hx
        rcases hx with ⟨-, hx⟩ | ⟨rfl, rfl⟩
        · exact h.fewer i x hx hl
        · exact h.fewer i j hj hl
      wanted := fun i x hx hn => by
        rw [h1, hjob] at hx
        rcases hx with ⟨-, hx⟩ | ⟨rfl, rfl⟩
        · exact h.wanted i x hx hn
        · exact absurd rfl hn
      left := fun i hi => by
        refine ⟨h4 ▸ (h.left i hi).1, fun x hx => ?_⟩
        rw [h1, hjob] at hx
        rcases hx with ⟨-, hx⟩ | ⟨rfl, rfl⟩
        · exact (h.left i hi).2 x hx
        · exact (h.left i hi).2 j hj
      waits := fun n i => by
        have a := h.waits n i; have b := h.waits t.action i; have c := h.waits n id
        rw [h1, h2]; simp only [hjob]; grind
      inQueue := fun n => by
        have a := h.inQueue n
        have b : ¬ ∃ r, g.h.waits t.action r := by
          obtain ⟨events, e⟩ := h.past
          rw [e, Schedule.waits_iff]
          exact fun hw => hw.2.1 t (e ▸ hst) rfl
        rw [h2]; grind
      works := fun k p w hp => by
        rw [h1]; simp only [hjob]
        rcases (has k p w).mp hp with hp | ⟨rfl, rfl, rfl⟩
        · obtain ⟨x, hx, hxn⟩ := h.works k p w hp
          exact ⟨x, .inl ⟨hnew k p w hp, hx⟩, hxn⟩
        · exact ⟨_, .inr ⟨rfl, rfl⟩, rfl⟩
      apart := fun k k' p q v w hv hw he => by
        rcases (has _ _ _).mp hv with hv | ⟨rfl, rfl, rfl⟩ <;> rcases (has _ _ _).mp hw with hw | ⟨rfl, rfl, rfl⟩
        · exact h.apart _ _ _ _ _ _ hv hw he
        · exact absurd he (not_or.mpr ⟨hnew _ _ _ hv, hn _ _ _ hv⟩)
        · exact absurd he (not_or.mpr ⟨(hnew _ _ _ hw).symm, (hn _ _ _ hw).symm⟩)
        · exact ⟨rfl, rfl, rfl⟩
      inboxes := fun k m hm => (h8 k m hm).1
      placed := fun i x hx hxn => by
        rw [h1, hjob] at hx
        rcases hx with ⟨-, hx⟩ | ⟨rfl, rfl⟩
        · exact (h.placed i x hx hxn).imp_right fun ⟨k, p, w, hp, e⟩ => ⟨k, p, w, (has _ _ _).mpr (.inl hp), e⟩
        · exact .inr ⟨_, _, _, (has _ _ _).mpr (.inr ⟨rfl, rfl, rfl⟩), rfl⟩
      nowhere := fun i hi => by
        obtain ⟨⟨x, hx, hxn⟩, hp⟩ := h.nowhere i hi
        have hne : i ≠ id := by rintro rfl; grind
        refine ⟨⟨x, by rw [h1, hjob]; exact .inl ⟨hne, hx⟩, hxn⟩, fun k p w hw => ?_⟩
        rcases (has _ _ _).mp hw with hw | ⟨rfl, rfl, rfl⟩
        · exact hp k p w hw
        · exact hne.symm
      looseOnce := h.looseOnce
      started := fun k p w hw => by
        rcases (has _ _ _).mp hw with hw | ⟨rfl, rfl, rfl⟩
        · exact h.started k p w hw
        · exact ⟨hst, rfl⟩
      running := fun k p w hw hm => by
        rcases (has _ _ _).mp hw with hw | ⟨rfl, rfl, rfl⟩
        · exact h.running k p w hw ((h7 k).mp hm)
        · exact hr
      taken := fun r hr => by
        rcases h.taken r hr with hr | ⟨k, p, w, hp, e⟩
        · rcases List.mem_cons.mp hr with rfl | hr
          · exact .inr ⟨_, _, _, (has _ _ _).mpr (.inr ⟨rfl, rfl, rfl⟩), rfl⟩
          · exact .inl hr
        · exact .inr ⟨k, p, w, (has _ _ _).mpr (.inl hp), e⟩
      todoRuns := fun r hr => by
        refine ⟨(h.todoRuns r (.tail _ hr)).1, fun k p w hw => ?_⟩
        rcases (has _ _ _).mp hw with hw | ⟨rfl, rfl, rfl⟩
        · exact (h.todoRuns r (.tail _ hr)).2 k p w hw
        · exact t1 r hr
      todoOnce := t2
      members := fun k => (h7 k).trans (h.members k)
      busy := fun k m hm => (h8 k m hm).2.1
      idleOnce := fun k m hm => (h8 k m hm).2.2.1
      idle := fun k m hm => (h8 k m hm).2.2.2.1
      memberNames := fun k m hm => (h8 k m hm).2.2.2.2
      lines := fun n l hl => h5 ▸ (h9 n l hl).1
      lineNames := fun n l hl => (h9 n l hl).2
      joinedOnce := h.joinedOnce, joinedBefore := h.joinedBefore
      failedBefore := h4 ▸ h.failedBefore, arrivedBefore := h4 ▸ h.arrivedBefore, arrivedOnce := h.arrivedOnce
      names := h10 ▸ h.names
      asks := fun i x hx => by
        rw [h1, hjob] at hx; rw [h10]
        rcases hx with ⟨-, hx⟩ | ⟨rfl, rfl⟩
        · exact h.asks i x hx
        · exact h.asks i j hj
      shapes := by rw [h3, h10]; exact h.shapes
      entry := fun i x hx n hn => by
        rw [h1, hjob] at hx
        rcases hx with ⟨-, hx⟩ | ⟨rfl, rfl⟩
        · exact h.entry i x hx n hn
        · cases hn
      keyed := fun i x hx n hn => by
        rw [h1, hjob] at hx
        rcases hx with ⟨-, hx⟩ | ⟨rfl, rfl⟩
        · exact h.keyed i x hx n hn
        · cases hn
      workEntry := fun k p w hw x hx => by
        rw [h1, hjob] at hx
        rcases (has _ _ _).mp hw with hw | ⟨rfl, rfl, rfl⟩ <;> rcases hx with ⟨hne, hx⟩ | ⟨e, rfl⟩
        · exact h.workEntry k p w hw x hx
        · exact absurd e (hnew k p w hw)
        · exact absurd rfl hne
        · -- The number that it had in the queue is one action's alone.
          obtain ⟨events, e⟩ := h.past
          have h1 := ((Schedule.after_good events).does t (e ▸ hst)).1
          have h2 := h.entry id j hj _ hjn
          rw [e] at h2
          exact ⟨congrArg Prod.snd (same_of_first (Schedule.numbers_differ events) h1 h2 rfl), h.keyed id j hj _ hjn⟩
      leftOnly := fun i x hx hu => by
        rw [h1, hjob] at hx
        rcases hx with ⟨-, hx⟩ | ⟨rfl, rfl⟩
        · exact h.leftOnly i x hx hu
        · exact h.leftOnly i j hj hu
      reason := h6 ▸ h.reason
      tokens := fun k k' m m' hm hm' ht => by
        obtain ⟨n, h1, h2⟩ := h12 k m hm
        obtain ⟨n', h1', h2'⟩ := h12 k' m' hm'
        exact h.tokens k k' n n' h1 h1' (h2.trans (ht.trans h2'.symm))
      gone := h11 ▸ h.gone
      wentNames := by rw [h13, h10]; exact h.wentNames
      fresh := fun k m hm => by obtain ⟨n, h1, h2⟩ := h12 k m hm; rw [h11, ← h2]; exact h.fresh k n h1 }
  have old (k : Nat) (m : Member W) (hm : s.members[k]? = some m) : (m.inbox.map (·.job)).Nodup ∧
        (m.idle ≠ [] → m.inbox = []) ∧ (m.idle.map (·.1)).Nodup ∧
        (∀ i ∈ m.idle, ∃ l : Line, s.lines[i.1]? = some l ∧ l.worker = k ∧ l.work = none) ∧
        ∃ items, (k, items) ∈ g.joined ∧ m.devices = Platform.deviceNames items :=
    ⟨h.inboxes k m hm, h.busy k m hm, h.idleOnce k m hm, h.idle k m hm, h.memberNames k m hm⟩
  have oldl (n : Nat) (l : Line) (hl : s.lines[n]? = some l) := And.intro (h.lines n l hl) (h.lineNames n l hl)
  unfold State.give
  simp only [hid, hm]
  split
  · rename_i hi
    have toks (k : Nat) (x : Member W) (hx : (s.members.insert t.worker.id
        { m with inbox := m.inbox ++ [⟨id, t⟩] })[k]? = some x) : ∃ n, s.members[k]? = some n ∧ n.token = x.token := by
      rw [Std.TreeMap.getElem?_insert] at hx
      split at hx
      · rename_i hk
        obtain rfl := Std.LawfulEqCmp.compare_eq_iff_eq.mp hk
        obtain rfl := Option.some.inj hx; exact ⟨m, hm, rfl⟩
      · exact ⟨x, hx, rfl⟩
    refine key _ .inbox rfl rfl rfl rfl rfl rfl rfl rfl toks rfl (by grind) ?_ (fun _ _ => .inr rfl) (fun k x hx => ?_) oldl
    · intro k p w; cases p <;> simp only [State.Has] <;> grind
    · have := old _ _ hm
      have hno : ∀ w ∈ m.inbox, w.job ≠ id := fun w hw => hnew t.worker.id .inbox w ⟨m, hm, hw⟩
      by_cases hk : t.worker.id = k
      · subst hk
        simp only [Std.TreeMap.getElem?_insert_self, Option.some.injEq] at hx
        subst hx
        refine ⟨?_, by simp [hi], by simp [hi], by simp [hi], this.2.2.2.2⟩
        simp only [List.map_append, List.map_cons, List.map_nil]
        refine List.nodup_append.mpr ⟨this.1, by simp, ?_⟩
        simp only [List.mem_map, List.mem_singleton]
        rintro _ ⟨w, hw, rfl⟩ _ rfl
        exact hno w hw
      · exact old k x (by grind)
  · rename_i line wake idle hi
    obtain ⟨a1, a2, a3, a4, a5⟩ := old _ _ hm
    obtain ⟨l, hl, hlk, hlw⟩ := a4 (line, wake) (by simp [hi])
    simp only [hi, List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and] at a3
    have toks (k : Nat) (x : Member W) (hx : (s.members.insert t.worker.id { m with idle })[k]? = some x) :
        ∃ n, s.members[k]? = some n ∧ n.token = x.token := by
      rw [Std.TreeMap.getElem?_insert] at hx
      split at hx
      · rename_i hk
        obtain rfl := Std.LawfulEqCmp.compare_eq_iff_eq.mp hk
        obtain rfl := Option.some.inj hx; exact ⟨m, hm, rfl⟩
      · exact ⟨x, hx, rfl⟩
    refine key _ (.line line) rfl rfl rfl rfl rfl rfl rfl rfl toks rfl (by grind) ?_ (fun k w => .inl ?_) (fun k x hx => ?_) ?_
    · intro k p w; cases p <;> simp only [State.Has] <;> grind
    · rintro ⟨x, hx, -, h1⟩; grind
    · by_cases hk : t.worker.id = k
      · subst hk
        simp only [Std.TreeMap.getElem?_insert_self, Option.some.injEq] at hx
        subst hx
        have := a2 (by simp [hi])
        refine ⟨a1, fun _ => this, a3.2, fun i hin => ?_, a5⟩
        obtain ⟨x, h1, h2⟩ := a4 i (by simp [hi, hin])
        exact ⟨x, by have := a3.1 i hin; grind, h2⟩
      · obtain ⟨b1, b2, b3, b4, b5⟩ := old k x (by grind)
        refine ⟨b1, b2, b3, fun i hin => ?_, b5⟩
        obtain ⟨y, h1, h2⟩ := b4 i hin
        exact ⟨y, by grind, h2⟩
    · intro n x hx
      by_cases hk : line = n
      · subst hk
        simp only [Std.TreeMap.getElem?_insert_self, Option.some.injEq] at hx
        subst hx
        exact ⟨h.lines _ _ hl, a5⟩
      · exact oldl n x (by grind)

theorem Good.gives {starts : List Start} : ∀ {s : State J W}, Good s g starts loose →
    Good (starts.foldl .give s) g [] loose := by
  induction starts with
  | nil => exact fun h => h
  | cons t starts ih => exact fun h => ih h.give

/-- The same, with the queue's history going on with some events. -/
def Grows (s : State J W) (g : Past J) (loose : List Nat) (events : List Schedule.Event) : Prop :=
  Good s { g with h := events.foldl .next g.h } [] loose

theorem Grows.nothing (h : Good s g [] loose) : Grows s g loose [] := h

theorem Grows.more {t : State J W} {loose' : List Nat} {events more : List Schedule.Event}
    (h : Grows t { g with h := events.foldl .next g.h } loose' more) : Grows t g loose' (events ++ more) := by
  unfold Grows at h ⊢; rw [List.foldl_append]; exact h

/-- All start that can. The queue's history then ends with that. -/
theorem Good.start (h : Good s g [] loose) : Grows s.start g loose [.start] := h.begin.gives

/-- A job that is nowhere is answered. -/
theorem Good.answer {id : Nat} (h : Good s g [] (id :: loose)) (p : Execution.Performed)
    (hwhy : ∀ j : Job J, s.jobs[id]? = some j → (p = abandoned ∧ id ∈ g.left) ∨
      (g.failed.count id = MAX_LOST_WORKERS.toNat ∧ p = tooManyLost MAX_LOST_WORKERS.toNat) ∨ g.why (id, j.to, p)) :
    Good (s.answer id p) g [] loose := by
  obtain ⟨⟨j, hj, hjn⟩, hno⟩ := h.nowhere id (.head _)
  have hwhy := hwhy j hj
  obtain ⟨l1, l2⟩ := List.nodup_cons.mp h.looseOnce
  have hjob (i : Nat) (x : Job J) : (s.jobs.erase id)[i]? = some x ↔ i ≠ id ∧ s.jobs[i]? = some x := by grind
  have ha : ({ s with jobs := s.jobs.erase id, out := .answer id j.to p :: s.out } : State J W).answers =
      id :: s.answers := rfl
  unfold State.answer
  simp only [hj]
  exact { h with
    known := fun i => by
      have a := h.known i; rw [ha]; simp only [hjob, a, List.cons_append, List.mem_cons]; grind
    once := by rw [ha]; exact List.nodup_cons.mpr ⟨(h.still id j hj).1, h.once⟩
    still := fun i x hx => by
      obtain ⟨hne, hx⟩ := (hjob i x).mp hx
      have := h.still i x hx
      rw [ha]; exact ⟨by simpa [hne] using this.1, this.2⟩
    told := fun e he => by
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨_, (h.still id j hj).2.1⟩
      · exact h.told e he
    fewer := fun i x hx hl => by
      obtain ⟨hne, hx⟩ := (hjob i x).mp hx
      exact h.fewer i x hx (by simp [hne, hl])
    wanted := fun i x hx => h.wanted i x ((hjob i x).mp hx).2
    left := fun i hi => ⟨(h.left i hi).1, fun x hx => (h.left i hi).2 x ((hjob i x).mp hx).2⟩
    waits := fun n i => by rw [h.waits n i]; simp only [hjob]; grind
    works := fun k p w hw => by
      obtain ⟨x, hx, hxn⟩ := h.works k p w hw
      exact ⟨x, (hjob _ _).mpr ⟨hno k p w hw, hx⟩, hxn⟩
    placed := fun i x hx hxn => by
      obtain ⟨hne, hx⟩ := (hjob i x).mp hx
      exact (h.placed i x hx hxn).imp_left fun hl => (List.mem_cons.mp hl).resolve_left hne
    nowhere := fun i hi => by
      obtain ⟨⟨x, hx, hxn⟩, hp⟩ := h.nowhere i (.tail _ hi)
      exact ⟨⟨x, (hjob _ _).mpr ⟨fun e => l1 (e ▸ hi), hx⟩, hxn⟩, hp⟩
    looseOnce := l2
    asks := fun i x hx => h.asks i x ((hjob i x).mp hx).2
    entry := fun i x hx => h.entry i x ((hjob i x).mp hx).2
    keyed := fun i x hx => h.keyed i x ((hjob i x).mp hx).2
    workEntry := fun k p w hw x hx => h.workEntry k p w hw x ((hjob _ _).mp hx).2
    leftOnly := fun i x hx => h.leftOnly i x ((hjob i x).mp hx).2
    reason := fun e he => by
      rcases List.mem_cons.mp he with rfl | he
      · exact hwhy
      · exact h.reason e he }

/-- Nor does it matter to an answer what else the state says of the job. -/
theorem Good.answer_same {id : Nat} {j j' : Job J} (h : Good { s with jobs := s.jobs.insert id j } g [] (id :: loose))
    (hj : s.jobs[id]? = some j') (hto : j.to = j'.to) (p : Execution.Performed)
    (hwhy : ∀ j : Job J, s.jobs[id]? = some j → (p = abandoned ∧ id ∈ g.left) ∨
      (g.failed.count id = MAX_LOST_WORKERS.toNat ∧ p = tooManyLost MAX_LOST_WORKERS.toNat) ∨ g.why (id, j.to, p)) :
    Good (s.answer id p) g [] loose := by
  have := h.answer p fun x hx => by
    rw [Std.TreeMap.getElem?_insert_self] at hx
    obtain rfl := Option.some.inj hx
    rw [hto]; exact hwhy j' hj
  simp only [State.answer, Std.TreeMap.getElem?_insert_self, hj, hto] at this ⊢
  have he (i : Nat) : ((s.jobs.insert id j).erase id)[i]? = (s.jobs.erase id)[i]? := by
    simp only [Std.TreeMap.getElem?_erase, Std.TreeMap.getElem?_insert]; split <;> rfl
  exact { this with
    known := fun i => he i ▸ this.known i
    still := fun i => he i ▸ this.still i
    fewer := fun i => he i ▸ this.fewer i
    wanted := fun i => he i ▸ this.wanted i
    left := fun i => he i ▸ this.left i
    waits := fun n i => he i ▸ this.waits n i
    works := fun k p w hp => he w.job ▸ this.works k p w hp
    placed := fun i => he i ▸ this.placed i
    nowhere := fun i => he i ▸ this.nowhere i
    asks := fun i => he i ▸ this.asks i
    entry := fun i => he i ▸ this.entry i
    keyed := fun i => he i ▸ this.keyed i
    workEntry := fun k p w hp => he w.job ▸ this.workEntry k p w hp
    leftOnly := fun i => he i ▸ this.leftOnly i }

/-- A job that is nowhere waits. -/
theorem Good.arrive {id : Nat} {j : Job J} (h : Good s g [] (id :: loose)) (hj : s.jobs[id]? = some j)
    (hw1 : j.unwanted = false) (hw2 : j.lost < MAX_LOST_WORKERS.toNat) :
    Good { s with
      queue := s.queue.arrive j.request j.wanted.said, waiting := s.waiting.insert s.queue.nextAction id
      jobs := s.jobs.modify id ({ · with number := some s.queue.nextAction }) }
      { g with h := g.h.next (.arrive j.request j.wanted.said) } [] loose := by
  obtain ⟨-, hno⟩ := h.nowhere id (.head _)
  obtain ⟨l1, l2⟩ := List.nodup_cons.mp h.looseOnce
  obtain ⟨events, e⟩ := h.past
  have hq := h.queue
  have hwa := Schedule.waits_arrive events j.request j.wanted.said
  rw [← e, ← hq] at hwa
  have hh (k) := Schedule.here_arrive g.h j.request j.wanted.said k
  have hnew : ∀ n i, s.waiting[n]? = some i → n ≠ s.queue.nextAction := by
    rintro n i hn rfl
    rcases (h.inQueue _).mp ⟨i, hn⟩ with hr | ⟨t, ht, -⟩
    · rw [e, Schedule.waits_iff] at hr
      obtain ⟨⟨r, hr⟩, -⟩ := hr
      have := Schedule.arrived_before events _ hr
      rw [hq, e] at this; exact Nat.lt_irrefl _ this
    · cases ht
  have hjob (i : Nat) (x : Job J) : (s.jobs.modify id ({ · with number := some s.queue.nextAction }))[i]? = some x ↔
      (i ≠ id ∧ s.jobs[i]? = some x) ∨ i = id ∧ x = { j with number := some s.queue.nextAction } := by grind
  exact { h with
    past := ⟨events ++ [.arrive j.request j.wanted.said], by rw [Schedule.after_next, e]⟩
    grows := grown h.grows (.arrive j.request j.wanted.said)
    queue := by simp only [History.next, hq]
    known := fun i => by
      have a := h.known i
      have ha : State.answers { s with
        queue := s.queue.arrive j.request j.wanted.said, waiting := s.waiting.insert s.queue.nextAction id
        jobs := s.jobs.modify id ({ · with number := some s.queue.nextAction }) } = s.answers := rfl
      rw [ha]; simp only [hjob, a]; grind
    still := fun i x hx => by
      rcases (hjob i x).mp hx with ⟨-, hx⟩ | ⟨rfl, rfl⟩
      · exact h.still i x hx
      · exact h.still i j hj
    fewer := fun i x hx hl => by
      rcases (hjob i x).mp hx with ⟨hne, hx⟩ | ⟨rfl, rfl⟩
      · exact h.fewer i x hx (by simp [hne, hl])
      · exact hw2
    wanted := fun i x hx hn => by
      rcases (hjob i x).mp hx with ⟨-, hx⟩ | ⟨rfl, rfl⟩
      · exact h.wanted i x hx hn
      · exact hw1
    left := fun i hi => ⟨(h.left i hi).1, fun x hx => by
      rcases (hjob i x).mp hx with ⟨-, hx⟩ | ⟨rfl, rfl⟩
      · exact (h.left i hi).2 x hx
      · exact (h.left i hi).2 j hj⟩
    waits := fun n i => by
      simp only [hjob, Std.TreeMap.getElem?_insert, Std.LawfulEqCmp.compare_eq_iff_eq]
      by_cases hn : s.queue.nextAction = n
      · subst hn
        simp only [if_true, Option.some.injEq]
        constructor
        · rintro rfl; exact ⟨_, .inr ⟨rfl, rfl⟩, rfl⟩
        · rintro ⟨x, ⟨-, hx⟩ | ⟨e, -⟩, hxn⟩
          · exact absurd rfl (hnew _ i ((h.waits _ i).mpr ⟨x, hx, hxn⟩))
          · exact e.symm
      · rw [if_neg hn, h.waits n i]
        constructor
        · rintro ⟨x, hx, hxn⟩
          refine ⟨x, .inl ⟨?_, hx⟩, hxn⟩
          rintro rfl
          obtain ⟨⟨y, hy, hyn⟩, -⟩ := h.nowhere _ (.head _)
          rw [hx] at hy; obtain rfl := Option.some.inj hy; rw [hxn] at hyn; cases hyn
        · rintro ⟨x, ⟨-, hx⟩ | ⟨-, rfl⟩, hxn⟩
          · exact ⟨x, hx, hxn⟩
          · exact absurd (Option.some.inj hxn) hn
    inQueue := fun n => by
      have a := h.inQueue n
      rw [hwa n]; simp only [List.not_mem_nil, false_and, exists_false, or_false] at a ⊢
      rw [← a]
      simp only [Std.TreeMap.getElem?_insert, Std.LawfulEqCmp.compare_eq_iff_eq]
      by_cases hn : s.queue.nextAction = n
      · simp [hn]
      · simp [hn, Ne.symm hn]
    works := fun k p w hp => by
      obtain ⟨x, hx, hxn⟩ := h.works k p w hp
      exact ⟨x, (hjob _ _).mpr (.inl ⟨hno k p w hp, hx⟩), hxn⟩
    placed := fun i x hx hxn => by
      rcases (hjob i x).mp hx with ⟨hne, hx⟩ | ⟨rfl, rfl⟩
      · exact (h.placed i x hx hxn).imp_left fun hl => (List.mem_cons.mp hl).resolve_left hne
      · cases hxn
    nowhere := fun i hi => by
      obtain ⟨⟨x, hx, hxn⟩, hp⟩ := h.nowhere i (.tail _ hi)
      exact ⟨⟨x, (hjob _ _).mpr (.inl ⟨fun e => l1 (e ▸ hi), hx⟩), hxn⟩, hp⟩
    looseOnce := l2
    members := fun k => (h.members k).trans (hh k).symm
    joinedBefore := fun p hp => by
      have : (g.h.queue.arrive j.request j.wanted.said).nextWorker = g.h.queue.nextWorker := by
        simp only [Schedule.Queue.arrive]; split <;> rfl
      exact this ▸ h.joinedBefore p hp
    asks := fun i x hx => by
      rcases (hjob i x).mp hx with ⟨-, hx⟩ | ⟨rfl, rfl⟩
      · exact h.asks i x hx
      · exact h.asks i j hj
    shapes := by
      have : (s.queue.arrive j.request j.wanted.said).workers = s.queue.workers := by
        simp only [Schedule.Queue.arrive]; split <;> rfl
      simp only [this]; exact h.shapes
    entry := fun i x hx n hn => by
      rcases (hjob i x).mp hx with ⟨-, hx⟩ | ⟨rfl, rfl⟩
      · exact .tail _ (h.entry i x hx n hn)
      · obtain rfl := Option.some.inj hn; rw [hq]; exact .head _
    keyed := fun i x hx n hn k => by
      show ((n, k) ∈ (g.h.next (.arrive j.request j.wanted.said)).keyed ↔ _) ∧
        ((n, k) ∈ (g.h.next (.arrive j.request j.wanted.said)).claimed ↔ _)
      rw [arrive_keyed, arrive_claimed]
      rcases (hjob i x).mp hx with ⟨-, hx⟩ | ⟨rfl, rfl⟩
      · -- A job that waited has an older number, and what is said of it is as before.
        have lt : n < g.h.queue.nextAction := by
          have := Schedule.arrived_before events _ (e ▸ h.entry i x hx n hn)
          rw [← e] at this; exact this
        rw [(h.keyed i x hx n hn k).1, (h.keyed i x hx n hn k).2]
        exact ⟨⟨fun h1 => h1.elim (fun h2 => h2) fun h2 => absurd h2.1 (Nat.ne_of_lt lt), .inl⟩,
          ⟨fun h1 => h1.elim (fun h2 => h2) fun h2 => absurd h2.1 (Nat.ne_of_lt lt), .inl⟩⟩
      · -- The job that comes has the next number, which nothing had.
        obtain rfl := Option.some.inj hn
        have new : (s.queue.nextAction, k) ∉ g.h.keyed := fun hm => by
          have := (Schedule.after_keyed events).known _ (e ▸ hm)
          rw [← e, ← hq] at this; exact Nat.lt_irrefl _ this
        have new' : (s.queue.nextAction, k) ∉ g.h.claimed := fun hm => by
          have := (Schedule.after_claimed events).known _ (e ▸ hm)
          rw [← e, ← hq] at this; exact Nat.lt_irrefl _ this
        exact ⟨⟨fun h1 => h1.elim (fun h2 => absurd h2 new) (·.2), fun h1 => .inr ⟨by rw [hq], h1⟩⟩,
          ⟨fun h1 => h1.elim (fun h2 => absurd h2 new') (·.2), fun h1 => .inr ⟨by rw [hq], h1⟩⟩⟩
    workEntry := fun k p w hp x hx => by
      rcases (hjob _ x).mp hx with ⟨-, hx⟩ | ⟨e, -⟩
      · -- What started has an older number, too.
        refine ⟨(h.workEntry k p w hp x hx).1, fun c => ?_⟩
        have lt : w.start.action < g.h.queue.nextAction := by
          have := Schedule.started_before events _ (e ▸ (h.started k p w hp).1)
          rw [← e] at this; exact this
        show ((w.start.action, c) ∈ (g.h.next (.arrive j.request j.wanted.said)).keyed ↔ _) ∧
          ((w.start.action, c) ∈ (g.h.next (.arrive j.request j.wanted.said)).claimed ↔ _)
        rw [arrive_keyed, arrive_claimed, ((h.workEntry k p w hp x hx).2 c).1, ((h.workEntry k p w hp x hx).2 c).2]
        exact ⟨⟨fun h1 => h1.elim (fun h2 => h2) fun h2 => absurd h2.1 (Nat.ne_of_lt lt), .inl⟩,
          ⟨fun h1 => h1.elim (fun h2 => h2) fun h2 => absurd h2.1 (Nat.ne_of_lt lt), .inl⟩⟩
      · exact absurd e (hno k p w hp)
    leftOnly := fun i x hx hu => by
      rcases (hjob i x).mp hx with ⟨-, hx⟩ | ⟨rfl, rfl⟩
      · exact h.leftOnly i x hx hu
      · exact h.leftOnly i j hj hu }

/-- What `enter` does to the queue. -/
def State.entered (s : State J W) (id : Nat) : List Schedule.Event :=
  match s.jobs[id]? with
  | none => []
  | some job => if job.unwanted || job.lost ≥ MAX_LOST_WORKERS.toNat then [] else [.arrive job.request job.wanted.said]

theorem Good.enter {id : Nat} (h : Good s g [] (id :: loose)) : Grows (s.enter id) g loose (s.entered id) := by
  obtain ⟨⟨j, hj, hjn⟩, hno⟩ := h.nowhere id (.head _)
  unfold State.enter State.entered
  simp only [hj]
  split
  · rename_i hu
    simp only [hu, Bool.true_or, if_true]
    exact h.answer _ fun x hx => by
      rw [hj] at hx; obtain rfl := Option.some.inj hx
      exact .inl ⟨rfl, h.leftOnly id j hj hu⟩
  rename_i hu
  split
  · rename_i hl
    have h1 := (h.still id j hj).2.2
    have h2 := h.few id
    have h3 : j.lost = MAX_LOST_WORKERS.toNat := by omega
    simp only [hl, decide_true, Bool.or_true, if_true]
    exact h.answer _ fun _ _ => .inr (.inl ⟨h1 ▸ h3, by rw [h3]⟩)
  · rename_i hl
    have : (j.unwanted || decide (j.lost ≥ MAX_LOST_WORKERS.toNat)) = false := by simp [hu, hl]
    rw [if_neg (by rw [this]; simp)]
    exact h.arrive hj (by simpa using hu) (Nat.lt_of_not_le hl)

/-- Numbers that are in use stay as they are. -/
theorem Good.rename (h : Good s g todo loose) {names : Platform.Names} (hn : names.Good)
    (hk : s.names.Keeps names fun x => (∃ w ∈ s.queue.workers, x ∈ Platform.numbersOfShape w.shape) ∨
      (∃ (id : Nat) (j : Job J), s.jobs[id]? = some j ∧ x ∈ Platform.numbersOfRequest j.request) ∨
      ∃ y ∈ s.went, x ∈ Platform.numbersOfShape y.1) :
    Good { s with names } g todo loose := { h with
  wentNames := fun y hy => by
    obtain ⟨k, items, h1, h2⟩ := h.wentNames y hy
    exact ⟨k, items, h1, (Platform.fine_shape _).again h2 h.names fun str x hx => hk str x (.inr (.inr ⟨y, hy, hx⟩))⟩
  names := hn
  asks := fun i j hj => (Platform.fine_request _).again (h.asks i j hj) h.names
    fun str x hx => hk str x (.inr (.inl ⟨i, j, hj, hx⟩))
  shapes := fun p hp => by
    obtain ⟨items, h1, h2⟩ := h.shapes p hp
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hp
    exact ⟨items, h1, (Platform.fine_shape _).again h2 h.names fun str x hx => hk str x (.inl ⟨w, hw, hx⟩)⟩ }

/-- What `named` gives is right with the names that come with it, and those in use are among them. -/
theorem Good.named (h : Good s g todo loose) {α : Type} {act : StateT Platform.Names (Except String) α} {most : Nat}
    {has : UInt32 → α → Prop} (hf : Platform.Fine act has) {a : α} {names : Platform.Names}
    (ha : s.named act most = .ok (a, names)) : Good { s with names } g todo loose ∧ act names = .ok (a, names) := by
  have run {n : Platform.Names} (hn : n.Good) (hk : s.names.Keeps n fun x =>
      (∃ w ∈ s.queue.workers, x ∈ Platform.numbersOfShape w.shape) ∨
      (∃ (id : Nat) (j : Job J), s.jobs[id]? = some j ∧ x ∈ Platform.numbersOfRequest j.request) ∨
      ∃ y ∈ s.went, x ∈ Platform.numbersOfShape y.1)
      (hr : act n = .ok (a, names)) : Good { s with names } g todo loose ∧ act names = .ok (a, names) := by
    obtain ⟨h1, h2, h3⟩ := hf _ _ _ hr hn
    exact ⟨h.rename h1 fun str x hx hs => h2 str x trivial (hk str x hx hs), h3 names fun _ _ _ h => h⟩
  have only (n : Platform.Names) (hr : (do
      let (a, all) ← act.run n
      if all.numbers.size > max most n.numbers.size then throw "too many names of kinds and types are asked for"
      return (a, all) : Except String (α × Platform.Names)) = .ok (a, names)) : act n = .ok (a, names) := by
    simp only [StateT.run, bind, Except.bind] at hr
    split at hr
    · cases hr
    · rename_i r he
      split at hr
      · cases hr
      · rw [he]; exact hr
  unfold State.named at ha
  dsimp only at ha
  split at ha
  · rename_i r he
    exact run h.names (fun _ _ _ h => h) (only _ (he.trans ha))
  · refine run (h.names.only _).1 (fun str x hx => (h.names.only _).2 str x ?_) (only _ ha)
    simp only [List.mem_append, List.mem_flatMap]
    rcases hx with ⟨w, hw, hx⟩ | ⟨id, j, hj, hx⟩ | ⟨y, hy, hx⟩
    · exact .inl (.inl ⟨w, hw, hx⟩)
    · exact .inl (.inr ⟨(id, j), Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hj, hx⟩)
    · exact .inr ⟨y, hy, hx⟩

/-- A line's action is no longer there: nowhere. Its devices are free. -/
theorem Good.detach (h : Good s g [] loose) {line : Nat} {l : Line} {work : Work} (hl : s.lines[line]? = some l)
    (hw : l.work = some work) :
    Good { s with queue := s.queue.leave work.start.action, lines := s.lines.insert line { l with work := none } }
      { g with h := g.h.next (.leave work.start.action) } [] (work.job :: loose) ∧
    ∃ j : Job J, s.jobs[work.job]? = some j ∧ j.lost < MAX_LOST_WORKERS.toNat := by
  have hhas : s.Has l.worker (.line line) work := ⟨l, hl, rfl, hw⟩
  obtain ⟨j, hj, hjn⟩ := h.works _ _ _ hhas
  have hnl : work.job ∉ loose := fun hm => (h.nowhere _ hm).2 _ _ _ hhas rfl
  obtain ⟨events, e⟩ := h.past
  have hq := h.queue
  have hwa := Schedule.waits_leave events work.start.action
  rw [← e] at hwa
  have hh (k) := Schedule.here_leave g.h work.start.action k
  have has (k p w) : State.Has { s with
      queue := s.queue.leave work.start.action, lines := s.lines.insert line { l with work := none } } k p w ↔
      s.Has k p w ∧ p ≠ .line line := by
    cases p <;> simp only [State.Has] <;> grind
  have others {k p w} (hp : s.Has k p w) (hne : p ≠ .line line) :
      w.job ≠ work.job ∧ w.start.action ≠ work.start.action :=
    not_or.mp fun ho => hne (h.apart _ _ _ _ _ _ hp hhas ho).2.1
  refine ⟨{ h with
    past := ⟨events ++ [.leave work.start.action], by rw [Schedule.after_next, e]⟩
    grows := grown h.grows (.leave work.start.action)
    queue := by simp only [History.next, hq]
    fewer := fun i x hx hl => h.fewer i x hx fun hm => hl (.tail _ hm)
    inQueue := fun n => by
      rw [h.inQueue n, hwa n]
      simp only [List.not_mem_nil, false_and, exists_false, or_false, iff_self_and]
      rintro hr rfl
      rw [e, Schedule.waits_iff] at hr
      exact hr.2.1 _ (e ▸ (h.started _ _ _ hhas).1) rfl
    works := fun k p w hp => h.works k p w ((has _ _ _).mp hp).1
    apart := fun k k' p q v w hv hw => h.apart k k' p q v w ((has _ _ _).mp hv).1 ((has _ _ _).mp hw).1
    placed := fun i x hx hxn => by
      rcases h.placed i x hx hxn with hm | ⟨k, p, w, hp, rfl⟩
      · exact .inl (.tail _ hm)
      · by_cases hpl : p = .line line
        · subst hpl
          obtain ⟨y, h1, h2, h3⟩ := hp
          have : w = work := by grind
          exact .inl (this ▸ .head _)
        · exact .inr ⟨k, p, w, (has _ _ _).mpr ⟨hp, hpl⟩, rfl⟩
    nowhere := fun i hi => by
      rcases List.mem_cons.mp hi with rfl | hi
      · exact ⟨⟨j, hj, hjn⟩, fun k p w hp => (others ((has _ _ _).mp hp).1 ((has _ _ _).mp hp).2).1⟩
      · exact ⟨(h.nowhere i hi).1, fun k p w hp => (h.nowhere i hi).2 k p w ((has _ _ _).mp hp).1⟩
    looseOnce := List.nodup_cons.mpr ⟨hnl, h.looseOnce⟩
    started := fun k p w hp => h.started k p w ((has _ _ _).mp hp).1
    running := fun k p w hp hm => by
      obtain ⟨hp, hne⟩ := (has _ _ _).mp hp
      exact List.mem_filter.mpr ⟨h.running k p w hp hm, by simpa using (others hp hne).2⟩
    taken := fun r hr => by
      obtain ⟨hr, hne⟩ := List.mem_filter.mp hr
      rcases h.taken r hr with hr | ⟨k, p, w, hp, rfl⟩
      · cases hr
      · refine .inr ⟨k, p, w, (has _ _ _).mpr ⟨hp, ?_⟩, rfl⟩
        rintro rfl
        obtain ⟨y, h1, h2, h3⟩ := hp
        have : w = work := by grind
        simp [this] at hne
    todoRuns := fun _ ht => nomatch ht
    members := fun k => (h.members k).trans (hh k).symm
    idle := fun k m hm i hi => by
      obtain ⟨x, h1, h2⟩ := h.idle k m hm i hi
      have hne : line ≠ i.1 := by rintro rfl; rw [hl] at h1; obtain rfl := Option.some.inj h1; simp [hw] at h2
      exact ⟨x, by rw [Std.TreeMap.getElem?_insert]; simp [hne, h1], h2⟩
    shapes := by rw [Schedule.leave_same]; exact h.shapes
    workEntry := fun k p w hp => h.workEntry k p w ((has _ _ _).mp hp).1
    lines := fun n x hx => by have := h.lines n; grind
    lineNames := fun n x hx => by have := h.lineNames n; have := h.lineNames _ _ hl; grind }, j, hj, h.fewer _ j hj hnl⟩

/-- A worker is lost, and what was in its inbox is nowhere. -/
theorem Good.lose (h : Good s g [] loose) (worker now : Nat) :
    Grows (s.lose worker now).2 { g with lost := (s.members[worker]?.map (·.token)).toList ++ g.lost }
      ((s.lose worker now).1 ++ loose) (if s.members.contains worker then [.lose worker] else []) ∧
      (s.lose worker now).2.members[worker]? = none ∧
      (s.lose worker now).2.lines = s.lines ∧ (s.lose worker now).2.jobs = s.jobs := by
  unfold State.lose
  split
  · rename_i hm
    have hc : s.members.contains worker = false := by rw [Std.TreeMap.contains_eq_isSome_getElem?, hm]; rfl
    exact ⟨by simpa [hm, hc, Grows] using h, hm, rfl, rfl⟩
  rename_i member hm
  have hc : s.members.contains worker = true := by rw [Std.TreeMap.contains_eq_isSome_getElem?, hm]; rfl
  rw [if_pos hc]
  refine ⟨?_, by simp, rfl, rfl⟩
  show Good _ { g with h := g.h.next (.lose worker), lost := _ } [] _
  obtain ⟨events, e⟩ := h.past
  have hq := h.queue
  have hwa := Schedule.waits_lose events worker
  rw [← e] at hwa
  have hh (k) := Schedule.here_lose g.h worker k
  have ho : (member.idle.map (fun i => Effect.wake (J := J) i.2) ++ s.out).filterMap Effect.answered =
      s.out.filterMap Effect.answered := by
    have : (member.idle.map (fun i => Effect.wake (J := J) i.2)).filterMap Effect.answered = [] := by
      simp [List.filterMap_eq_nil_iff, Effect.answered]
    rw [List.filterMap_append, this, List.nil_append]
  let s' : State J W := { s with
    queue := s.queue.lose worker, members := s.members.erase worker, gone := (member.token :: s.gone).take maxGone
    went := match s.queue.workers.find? (·.id == worker) with
      | some w => ((w.shape, now) :: s.went).take maxGone
      | none => s.went
    out := member.idle.map (fun i => .wake i.2) ++ s.out }
  have ha : s'.answers = s.answers := by simp only [State.answers, s', ho]
  have has (k p w) : s'.Has k p w ↔ s.Has k p w ∧ ¬ (k = worker ∧ p = .inbox) := by
    cases p with
    | line n => simp [State.Has, s']
    | inbox =>
      simp only [State.Has, s', Std.TreeMap.getElem?_erase, Std.LawfulEqCmp.compare_eq_iff_eq]
      by_cases hk : worker = k
      · simp [hk]
      · simp [hk, Ne.symm hk]
  have hmem (k : Nat) (m : Member W) : s'.members[k]? = some m ↔ k ≠ worker ∧ s.members[k]? = some m := by
    simp only [s', Std.TreeMap.getElem?_erase, Std.LawfulEqCmp.compare_eq_iff_eq]
    by_cases hk : worker = k
    · simp [hk]
    · simp [hk, Ne.symm hk]
  have hgone : s'.gone = (member.token :: g.lost).take maxGone := by
    show (member.token :: s.gone).take maxGone = _
    rw [h.gone]
    show _ :: List.take 999 (List.take 1000 g.lost) = _ :: List.take 999 g.lost
    rw [List.take_take]; rfl
  simp only [hm, Option.map_some, Option.toList_some, List.singleton_append]
  exact { h with
    past := ⟨events ++ [.lose worker], by rw [Schedule.after_next, e]⟩
    grows := grown h.grows (.lose worker)
    queue := by simp only [History.next, hq]
    known := fun i => ha ▸ h.known i
    once := ha ▸ h.once
    still := fun i x hx => ha ▸ h.still i x hx
    told := ho ▸ h.told
    fewer := fun i x hx hl => h.fewer i x hx fun hm => hl (List.mem_append_right _ hm)
    inQueue := fun n => by rw [h.inQueue n, hwa n]
    works := fun k p w hp => h.works k p w ((has _ _ _).mp hp).1
    apart := fun k k' p q v w hv hw => h.apart k k' p q v w ((has _ _ _).mp hv).1 ((has _ _ _).mp hw).1
    inboxes := fun k m hm => h.inboxes k m (by grind)
    placed := fun i x hx hxn => by
      rcases h.placed i x hx hxn with hm | ⟨k, p, w, hp, rfl⟩
      · exact .inl (List.mem_append_right _ hm)
      · by_cases hpl : k = worker ∧ p = .inbox
        · obtain ⟨rfl, rfl⟩ := hpl
          obtain ⟨y, h1, h2⟩ := hp
          obtain rfl : member = y := by grind
          exact .inl (List.mem_append_left _ (List.mem_map_of_mem h2))
        · exact .inr ⟨k, p, w, (has _ _ _).mpr ⟨hp, hpl⟩, rfl⟩
    nowhere := fun i hi => by
      rcases List.mem_append.mp hi with hi | hi
      · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hi
        have hp : s.Has worker .inbox w := ⟨member, hm, hw⟩
        refine ⟨h.works _ _ _ hp, fun k p v hv he => ?_⟩
        obtain ⟨hv, hne⟩ := (has _ _ _).mp hv
        obtain ⟨h1, h2, -⟩ := h.apart _ _ _ _ _ _ hv hp (.inl he)
        exact hne ⟨h1, h2⟩
      · exact ⟨(h.nowhere i hi).1, fun k p w hp => (h.nowhere i hi).2 k p w ((has _ _ _).mp hp).1⟩
    looseOnce := by
      refine List.nodup_append.mpr ⟨h.inboxes _ _ hm, h.looseOnce, ?_⟩
      rintro i hi _ hj rfl
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hi
      exact (h.nowhere _ hj).2 worker .inbox w ⟨member, hm, hw⟩ rfl
    started := fun k p w hp => h.started k p w ((has _ _ _).mp hp).1
    running := fun k p w hp hm => by
      have hk : k ≠ worker ∧ ∃ m, s.members[k]? = some m := by
        obtain ⟨m, hm⟩ := hm; grind
      have hp := ((has _ _ _).mp hp).1
      exact List.mem_filter.mpr ⟨h.running k p w hp hk.2, by simpa [(h.started k p w hp).2] using hk.1⟩
    taken := fun r hr => by
      obtain ⟨hr, hne⟩ := List.mem_filter.mp hr
      rcases h.taken r hr with hr | ⟨k, p, w, hp, rfl⟩
      · cases hr
      · refine .inr ⟨k, p, w, (has _ _ _).mpr ⟨hp, ?_⟩, rfl⟩
        rintro ⟨rfl, -⟩
        simp [(h.started _ _ _ hp).2] at hne
    todoRuns := fun _ ht => nomatch ht
    members := fun k => by
      rw [hh k, ← h.members k]
      simp only [Std.TreeMap.getElem?_erase, Std.LawfulEqCmp.compare_eq_iff_eq]
      by_cases hk : worker = k <;> simp [hk, eq_comm]
    busy := fun k m hm => h.busy k m (by grind)
    idleOnce := fun k m hm => h.idleOnce k m (by grind)
    idle := fun k m hm => h.idle k m (by grind)
    memberNames := fun k m hm => h.memberNames k m (by grind)
    shapes := fun p hp => by
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hp
      exact h.shapes _ (List.mem_map.mpr ⟨w, (List.mem_filter.mp hw).1, rfl⟩)
    workEntry := fun k p w hp => h.workEntry k p w ((has _ _ _).mp hp).1
    reason := ho ▸ h.reason
    tokens := fun k k' m m' h1 h2 => h.tokens k k' m m' ((hmem _ _).mp h1).2 ((hmem _ _).mp h2).2
    gone := hgone
    wentNames := fun y hy => by
      have hy : y ∈ (match s.queue.workers.find? (·.id == worker) with
        | some w => ((w.shape, now) :: s.went).take maxGone
        | none => s.went) := hy
      split at hy
      · rename_i w hf
        rcases List.mem_cons.mp (List.mem_of_mem_take hy) with rfl | hy
        · obtain ⟨items, h1, h2⟩ := h.shapes (w.id, w.shape) (List.mem_map_of_mem (List.mem_of_find?_eq_some hf))
          exact ⟨w.id, items, h1, h2⟩
        · exact h.wentNames y hy
      · exact h.wentNames y hy
    fresh := fun k m hk hg => by
      obtain ⟨hne, hk⟩ := (hmem k m).mp hk
      rcases List.mem_cons.mp (List.mem_of_mem_take hg) with e | hg
      · exact hne (h.tokens _ _ _ _ hk hm e)
      · exact h.fresh k m hk hg }

/-- A line without an action goes, if its worker is lost. -/
theorem Good.erase (h : Good s g todo loose) {line : Nat} {l : Line} (hl : s.lines[line]? = some l) (hw : l.work = none)
    (hm : s.members[l.worker]? = none) : Good { s with lines := s.lines.erase line } g todo loose := by
  have has (k p w) : State.Has { s with lines := s.lines.erase line } k p w ↔ s.Has k p w := by
    cases p <;> simp only [State.Has] <;> grind
  have has : State.Has { s with lines := s.lines.erase line } = s.Has := by funext k p w; exact propext (has k p w)
  exact { h with
    works := has ▸ h.works, apart := has ▸ h.apart, placed := has ▸ h.placed, nowhere := has ▸ h.nowhere
    started := has ▸ h.started, running := has ▸ h.running, taken := has ▸ h.taken, todoRuns := has ▸ h.todoRuns
    workEntry := has ▸ h.workEntry
    idle := fun k m hk i hi => by
      obtain ⟨x, h1, h2, h3⟩ := h.idle k m hk i hi
      exact ⟨x, by grind, h2, h3⟩
    lines := fun n x hx => h.lines n x (by grind)
    lineNames := fun n x hx => h.lineNames n x (by grind) }

/-- Another line of a worker, with nothing to do. -/
theorem Good.newLine (h : Good s g todo loose) {worker : Nat} {devices : Array String} {items : List Platform.Item}
    (hi : (worker, items) ∈ g.joined) (hd : devices = Platform.deviceNames items) :
    Good (s.newLine worker devices).2 g todo loose := by
  have hn : s.lines[s.nextLine]? = none := by
    cases hl : s.lines[s.nextLine]? with
    | none => rfl
    | some l => exact absurd (h.lines _ _ hl) (Nat.lt_irrefl _)
  have has (k p w) : (s.newLine worker devices).2.Has k p w ↔ s.Has k p w := by
    cases p <;> simp only [State.Has, State.newLine] <;> grind
  have has : (s.newLine worker devices).2.Has = s.Has := by funext k p w; exact propext (has k p w)
  exact { h with
    works := has ▸ h.works, apart := has ▸ h.apart, placed := has ▸ h.placed, nowhere := has ▸ h.nowhere
    started := has ▸ h.started, running := has ▸ h.running, taken := has ▸ h.taken, todoRuns := has ▸ h.todoRuns
    workEntry := has ▸ h.workEntry
    idle := fun k m hk i hi => by
      obtain ⟨x, h1, h2, h3⟩ := h.idle k m hk i hi
      have hne : s.nextLine ≠ i.1 := by rintro e; rw [← e, hn] at h1; cases h1
      exact ⟨x, by simp [State.newLine, Std.TreeMap.getElem?_insert, hne, h1], h2, h3⟩
    lines := fun n x hx => by
      simp only [State.newLine, Std.TreeMap.getElem?_insert, Std.LawfulEqCmp.compare_eq_iff_eq] at hx ⊢
      split at hx
      · omega
      · exact Nat.lt_succ_of_lt (h.lines n x hx)
    lineNames := fun n x hx => by
      simp only [State.newLine, Std.TreeMap.getElem?_insert, Std.LawfulEqCmp.compare_eq_iff_eq] at hx ⊢
      split at hx
      · obtain rfl := Option.some.inj hx; exact ⟨items, hi, hd⟩
      · exact h.lineNames n x hx }

/-- A worker comes. -/
theorem Good.join (h : Good s g [] loose) (shape : worker_shape) (token : ByteArray) (items : List Platform.Item)
    (hs : Platform.shapeOf items s.names = .ok (shape, s.names)) (hg : token ∉ s.gone)
    (ht : ∀ (k : Nat) (m : Member W), s.members[k]? = some m → m.token ≠ token) :
    Good { s with
      queue := s.queue.join shape
      members := s.members.insert s.queue.nextWorker { token, devices := Platform.deviceNames items } }
      { g with h := g.h.next (.join shape), joined := (s.queue.nextWorker, items) :: g.joined } [] loose := by
  obtain ⟨events, e⟩ := h.past
  have hq := h.queue
  have hwa := Schedule.waits_join events shape
  rw [← e] at hwa
  have hh (k) := Schedule.here_join g.h shape k
  have hn : s.members[s.queue.nextWorker]? = none := by
    cases hl : s.members[s.queue.nextWorker]? with
    | none => rfl
    | some l =>
      have := (h.members _).mp ⟨l, hl⟩
      rw [hq, e] at this
      exact absurd (Schedule.here_before events this) (Nat.lt_irrefl _)
  let s' : State J W := { s with
      queue := s.queue.join shape
      members := s.members.insert s.queue.nextWorker { token, devices := Platform.deviceNames items } }
  have hm (k : Nat) (m : Member W) : s'.members[k]? = some m ↔ (k ≠ s.queue.nextWorker ∧ s.members[k]? = some m) ∨
      k = s.queue.nextWorker ∧ m = { token, devices := Platform.deviceNames items } := by
    simp only [s', Std.TreeMap.getElem?_insert, Std.LawfulEqCmp.compare_eq_iff_eq]
    by_cases hk : s.queue.nextWorker = k
    · simp [hk, eq_comm]
    · simp [hk, Ne.symm hk]
  have has (k p w) : s'.Has k p w ↔ s.Has k p w := by
    cases p with
    | line n => exact Iff.rfl
    | inbox =>
      simp only [State.Has, hm]
      constructor
      · rintro ⟨m, ⟨-, h1⟩ | ⟨-, rfl⟩, h2⟩
        · exact ⟨m, h1, h2⟩
        · cases h2
      · rintro ⟨m, h1, h2⟩
        exact ⟨m, .inl ⟨(by rintro rfl; rw [hn] at h1; cases h1), h1⟩, h2⟩
  have hase : s'.Has = s.Has := by funext k p w; exact propext (has k p w)
  exact { h with
    past := ⟨events ++ [.join shape], by rw [Schedule.after_next, e]⟩
    grows := grown h.grows (.join shape)
    queue := by simp only [History.next, hq]
    inQueue := fun n => by rw [h.inQueue n, hwa n]
    works := hase ▸ h.works, apart := hase ▸ h.apart, placed := hase ▸ h.placed, nowhere := hase ▸ h.nowhere
    started := hase ▸ h.started
    running := fun k p w hp hm => by
      have hp := (has k p w).mp hp
      refine h.running k p w hp ?_
      obtain ⟨m, hm'⟩ := hm
      rcases (hm k m).mp hm' with ⟨-, h1⟩ | ⟨h1, -⟩
      · exact ⟨m, h1⟩
      · -- An action never had a worker that is yet to come.
        have h2 := h.started k p w hp
        have := (Schedule.after_tied events).joined
        have hs := Schedule.started_here events _ (e ▸ h2.1)
        rw [h2.2, h1, hq, e] at hs
        exact absurd hs (Nat.lt_irrefl _)
    taken := hase ▸ h.taken
    todoRuns := fun _ ht => nomatch ht
    members := fun k => by
      rw [hh k, ← h.members k, ← hq]
      show (∃ m, s'.members[k]? = some m) ↔ _
      simp only [hm]
      constructor
      · rintro ⟨m, ⟨-, h1⟩ | ⟨h1, -⟩⟩
        · exact .inl ⟨m, h1⟩
        · exact .inr h1
      · rintro (⟨m, h1⟩ | rfl)
        · exact ⟨m, .inl ⟨(by rintro rfl; rw [hn] at h1; cases h1), h1⟩⟩
        · exact ⟨_, .inr ⟨rfl, rfl⟩⟩
    inboxes := fun k m hk => by
      rcases (hm k m).mp hk with ⟨-, h1⟩ | ⟨-, rfl⟩
      · exact h.inboxes k m h1
      · exact .nil
    busy := fun k m hk => by
      rcases (hm k m).mp hk with ⟨-, h1⟩ | ⟨-, rfl⟩
      · exact h.busy k m h1
      · exact fun _ => rfl
    idleOnce := fun k m hk => by
      rcases (hm k m).mp hk with ⟨-, h1⟩ | ⟨-, rfl⟩
      · exact h.idleOnce k m h1
      · exact .nil
    idle := fun k m hk => by
      rcases (hm k m).mp hk with ⟨-, h1⟩ | ⟨-, rfl⟩
      · exact h.idle k m h1
      · exact fun _ hi => nomatch hi
    memberNames := fun k m hk => by
      rcases (hm k m).mp hk with ⟨-, h1⟩ | ⟨rfl, rfl⟩
      · obtain ⟨i, h2, h3⟩ := h.memberNames k m h1; exact ⟨i, .tail _ h2, h3⟩
      · exact ⟨items, .head _, rfl⟩
    lineNames := fun n l hl => by obtain ⟨i, h2, h3⟩ := h.lineNames n l hl; exact ⟨i, .tail _ h2, h3⟩
    joinedOnce := List.pairwise_cons.mpr ⟨fun p hp => by
      have := h.joinedBefore p hp; rw [← hq] at this; exact (Nat.ne_of_lt this).symm, h.joinedOnce⟩
    joinedBefore := fun p hp => by
      have : (g.h.queue.join shape).nextWorker = g.h.queue.nextWorker + 1 := rfl
      show _ < (g.h.queue.join shape).nextWorker
      rw [this]
      rcases List.mem_cons.mp hp with rfl | hp
      · rw [hq]; exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (h.joinedBefore p hp)
    wentNames := fun y hy => let ⟨k, i, h1, h2⟩ := h.wentNames y hy; ⟨k, i, .tail _ h1, h2⟩
    shapes := fun p hp => by
      simp only [Schedule.Queue.join, List.map_append, List.mem_append, List.map_cons, List.map_nil,
        List.mem_singleton] at hp
      rcases hp with hp | rfl
      · obtain ⟨i, h1, h2⟩ := h.shapes p hp; exact ⟨i, .tail _ h1, h2⟩
      · exact ⟨items, .head _, hs⟩
    workEntry := hase ▸ h.workEntry
    tokens := fun k k' m m' h1 h2 he => by
      rcases (hm k m).mp h1 with ⟨-, h1⟩ | ⟨rfl, rfl⟩ <;> rcases (hm k' m').mp h2 with ⟨-, h2⟩ | ⟨rfl, rfl⟩
      · exact h.tokens _ _ _ _ h1 h2 he
      · exact absurd he (ht _ _ h1)
      · exact absurd he.symm (ht _ _ h2)
      · rfl
    fresh := fun k m hk => by
      rcases (hm k m).mp hk with ⟨-, h1⟩ | ⟨-, rfl⟩
      · exact h.fresh k m h1
      · exact hg }

/-- An action comes, and is nowhere. -/
theorem Good.newJob (h : Good s g todo loose) (to : J) (wanted : Platform.Wanted) (left : Bool)
    {request : device_request} (hr : wanted.asked.request s.names = .ok (request, s.names)) :
    Good { s with nextJob := s.nextJob + 1, jobs := s.jobs.insert s.nextJob { to, wanted, request, unwanted := left } }
      { g with arrived := (s.nextJob, to, wanted) :: g.arrived, left := if left then s.nextJob :: g.left else g.left }
      todo (s.nextJob :: loose) := by
  have hold (i : Nat) (x : Job J) (hx : s.jobs[i]? = some x) : i < s.nextJob := (h.known i).mpr (.inl ⟨x, hx⟩)
  have hjob (i : Nat) (x : Job J) :
      (s.jobs.insert s.nextJob ({ to, wanted, request, unwanted := left } : Job J))[i]? = some x ↔
      (i ≠ s.nextJob ∧ s.jobs[i]? = some x) ∨ i = s.nextJob ∧ x = { to, wanted, request, unwanted := left } := by
    simp only [Std.TreeMap.getElem?_insert, Std.LawfulEqCmp.compare_eq_iff_eq]
    by_cases hk : s.nextJob = i
    · simp [hk, eq_comm]
    · simp [hk, Ne.symm hk]
  have hns : ∀ k p w, s.Has k p w → w.job ≠ s.nextJob := fun k p w hp => by
    obtain ⟨x, hx, -⟩ := h.works k p w hp; exact Nat.ne_of_lt (hold _ _ hx)
  have hnn : s.nextJob ∉ s.answers ++ g.before := fun hm => Nat.lt_irrefl _ ((h.known _).mpr (.inr hm))
  exact { h with
    known := fun i => by
      have a := h.known i
      show _ ↔ _ ∨ i ∈ s.answers ++ g.before
      simp only [hjob]
      constructor
      · intro hi
        by_cases hk : i = s.nextJob
        · exact .inl ⟨_, .inr ⟨hk, rfl⟩⟩
        · rcases a.mp (by have : i < s.nextJob + 1 := hi; omega) with ⟨x, hx⟩ | hx
          · exact .inl ⟨x, .inl ⟨hk, hx⟩⟩
          · exact .inr hx
      · rintro (⟨x, ⟨-, hx⟩ | ⟨rfl, -⟩⟩ | hx)
        · exact Nat.lt_succ_of_lt (a.mpr (.inl ⟨x, hx⟩))
        · exact Nat.lt_succ_self _
        · exact Nat.lt_succ_of_lt (a.mpr (.inr hx))
    still := fun i x hx => by
      rcases (hjob i x).mp hx with ⟨-, hx⟩ | ⟨rfl, rfl⟩
      · obtain ⟨a, b, c⟩ := h.still i x hx; exact ⟨a, .tail _ b, c⟩
      · refine ⟨hnn, .head _, (List.count_eq_zero.mpr fun hm => ?_).symm⟩
        exact Nat.lt_irrefl _ (h.failedBefore _ hm)
    told := fun e he => by obtain ⟨w, hw⟩ := h.told e he; exact ⟨w, .tail _ hw⟩
    fewer := fun i x hx hl => by
      rcases (hjob i x).mp hx with ⟨-, hx⟩ | ⟨rfl, rfl⟩
      · exact h.fewer i x hx fun hm => hl (.tail _ hm)
      · exact absurd (.head _) hl
    wanted := fun i x hx hn => by
      rcases (hjob i x).mp hx with ⟨-, hx⟩ | ⟨rfl, rfl⟩
      · exact h.wanted i x hx hn
      · exact absurd rfl hn
    left := fun i hi => by
      have hi : i ∈ g.left ∨ i = s.nextJob ∧ left = true := by
        cases left with
        | true => exact (List.mem_cons.mp hi).elim (fun e => .inr ⟨e, rfl⟩) .inl
        | false => exact .inl hi
      refine ⟨?_, fun x hx => ?_⟩
      · rcases hi with hi | ⟨rfl, -⟩
        · exact Nat.lt_succ_of_lt (h.left i hi).1
        · exact Nat.lt_succ_self _
      · rcases (hjob i x).mp hx with ⟨hne, hx⟩ | ⟨rfl, rfl⟩ <;> rcases hi with hi | ⟨e, hl⟩
        · exact (h.left i hi).2 x hx
        · exact absurd e hne
        · exact absurd (h.left _ hi).1 (Nat.lt_irrefl _)
        · exact hl
    waits := fun n i => by
      rw [h.waits n i]; simp only [hjob]
      constructor
      · rintro ⟨x, hx, hn⟩; exact ⟨x, .inl ⟨Nat.ne_of_lt (hold _ _ hx), hx⟩, hn⟩
      · rintro ⟨x, ⟨-, hx⟩ | ⟨-, rfl⟩, hn⟩
        · exact ⟨x, hx, hn⟩
        · cases hn
    works := fun k p w hp => by
      obtain ⟨x, hx, hn⟩ := h.works k p w hp
      exact ⟨x, (hjob _ _).mpr (.inl ⟨hns k p w hp, hx⟩), hn⟩
    placed := fun i x hx hn => by
      rcases (hjob i x).mp hx with ⟨-, hx⟩ | ⟨rfl, rfl⟩
      · exact (h.placed i x hx hn).imp_left (.tail _)
      · exact .inl (.head _)
    nowhere := fun i hi => by
      rcases List.mem_cons.mp hi with rfl | hi
      · exact ⟨⟨_, (hjob _ _).mpr (.inr ⟨rfl, rfl⟩), rfl⟩, hns⟩
      · obtain ⟨⟨x, hx, hn⟩, hp⟩ := h.nowhere i hi
        exact ⟨⟨x, (hjob _ _).mpr (.inl ⟨Nat.ne_of_lt (hold _ _ hx), hx⟩), hn⟩, hp⟩
    looseOnce := List.nodup_cons.mpr ⟨fun hm => by
      obtain ⟨⟨x, hx, -⟩, -⟩ := h.nowhere _ hm; exact Nat.lt_irrefl _ (hold _ _ hx), h.looseOnce⟩
    failedBefore := fun i hi => Nat.lt_succ_of_lt (h.failedBefore i hi)
    arrivedBefore := fun p hp => by
      rcases List.mem_cons.mp hp with rfl | hp
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (h.arrivedBefore p hp)
    arrivedOnce := List.pairwise_cons.mpr ⟨fun p hp => (Nat.ne_of_lt (h.arrivedBefore p hp)).symm, h.arrivedOnce⟩
    asks := fun i x hx => by
      rcases (hjob i x).mp hx with ⟨-, hx⟩ | ⟨rfl, rfl⟩
      · exact h.asks i x hx
      · exact hr
    entry := fun i x hx n hn => by
      rcases (hjob i x).mp hx with ⟨-, hx⟩ | ⟨rfl, rfl⟩
      · exact h.entry i x hx n hn
      · cases hn
    keyed := fun i x hx n hn => by
      rcases (hjob i x).mp hx with ⟨-, hx⟩ | ⟨rfl, rfl⟩
      · exact h.keyed i x hx n hn
      · cases hn
    workEntry := fun k p w hp x hx => by
      rcases (hjob _ x).mp hx with ⟨-, hx⟩ | ⟨e, -⟩
      · exact h.workEntry k p w hp x hx
      · exact absurd e (hns k p w hp)
    leftOnly := fun i x hx hu => by
      rcases (hjob i x).mp hx with ⟨-, hx⟩ | ⟨rfl, rfl⟩
      · have := h.leftOnly i x hx hu
        split
        · exact .tail _ this
        · exact this
      · obtain rfl : left = true := hu; exact .head _
    reason := fun e he => (h.reason e he).imp_left fun ⟨h1, h2⟩ => ⟨h1, by
      split
      · exact .tail _ h2
      · exact h2⟩ }

/-- An action comes, and is answered right away. -/
theorem Good.refuse (h : Good s g todo loose) (to : J) (wanted : Platform.Wanted) (left : Bool)
    (refusal : Execution.Performed) (hwhy : g.why (s.nextJob, to, refusal)) :
    Good { s with nextJob := s.nextJob + 1, out := .answer s.nextJob to refusal :: s.out }
      { g with arrived := (s.nextJob, to, wanted) :: g.arrived, left := if left then s.nextJob :: g.left else g.left }
      todo loose := by
  have hold (i : Nat) (x : Job J) (hx : s.jobs[i]? = some x) : i < s.nextJob := (h.known i).mpr (.inl ⟨x, hx⟩)
  have hnn : s.nextJob ∉ s.answers ++ g.before := fun hm => Nat.lt_irrefl _ ((h.known _).mpr (.inr hm))
  have ha : ({ s with nextJob := s.nextJob + 1, out := .answer s.nextJob to refusal :: s.out } : State J W).answers =
      s.nextJob :: s.answers := rfl
  have more {i : Nat} (hi : i ∈ g.left) : i ∈ if left then s.nextJob :: g.left else g.left := by
    split
    · exact .tail _ hi
    · exact hi
  exact { h with
    known := fun i => by
      have a := h.known i
      rw [ha, List.cons_append, List.mem_cons]
      show i < s.nextJob + 1 ↔ _
      constructor
      · intro hi
        by_cases hk : i = s.nextJob
        · exact .inr (.inl hk)
        · exact (a.mp (by omega)).imp_right .inr
      · rintro (hx | rfl | hx)
        · exact Nat.lt_succ_of_lt (a.mpr (.inl hx))
        · exact Nat.lt_succ_self _
        · exact Nat.lt_succ_of_lt (a.mpr (.inr hx))
    once := by rw [ha]; exact List.nodup_cons.mpr ⟨hnn, h.once⟩
    still := fun i x hx => by
      obtain ⟨a, b, c⟩ := h.still i x hx
      rw [ha]; exact ⟨by simpa [Nat.ne_of_lt (hold i x hx)] using a, .tail _ b, c⟩
    told := fun e he => by
      rcases List.mem_cons.mp he with rfl | he
      · exact ⟨_, .head _⟩
      · obtain ⟨w, hw⟩ := h.told e he; exact ⟨w, .tail _ hw⟩
    left := fun i hi => by
      have hi : i ∈ g.left ∨ i = s.nextJob := by
        cases left with
        | true => exact (List.mem_cons.mp hi).symm
        | false => exact .inl hi
      rcases hi with hi | rfl
      · exact ⟨Nat.lt_succ_of_lt (h.left i hi).1, (h.left i hi).2⟩
      · exact ⟨Nat.lt_succ_self _, fun x hx => absurd (hold _ x hx) (Nat.lt_irrefl _)⟩
    failedBefore := fun i hi => Nat.lt_succ_of_lt (h.failedBefore i hi)
    arrivedBefore := fun p hp => by
      rcases List.mem_cons.mp hp with rfl | hp
      · exact Nat.lt_succ_self _
      · exact Nat.lt_succ_of_lt (h.arrivedBefore p hp)
    arrivedOnce := List.pairwise_cons.mpr ⟨fun p hp => (Nat.ne_of_lt (h.arrivedBefore p hp)).symm, h.arrivedOnce⟩
    leftOnly := fun i x hx hu => more (h.leftOnly i x hx hu)
    reason := fun e he => by
      rcases List.mem_cons.mp he with rfl | he
      · exact .inr (.inr hwhy)
      · exact (h.reason e he).imp_left fun ⟨h1, h2⟩ => ⟨h1, more h2⟩ }

/-- A job that is with a worker, or nowhere, is no longer wanted. -/
theorem Good.unwant (h : Good s g todo loose) {id : Nat} (hn : ∀ j, s.jobs[id]? = some j → j.number = none) :
    Good { s with jobs := s.jobs.modify id ({ · with unwanted := true }) }
      { g with left := if id < s.nextJob then id :: g.left else g.left } todo loose := by
  have hjob (i : Nat) (x : Job J) : (s.jobs.modify id ({ · with unwanted := true }))[i]? = some x ↔
      ∃ y, s.jobs[i]? = some y ∧ x = if i = id then { y with unwanted := true } else y := by
    simp only [Std.TreeMap.getElem?_modify, Std.LawfulEqCmp.compare_eq_iff_eq]
    by_cases hk : id = i
    · subst hk; cases s.jobs[id]? <;> simp [eq_comm]
    · simp [hk, Ne.symm hk]
  have keep {P : Job J → Prop} (hP : ∀ y, P { y with unwanted := true } ↔ P y) (i : Nat) :
      (∃ x, (s.jobs.modify id ({ · with unwanted := true }))[i]? = some x ∧ P x) ↔ ∃ x, s.jobs[i]? = some x ∧ P x := by
    simp only [hjob]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, hp⟩
      refine ⟨y, hy, ?_⟩; split at hp
      · exact (hP y).mp hp
      · exact hp
    · rintro ⟨y, hy, hp⟩
      refine ⟨_, ⟨y, hy, rfl⟩, ?_⟩; split
      · exact (hP y).mpr hp
      · exact hp
  have more {i : Nat} (hi : i ∈ g.left) : i ∈ if id < s.nextJob then id :: g.left else g.left := by
    split
    · exact .tail _ hi
    · exact hi
  exact { h with
    known := fun i => by
      have := keep (P := fun _ => True) (fun _ => Iff.rfl) i
      simp only [and_true] at this
      exact (h.known i).trans (or_congr this.symm Iff.rfl)
    still := fun i x hx => by
      obtain ⟨y, hy, rfl⟩ := (hjob i x).mp hx
      have := h.still i y hy
      by_cases e : i = id
      · rw [if_pos e]; exact this
      · rw [if_neg e]; exact this
    fewer := fun i x hx hl => by
      obtain ⟨y, hy, rfl⟩ := (hjob i x).mp hx
      have := h.fewer i y hy hl
      by_cases e : i = id
      · rw [if_pos e]; exact this
      · rw [if_neg e]; exact this
    wanted := fun i x hx hne => by
      obtain ⟨y, hy, rfl⟩ := (hjob i x).mp hx
      by_cases e : i = id
      · subst e; rw [if_pos rfl] at hne; exact absurd (hn y hy) hne
      · rw [if_neg e] at hne ⊢; exact h.wanted i y hy hne
    left := fun i hi => by
      have hi : i ∈ g.left ∨ i = id ∧ id < s.nextJob := by
        simp only at hi; split at hi
        · rename_i hlt; exact (List.mem_cons.mp hi).elim (fun e => .inr ⟨e, hlt⟩) .inl
        · exact .inl hi
      refine ⟨hi.elim (fun hi => (h.left i hi).1) fun ⟨e, hlt⟩ => e ▸ hlt, fun x hx => ?_⟩
      obtain ⟨y, hy, rfl⟩ := (hjob i x).mp hx
      by_cases e : i = id
      · rw [if_pos e]
      · rw [if_neg e]; exact (h.left i (hi.resolve_right fun hi => e hi.1)).2 y hy
    waits := fun n i => (h.waits n i).trans (keep (P := fun x => x.number = some n) (fun _ => Iff.rfl) i).symm
    works := fun k p w hp => (keep (P := fun x => x.number = none) (fun _ => Iff.rfl) _).mpr (h.works k p w hp)
    placed := fun i x hx hxn => by
      obtain ⟨y, hy, rfl⟩ := (hjob i x).mp hx
      exact h.placed i y hy (by split at hxn <;> exact hxn)
    nowhere := fun i hi =>
      ⟨(keep (P := fun x => x.number = none) (fun _ => Iff.rfl) _).mpr (h.nowhere i hi).1, (h.nowhere i hi).2⟩
    asks := fun i x hx => by
      obtain ⟨y, hy, rfl⟩ := (hjob i x).mp hx
      have := h.asks i y hy
      by_cases e : i = id
      · rw [if_pos e]; exact this
      · rw [if_neg e]; exact this
    entry := fun i x hx n hxn => by
      obtain ⟨y, hy, rfl⟩ := (hjob i x).mp hx
      have := h.entry i y hy n
      by_cases e : i = id
      · rw [if_pos e] at hxn ⊢; exact this hxn
      · rw [if_neg e] at hxn ⊢; exact this hxn
    keyed := fun i x hx n hxn => by
      obtain ⟨y, hy, rfl⟩ := (hjob i x).mp hx
      have := h.keyed i y hy n
      by_cases e : i = id
      · rw [if_pos e] at hxn ⊢; exact this hxn
      · rw [if_neg e] at hxn ⊢; exact this hxn
    workEntry := fun k p w hp x hx => by
      obtain ⟨y, hy, rfl⟩ := (hjob _ x).mp hx
      have := h.workEntry k p w hp y hy
      by_cases e : w.job = id
      · rw [if_pos e]; exact this
      · rw [if_neg e]; exact this
    leftOnly := fun i x hx hu => by
      obtain ⟨y, hy, rfl⟩ := (hjob i x).mp hx
      by_cases e : i = id
      · subst e; rw [if_pos ((h.known i).mpr (.inl ⟨y, hy⟩))]; exact .head _
      · rw [if_neg e] at hu; exact more (h.leftOnly i y hy hu)
    reason := fun e he => (h.reason e he).imp_left fun ⟨h1, h2⟩ => ⟨h1, more h2⟩ }

/-- A worker went away while it ran a job, which is nowhere now. -/
theorem Good.blame {id : Nat} (h : Good s g todo (id :: loose)) {j : Job J} (hj : s.jobs[id]? = some j)
    (hf : j.lost < MAX_LOST_WORKERS.toNat) (began : Bool) :
    Good { s with jobs := s.jobs.modify id fun job => { job with lost := job.lost + if began then 1 else 0 } }
      { g with failed := (if began then [id] else []) ++ g.failed } todo (id :: loose) := by
  have hjob (i : Nat) (x : Job J) : (s.jobs.modify id fun job =>
      { job with lost := job.lost + if began then 1 else 0 })[i]? = some x ↔
      ∃ y, s.jobs[i]? = some y ∧ x = if i = id then { y with lost := y.lost + if began then 1 else 0 } else y := by
    simp only [Std.TreeMap.getElem?_modify, Std.LawfulEqCmp.compare_eq_iff_eq]
    by_cases hk : id = i
    · subst hk; cases s.jobs[id]? <;> simp [eq_comm]
    · simp [hk, Ne.symm hk]
  have keep {P : Job J → Prop} (hP : ∀ y n, P { y with lost := n } ↔ P y) (i : Nat) :
      (∃ x, (s.jobs.modify id fun job => { job with lost := job.lost + if began then 1 else 0 })[i]? = some x ∧ P x) ↔
      ∃ x, s.jobs[i]? = some x ∧ P x := by
    simp only [hjob]
    constructor
    · rintro ⟨_, ⟨y, hy, rfl⟩, hp⟩
      refine ⟨y, hy, ?_⟩; split at hp
      · exact (hP y _).mp hp
      · exact hp
    · rintro ⟨y, hy, hp⟩
      refine ⟨_, ⟨y, hy, rfl⟩, ?_⟩; split
      · exact (hP y _).mpr hp
      · exact hp
  have hc (i : Nat) : ((if began then [id] else []) ++ g.failed).count i =
      g.failed.count i + if i = id then if began then 1 else 0 else 0 := by
    rw [List.count_append]
    by_cases hi : i = id
    · subst hi; cases began <;> simp [Nat.add_comm]
    · cases began <;> simp [hi, List.count_cons, Ne.symm hi]
  have few (i : Nat) : ((if began then [id] else []) ++ g.failed).count i ≤ MAX_LOST_WORKERS.toNat := by
    rw [hc i]
    have := h.few i
    split
    · rename_i e; subst e
      have := (h.still _ j hj).2.2
      split <;> omega
    · exact this
  exact { h with
    known := fun i => by
      have := keep (P := fun _ => True) (fun _ _ => Iff.rfl) i
      simp only [and_true] at this
      exact (h.known i).trans (or_congr this.symm Iff.rfl)
    still := fun i x hx => by
      obtain ⟨y, hy, rfl⟩ := (hjob i x).mp hx
      obtain ⟨a, b, c⟩ := h.still i y hy
      rw [hc i, ← c]
      by_cases e : i = id
      · rw [if_pos e, if_pos e]; exact ⟨a, b, rfl⟩
      · rw [if_neg e, if_neg e]; exact ⟨a, b, rfl⟩
    few := few
    fewer := fun i x hx hl => by
      obtain ⟨y, hy, rfl⟩ := (hjob i x).mp hx
      have hne : i ≠ id := fun e => hl (e ▸ .head _)
      rw [if_neg hne]; exact h.fewer i y hy hl
    wanted := fun i x hx hne => by
      obtain ⟨y, hy, rfl⟩ := (hjob i x).mp hx
      by_cases e : i = id
      · rw [if_pos e] at hne ⊢; exact h.wanted i y hy hne
      · rw [if_neg e] at hne ⊢; exact h.wanted i y hy hne
    left := fun i hi => ⟨(h.left i hi).1, fun x hx => by
      obtain ⟨y, hy, rfl⟩ := (hjob i x).mp hx
      have := (h.left i hi).2 y hy
      by_cases e : i = id
      · rw [if_pos e]; exact this
      · rw [if_neg e]; exact this⟩
    waits := fun n i => (h.waits n i).trans (keep (P := fun x => x.number = some n) (fun _ _ => Iff.rfl) i).symm
    works := fun k p w hp => (keep (P := fun x => x.number = none) (fun _ _ => Iff.rfl) _).mpr (h.works k p w hp)
    placed := fun i x hx hxn => by
      obtain ⟨y, hy, rfl⟩ := (hjob i x).mp hx
      exact h.placed i y hy (by split at hxn <;> exact hxn)
    nowhere := fun i hi =>
      ⟨(keep (P := fun x => x.number = none) (fun _ _ => Iff.rfl) _).mpr (h.nowhere i hi).1, (h.nowhere i hi).2⟩
    failedBefore := fun i hi => by
      rcases List.mem_append.mp hi with hi | hi
      · split at hi
        · rw [List.mem_singleton.mp hi]; exact (h.known id).mpr (.inl ⟨j, hj⟩)
        · cases hi
      · exact h.failedBefore i hi
    asks := fun i x hx => by
      obtain ⟨y, hy, rfl⟩ := (hjob i x).mp hx
      have := h.asks i y hy
      by_cases e : i = id
      · rw [if_pos e]; exact this
      · rw [if_neg e]; exact this
    entry := fun i x hx n hxn => by
      obtain ⟨y, hy, rfl⟩ := (hjob i x).mp hx
      have := h.entry i y hy n
      by_cases e : i = id
      · rw [if_pos e] at hxn ⊢; exact this hxn
      · rw [if_neg e] at hxn ⊢; exact this hxn
    keyed := fun i x hx n hxn => by
      obtain ⟨y, hy, rfl⟩ := (hjob i x).mp hx
      have := h.keyed i y hy n
      by_cases e : i = id
      · rw [if_pos e] at hxn ⊢; exact this hxn
      · rw [if_neg e] at hxn ⊢; exact this hxn
    workEntry := fun k p w hp x hx => by
      obtain ⟨y, hy, rfl⟩ := (hjob _ x).mp hx
      have := h.workEntry k p w hp y hy
      by_cases e : w.job = id
      · rw [if_pos e]; exact this
      · rw [if_neg e]; exact this
    leftOnly := fun i x hx hu => by
      obtain ⟨y, hy, rfl⟩ := (hjob i x).mp hx
      have := h.leftOnly i y hy
      by_cases e : i = id
      · rw [if_pos e] at hu; exact this hu
      · rw [if_neg e] at hu; exact this hu
    reason := fun e he => (h.reason e he).imp_right <| .imp_left fun ⟨h1, h2⟩ =>
      ⟨Nat.le_antisymm (few _) (by rw [hc, ← h1]; exact Nat.le_add_right _ _), h2⟩ }

/-- A job that waits is answered, and waits no more. -/
theorem Good.dismissed (h : Good s g [] loose) {id number : Nat} {j : Job J} (hj : s.jobs[id]? = some j)
    (hn : j.number = some number) (leaving : Bool) (p : Execution.Performed)
    (hwhy : (leaving = true ∧ p = abandoned) ∨ g.why (id, j.to, p)) :
    Good (({ s with queue := s.queue.leave number, waiting := s.waiting.erase number } : State J W).answer id p)
      { g with h := g.h.next (.leave number), left := bif leaving then id :: g.left else g.left } [] loose := by
  have hidl : id ∉ g.left := fun hi => by
    have h1 := (h.left id hi).2 j hj
    have h2 := h.wanted id j hj (by rw [hn]; exact Option.some_ne_none _)
    rw [h1] at h2; cases h2
  have hmore {i : Nat} (hi : i ∈ g.left) : i ∈ bif leaving then id :: g.left else g.left := by
    cases leaving
    · exact hi
    · exact .tail _ hi
  have hleft {i : Nat} (hi : i ∈ bif leaving then id :: g.left else g.left) : (i = id ∧ leaving = true) ∨ i ∈ g.left := by
    cases leaving
    · exact .inr hi
    · exact (List.mem_cons.mp hi).imp_left fun e => ⟨e, rfl⟩
  obtain ⟨events, e⟩ := h.past
  have hq := h.queue
  have hwa := Schedule.waits_leave events number
  rw [← e] at hwa
  have hh (k) := Schedule.here_leave g.h number k
  have hw := (h.waits number id).mpr ⟨j, hj, hn⟩
  obtain ⟨r, hr⟩ := ((h.inQueue number).mp ⟨id, hw⟩).resolve_right (by simp)
  have hns : ∀ s ∈ g.h.starts, s.action ≠ number := by
    have := (Schedule.waits_iff events number).mp ⟨r, e ▸ hr⟩
    exact e ▸ this.2.1
  have hnw : ∀ k p w, s.Has k p w → w.job ≠ id := fun k p w hp e => by
    obtain ⟨x, hx, hxn⟩ := h.works k p w hp
    rw [e, hj] at hx; obtain rfl := Option.some.inj hx; rw [hn] at hxn; cases hxn
  have hnl : id ∉ loose := fun hm => by
    obtain ⟨⟨x, hx, hxn⟩, -⟩ := h.nowhere id hm
    rw [hj] at hx; obtain rfl := Option.some.inj hx; rw [hn] at hxn; cases hxn
  -- As if it had been nowhere for a moment.
  have hjob (i : Nat) (x : Job J) : (s.jobs.insert id { j with number := none, unwanted := leaving })[i]? = some x ↔
      (i ≠ id ∧ s.jobs[i]? = some x) ∨ i = id ∧ x = { j with number := none, unwanted := leaving } := by
    simp only [Std.TreeMap.getElem?_insert, Std.LawfulEqCmp.compare_eq_iff_eq]
    by_cases hk : id = i
    · simp [hk, eq_comm]
    · simp [hk, Ne.symm hk]
  have mid : Good { s with
      queue := s.queue.leave number, waiting := s.waiting.erase number
      jobs := s.jobs.insert id { j with number := none, unwanted := leaving } }
      { g with h := g.h.next (.leave number), left := bif leaving then id :: g.left else g.left } [] (id :: loose) := { h with
    past := ⟨events ++ [.leave number], by rw [Schedule.after_next, e]⟩
    grows := grown h.grows (.leave number)
    queue := by simp only [History.next, hq]
    known := fun i => by
      refine (h.known i).trans (or_congr ?_ Iff.rfl)
      simp only [hjob]
      by_cases hi : i = id
      · subst hi; simp [hj]
      · simp [hi]
    still := fun i x hx => by
      rcases (hjob i x).mp hx with ⟨-, hx⟩ | ⟨rfl, rfl⟩
      · exact h.still i x hx
      · exact h.still i j hj
    fewer := fun i x hx hl => by
      rcases (hjob i x).mp hx with ⟨-, hx⟩ | ⟨rfl, rfl⟩
      · exact h.fewer i x hx fun hm => hl (.tail _ hm)
      · exact absurd (.head _) hl
    wanted := fun i x hx hne => by
      rcases (hjob i x).mp hx with ⟨-, hx⟩ | ⟨rfl, rfl⟩
      · exact h.wanted i x hx hne
      · exact absurd rfl hne
    left := fun i hi => by
      rcases hleft hi with ⟨rfl, hl⟩ | hin
      · refine ⟨(h.known i).mpr (.inl ⟨j, hj⟩), fun x hx => ?_⟩
        rcases (hjob i x).mp hx with ⟨hne, -⟩ | ⟨-, rfl⟩
        · exact absurd rfl hne
        · exact hl
      · refine ⟨(h.left i hin).1, fun x hx => ?_⟩
        rcases (hjob i x).mp hx with ⟨-, hx⟩ | ⟨e, -⟩
        · exact (h.left i hin).2 x hx
        · exact absurd (e ▸ hin) hidl
    waits := fun n i => by
      simp only [hjob, Std.TreeMap.getElem?_erase, Std.LawfulEqCmp.compare_eq_iff_eq]
      have a := h.waits n i
      constructor
      · intro hx
        split at hx
        · cases hx
        · rename_i hne
          obtain ⟨x, hx, hxn⟩ := a.mp hx
          refine ⟨x, .inl ⟨?_, hx⟩, hxn⟩
          rintro rfl; rw [hj] at hx; obtain rfl := Option.some.inj hx; rw [hn] at hxn; exact hne (Option.some.inj hxn)
      · rintro ⟨x, ⟨hne, hx⟩ | ⟨-, rfl⟩, hxn⟩
        · have := a.mpr ⟨x, hx, hxn⟩
          split
          · rename_i e; subst e; rw [hw] at this; exact absurd (Option.some.inj this).symm hne
          · exact this
        · cases hxn
    inQueue := fun n => by
      have a := h.inQueue n
      rw [hwa n]
      simp only [List.not_mem_nil, false_and, exists_false, or_false] at a ⊢
      rw [← a]
      simp only [Std.TreeMap.getElem?_erase, Std.LawfulEqCmp.compare_eq_iff_eq]
      by_cases hk : number = n
      · simp [hk]
      · simp [hk, Ne.symm hk]
    works := fun k p w hp => by
      obtain ⟨x, hx, hxn⟩ := h.works k p w hp
      exact ⟨x, (hjob _ _).mpr (.inl ⟨hnw k p w hp, hx⟩), hxn⟩
    placed := fun i x hx hxn => by
      rcases (hjob i x).mp hx with ⟨-, hx⟩ | ⟨rfl, rfl⟩
      · exact (h.placed i x hx hxn).imp_left (.tail _)
      · exact .inl (.head _)
    nowhere := fun i hi => by
      rcases List.mem_cons.mp hi with rfl | hi
      · exact ⟨⟨_, (hjob _ _).mpr (.inr ⟨rfl, rfl⟩), rfl⟩, hnw⟩
      · obtain ⟨⟨x, hx, hxn⟩, hp⟩ := h.nowhere i hi
        exact ⟨⟨x, (hjob _ _).mpr (.inl ⟨fun e => hnl (e ▸ hi), hx⟩), hxn⟩, hp⟩
    looseOnce := List.nodup_cons.mpr ⟨hnl, h.looseOnce⟩
    running := fun k p w hp hm => List.mem_filter.mpr
      ⟨h.running k p w hp hm, by simpa using hns _ (h.started k p w hp).1⟩
    taken := fun r hr => h.taken r (List.mem_filter.mp hr).1
    todoRuns := fun _ ht => nomatch ht
    members := fun k => (h.members k).trans (hh k).symm
    asks := fun i x hx => by
      rcases (hjob i x).mp hx with ⟨-, hx⟩ | ⟨rfl, rfl⟩
      · exact h.asks i x hx
      · exact h.asks i j hj
    shapes := by rw [Schedule.leave_same]; exact h.shapes
    entry := fun i x hx n hxn => by
      rcases (hjob i x).mp hx with ⟨-, hx⟩ | ⟨rfl, rfl⟩
      · exact h.entry i x hx n hxn
      · cases hxn
    keyed := fun i x hx n hxn => by
      rcases (hjob i x).mp hx with ⟨-, hx⟩ | ⟨rfl, rfl⟩
      · exact h.keyed i x hx n hxn
      · cases hxn
    workEntry := fun k p w hp x hx => by
      rcases (hjob _ x).mp hx with ⟨-, hx⟩ | ⟨e, -⟩
      · exact h.workEntry k p w hp x hx
      · exact absurd e (hnw k p w hp)
    leftOnly := fun i x hx hu => by
      rcases (hjob i x).mp hx with ⟨-, hx⟩ | ⟨rfl, rfl⟩
      · exact hmore (h.leftOnly i x hx hu)
      · obtain rfl : leaving = true := hu
        exact .head _
    reason := fun e he => (h.reason e he).imp_left fun ⟨h1, h2⟩ => ⟨h1, hmore h2⟩ }
  refine Good.answer_same
    (s := { s with queue := s.queue.leave number, waiting := s.waiting.erase number }) mid hj rfl p fun x hx => ?_
  obtain rfl : j = x := Option.some.inj (hj.symm.trans hx)
  rcases hwhy with ⟨rfl, rfl⟩ | hw
  · exact .inl ⟨rfl, .head _⟩
  · exact .inr (.inr hw)

/-- What `dismiss` does to an action that waits. -/
theorem dismiss_waiting {id number : Nat} {j : Job J} (hj : s.jobs[id]? = some j) (hn : j.number = some number)
    (p : Execution.Performed) : s.dismiss id p =
      ({ s with queue := s.queue.leave number, waiting := s.waiting.erase number } : State J W).answer id p := by
  simp only [State.dismiss, hj, hn]

/-- Whoever asked for an action that waits has left. -/
theorem Good.withdraw (h : Good s g [] loose) {id number : Nat} {j : Job J} (hj : s.jobs[id]? = some j)
    (hn : j.number = some number) :
    Good (s.dismiss id abandoned) { g with h := g.h.next (.leave number), left := id :: g.left } [] loose :=
  dismiss_waiting hj hn abandoned ▸ h.dismissed hj hn true abandoned (.inl ⟨rfl, rfl⟩)

/-- A line takes the first action in its worker's inbox. -/
theorem Good.pop (h : Good s g [] loose) {line : Nat} {l : Line} {member : Member W} {work : Work} {inbox : List Work}
    (hl : s.lines[line]? = some l) (hw : l.work = none) (hm : s.members[l.worker]? = some member)
    (hi : member.inbox = work :: inbox) :
    Good { s with members := s.members.insert l.worker { member with inbox }
                  lines := s.lines.insert line { l with work := some work } } g [] loose := by
  let s' : State J W := { s with members := s.members.insert l.worker { member with inbox }
                                 lines := s.lines.insert line { l with work := some work } }
  have hhas : s.Has l.worker .inbox work := ⟨member, hm, hi ▸ .head _⟩
  have hin := h.inboxes _ _ hm
  rw [hi, List.map_cons, List.nodup_cons] at hin
  have hidle : member.idle = [] := by
    by_cases hd : member.idle = []
    · exact hd
    · have := h.busy _ _ hm hd; rw [hi] at this; cases this
  have hm' (k : Nat) (m : Member W) : s'.members[k]? = some m ↔ (k ≠ l.worker ∧ s.members[k]? = some m) ∨
      k = l.worker ∧ m = { member with inbox } := by
    simp only [s', Std.TreeMap.getElem?_insert, Std.LawfulEqCmp.compare_eq_iff_eq]
    by_cases hk : l.worker = k
    · simp [hk, eq_comm]
    · simp [hk, Ne.symm hk]
  have hl' (n : Nat) (x : Line) : s'.lines[n]? = some x ↔ (n ≠ line ∧ s.lines[n]? = some x) ∨
      n = line ∧ x = { l with work := some work } := by
    simp only [s', Std.TreeMap.getElem?_insert, Std.LawfulEqCmp.compare_eq_iff_eq]
    by_cases hk : line = n
    · simp [hk, eq_comm]
    · simp [hk, Ne.symm hk]
  have token {k : Nat} {m : Member W} (hk : s'.members[k]? = some m) :
      ∃ n, s.members[k]? = some n ∧ n.token = m.token := by
    rcases (hm' k m).mp hk with ⟨-, h1⟩ | ⟨rfl, rfl⟩
    · exact ⟨m, h1, rfl⟩
    · exact ⟨member, hm, rfl⟩
  have here (k : Nat) : (∃ m, s'.members[k]? = some m) ↔ ∃ m, s.members[k]? = some m := by
    simp only [hm']
    constructor
    · rintro ⟨m, ⟨-, h1⟩ | ⟨rfl, -⟩⟩
      · exact ⟨m, h1⟩
      · exact ⟨_, hm⟩
    · rintro ⟨m, h1⟩
      by_cases hk : k = l.worker
      · exact ⟨_, .inr ⟨hk, rfl⟩⟩
      · exact ⟨m, .inl ⟨hk, h1⟩⟩
  -- It is where another action was not, and is no longer where it was.
  have has {k p w} (hp : s'.Has k p w) :
      (s.Has k p w ∧ w ≠ work ∧ p ≠ .line line) ∨ k = l.worker ∧ p = .line line ∧ w = work := by
    cases p with
    | line n =>
      obtain ⟨x, h1, h2, h3⟩ := hp
      rcases (hl' n x).mp h1 with ⟨hne, h1⟩ | ⟨rfl, rfl⟩
      · have hp : s.Has k (.line n) w := ⟨x, h1, h2, h3⟩
        refine .inl ⟨hp, ?_, by simpa using hne⟩
        rintro rfl; exact nomatch (h.apart _ _ _ _ _ _ hp hhas (.inl rfl)).2.1
      · exact .inr ⟨h2.symm, rfl, (Option.some.inj h3).symm⟩
    | inbox =>
      obtain ⟨m, h1, h2⟩ := hp
      rcases (hm' k m).mp h1 with ⟨hne, h1⟩ | ⟨rfl, rfl⟩
      · have hp : s.Has k .inbox w := ⟨m, h1, h2⟩
        refine .inl ⟨hp, ?_, by simp⟩
        rintro rfl; exact hne (h.apart _ _ _ _ _ _ hp hhas (.inl rfl)).1
      · refine .inl ⟨⟨member, hm, hi ▸ .tail _ h2⟩, ?_, by simp⟩
        rintro rfl; exact hin.1 (List.mem_map_of_mem h2)
  have back {k p w} (hp : s.Has k p w) : ∃ q, s'.Has k q w := by
    cases p with
    | line n =>
      obtain ⟨x, h1, h2, h3⟩ := hp
      refine ⟨.line n, x, (hl' n x).mpr (.inl ⟨?_, h1⟩), h2, h3⟩
      rintro rfl; rw [hl] at h1; obtain rfl := Option.some.inj h1; rw [hw] at h3; cases h3
    | inbox =>
      obtain ⟨m, h1, h2⟩ := hp
      by_cases hk : k = l.worker
      · subst hk
        rw [hm] at h1; obtain rfl := Option.some.inj h1
        rw [hi] at h2
        rcases List.mem_cons.mp h2 with rfl | h2
        · exact ⟨.line line, _, (hl' _ _).mpr (.inr ⟨rfl, rfl⟩), rfl, rfl⟩
        · exact ⟨.inbox, _, (hm' _ _).mpr (.inr ⟨rfl, rfl⟩), h2⟩
      · exact ⟨.inbox, m, (hm' _ _).mpr (.inl ⟨hk, h1⟩), h2⟩
  have old {k p w} (hp : s'.Has k p w) : ∃ q, s.Has k q w := by
    rcases has hp with ⟨hp, -⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨p, hp⟩
    · exact ⟨_, hhas⟩
  exact { h with
    works := fun k p w hp => let ⟨_, hp⟩ := old hp; h.works _ _ _ hp
    apart := fun k k' p q v w hv' hw' he => by
      rcases has hv' with ⟨hv, h1, h2⟩ | ⟨rfl, rfl, rfl⟩ <;> rcases has hw' with ⟨hw, h3, h4⟩ | ⟨rfl, rfl, rfl⟩
      · exact h.apart _ _ _ _ _ _ hv hw he
      · exact absurd (h.apart _ _ _ _ _ _ hv hhas he).2.2 h1
      · exact absurd (h.apart _ _ _ _ _ _ hhas hw he).2.2.symm h3
      · exact ⟨rfl, rfl, rfl⟩
    inboxes := fun k m hk => by
      rcases (hm' k m).mp hk with ⟨-, h1⟩ | ⟨-, rfl⟩
      · exact h.inboxes k m h1
      · exact hin.2
    placed := fun i x hx hxn => (h.placed i x hx hxn).imp_right fun ⟨k, p, w, hp, e⟩ =>
      let ⟨q, hq⟩ := back hp; ⟨k, q, w, hq, e⟩
    nowhere := fun i hi => ⟨(h.nowhere i hi).1, fun k p w hp => let ⟨_, hp⟩ := old hp; (h.nowhere i hi).2 _ _ _ hp⟩
    started := fun k p w hp => let ⟨_, hp⟩ := old hp; h.started _ _ _ hp
    running := fun k p w hp hk => let ⟨_, hp⟩ := old hp; h.running _ _ _ hp ((here k).mp hk)
    taken := fun r hr => (h.taken r hr).imp_right fun ⟨k, p, w, hp, e⟩ => let ⟨q, hq⟩ := back hp; ⟨k, q, w, hq, e⟩
    todoRuns := fun _ ht => nomatch ht
    members := fun k => (here k).trans (h.members k)
    busy := fun k m hk => by
      rcases (hm' k m).mp hk with ⟨-, h1⟩ | ⟨-, rfl⟩
      · exact h.busy k m h1
      · exact fun hd => absurd hidle hd
    idleOnce := fun k m hk => by
      rcases (hm' k m).mp hk with ⟨-, h1⟩ | ⟨-, rfl⟩
      · exact h.idleOnce k m h1
      · exact h.idleOnce _ member hm
    idle := fun k m hk i hin => by
      rcases (hm' k m).mp hk with ⟨hne, h1⟩ | ⟨-, rfl⟩
      · obtain ⟨x, h2, h3, h4⟩ := h.idle k m h1 i hin
        refine ⟨x, (hl' _ _).mpr (.inl ⟨?_, h2⟩), h3, h4⟩
        intro e; rw [e, hl] at h2; obtain rfl := Option.some.inj h2; exact hne h3.symm
      · simp [hidle] at hin
    memberNames := fun k m hk => by
      rcases (hm' k m).mp hk with ⟨-, h1⟩ | ⟨rfl, rfl⟩
      · exact h.memberNames k m h1
      · exact h.memberNames _ member hm
    lines := fun n x hx => by
      rcases (hl' n x).mp hx with ⟨-, h1⟩ | ⟨rfl, rfl⟩
      · exact h.lines n x h1
      · exact h.lines _ l hl
    lineNames := fun n x hx => by
      rcases (hl' n x).mp hx with ⟨-, h1⟩ | ⟨rfl, rfl⟩
      · exact h.lineNames n x h1
      · exact h.lineNames _ l hl
    workEntry := fun k p w hp => let ⟨_, hp⟩ := old hp; h.workEntry _ _ _ hp
    tokens := fun k k' m m' h1 h2 he => by
      obtain ⟨n, h1, e1⟩ := token h1; obtain ⟨n', h2, e2⟩ := token h2
      exact h.tokens _ _ _ _ h1 h2 (e1.trans (he.trans e2.symm))
    fresh := fun k m h1 => by obtain ⟨n, h1, e1⟩ := token h1; exact e1 ▸ h.fresh k n h1 }

/-- A line has nothing to do. -/
theorem Good.rest (h : Good s g [] loose) {line : Nat} {l : Line} {member : Member W} (wake : W)
    (hl : s.lines[line]? = some l) (hw : l.work = none) (hm : s.members[l.worker]? = some member)
    (hi : member.inbox = []) (hn : member.idle.any (·.1 == line) = false) :
    Good { s with members := s.members.insert l.worker { member with idle := (line, wake) :: member.idle } } g [] loose := by
  let s' : State J W :=
    { s with members := s.members.insert l.worker { member with idle := (line, wake) :: member.idle } }
  have hm' (k : Nat) (m : Member W) : s'.members[k]? = some m ↔ (k ≠ l.worker ∧ s.members[k]? = some m) ∨
      k = l.worker ∧ m = { member with idle := (line, wake) :: member.idle } := by
    simp only [s', Std.TreeMap.getElem?_insert, Std.LawfulEqCmp.compare_eq_iff_eq]
    by_cases hk : l.worker = k
    · simp [hk, eq_comm]
    · simp [hk, Ne.symm hk]
  have token {k : Nat} {m : Member W} (hk : s'.members[k]? = some m) :
      ∃ n, s.members[k]? = some n ∧ n.token = m.token := by
    rcases (hm' k m).mp hk with ⟨-, h1⟩ | ⟨rfl, rfl⟩
    · exact ⟨m, h1, rfl⟩
    · exact ⟨member, hm, rfl⟩
  have here (k : Nat) : (∃ m, s'.members[k]? = some m) ↔ ∃ m, s.members[k]? = some m := by
    simp only [hm']
    constructor
    · rintro ⟨m, ⟨-, h1⟩ | ⟨rfl, -⟩⟩
      · exact ⟨m, h1⟩
      · exact ⟨_, hm⟩
    · rintro ⟨m, h1⟩
      by_cases hk : k = l.worker
      · exact ⟨_, .inr ⟨hk, rfl⟩⟩
      · exact ⟨m, .inl ⟨hk, h1⟩⟩
  have has (k p w) : s'.Has k p w ↔ s.Has k p w := by
    cases p with
    | line n => exact Iff.rfl
    | inbox =>
      simp only [State.Has, hm']
      constructor
      · rintro ⟨m, ⟨-, h1⟩ | ⟨-, rfl⟩, h2⟩
        · exact ⟨m, h1, h2⟩
        · rw [hi] at h2; cases h2
      · rintro ⟨m, h1, h2⟩
        refine ⟨m, .inl ⟨?_, h1⟩, h2⟩
        rintro rfl; rw [hm] at h1; obtain rfl := Option.some.inj h1; rw [hi] at h2; cases h2
  have hase : s'.Has = s.Has := by funext k p w; exact propext (has k p w)
  exact { h with
    works := hase ▸ h.works, apart := hase ▸ h.apart, placed := hase ▸ h.placed, nowhere := hase ▸ h.nowhere
    started := hase ▸ h.started, taken := hase ▸ h.taken
    running := fun k p w hp hk => h.running k p w ((has k p w).mp hp) ((here k).mp hk)
    todoRuns := fun _ ht => nomatch ht
    members := fun k => (here k).trans (h.members k)
    inboxes := fun k m hk => by
      rcases (hm' k m).mp hk with ⟨-, h1⟩ | ⟨-, rfl⟩
      · exact h.inboxes k m h1
      · exact h.inboxes _ member hm
    busy := fun k m hk => by
      rcases (hm' k m).mp hk with ⟨-, h1⟩ | ⟨-, rfl⟩
      · exact h.busy k m h1
      · exact fun _ => hi
    idleOnce := fun k m hk => by
      rcases (hm' k m).mp hk with ⟨-, h1⟩ | ⟨-, rfl⟩
      · exact h.idleOnce k m h1
      · refine List.nodup_cons.mpr ⟨fun hx => ?_, h.idleOnce _ _ hm⟩
        obtain ⟨i, h1, h2⟩ := List.mem_map.mp hx
        exact absurd (show member.idle.any (·.1 == line) = true from
          List.any_eq_true.mpr ⟨i, h1, by simpa using h2⟩) (by simp [hn])
    idle := fun k m hk i hin => by
      rcases (hm' k m).mp hk with ⟨-, h1⟩ | ⟨rfl, rfl⟩
      · exact h.idle k m h1 i hin
      · rcases List.mem_cons.mp hin with rfl | hin
        · exact ⟨l, hl, rfl, hw⟩
        · exact h.idle _ _ hm i hin
    memberNames := fun k m hk => by
      rcases (hm' k m).mp hk with ⟨-, h1⟩ | ⟨rfl, rfl⟩
      · exact h.memberNames k m h1
      · exact h.memberNames _ member hm
    workEntry := hase ▸ h.workEntry
    tokens := fun k k' m m' h1 h2 he => by
      obtain ⟨n, h1, e1⟩ := token h1; obtain ⟨n', h2, e2⟩ := token h2
      exact h.tokens _ _ _ _ h1 h2 (e1.trans (he.trans e2.symm))
    fresh := fun k m h1 => by obtain ⟨n, h1, e1⟩ := token h1; exact e1 ▸ h.fresh k n h1 }

/-! ## Steps -/

/-- What is so after a step: the queue's history goes on from what it was, and ends with a start. -/
def Settled (s : State J W) (g : Past J) : Prop :=
  ∃ events, (g.h = Schedule.after (events ++ [.start]) ∧ g.base <+: events ++ [.start]) ∧ Good s g [] []

/-- What is so of a state that a step makes, but for the queue's history. -/
def Steady (s : State J W) (g : Past J) (events : List Schedule.Event) : Prop := Settled s { g with h := events.foldl .next g.h }

theorem Grows.settle {events : List Schedule.Event} (h : Grows s g [] events) : Steady s.start g (events ++ [.start]) := by
  obtain ⟨more, e⟩ := h.grows
  have h' := h.start
  unfold Steady
  rw [List.foldl_append]
  refine ⟨g.base ++ more, ⟨?_, ⟨more ++ [.start], by simp⟩⟩, h'⟩
  rw [Schedule.after_next, ← e]; rfl

theorem Good.settle (h : Good s g [] []) : Steady s.start g [.start] := Grows.settle (events := []) h

theorem Settled.steady (h : Settled s g) : Steady s g [] := h

/-- While nothing is answered yet, there may be any reasons for it. -/
theorem Good.because (h : Good s g todo loose) (ho : s.out = []) (why : Nat × J × Execution.Performed → Prop) :
    Good s { g with why } todo loose := { h with reason := fun e he => by rw [ho] at he; cases he }

theorem admit_ok {s : State J W} {wanted : Platform.Wanted} {request : device_request} {names : Platform.Names}
    (h : s.admit wanted = .ok (request, names)) :
    s.named wanted.asked.request maxAskedNames = .ok (request, names) := by
  unfold State.admit at h
  split at h
  · cases h
  · rename_i r n hn
    repeat' split at h
    all_goals first
      | cases h; exact hn
      | cases h

theorem Settled.arrive (h : Settled s g) (to : J) (wanted : Platform.Wanted) (left : Bool)
    (hwhy : ∀ refusal, s.admit wanted = .error refusal → g.why (s.nextJob, to, refusal)) :
    Steady (s.arrive to wanted left).2 { g with
      arrived := (s.nextJob, to, wanted) :: g.arrived, left := if left then s.nextJob :: g.left else g.left }
      ((Step.arrive to wanted left).queued s) := by
  obtain ⟨events, e, h⟩ := h
  unfold State.arrive Step.queued
  dsimp only
  split
  · rename_i refusal hr
    simp only [hr]
    exact ⟨events, e, h.refuse to wanted left refusal (hwhy _ hr)⟩
  · rename_i request names hr
    simp only [hr]
    obtain ⟨h1, h2⟩ := h.named (Platform.fine_request _) (admit_ok hr)
    have h3 := (h1.newJob to wanted left h2).enter
    have e : ({ s with names, nextJob := s.nextJob + 1,
                       jobs := s.jobs.insert s.nextJob { to, wanted, request, unwanted := left } } : State J W).entered s.nextJob =
        if left then [] else [.arrive request wanted.said] := by
      cases left <;> simp [State.entered, MAX_LOST_WORKERS]
    rw [e] at h3
    exact h3.settle

theorem Good.leaves (h : Good s g todo loose) {id : Nat} (hj : s.jobs[id]? = none) :
    Good s { g with left := if id < s.nextJob then id :: g.left else g.left } todo loose := by
  have more {i : Nat} (hi : i ∈ g.left) : i ∈ if id < s.nextJob then id :: g.left else g.left := by
    split
    · exact .tail _ hi
    · exact hi
  exact { h with
    left := fun i hi => by
      simp only at hi; split at hi
      · rename_i hlt
        rcases List.mem_cons.mp hi with rfl | hi
        · exact ⟨hlt, fun x hx => by rw [hj] at hx; cases hx⟩
        · exact h.left i hi
      · exact h.left i hi
    leftOnly := fun i x hx hu => more (h.leftOnly i x hx hu)
    reason := fun e he => (h.reason e he).imp_left fun ⟨h1, h2⟩ => ⟨h1, more h2⟩ }

theorem Settled.withdraw (h : Settled s g) (id : Nat) :
    Steady (s.withdraw id) { g with left := if g.arrived.any (·.1 == id) then id :: g.left else g.left }
      ((Step.withdraw id).queued s) := by
  obtain ⟨events, e, h⟩ := h
  -- One that came has a number that was given out, and one that is there came.
  have came (hc : g.arrived.any (·.1 == id) = true) : id < s.nextJob := by
    obtain ⟨p, hp, e⟩ := List.any_eq_true.mp hc
    exact (beq_iff_eq.mp e) ▸ h.arrivedBefore p hp
  have there {job : Job J} (hj : s.jobs[id]? = some job) : g.arrived.any (·.1 == id) = true :=
    List.any_eq_true.mpr ⟨_, (h.still id job hj).2.1, by simp⟩
  unfold State.withdraw Step.queued
  split
  · rename_i hj
    simp only [hj, Option.bind_none]
    by_cases hc : g.arrived.any (·.1 == id) = true
    · have := h.leaves hj
      rw [if_pos (came hc)] at this
      rw [if_pos hc]; exact ⟨events, e, this⟩
    · rw [if_neg hc]; exact ⟨events, e, h⟩
  · rename_i job hj
    rw [if_pos (there hj)]
    simp only [hj, Option.bind_some]
    split
    · rename_i hn
      simp only [hn]
      have := h.unwant (id := id) fun x hx => by rw [hj] at hx; exact Option.some.inj hx ▸ hn
      rw [if_pos (came (there hj))] at this
      exact ⟨events, e, this⟩
    · rename_i n hn
      simp only [hn]
      exact Grows.settle (events := [.leave n]) (h.withdraw hj hn)

theorem Settled.finish (h : Settled s g) (line : Nat) (performed : Execution.Performed)
    (hwhy : ∀ (l : Line) (work : Work) (to : J), s.lines[line]? = some l → l.work = some work →
      g.why (work.job, to, performed)) : Steady (s.finish line performed) g ((Step.finish line performed).queued s) := by
  unfold State.finish Step.queued
  split
  · rename_i hl
    simp only [hl, Option.bind_none]; exact h.steady
  · rename_i l hl
    simp only [hl, Option.bind_some]
    split
    · rename_i hw
      simp only [hw]; exact h.steady
    · rename_i work hw
      simp only [hw]
      obtain ⟨_, -, h⟩ := h
      exact Grows.settle (events := [.leave work.start.action])
        ((h.detach hl hw).1.answer performed fun j _ => .inr (.inr (hwhy l work j.to hl hw)))

/-! A worker that is not there does not come back but by joining. -/

theorem none_give {k : Nat} (t : Start) (h : s.members[k]? = none) : (s.give t).members[k]? = none := by
  unfold State.give
  split
  · rename_i id m _ hm
    have : t.worker.id ≠ k := by rintro rfl; rw [h] at hm; cases hm
    dsimp only
    split <;> simp [Std.TreeMap.getElem?_insert, this, h]
  · exact h

theorem none_start {k : Nat} (h : s.members[k]? = none) : s.start.members[k]? = none := by
  have : ∀ (l : List Start) (s : State J W), s.members[k]? = none → (l.foldl .give s).members[k]? = none := by
    intro l; induction l with
    | nil => exact fun _ h => h
    | cons t l ih => exact fun s h => ih _ (none_give t h)
  exact this _ _ h

theorem answer_members (s : State J W) (id : Nat) (p : Execution.Performed) :
    (s.answer id p).members = s.members ∧ (s.answer id p).lines = s.lines ∧ (s.answer id p).queue = s.queue := by
  unfold State.answer; split <;> exact ⟨rfl, rfl, rfl⟩

theorem enter_members (s : State J W) (id : Nat) :
    (s.enter id).members = s.members ∧ (s.enter id).lines = s.lines ∧
      (s.enter id).queue.nextWorker = s.queue.nextWorker := by
  unfold State.enter
  repeat' split
  · exact ⟨rfl, rfl, rfl⟩
  · have := answer_members s id abandoned; exact ⟨this.1, this.2.1, congrArg _ this.2.2⟩
  · rename_i job _ _ _
    have := answer_members s id (tooManyLost job.lost); exact ⟨this.1, this.2.1, congrArg _ this.2.2⟩
  · refine ⟨rfl, rfl, ?_⟩; simp only [Schedule.Queue.arrive]; split <;> rfl

theorem reenter_members (s : State J W) (id : Nat) :
    (s.reenter id).members = s.members ∧ (s.reenter id).lines = s.lines ∧
      (s.reenter id).queue.nextWorker = s.queue.nextWorker := by
  unfold State.reenter
  repeat' split
  · exact ⟨rfl, rfl, rfl⟩
  · have := answer_members s id workersWent; exact ⟨this.1, this.2.1, congrArg _ this.2.2⟩
  · exact enter_members s id

theorem enters_members (ids : List Nat) : ∀ s : State J W,
    (ids.foldl State.reenter s).members = s.members ∧ (ids.foldl State.reenter s).lines = s.lines ∧
      (ids.foldl State.reenter s).queue.nextWorker = s.queue.nextWorker := by
  induction ids with
  | nil => exact fun _ => ⟨rfl, rfl, rfl⟩
  | cons id ids ih =>
    intro s
    obtain ⟨a, b, c⟩ := ih (s.reenter id); obtain ⟨a', b', c'⟩ := reenter_members s id
    exact ⟨a.trans a', b.trans b', c.trans c'⟩

theorem answer_went (s : State J W) (id : Nat) (p : Execution.Performed) : (s.answer id p).went = s.went := by
  unfold State.answer; split <;> rfl

/-- Whether an action could run depends on what the workers have that are there, and on those that went. -/
theorem could_same {s t : State J W}
    (hw : t.queue.workers.map (fun w => (w.id, w.shape)) = s.queue.workers.map (fun w => (w.id, w.shape)))
    (hg : t.went = s.went) (r : device_request) : t.couldRun r = s.couldRun r := by
  have any (q : Schedule.Queue) : q.accepts r =
      (request_valid r && (q.workers.map (fun w => (w.id, w.shape))).any fun p => Schedule.couldRun p.2 r) := by
    simp only [Schedule.Queue.accepts, List.any_map]; rfl
  simp only [State.couldRun, any, hw, hg]

/-- An answer leaves the other actions as they are, and what workers could run. -/
theorem answer_kept (s : State J W) (id : Nat) (p : Execution.Performed) : (∀ r, (s.answer id p).couldRun r = s.couldRun r) ∧
    ∀ (i : Nat) (j : Job J), (s.answer id p).jobs[i]? = some j → i ≠ id ∧ s.jobs[i]? = some j := by
  refine ⟨could_same (by rw [(answer_members s id p).2.2]) (answer_went s id p), fun i j hj => ?_⟩
  unfold State.answer at hj
  split at hj
  · rename_i hn; exact ⟨fun e => (by rw [e, hn] at hj; cases hj), hj⟩
  · simp only [Std.TreeMap.getElem?_erase, Std.LawfulEqCmp.compare_eq_iff_eq] at hj
    split at hj
    · cases hj
    · rename_i e; exact ⟨fun e' => e e'.symm, hj⟩

/-- So does an action that waits again: it alone has another number. If it waits, whoever asked is there, and it lost few workers. -/
theorem enter_kept (s : State J W) (id : Nat) : (∀ r, (s.enter id).couldRun r = s.couldRun r) ∧
    ∀ (i : Nat) (j' : Job J), (s.enter id).jobs[i]? = some j' → ∃ j : Job J, s.jobs[i]? = some j ∧ j'.to = j.to ∧
      j'.request = j.request ∧ (j'.number = j.number ∨ i = id ∧ j.unwanted = false ∧ j.lost < MAX_LOST_WORKERS.toNat) := by
  unfold State.enter
  split
  · exact ⟨fun _ => rfl, fun i j h => ⟨j, h, rfl, rfl, .inl rfl⟩⟩
  rename_i job hjob
  split
  · exact ⟨(answer_kept _ _ _).1, fun i j h => ⟨j, ((answer_kept _ _ _).2 i j h).2, rfl, rfl, .inl rfl⟩⟩
  rename_i hu
  split
  · exact ⟨(answer_kept _ _ _).1, fun i j h => ⟨j, ((answer_kept _ _ _).2 i j h).2, rfl, rfl, .inl rfl⟩⟩
  rename_i hl
  refine ⟨could_same (by simp only [Schedule.Queue.arrive]; split <;> rfl) rfl, fun i j' h => ?_⟩
  simp only [Std.TreeMap.getElem?_modify, Std.LawfulEqCmp.compare_eq_iff_eq] at h
  split at h
  · rename_i e; subst e
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
    obtain rfl : job = x := Option.some.inj (hjob.symm.trans hx)
    exact ⟨job, hx, rfl, rfl, .inr ⟨rfl, by simpa using hu, Nat.lt_of_not_le hl⟩⟩
  · exact ⟨j', h, rfl, rfl, .inl rfl⟩

/-- And one that waits again after its worker went. If it waits, some worker could run it. -/
theorem reenter_kept (s : State J W) (id : Nat) : (∀ r, (s.reenter id).couldRun r = s.couldRun r) ∧
    ∀ (i : Nat) (j' : Job J), (s.reenter id).jobs[i]? = some j' → ∃ j : Job J, s.jobs[i]? = some j ∧ j'.to = j.to ∧
      j'.request = j.request ∧ (j'.number = j.number ∨ s.couldRun j.request = true) := by
  unfold State.reenter
  split
  · exact ⟨fun _ => rfl, fun i j h => ⟨j, h, rfl, rfl, .inl rfl⟩⟩
  rename_i job hjob
  split
  · exact ⟨(answer_kept _ _ _).1, fun i j h => ⟨j, ((answer_kept _ _ _).2 i j h).2, rfl, rfl, .inl rfl⟩⟩
  rename_i hc
  refine ⟨(enter_kept s id).1, fun i j' h => ?_⟩
  obtain ⟨j, hj, e1, e2, e3 | ⟨rfl, hu, hl⟩⟩ := (enter_kept s id).2 i j' h
  · exact ⟨j, hj, e1, e2, .inl e3⟩
  · obtain rfl : job = j := Option.some.inj (hjob.symm.trans hj)
    refine ⟨job, hj, e1, e2, .inr ?_⟩
    cases hr : s.couldRun job.request with
    | true => rfl
    | false => exact absurd (by simp [hu, hl, hr]) hc

/-- Whatever the reasons of a step are. -/
theorem Good.anyWhy (h : Good s g todo loose) : Good s { g with why := fun _ => True } todo loose :=
  { h with reason := fun _ _ => .inr (.inr trivial) }

/-- The events that `State.enters` names for one action. -/
@[expose] def State.came (s : State J W) (id : Nat) : List Schedule.Event :=
  (if (s.reenter id).queue.nextAction == s.queue.nextAction then none else s.jobs[id]?).toList.map
    fun job => .arrive job.request job.wanted.said

theorem entered_eq (s : State J W) (id : Nat) : s.entered id =
    (if (s.enter id).queue.nextAction == s.queue.nextAction then none else s.jobs[id]?).toList.map
      fun job => .arrive job.request job.wanted.said := by
  unfold State.entered State.enter
  cases s.jobs[id]? with
  | none => simp
  | some j =>
    cases hu : j.unwanted
    · by_cases hl : j.lost ≥ MAX_LOST_WORKERS.toNat
      · simp [hu, hl, (answer_members s id _).2.2]
      · have : (s.queue.arrive j.request j.wanted.said).nextAction = s.queue.nextAction + 1 := by
          simp only [Schedule.Queue.arrive]; split <;> rfl
        simp [hu, hl, this]
    · simp [hu, (answer_members s id _).2.2]

/-- A job that is nowhere waits again, or is told that no worker could run it. -/
theorem Good.reenter {id : Nat} (h : Good s g [] (id :: loose))
    (hwhy : ∀ j : Job J, s.jobs[id]? = some j → s.couldRun j.request = false → g.why (id, j.to, workersWent)) :
    Grows (s.reenter id) g loose (s.came id) := by
  obtain ⟨⟨j, hj, -⟩, -⟩ := h.nowhere id (.head _)
  unfold State.came State.reenter
  simp only [hj]
  split
  · rename_i hc
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hc
    simp only [(answer_members s id _).2.2, beq_self_eq_true, if_true]
    exact h.answer _ fun x hx => .inr (.inr (hwhy x hx (Option.some.inj (hj.symm.trans hx) ▸ hc.2)))
  · have := entered_eq s id
    rw [hj] at this
    rw [← this]; exact h.enter

theorem Good.reenters : ∀ {ids : List Nat} {s : State J W} {g : Past J}, Good s g [] (ids ++ loose) →
    (∀ i ∈ ids, ∀ j : Job J, s.jobs[i]? = some j → s.couldRun j.request = false → g.why (i, j.to, workersWent)) →
    Grows (ids.foldl State.reenter s) g loose (s.enters ids)
  | [], _, _, h, _ => h
  | id :: ids, s, g, h, hw => by
    have h1 := h.reenter (hw id (.head _))
    have h2 := Good.reenters h1 fun i hi j' hj hc => by
      obtain ⟨j, hj0, e1, e2, -⟩ := (reenter_kept s id).2 i j' hj
      rw [(reenter_kept s id).1, e2] at hc
      rw [e1]; exact hw i (.tail _ hi) j hj0 hc
    exact h2.more

/-- The same, whatever the reasons of the step are. -/
theorem Good.enters {ids : List Nat} (h : Good s g [] (ids ++ loose)) :
    ∃ g', Good (ids.foldl State.reenter s) g' [] loose :=
  ⟨_, h.anyWhy.reenters fun _ _ _ _ _ => trivial⟩

theorem lose_member (s : State J W) (worker now : Nat) : (s.lose worker now).2.members[worker]? = none := by
  unfold State.lose
  split
  · assumption
  · simp

/-- Whoever fails is lost. -/
theorem drop_member {line : Nat} {l : Line} (hl : s.lines[line]? = some l) (began : Bool) (now : Nat) :
    (s.drop line began now).members[l.worker]? = none := by
  unfold State.drop
  simp only [hl]
  refine none_start ?_
  rw [(enters_members _ _).1]
  exact lose_member _ _ _

/-- The job that a line has. -/
def State.jobOf (s : State J W) (line : Nat) : List Nat := ((s.lines[line]?.bind (·.work)).map (·.job)).toList

theorem reenters_kept (ids : List Nat) : ∀ s : State J W, (∀ r, (ids.foldl State.reenter s).couldRun r = s.couldRun r) ∧
    ∀ (i : Nat) (j' : Job J), (ids.foldl State.reenter s).jobs[i]? = some j' → ∃ j : Job J, s.jobs[i]? = some j ∧
      j'.to = j.to ∧ j'.request = j.request ∧ (j'.number = j.number ∨ s.couldRun j.request = true) := by
  induction ids with
  | nil => exact fun _ => ⟨fun _ => rfl, fun i j h => ⟨j, h, rfl, rfl, .inl rfl⟩⟩
  | cons id ids ih =>
    intro s
    refine ⟨fun r => ((ih _).1 r).trans ((reenter_kept s id).1 r), fun i j'' h => ?_⟩
    obtain ⟨j', hj', a1, a2, a3⟩ := (ih _).2 i j'' h
    obtain ⟨j, hj, b1, b2, b3⟩ := (reenter_kept s id).2 i j' hj'
    refine ⟨j, hj, a1.trans b1, a2.trans b2, ?_⟩
    rcases a3 with a3 | a3
    · exact b3.imp_left fun b3 => a3.trans b3
    · rw [(reenter_kept s id).1, b2] at a3; exact .inr a3

/-- A start changes nothing of what workers could run. -/
theorem start_could (s : State J W) (r : device_request) : s.start.couldRun r = s.couldRun r := by
  have went : ∀ (l : List Start) (s : State J W), (l.foldl .give s).went = s.went := by
    intro l; induction l with
    | nil => exact fun _ => rfl
    | cons t l ih =>
      intro s
      refine (ih _).trans ?_
      unfold State.give; repeat' split
      all_goals rfl
  have queue : ∀ (l : List Start) (s : State J W), (l.foldl .give s).queue = s.queue := by
    intro l; induction l with
    | nil => exact fun _ => rfl
    | cons t l ih =>
      intro s
      refine (ih _).trans ?_
      unfold State.give; repeat' split
      all_goals rfl
  show (List.foldl State.give ({ s with queue := s.queue.start.1 } : State J W) s.queue.start.2.reverse).couldRun r = s.couldRun r
  refine could_same (s := s) (t := List.foldl State.give { s with queue := s.queue.start.1 } s.queue.start.2.reverse) ?_ (went _ _) r
  rw [queue]; exact (Schedule.start_same s.queue).2.1

/-- What comes back when a worker goes was in its inbox. -/
theorem lose_ids (s : State J W) (worker now : Nat) :
    ∀ i ∈ (s.lose worker now).1, ∃ work, s.Has worker .inbox work ∧ work.job = i := by
  intro i hi
  unfold State.lose at hi
  split at hi
  · cases hi
  · rename_i member hm
    obtain ⟨work, hw, rfl⟩ := List.mem_map.mp hi
    exact ⟨work, ⟨member, hm, hw⟩, rfl⟩

/-- A line that fails: what it and its worker had is nowhere for a moment, and enters again. All of that was the worker's. -/
theorem Settled.failing (h : Settled s g) {line : Nat} {l : Line} (hl : s.lines[line]? = some l) (began : Bool) (now : Nat) :
    ∃ (ids : List Nat) (t : State J W), s.takeBack line l began now = (ids, t) ∧
      s.drop line began now = (ids.foldl State.reenter t).start ∧
      Grows t { g with
        failed := (if began then s.jobOf line else []) ++ g.failed
        lost := (s.members[l.worker]?.map (·.token)).toList ++ g.lost } ids
        (l.work.toList.map (.leave ·.start.action) ++ if s.members.contains l.worker then [.lose l.worker] else []) ∧
      (∀ i : Nat, t.jobs[i]?.map (·.number) = s.jobs[i]?.map (·.number)) ∧
      (∀ k : Nat, t.members[k]? = if k = l.worker then none else s.members[k]?) ∧
      (∀ n : Nat, t.lines[n]? = if n = line then none else s.lines[n]?) ∧
      (∀ (i : Nat) (j : Job J), t.jobs[i]? = some j → ∃ j0 : Job J, s.jobs[i]? = some j0 ∧ j.to = j0.to ∧ j.request = j0.request) ∧
      ∀ i ∈ ids, ∃ place work, s.Has l.worker place work ∧ work.job = i := by
  unfold State.drop State.takeBack
  simp only [hl]
  obtain ⟨_, -, h⟩ := h
  -- What is so once the line's own action is nowhere, or it had none.
  have go (own : List Nat) (s' : State J W) (l' : Line) (g' : Past J) (h : Good s' g' [] own)
      (hl' : s'.lines[line]? = some l') (hk : l'.worker = l.worker) (hw : l'.work = none) :
      Grows { (s'.lose l.worker now).2 with lines := (s'.lose l.worker now).2.lines.erase line }
        { g' with lost := (s'.members[l.worker]?.map (·.token)).toList ++ g'.lost }
        ((s'.lose l.worker now).1 ++ own) (if s'.members.contains l.worker then [.lose l.worker] else []) ∧
        (s'.lose l.worker now).2.jobs = s'.jobs ∧
        (∀ k : Nat, (s'.lose l.worker now).2.members[k]? = if k = l.worker then none else s'.members[k]?) ∧
        ∀ n : Nat, ((s'.lose l.worker now).2.lines.erase line)[n]? = if n = line then none else s'.lines[n]? := by
    obtain ⟨h1, h2, h3, h4⟩ := h.lose l.worker now
    refine ⟨Good.erase h1 (line := line) (h3 ▸ hl') hw (hk ▸ h2), h4, fun k => ?_, fun n => ?_⟩
    · split
      · rename_i e; rw [e]; exact h2
      · rename_i hne
        unfold State.lose; split
        · rfl
        · simp [Std.TreeMap.getElem?_erase, Ne.symm hne]
    · rw [h3, Std.TreeMap.getElem?_erase]
      by_cases e : line = n
      · simp [e]
      · simp [e, Ne.symm e]
  cases hw : l.work with
  | none =>
    have : (if began then s.jobOf line else []) = [] := by simp [State.jobOf, hl, hw]
    rw [this]
    obtain ⟨h1, h2, h3, h4⟩ := go [] s l g h hl rfl hw
    exact ⟨_, _, rfl, rfl, h1, fun i => by rw [h2], h3, h4, fun i j hj => ⟨j, h2 ▸ hj, rfl, rfl⟩,
      fun i hi => ⟨.inbox, lose_ids s l.worker now i (by simpa using hi)⟩⟩
  | some work =>
    have : (if began then s.jobOf line else []) = if began then [work.job] else [] := by simp [State.jobOf, hl, hw]
    rw [this]
    obtain ⟨h1, j, hj, hf⟩ := h.detach hl hw
    obtain ⟨h1, h2, h3, h4⟩ := go [work.job] _ { l with work := none } _ (h1.blame hj hf began) (by simp) rfl rfl
    refine ⟨_, _, rfl, rfl, h1, fun i => ?_, h3, fun n => (h4 n).trans ?_, fun i x hx => ?_, fun i hi => ?_⟩
    rotate_right
    · rcases List.mem_append.mp hi with hi | hi
      · obtain ⟨w, hp, e⟩ := lose_ids _ l.worker now i hi
        exact ⟨.inbox, w, hp, e⟩
      · obtain rfl := List.mem_singleton.mp hi
        exact ⟨.line line, work, ⟨l, hl, rfl, hw⟩, rfl⟩
    · rw [h2]
      simp only [Std.TreeMap.getElem?_modify, Std.LawfulEqCmp.compare_eq_iff_eq]
      split
      · rename_i e; subst e; cases s.jobs[work.job]? <;> rfl
      · rfl
    rotate_left
    · rw [h2] at hx
      simp only [Std.TreeMap.getElem?_modify, Std.LawfulEqCmp.compare_eq_iff_eq] at hx
      split at hx
      · rename_i e; subst e
        obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hx
        exact ⟨y, hy, rfl, rfl⟩
      · exact ⟨x, hx, rfl, rfl⟩
    · by_cases e : n = line
      · simp [e]
      · simp [e, Std.TreeMap.getElem?_insert, Ne.symm e]

/-- The part of `State.fails` that `drop` does. -/
@[expose] def State.drops (s : State J W) (line : Nat) (began : Bool) (now : Nat) : List Schedule.Event :=
  match s.lines[line]? with
  | none => []
  | some l =>
    let (ids, next) := s.takeBack line l began now
    l.work.toList.map (.leave ·.start.action) ++ (if s.members.contains l.worker then [.lose l.worker] else []) ++
      next.enters ids ++ [.start]

theorem Settled.drop (h : Settled s g) (line : Nat) (began : Bool) (now : Nat)
    (hwhy : ∀ (i : Nat) (j : Job J) (l : Line), s.jobs[i]? = some j → (s.drop line began now).couldRun j.request = false →
      s.lines[line]? = some l → (∃ place work, s.Has l.worker place work ∧ work.job = i) → g.why (i, j.to, workersWent)) :
    Steady (s.drop line began now) { g with
      failed := (if began then s.jobOf line else []) ++ g.failed
      lost := (s.lostWith (s.drop line began now) line).toList ++ g.lost } (s.drops line began now) := by
  cases hl : s.lines[line]? with
  | none =>
    have h1 : (if began then s.jobOf line else []) = [] := by simp [State.jobOf, hl]
    have h2 : s.lostWith (s.drop line began now) line = none := by simp [State.lostWith, hl]
    rw [h1, h2]; simp only [State.drop, State.drops, hl]; exact h.steady
  | some l =>
    have hlost : s.lostWith (s.drop line began now) line = s.members[l.worker]?.map (·.token) := by
      simp only [State.lostWith, hl, drop_member hl began]; cases s.members[l.worker]? <;> rfl
    rw [hlost]
    obtain ⟨ids, t, e0, e, h1, -, -, -, hjobs, hids⟩ := h.failing hl began now
    rw [← List.append_nil ids] at h1
    have h := Good.reenters h1 fun i hi j hj hc => by
      obtain ⟨j0, hj0, e1, e2⟩ := hjobs i j hj
      rw [e1]; refine hwhy i j0 l hj0 ?_ hl (hids i hi)
      rw [e, start_could, (reenters_kept ids t).1, ← e2]; exact hc
    rw [e]; simp only [State.drops, hl, e0]
    exact (Grows.more h).settle

theorem give_queue (s : State J W) (t : Start) : (s.give t).queue = s.queue := by
  unfold State.give; repeat' split
  all_goals rfl

theorem start_queue (s : State J W) : s.start.queue = s.queue.start.1 := by
  have : ∀ (l : List Start) (s : State J W), (l.foldl .give s).queue = s.queue := by
    intro l; induction l with
    | nil => exact fun _ => rfl
    | cons t l ih => exact fun s => (ih _).trans (give_queue s t)
  exact this _ _

theorem Settled.join (h : Settled s g) (token : ByteArray) (items : List Platform.Item) :
    Steady (s.join token items).2 { g with joined :=
      if s.queue.nextWorker < (s.join token items).2.queue.nextWorker then (s.queue.nextWorker, items) :: g.joined
      else g.joined } ((Step.join token items).queued s) := by
  have none_ : s.queue.workers.find? (·.id == s.queue.nextWorker) = none := by
    obtain ⟨_, -, h⟩ := h
    obtain ⟨events, he⟩ := h.past
    have ids : ∀ v ∈ s.queue.workers, v.id < s.queue.nextWorker := by
      rw [h.queue, he]; exact (Schedule.after_good events).ids
    exact List.find?_eq_none.mpr fun v hv => by simpa using Nat.ne_of_lt (ids v hv)
  -- What a worker has is asked by its number, which a `start` leaves as it is.
  have shape_ (q : Schedule.Queue) (k : Nat) : (q.workers.find? (·.id == k)).map (·.shape) =
      ((q.workers.map fun w => (w.id, w.shape)).find? (·.1 == k)).map (·.2) := by
    rw [List.find?_map, Option.map_map]; rfl
  unfold Step.queued State.join
  split
  · rename_i worker member hf
    simp only [hf]
    have hm := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp (List.mem_of_find?_eq_some hf)
    obtain ⟨events, e, h⟩ := h
    obtain ⟨_, h1, h2⟩ := h.memberNames _ _ hm
    simp only [State.newLine, Nat.lt_irrefl, if_false, none_]
    exact ⟨events, e, h.newLine h1 h2⟩
  rename_i hf
  simp only [hf]
  split
  · rename_i hg
    simp only [hg, if_true, Nat.lt_irrefl, if_false, none_]; exact h.steady
  rename_i hg
  split
  · rename_i hn
    simp only [hn, Nat.lt_irrefl, if_false, none_]; exact h.steady
  rename_i shape names hn
  split
  · rename_i hv
    simp only [if_pos hv, Nat.lt_irrefl, if_false, none_]; exact h.steady
  rename_i hv
  obtain ⟨_, -, h⟩ := h
  obtain ⟨h1, h2⟩ := h.named (Platform.fine_shape _) hn
  have ht (k : Nat) (m : Member W) (hm : s.members[k]? = some m) : m.token ≠ token := by
    have := List.find?_eq_none.mp hf _ (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hm)
    simpa using this
  have h3 := (h1.join shape token items h2 (by simpa using hg) ht).newLine (.head _) rfl
  have := Grows.settle (events := [.join shape]) (g := { g with joined := (s.queue.nextWorker, items) :: g.joined }) h3
  have hs := shape_ (s.queue.join shape).start.1 s.queue.nextWorker
  rw [(Schedule.start_same (s.queue.join shape)).2.1, ← shape_] at hs
  have hf : (s.queue.join shape).workers.find? (·.id == s.queue.nextWorker) = some (Schedule.Worker.new s.queue.nextWorker shape) := by
    show (s.queue.workers ++ [Schedule.Worker.new s.queue.nextWorker shape]).find? _ = _
    rw [List.find?_append, none_]; simp [Schedule.Worker.new]
  rw [hf] at hs
  obtain ⟨v, hv, hvs⟩ := Option.map_eq_some_iff.mp hs
  simp only [State.newLine, start_queue, hv, hvs]
  rw [if_pos]
  · exact this
  · exact Nat.lt_succ_self _

/-- A worker that the queue has after a `join` and had not before is the one that the step took, with the next number. -/
theorem joined_new (h : Settled s g) (token : ByteArray) (items : List Platform.Item) :
    (match (s.join token items).2.queue.workers.find? (fun v => !s.queue.workers.any (·.id == v.id)) with
      | some v => (v.id, items) :: g.joined
      | none => g.joined) =
    if s.queue.nextWorker < (s.join token items).2.queue.nextWorker then (s.queue.nextWorker, items) :: g.joined
    else g.joined := by
  obtain ⟨_, -, h⟩ := h
  obtain ⟨events, he⟩ := h.past
  have ids : ∀ v ∈ s.queue.workers, v.id < s.queue.nextWorker := by
    rw [h.queue, he]; exact (Schedule.after_good events).ids
  have same : s.queue.workers.find? (fun v => !s.queue.workers.any (·.id == v.id)) = none :=
    List.find?_eq_none.mpr fun v hv => by simpa using ⟨v, hv, rfl⟩
  have key : ((s.join token items).2.queue.workers.find? (fun v => !s.queue.workers.any (·.id == v.id)) = none ∧
        ¬s.queue.nextWorker < (s.join token items).2.queue.nextWorker) ∨
      ∃ v, (s.join token items).2.queue.workers.find? (fun v => !s.queue.workers.any (·.id == v.id)) = some v ∧
        v.id = s.queue.nextWorker ∧ s.queue.nextWorker < (s.join token items).2.queue.nextWorker := by
    unfold State.join
    split
    · exact .inl ⟨by simpa only [State.newLine] using same, by simp [State.newLine]⟩
    split
    · exact .inl ⟨same, Nat.lt_irrefl _⟩
    split
    · exact .inl ⟨same, Nat.lt_irrefl _⟩
    split
    · exact .inl ⟨same, Nat.lt_irrefl _⟩
    rename_i shape names hn _
    right
    simp only [start_queue, State.newLine]
    have hmap := (Schedule.start_same (s.queue.join shape)).2.1
    have hw : (s.queue.join shape).workers = s.queue.workers ++ [Schedule.Worker.new s.queue.nextWorker shape] := rfl
    rw [hw, List.map_append] at hmap
    obtain ⟨old, new, e, h1, h2⟩ := List.map_eq_append_iff.mp hmap
    obtain ⟨v, rfl, h3⟩ : ∃ v, new = [v] ∧ (v.id, v.shape) = (s.queue.nextWorker, shape) := by
      cases new with
      | nil => cases h2
      | cons v rest =>
        cases rest with
        | nil => exact ⟨v, rfl, by simpa [Schedule.Worker.new] using h2⟩
        | cons _ _ => simp at h2
    have hv : v.id = s.queue.nextWorker := (Prod.mk.inj h3).1
    have hold : old.find? (fun v => !s.queue.workers.any (·.id == v.id)) = none := by
      refine List.find?_eq_none.mpr fun u hu => ?_
      have : (u.id, u.shape) ∈ s.queue.workers.map (fun w => (w.id, w.shape)) := h1 ▸ List.mem_map_of_mem hu
      obtain ⟨x, hx, ex⟩ := List.mem_map.mp this
      simpa using ⟨x, hx, (Prod.mk.inj ex).1⟩
    have hnew : (s.queue.workers.any (·.id == v.id)) = false := by
      refine Bool.eq_false_iff.mpr fun hc => ?_
      obtain ⟨x, hx, ex⟩ := List.any_eq_true.mp hc
      have := ids x hx
      rw [beq_iff_eq.mp ex, hv] at this
      exact Nat.lt_irrefl _ this
    refine ⟨v, ?_, hv, Nat.lt_succ_self _⟩
    rw [e, List.find?_append, hold]
    simp [List.find?_cons, hnew]
  rcases key with ⟨h1, h2⟩ | ⟨v, h1, h2, h3⟩
  · rw [h1, if_neg h2]
  · simp only [h1, if_pos h3, h2]

/-! ## The time is over for workers that went -/

/-- What is remembered of workers that went is of no matter to the rest. -/
theorem Good.forget (h : Good s g todo loose) (now grace : Nat) : Good (s.forget now grace) g todo loose :=
  { h with wentNames := fun y hy => h.wentNames y (List.mem_filter.mp hy).1 }

/-- Which actions are there after one is dismissed. -/
theorem dismiss_jobs (s : State J W) (id : Nat) (p : Execution.Performed) (i : Nat) : (s.dismiss id p).jobs[i]? =
    if i = id ∧ ∃ j : Job J, s.jobs[id]? = some j ∧ j.number ≠ none then none else s.jobs[i]? := by
  unfold State.dismiss
  split
  · rename_i hj
    rw [if_neg]; rintro ⟨-, j, h, -⟩; rw [hj] at h; cases h
  rename_i j hj
  split
  · rename_i hn
    rw [if_neg]; rintro ⟨-, x, h, hx⟩; rw [hj] at h; exact hx (Option.some.inj h ▸ hn)
  rename_i number hn
  simp only [State.answer, hj, Std.TreeMap.getElem?_erase, Std.LawfulEqCmp.compare_eq_iff_eq]
  by_cases e : id = i
  · subst e; rw [if_pos rfl, if_pos ⟨rfl, j, rfl, by rw [hn]; exact Option.some_ne_none _⟩]
  · rw [if_neg e, if_neg fun h => e h.1.symm]

theorem dismiss_same (s : State J W) (id : Nat) (p : Execution.Performed) :
    (s.dismiss id p).members = s.members ∧ (s.dismiss id p).lines = s.lines := by
  unfold State.dismiss; repeat' split
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨(answer_members _ _ _).1, (answer_members _ _ _).2.1⟩

/-- What does not change when an action is told that no worker could run it. -/
theorem turnAway_same (s : State J W) (n : Nat) : (s.turnAway n).members = s.members ∧ (s.turnAway n).lines = s.lines ∧
    (s.turnAway n).queue = s.queue ∧ (s.turnAway n).went = s.went := by
  unfold State.turnAway; split
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · obtain ⟨h1, h2, h3⟩ := answer_members ({ s with waiting := s.waiting.erase n } : State J W) _ workersWent
    exact ⟨h1, h2, h3, answer_went _ _ _⟩

theorem giveUp_parts (s : State J W) : s.giveUp.members = s.members ∧ s.giveUp.lines = s.lines ∧
    s.giveUp.queue.workers = s.queue.workers ∧ s.giveUp.went = s.went := by
  have : ∀ (ns : List Nat) (s : State J W), (ns.foldl .turnAway s).members = s.members ∧ (ns.foldl .turnAway s).lines = s.lines ∧
      (ns.foldl .turnAway s).queue = s.queue ∧ (ns.foldl .turnAway s).went = s.went := by
    intro ns; induction ns with
    | nil => exact fun _ => ⟨rfl, rfl, rfl, rfl⟩
    | cons n ns ih =>
      intro s
      obtain ⟨h1, h2, h3, h4⟩ := ih (s.turnAway n)
      obtain ⟨e1, e2, e3, e4⟩ := turnAway_same s n
      exact ⟨h1.trans e1, h2.trans e2, h3.trans e3, h4.trans e4⟩
  obtain ⟨h1, h2, h3, h4⟩ := this _ _
  exact ⟨h1, h2, congrArg (·.workers) h3, h4⟩

theorem giveUp_same (s : State J W) : s.giveUp.members = s.members ∧ s.giveUp.lines = s.lines :=
  ⟨(giveUp_parts s).1, (giveUp_parts s).2.1⟩

theorem giveUp_kept (s : State J W) : s.giveUp.went = s.went ∧
    s.giveUp.queue.workers.map (fun w => (w.id, w.shape)) = s.queue.workers.map (fun w => (w.id, w.shape)) :=
  ⟨(giveUp_parts s).2.2.2, by rw [(giveUp_parts s).2.2.1]⟩

/-- What is there after some gave up was there before, as it was. -/
theorem giveUp_sub (s : State J W) (i : Nat) (j : Job J) (h : s.giveUp.jobs[i]? = some j) : s.jobs[i]? = some j := by
  have : ∀ (ns : List Nat) (s : State J W), (ns.foldl .turnAway s).jobs[i]? = some j → s.jobs[i]? = some j := by
    intro ns; induction ns with
    | nil => exact fun _ h => h
    | cons n ns ih =>
      intro s h
      have h := ih _ h
      unfold State.turnAway State.answer at h
      repeat' split at h
      · exact h
      · exact h
      · rw [Std.TreeMap.getElem?_erase] at h
        split at h
        · cases h
        · exact h
  let removed := s.queue.remove fun l => (s.hopeless (s.queue.lines.map (·.request))).contains l.request
  exact this removed.1 { s with queue := removed.2 } h

/-- Actions that wait are told one after the other, and the queue is as it is once all have left it: that is to dismiss each. -/
theorem turnAways_eq {s0 : State J W} : ∀ (ns : List Nat) (s : State J W), ns.Nodup →
    (∀ n ∈ ns, s.waiting[n]? = s0.waiting[n]? ∧
      ∃ (id : Nat) (j : Job J), s.waiting[n]? = some id ∧ s.jobs[id]? = some j ∧ j.number = some n) →
    ns.foldl .turnAway { s with queue := ns.foldl .leave s.queue } =
      (ns.filterMap (s0.waiting[·]?)).foldl (·.dismiss · workersWent) s
  | [], _, _, _ => rfl
  | n :: ns, s, hd, h => by
    obtain ⟨e0, id, j, hw, hj, hn⟩ := h n (.head _)
    obtain ⟨hnot, hd⟩ := List.nodup_cons.mp hd
    let t : State J W := s.dismiss id workersWent
    have ht : t = { s with queue := s.queue.leave n, waiting := s.waiting.erase n, jobs := s.jobs.erase id,
                           out := .answer id j.to workersWent :: s.out } := by
      simp only [t, dismiss_waiting hj hn, State.answer, hj]
    have hs : State.turnAway { s with queue := (n :: ns).foldl .leave s.queue } n = { t with queue := ns.foldl .leave t.queue } := by
      simp only [ht, State.turnAway, hw, State.answer, hj, List.foldl_cons]
    rw [List.foldl_cons, hs, List.filterMap_cons_some (e0 ▸ hw), List.foldl_cons]
    refine turnAways_eq ns t hd fun m hm => ?_
    obtain ⟨e1, id', j', hw', hj', hn'⟩ := h m (.tail _ hm)
    have hne : n ≠ m := fun e => hnot (e ▸ hm)
    have hid : id ≠ id' := by
      rintro rfl
      obtain rfl := Option.some.inj (hj.symm.trans hj')
      exact hne (Option.some.inj (hn.symm.trans hn'))
    have hw1 : t.waiting[m]? = s.waiting[m]? := by simp [ht, Std.TreeMap.getElem?_erase, hne]
    exact ⟨hw1.trans e1, id', j', hw1.trans hw', by simpa [ht, Std.TreeMap.getElem?_erase, hid] using hj', hn'⟩

/-- To take the lines out at once that give up is to dismiss each of their actions, one after the other. -/
theorem Good.giveUp_eq (h : Good s g [] loose) : s.giveUp =
    ((s.queue.lines.filter fun l => (s.hopeless (s.queue.lines.map (·.request))).contains l.request).flatMap
      fun l => l.waiting.filterMap (s.waiting[·]?)).foldl (·.dismiss · workersWent) s := by
  obtain ⟨events, he⟩ := h.past
  have hq := Schedule.after_good events
  rw [← he] at hq
  dsimp only at hq
  rw [← h.queue] at hq
  let which (l : Schedule.Line) := (s.hopeless (s.queue.lines.map (·.request))).contains l.request
  have e : s.giveUp = (s.queue.remove which).1.foldl .turnAway { s with queue := (s.queue.remove which).1.foldl .leave s.queue } := by
    rw [← hq.remove which]; rfl
  rw [e, turnAways_eq (s0 := s) _ s (hq.remove_once which) fun n hn => ?_, Schedule.remove_actions, List.filterMap_flatMap]
  rw [Schedule.remove_actions] at hn
  obtain ⟨l, hl, hnl⟩ := List.mem_flatMap.mp hn
  obtain ⟨id, hw⟩ := (h.inQueue n).mpr (.inl ⟨l.request, l, h.queue ▸ (List.mem_filter.mp hl).1, hnl, rfl⟩)
  obtain ⟨j, hj, hjn⟩ := (h.waits n id).mp hw
  exact ⟨rfl, id, j, hw, hj, hjn⟩

/-- Some actions that wait are dismissed, by their numbers, each for a reason of the step's. -/
theorem Good.dismisses {s0 : State J W} : ∀ (ns : List Nat) {s : State J W} {g : Past J}, Good s g [] loose → ns.Nodup →
    (∀ n ∈ ns, s.waiting[n]? = s0.waiting[n]? ∧
      ∃ (id : Nat) (j : Job J), s.jobs[id]? = some j ∧ j.number = some n ∧ g.why (id, j.to, workersWent)) →
    Grows ((ns.filterMap (s0.waiting[·]?)).foldl (·.dismiss · workersWent) s) g loose (ns.map .leave)
  | [], _, _, h, _, _ => h
  | n :: ns, s, g, h, hd, hn => by
    obtain ⟨e0, id, j, hj, hjn, hw⟩ := hn n (.head _)
    obtain ⟨hnot, hd⟩ := List.nodup_cons.mp hd
    have hwait := (h.waits n id).mpr ⟨j, hj, hjn⟩
    have h1 : Good (s.dismiss id workersWent) { g with h := g.h.next (.leave n) } [] loose :=
      dismiss_waiting hj hjn workersWent ▸ h.dismissed hj hjn false workersWent (.inr hw)
    rw [List.filterMap_cons_some (e0 ▸ hwait), List.foldl_cons]
    refine Grows.more (events := [.leave n]) (Good.dismisses ns h1 hd fun m hm => ?_)
    obtain ⟨e1, id', j', hj', hjn', hw'⟩ := hn m (.tail _ hm)
    have hne : n ≠ m := fun e => hnot (e ▸ hm)
    have hid : id ≠ id' := by
      rintro rfl
      obtain rfl := Option.some.inj (hj.symm.trans hj')
      exact hne (Option.some.inj (hjn.symm.trans hjn'))
    refine ⟨?_, id', j', by rw [dismiss_jobs, if_neg (fun e => hid e.1.symm)]; exact hj', hjn', hw'⟩
    rw [dismiss_waiting hj hjn, ← e1]
    simp [State.answer, hj, Std.TreeMap.getElem?_erase, hne]

/-- What `hopeless` gives: those of the requests that no worker could run, and what was known. -/
theorem hopeless_iff (s : State J W) (r : device_request) : ∀ (requests good bad : List device_request),
    (∀ x ∈ good, s.couldRun x = true) → (r ∈ s.hopeless requests good bad ↔ r ∈ bad ∨ r ∈ requests ∧ s.couldRun r = false) := by
  intro requests; induction requests with
  | nil => intro good bad _; simp [State.hopeless]
  | cons q rest ih =>
    intro good bad hg
    unfold State.hopeless
    split
    · rename_i hk
      rw [ih good bad hg]
      refine ⟨fun h => h.imp_right fun ⟨h1, h2⟩ => ⟨.tail _ h1, h2⟩, ?_⟩
      rintro (h | ⟨h1, h2⟩)
      · exact .inl h
      · rcases List.mem_cons.mp h1 with rfl | h1
        · simp only [Bool.or_eq_true, List.contains_iff_mem] at hk
          rcases hk with hk | hk
          · rw [hg r hk] at h2; cases h2
          · exact .inl hk
        · exact .inr ⟨h1, h2⟩
    split
    · rename_i hc
      rw [ih (q :: good) bad fun x hx => (List.mem_cons.mp hx).elim (fun e => e ▸ hc) (hg x)]
      refine or_congr Iff.rfl ⟨fun ⟨h1, h2⟩ => ⟨.tail _ h1, h2⟩, fun ⟨h1, h2⟩ => ⟨?_, h2⟩⟩
      rcases List.mem_cons.mp h1 with rfl | h1
      · rw [hc] at h2; cases h2
      · exact h1
    · rename_i hc
      rw [ih good (q :: bad) hg]
      constructor
      · rintro (h | ⟨h1, h2⟩)
        · rcases List.mem_cons.mp h with rfl | h
          · exact .inr ⟨.head _, by simpa using hc⟩
          · exact .inl h
        · exact .inr ⟨.tail _ h1, h2⟩
      · rintro (h | ⟨h1, h2⟩)
        · exact .inl (.tail _ h)
        · rcases List.mem_cons.mp h1 with rfl | h1
          · exact .inl (.head _)
          · exact .inr ⟨h1, h2⟩

/-- Which actions give up: those that wait, and that no worker could run. The lines of the queue have just the actions that wait,
each with what it asks for. -/
theorem Good.stuck_iff (h : Good s g [] loose) (id : Nat) :
    id ∈ ((s.queue.lines.filter fun l => (s.hopeless (s.queue.lines.map (·.request))).contains l.request).flatMap
      fun l => l.waiting.filterMap (s.waiting[·]?)) ↔
      ∃ j : Job J, s.jobs[id]? = some j ∧ j.number ≠ none ∧ s.couldRun j.request = false := by
  have hop (r : device_request) : r ∈ s.hopeless (s.queue.lines.map (·.request)) ↔
      r ∈ s.queue.lines.map (·.request) ∧ s.couldRun r = false := by
    rw [hopeless_iff s r _ [] [] (fun _ h => nomatch h)]; simp
  -- A job that waits with a number asks for what the line asks for that has the number.
  have same {n : Nat} {j : Job J} {l : Schedule.Line} (hj : s.jobs[id]? = some j) (hn : j.number = some n)
      (hl : l ∈ s.queue.lines) (hm : n ∈ l.waiting) : j.request = l.request := by
    obtain ⟨events, he⟩ := h.past
    have hw : (Schedule.after events).waits n l.request := ⟨l, by rw [← he, ← h.queue]; exact hl, hm, rfl⟩
    have a1 := (Schedule.what_waits events hw).1
    have a2 := h.entry id j hj n hn
    rw [he] at a2
    exact congrArg Prod.snd (Schedule.one_request (Schedule.numbers_differ events) a2 a1 rfl)
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨l, hl, hid⟩
    obtain ⟨hl, hh⟩ := List.mem_filter.mp hl
    obtain ⟨-, hc⟩ := (hop _).mp (List.contains_iff_mem.mp hh)
    obtain ⟨n, hn, hw⟩ := List.mem_filterMap.mp hid
    obtain ⟨j, hj, hjn⟩ := (h.waits n id).mp hw
    exact ⟨j, hj, by rw [hjn]; exact Option.some_ne_none _, by rw [same hj hjn hl hn]; exact hc⟩
  · rintro ⟨j, hj, hn, hc⟩
    obtain ⟨n, hjn⟩ := Option.ne_none_iff_exists'.mp hn
    have hw := (h.waits n id).mpr ⟨j, hj, hjn⟩
    obtain ⟨r, l, hl, hnl, -⟩ := ((h.inQueue n).mp ⟨id, hw⟩).resolve_right (by simp)
    rw [← h.queue] at hl
    have e := same hj hjn hl hnl
    exact ⟨l, List.mem_filter.mpr ⟨hl, List.contains_iff_mem.mpr ((hop _).mpr ⟨List.mem_map_of_mem hl, e ▸ hc⟩)⟩,
      List.mem_filterMap.mpr ⟨n, hnl, hw⟩⟩

theorem Good.giveUp (h : Good s g [] loose)
    (hwhy : ∀ (id : Nat) (j : Job J), s.jobs[id]? = some j → j.number ≠ none → s.couldRun j.request = false →
      g.why (id, j.to, workersWent)) :
    Grows s.giveUp g loose (((s.queue.lines.filter fun l => !s.couldRun l.request).flatMap (·.waiting)).map .leave) := by
  have hop : (s.queue.lines.filter fun l => (s.hopeless (s.queue.lines.map (·.request))).contains l.request) =
      s.queue.lines.filter fun l => !s.couldRun l.request := by
    refine List.filter_congr fun l hl => ?_
    rw [Bool.eq_iff_iff, List.contains_iff_mem, hopeless_iff s _ _ [] [] (fun _ h => nomatch h)]
    simp only [List.not_mem_nil, false_or, Bool.not_eq_true']
    exact ⟨(·.2), fun h => ⟨List.mem_map_of_mem hl, h⟩⟩
  have once : ((s.queue.lines.filter fun l => !s.couldRun l.request).flatMap (·.waiting)).Nodup := by
    obtain ⟨events, he⟩ := h.past
    have hq := Schedule.after_good events
    rw [← he] at hq
    dsimp only at hq
    rw [← h.queue] at hq
    have := hq.remove_once fun l => !s.couldRun l.request
    rwa [Schedule.remove_actions] at this
  rw [h.giveUp_eq, hop, ← List.filterMap_flatMap]
  refine Good.dismisses _ h once fun n hn => ⟨rfl, ?_⟩
  obtain ⟨l, hl, hnl⟩ := List.mem_flatMap.mp hn
  obtain ⟨id, hw⟩ := (h.inQueue n).mpr (.inl ⟨l.request, l, h.queue ▸ (List.mem_filter.mp hl).1, hnl, rfl⟩)
  obtain ⟨j, hj, hjn⟩ := (h.waits n id).mp hw
  obtain ⟨x, hx, hxn, hc⟩ := (h.stuck_iff id).mp (by
    rw [hop]; exact List.mem_flatMap.mpr ⟨l, hl, List.mem_filterMap.mpr ⟨n, hnl, hw⟩⟩)
  obtain rfl : x = j := Option.some.inj (hx.symm.trans hj)
  exact ⟨id, x, hx, hjn, hwhy id x hx hxn hc⟩

/-- The same, whatever the reasons of the step are. -/
theorem Good.giveUp_any (h : Good s g [] loose) : ∃ g', Good s.giveUp g' [] loose := by
  have h1 : Good s { g with why := fun _ => True } [] loose := { h with reason := fun _ _ => .inr (.inr trivial) }
  exact ⟨_, h1.giveUp fun _ _ _ _ _ => trivial⟩

theorem Settled.expire (h : Settled s g) (now grace : Nat)
    (hwhy : ∀ (id : Nat) (j : Job J), s.jobs[id]? = some j → j.number ≠ none →
      (s.forget now grace).couldRun j.request = false → g.why (id, j.to, workersWent)) :
    Steady (s.expire now grace) g (s.forget now grace).givesUp := by
  obtain ⟨_, -, h⟩ := h
  exact ((h.forget now grace).giveUp hwhy).settle

theorem dismiss_kept (s : State J W) (id : Nat) (p : Execution.Performed) : (s.dismiss id p).went = s.went ∧
    (s.dismiss id p).queue.workers.map (fun w => (w.id, w.shape)) = s.queue.workers.map (fun w => (w.id, w.shape)) := by
  unfold State.dismiss; repeat' split
  · exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · exact ⟨answer_went _ _ _, by rw [(answer_members _ _ _).2.2]; exact Schedule.leave_same _ _⟩

/-- Whether a worker went with an action, by a line of it: it had the action, on one of its lines or in its inbox. Or the action waited,
and as many workers were remembered as may be, so that one was forgotten early. -/
@[expose] def State.WentWith (s : State J W) (line job : Nat) : Prop :=
  (∃ (l : Line) (place : Place) (work : Work), s.lines[line]? = some l ∧ s.Has l.worker place work ∧ work.job = job) ∨
    maxGone ≤ s.went.length ∧ ∃ j : Job J, s.jobs[job]? = some j ∧ j.number ≠ none

/-- A start leaves the actions as they are, but for the numbers of those that wait no more. -/
theorem start_jobs (s : State J W) (i : Nat) :
    s.start.jobs[i]? = s.jobs[i]? ∨ s.start.jobs[i]? = s.jobs[i]?.map ({ · with number := none }) := by
  have give (t : Start) (s : State J W) : (s.give t).jobs[i]? = s.jobs[i]? ∨
      (s.give t).jobs[i]? = s.jobs[i]?.map ({ · with number := none }) := by
    unfold State.give
    split
    · rename_i id m _ _
      have : (s.jobs.modify id ({ · with number := none }))[i]? = s.jobs[i]? ∨
          (s.jobs.modify id ({ · with number := none }))[i]? = s.jobs[i]?.map ({ · with number := none }) := by
        simp only [Std.TreeMap.getElem?_modify, Std.LawfulEqCmp.compare_eq_iff_eq]
        split
        · rename_i e; subst e; exact .inr rfl
        · exact .inl rfl
      dsimp only
      split <;> exact this
    · exact .inl rfl
  have : ∀ (l : List Start) (s : State J W), (l.foldl .give s).jobs[i]? = s.jobs[i]? ∨
      (l.foldl .give s).jobs[i]? = s.jobs[i]?.map ({ · with number := none }) := by
    intro l; induction l with
    | nil => exact fun _ => .inl rfl
    | cons t l ih =>
      intro s
      rcases ih (s.give t) with e | e <;> rcases give t s with e' | e'
      · exact .inl (e.trans (e' ▸ rfl))
      · exact .inr (e.trans e')
      · exact .inr (e.trans (e' ▸ rfl))
      · right; rw [List.foldl_cons, e, e']; cases s.jobs[i]? <;> rfl
  exact this _ _

/-- Giving up leaves what could run so. -/
theorem giveUp_could (s : State J W) (r : device_request) : s.giveUp.start.couldRun r = s.couldRun r := by
  rw [start_could]
  refine could_same ?_ ?_ r
  · exact (giveUp_kept _).2
  · exact (giveUp_kept _).1

/-- A line that fails leaves what could run as `drop` does, also where what waits in vain gives up. -/
theorem fail_could_eq (s : State J W) (line : Nat) (began : Bool) (now : Nat) (r : device_request) :
    (s.fail line began now).couldRun r = (s.drop line began now).couldRun r := by
  unfold State.fail; dsimp only; split
  · rfl
  · exact giveUp_could _ r

/-- Whoever fails is lost, also where what waits in vain gives up. -/
theorem fail_member {line : Nat} {l : Line} (hl : s.lines[line]? = some l) (began : Bool) (now : Nat) :
    (s.fail line began now).members[l.worker]? = none := by
  unfold State.fail; dsimp only; split
  · exact drop_member hl began now
  · exact none_start (by rw [(giveUp_same _).1]; exact drop_member hl began now)

/-- A worker that `drop` leaves out is not there after the step. -/
theorem fail_none {line : Nat} {began : Bool} {now k : Nat} (h : (s.drop line began now).members[k]? = none) :
    (s.fail line began now).members[k]? = none := by
  unfold State.fail; dsimp only; split
  · exact h
  · exact none_start (by rw [(giveUp_same _).1]; exact h)

/-- What is so once a line failed, whatever the reasons are. -/
theorem Settled.dropped (h : Settled s g) (line : Nat) (began : Bool) (now : Nat) :
    ∃ g', Good (s.drop line began now) g' [] [] := by
  cases hl : s.lines[line]? with
  | none => simp only [State.drop, hl]; obtain ⟨_, _, hg⟩ := h; exact ⟨_, hg⟩
  | some l =>
    obtain ⟨ids, t, _, e, h1, -⟩ := h.failing hl began now
    rw [← List.append_nil ids] at h1
    obtain ⟨_, h2⟩ := Good.enters h1
    rw [e]; exact ⟨_, h2.start⟩

/-- What is so once a line failed, and once what waits in vain gave up then, whatever the reasons are. -/
theorem Settled.gaveUp (h : Settled s g) (line : Nat) (began : Bool) (now : Nat) :
    ∃ g', Good (s.drop line began now).giveUp g' [] [] := by
  obtain ⟨_, h1⟩ := h.dropped line began now
  exact h1.giveUp_any

/-- What is there after a line failed was there before, for the same caller and with the same request. -/
theorem Settled.drop_jobs (h : Settled s g) (line : Nat) (began : Bool) (now : Nat) (i : Nat) (j : Job J)
    (hj : (s.drop line began now).jobs[i]? = some j) : ∃ j0 : Job J, s.jobs[i]? = some j0 ∧ j.to = j0.to ∧ j.request = j0.request ∧
      (j.number ≠ none → j0.number ≠ none ∨ (s.drop line began now).couldRun j.request = true) := by
  cases hl : s.lines[line]? with
  | none => simp only [State.drop, hl] at hj; exact ⟨j, hj, rfl, rfl, .inl⟩
  | some l =>
    obtain ⟨ids, t, _, e, -, hnum, -, -, hjobs, -⟩ := h.failing hl began now
    have hc (r : device_request) : (s.drop line began now).couldRun r = t.couldRun r := by
      rw [e, start_could, (reenters_kept ids t).1]
    rw [e] at hj
    obtain ⟨j', hj', e1, e2, e0⟩ : ∃ j' : Job J, (ids.foldl State.reenter t).jobs[i]? = some j' ∧ j.to = j'.to ∧
        j.request = j'.request ∧ (j.number ≠ none → j'.number = j.number) := by
      rcases start_jobs (ids.foldl State.reenter t) i with e1 | e1
      · exact ⟨j, e1 ▸ hj, rfl, rfl, fun _ => rfl⟩
      · rw [e1] at hj; obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hj; exact ⟨x, hx, rfl, rfl, fun hn => absurd rfl hn⟩
    obtain ⟨j1, hj1, e3, e4, e7⟩ := (reenters_kept ids t).2 i j' hj'
    obtain ⟨j0, hj0, e5, e6⟩ := hjobs i j1 hj1
    refine ⟨j0, hj0, e1.trans (e3.trans e5), e2.trans (e4.trans e6), fun hn => ?_⟩
    rcases e7 with e7 | e7
    · have hn0 := hnum i
      rw [hj1, hj0] at hn0
      have hn0 : j1.number = j0.number := Option.some.inj hn0
      exact .inl (by rw [← hn0, ← e7, e0 hn]; exact hn)
    · exact .inr (by rw [hc, e2, e4]; exact e7)

/-- A line fails. Where as many workers were remembered as may be, what waits in vain gives up as well. -/
theorem Settled.fail (h : Settled s g) (line : Nat) (began : Bool) (now : Nat)
    (hwhy : ∀ (i : Nat) (j : Job J), s.jobs[i]? = some j → (s.fail line began now).couldRun j.request = false →
      s.WentWith line i → g.why (i, j.to, workersWent)) :
    Steady (s.fail line began now) { g with
      failed := (if began then s.jobOf line else []) ++ g.failed
      lost := (s.lostWith (s.fail line began now) line).toList ++ g.lost } (s.fails line began now) := by
  have hlost : s.lostWith (s.fail line began now) line = s.lostWith (s.drop line began now) line := by
    unfold State.lostWith
    cases hl : s.lines[line]? with
    | none => rfl
    | some l => simp only [fail_member hl, drop_member hl]
  rw [hlost]
  have h1 := h.drop line began now fun i j l hj hc hl hhas =>
    hwhy i j hj (by rw [fail_could_eq]; exact hc) (.inl (let ⟨place, work, h1, h2⟩ := hhas; ⟨l, place, work, hl, h1, h2⟩))
  have hfails : s.fails line began now = s.drops line began now ++
      if s.went.length < maxGone then [] else (s.drop line began now).givesUp := rfl
  rw [hfails]
  by_cases hcap : s.went.length < maxGone
  · rw [show s.fail line began now = s.drop line began now by simp only [State.fail, hcap, if_true], if_pos hcap, List.append_nil]
    exact h1
  · rw [show s.fail line began now = (s.drop line began now).giveUp.start by simp only [State.fail, hcap, if_false],
      if_neg hcap]
    obtain ⟨_, -, h2⟩ := h1
    have h3 := Good.giveUp h2 fun id j hj hn hc => by
      obtain ⟨j0, hj0, e1, e2, e3⟩ := h.drop_jobs line began now id j hj
      rw [e1]
      refine hwhy id j0 hj0 (by rw [fail_could_eq, ← e2]; exact hc) (.inr ⟨Nat.le_of_not_lt hcap, j0, hj0, ?_⟩)
      exact (e3 hn).resolve_right (by rw [hc]; simp)
    rw [State.givesUp, ← List.append_assoc]
    exact (Grows.more h3).settle

theorem Settled.look (h : Settled s g) (line : Nat) (wake : W) (gone : Bool) (now : Nat)
    (hwhy : ∀ (i : Nat) (j : Job J), s.jobs[i]? = some j → gone = true →
      (s.look line wake gone now).2.couldRun j.request = false → s.WentWith line i → g.why (i, j.to, workersWent)) :
    Steady (s.look line wake gone now).2 { g with
      lost := (s.lostWith (s.look line wake gone now).2 line).toList ++ g.lost } ((Step.look line wake gone now).queued s) := by
  have same {t : State J W} (ht : ∀ l : Line, s.lines[line]? = some l → s.members[l.worker]? = none ∨
      ∃ m, t.members[l.worker]? = some m) : s.lostWith t line = none := by
    unfold State.lostWith
    split
    · rfl
    · rename_i l hl
      rcases ht l hl with h | ⟨m, h⟩
      · simp [h]
      · rw [h]
        split
        · rename_i h1 h2; cases h2
        · rfl
  have here (l : Line) (_ : s.lines[line]? = some l) : s.members[l.worker]? = none ∨
      ∃ m, s.members[l.worker]? = some m := by cases s.members[l.worker]? <;> simp
  unfold State.look Step.queued
  split
  · rename_i hl; simp only [hl]; rw [same here]; exact h.steady
  rename_i l hl
  simp only [hl]
  split
  · rename_i hw
    rw [if_neg (by simp [hw]), same here]; exact h.steady
  rename_i hw
  split
  · rename_i hm
    rw [if_neg (by simp [Std.TreeMap.contains_eq_isSome_getElem?, hm])]
    obtain ⟨events, e, h⟩ := h
    show Steady _ { g with lost := (s.lostWith { s with lines := s.lines.erase line } line).toList ++ g.lost } []
    rw [same (t := { s with lines := s.lines.erase line }) here]
    exact ⟨events, e, h.erase hl hw hm⟩
  rename_i member hm
  split
  · rename_i hgo
    rw [if_pos (by simp [hgo, hw, Std.TreeMap.contains_eq_isSome_getElem?, hm])]
    refine h.fail line false now fun i j hj hc hhas => hwhy i j hj hgo ?_ hhas
    rw [show (s.look line wake gone now).2 = s.fail line false now by simp only [State.look, hl, hw, hm, hgo, if_true]]
    exact hc
  rename_i hgo
  have hq : (gone && l.work.isNone && s.members.contains l.worker) = false := by simp [hgo]
  simp only [hq, Bool.false_eq_true, if_false]
  obtain ⟨events, e, h⟩ := h
  have put (m : Member W) (l' : Line) (h' : s.lines[line]? = some l') : s.members[l'.worker]? = none ∨
      ∃ n, (s.members.insert l.worker m)[l'.worker]? = some n := by
    rw [hl] at h'; obtain rfl := Option.some.inj h'; exact .inr ⟨m, by simp⟩
  split
  · rename_i hi; rw [same (put _)]; exact ⟨events, e, h.pop hl hw hm hi⟩
  · rename_i hi
    split
    · rw [same here]; exact ⟨events, e, h⟩
    · rename_i hn; rw [same (put _)]; exact ⟨events, e, h.rest wake hl hw hm hi (Bool.eq_false_iff.mpr hn)⟩

/-! ## Any number of steps -/

def World.past (w : World J W) (h : History) : Past J :=
  { h, before := w.answers.map (·.1), arrived := w.arrived, failed := w.failed, left := w.left, joined := w.joined
    lost := w.lost }

/-- Why a step may answer an action, other than that whoever asked has left, or that it lost its workers. -/
@[expose] def Step.why (s : State J W) : Step J W → Nat × J × Execution.Performed → Prop
  | arrive to wanted _, e => s.admit wanted = .error e.2.2 ∧ e.1 = s.nextJob ∧ e.2.1 = to
  | finish line performed, e => ∃ (l : Line) (work : Work), s.lines[line]? = some l ∧ l.work = some work ∧
    e.1 = work.job ∧ e.2.2 = performed
  | expire now grace, e => e.2.2 = workersWent ∧ ∃ job : Job J, s.jobs[e.1]? = some job ∧ job.to = e.2.1 ∧ job.number ≠ none ∧
    (s.forget now grace).couldRun job.request = false
  | fail line began now, e => e.2.2 = workersWent ∧ ∃ job : Job J, s.jobs[e.1]? = some job ∧ job.to = e.2.1 ∧
    (s.fail line began now).couldRun job.request = false ∧ s.WentWith line e.1
  | look line wake gone now, e => e.2.2 = workersWent ∧ gone = true ∧ ∃ job : Job J, s.jobs[e.1]? = some job ∧ job.to = e.2.1 ∧
    (s.look line wake gone now).2.couldRun job.request = false ∧ s.WentWith line e.1
  | _, _ => False

structure World.Good (w : World J W) (events : List Schedule.Event) : Prop where
  ends : ∃ before, events = before ++ [.start]
  good : Pool.Steps.Good w.state (w.past (Schedule.after events)) [] []
  out : w.state.out = []
  told : ∀ a ∈ w.answers, ∃ wanted, (a.1, a.2.1, wanted) ∈ w.arrived

/-- Whatever a step does to the queue ends with a `start`. -/
theorem queued_ends (s : State J W) (step : Step J W) : step.queued s = [] ∨ ∃ before, step.queued s = before ++ [.start] := by
  have fails (line : Nat) (began : Bool) (now : Nat) :
      s.fails line began now = [] ∨ ∃ before, s.fails line began now = before ++ [.start] := by
    unfold State.fails
    by_cases hcap : s.went.length < maxGone
    · rw [if_pos hcap, List.append_nil]; split
      · exact .inl rfl
      · exact .inr ⟨_, rfl⟩
    · rw [if_neg hcap, State.givesUp, ← List.append_assoc]; exact .inr ⟨_, rfl⟩
  unfold Step.queued
  cases step with
  | arrive to wanted left =>
    dsimp only; split
    · exact .inl rfl
    · exact .inr ⟨_, rfl⟩
  | withdraw id =>
    dsimp only; split
    · exact .inl rfl
    · exact .inr ⟨[_], rfl⟩
  | join token items =>
    dsimp only; split
    · exact .inl rfl
    · exact .inr ⟨[_], rfl⟩
  | look line wake gone now =>
    dsimp only; split
    · exact .inl rfl
    · split
      · exact fails _ _ _
      · exact .inl rfl
  | finish line performed =>
    dsimp only; split
    · exact .inl rfl
    · exact .inr ⟨[_], rfl⟩
  | fail line began now => exact fails _ _ _
  | expire now grace => exact .inr ⟨_, rfl⟩

/-- What is so before what is to be done is. -/
theorem World.Good.run {w : World J W} {events : List Schedule.Event} (h : w.Good events) (step : Step J W) :
    Steady (step.run w.state) { ((w.next step).past (Schedule.after events)) with
      before := w.answers.map (·.1), why := step.why w.state, base := events } (step.queued w.state) := by
  have h1 (why) : Settled w.state { w.past (Schedule.after events) with why, base := events } := by
    obtain ⟨before, rfl⟩ := h.ends
    exact ⟨before, ⟨rfl, List.prefix_rfl⟩, { h.good.because h.out why with grows := ⟨[], by rw [List.append_nil]; rfl⟩ }⟩
  cases step with
  | arrive to wanted left =>
    have := (h1 ((Step.arrive to wanted left).why w.state)).arrive to wanted left fun _ h => ⟨h, rfl, rfl⟩
    cases left <;> exact this
  | withdraw id => exact (h1 _).withdraw id
  | join token items =>
    have := (h1 ((Step.join token items).why w.state)).join token items
    rw [← joined_new (h1 _)] at this
    exact this
  | look line wake gone now => exact (h1 _).look line wake gone now fun i j hj hg hc hw => ⟨rfl, hg, j, hj, rfl, hc, hw⟩
  | finish line performed => exact (h1 _).finish line performed fun l work _ hl hw => ⟨l, work, hl, hw, rfl, rfl⟩
  | fail line began now =>
    have := (h1 ((Step.fail line began now).why w.state)).fail line began now fun i j hj hc hw => ⟨rfl, j, hj, rfl, hc, hw⟩
    cases began <;> exact this
  | expire now grace => exact (h1 _).expire now grace fun id j hj hn hc => ⟨rfl, j, hj, rfl, hn, hc⟩

theorem World.Good.next {w : World J W} {events : List Schedule.Event} (h : w.Good events) (step : Step J W) :
    (w.next step).Good (events ++ step.queued w.state) := by
  have h3 := h.told
  have hh : (step.queued w.state).foldl .next (Schedule.after events) = Schedule.after (events ++ step.queued w.state) := by
    rw [Schedule.after, Schedule.after, List.foldl_append]
  have h0 := h.ends
  obtain ⟨_, -, h⟩ := h.run step
  have hh : (step.queued w.state).foldl .next ((w.next step).past (Schedule.after events)).h = _ := hh
  simp only [hh] at h
  have ha : ∀ x ∈ w.arrived, x ∈ (w.next step).arrived := by
    cases step
    case arrive => exact fun _ h => .tail _ h
    all_goals exact fun _ h => h
  have hans : (w.next step).answers = (step.run w.state).out.filterMap Effect.answered ++ w.answers := by
    simp [World.next, State.flush]
  refine ⟨?_, ?_, rfl, ?_⟩
  · rcases queued_ends w.state step with e | ⟨more, e⟩
    · rw [e, List.append_nil]; exact h0
    · exact ⟨events ++ more, by rw [e, List.append_assoc]⟩
  · have hb : (w.next step).answers.map (·.1) = (step.run w.state).answers ++ w.answers.map (·.1) := by
      rw [hans, List.map_append]; rfl
    have h0 : (w.next step).state.answers = [] := rfl
    exact { h with
      past := ⟨_, rfl⟩
      grows := ⟨events ++ step.queued w.state, rfl⟩
      known := fun i => by
        show _ ↔ _ ∨ i ∈ (w.next step).state.answers ++ (w.next step).answers.map (·.1)
        rw [h0, List.nil_append, hb]; exact h.known i
      once := by
        show ((w.next step).state.answers ++ (w.next step).answers.map (·.1)).Nodup
        rw [h0, List.nil_append, hb]; exact h.once
      still := fun i j hj => by
        show i ∉ (w.next step).state.answers ++ (w.next step).answers.map (·.1) ∧ _
        rw [h0, List.nil_append, hb]; exact h.still i j hj
      told := fun _ he => (nomatch he), reason := fun _ he => nomatch he }
  · intro x hx
    rw [hans] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact h.told x hx
    · obtain ⟨wanted, hw⟩ := h3 x hx; exact ⟨wanted, ha _ hw⟩

theorem started_nothing : Schedule.after ([] ++ [.start]) = {} := by
  simp [Schedule.after, History.next, Schedule.Queue.start, Schedule.round, Schedule.Queue.learned]

theorem good_nothing : ({} : World J W).Good [.start] := by
  refine ⟨⟨[], rfl⟩, ?_, rfl, fun _ h => (nomatch h)⟩
  rw [show Schedule.after [.start] = {} from started_nothing]
  have no {α : Type} (k : Nat) (x : α) : ¬ (∅ : Std.TreeMap Nat α)[k]? = some x := by simp
  have hno (k p w) : ¬ ({} : State J W).Has k p w := by
    cases p <;> rintro ⟨x, hx, -⟩ <;> exact no _ _ hx
  exact {
    past := ⟨[], rfl⟩, grows := ⟨[], rfl⟩, queue := rfl
    known := fun i => by simp [State.answers, World.past]
    once := .nil
    still := fun _ _ h => absurd h (no _ _), told := fun _ h => (nomatch h), few := fun i => Nat.zero_le _
    fewer := fun _ _ h => absurd h (no _ _), wanted := fun _ _ h => absurd h (no _ _)
    left := fun _ h => (nomatch h)
    waits := fun n i => by simp
    inQueue := fun n => by
      simp only [List.not_mem_nil, false_and, exists_false, or_false]
      constructor
      · rintro ⟨_, h⟩; exact absurd h (no _ _)
      · rintro ⟨_, l, h, -⟩; cases h
    works := fun _ _ _ h => absurd h (hno _ _ _), apart := fun _ _ _ _ _ _ h => absurd h (hno _ _ _)
    inboxes := fun _ _ h => absurd h (no _ _), placed := fun _ _ h => absurd h (no _ _)
    nowhere := fun _ h => (nomatch h), looseOnce := .nil
    started := fun _ _ _ h => absurd h (hno _ _ _), running := fun _ _ _ h => absurd h (hno _ _ _)
    taken := fun _ h => (nomatch h), todoRuns := fun _ h => (nomatch h), todoOnce := .nil
    members := fun k => by
      constructor
      · rintro ⟨_, h⟩; exact absurd h (no _ _)
      · rintro ⟨_, h, -⟩; cases h
    busy := fun _ _ h => absurd h (no _ _), idleOnce := fun _ _ h => absurd h (no _ _)
    idle := fun _ _ h => absurd h (no _ _), lines := fun _ _ h => absurd h (no _ _)
    memberNames := fun _ _ h => absurd h (no _ _), lineNames := fun _ _ h => absurd h (no _ _)
    joinedOnce := .nil, joinedBefore := fun _ h => (nomatch h), failedBefore := fun _ h => nomatch h
    arrivedBefore := fun _ h => (nomatch h), arrivedOnce := .nil
    names := Platform.Names.good_empty
    asks := fun _ _ h => absurd h (no _ _), shapes := fun _ h => (nomatch h)
    entry := fun _ _ h => absurd h (no _ _), keyed := fun _ _ h => absurd h (no _ _), workEntry := fun _ _ _ h => absurd h (hno _ _ _)
    leftOnly := fun _ _ h => absurd h (no _ _), reason := fun _ h => (nomatch h)
    tokens := fun _ _ _ _ h => absurd h (no _ _), gone := rfl, wentNames := fun _ h => (nomatch h)
    fresh := fun _ _ h => absurd h (no _ _) }

/-- What happened to the queue is what the steps say of it. -/
theorem histories (steps : List (Step J W)) : (after steps).Good (after steps).queued := by
  have : ∀ (steps : List (Step J W)) (w : World J W), w.Good w.queued → (steps.foldl .next w).Good (steps.foldl .next w).queued := by
    intro steps; induction steps with
    | nil => exact fun _ h => h
    | cons step steps ih => exact fun w h => ih _ (h.next step)
  exact this steps _ good_nothing

theorem after_good (steps : List (Step J W)) : ∃ events, (after steps).Good events := ⟨_, histories steps⟩

/-! ## Idle lines are woken -/

/-- From one state to the next, lines are idle or woken. -/
def Woken (s t : State J W) : Prop :=
  (∀ e ∈ s.out, e ∈ t.out) ∧ ∀ line wake, s.Idle line wake → t.Idle line wake ∨ .wake wake ∈ t.out

theorem Woken.trans {s t u : State J W} (h : Woken s t) (h' : Woken t u) : Woken s u :=
  ⟨fun e he => h'.1 e (h.1 e he), fun l w hi => (h.2 l w hi).elim (h'.2 l w) fun hw => .inr (h'.1 _ hw)⟩

/-- For parts that leave the workers as they are. -/
theorem Woken.same {s t : State J W} (hm : t.members = s.members) (ho : ∀ e ∈ s.out, e ∈ t.out) : Woken s t :=
  ⟨ho, fun _ _ ⟨k, m, h1, h2⟩ => .inl ⟨k, m, hm ▸ h1, h2⟩⟩

theorem Woken.rfl {s : State J W} : Woken s s := .same (Eq.refl _) fun _ h => h

theorem Woken.fold {α : Type} {f : State J W → α → State J W} (h : ∀ s a, Woken s (f s a)) (l : List α) :
    ∀ s, Woken s (l.foldl f s) := by
  induction l with
  | nil => exact fun _ => .rfl
  | cons a l ih => exact fun s => (h s a).trans (ih _)

/-- For parts that change one worker. -/
theorem Woken.insert {s t : State J W} {k : Nat} {m n : Member W} (hm : s.members[k]? = some m)
    (ht : t.members = s.members.insert k n) (ho : ∀ e ∈ s.out, e ∈ t.out)
    (hi : ∀ i ∈ m.idle, i ∈ n.idle ∨ .wake i.2 ∈ t.out) : Woken s t := by
  refine ⟨ho, fun line wake ⟨k', m', h1, h2⟩ => ?_⟩
  by_cases hk : k = k'
  · subst hk
    rw [hm] at h1; obtain rfl := Option.some.inj h1
    exact (hi _ h2).imp_left fun h => ⟨k, n, by simp [ht], h⟩
  · exact .inl ⟨k', m', by simp [ht, Std.TreeMap.getElem?_insert, hk, h1], h2⟩

theorem woken_give (s : State J W) (t : Start) : Woken s (s.give t) := by
  unfold State.give
  split
  · rename_i id member _ hm
    dsimp only
    split
    · exact .insert hm rfl (fun _ h => h) fun _ h => .inl h
    · rename_i line wake idle hi
      refine .insert hm rfl (fun _ h => .tail _ h) fun i h => ?_
      rw [hi] at h
      rcases List.mem_cons.mp h with rfl | h
      · exact .inr (.head _)
      · exact .inl h
  · exact .rfl

theorem woken_start (s : State J W) : Woken s s.start :=
  (Woken.same (s := s) (t := { s with queue := s.queue.start.1 }) rfl fun _ h => h).trans
    (Woken.fold woken_give s.queue.start.2.reverse _)

theorem woken_answer (s : State J W) (id : Nat) (p : Execution.Performed) : Woken s (s.answer id p) := by
  unfold State.answer; split
  · exact .rfl
  · exact .same rfl fun _ h => .tail _ h

theorem woken_enter (s : State J W) (id : Nat) : Woken s (s.enter id) := by
  unfold State.enter
  repeat' split
  all_goals first
    | exact .rfl
    | exact woken_answer _ _ _
    | exact .same rfl fun _ h => h

theorem woken_reenter (s : State J W) (id : Nat) : Woken s (s.reenter id) := by
  unfold State.reenter
  repeat' split
  · exact .rfl
  · exact woken_answer _ _ _
  · exact woken_enter _ _

theorem woken_lose (s : State J W) (worker now : Nat) : Woken s (s.lose worker now).2 := by
  unfold State.lose; split
  · exact .rfl
  · rename_i member hm
    refine ⟨fun e h => List.mem_append_right _ h, fun line wake ⟨k, m, h1, h2⟩ => ?_⟩
    by_cases hk : worker = k
    · subst hk
      rw [hm] at h1; obtain rfl := Option.some.inj h1
      exact .inr (List.mem_append_left _ (List.mem_map.mpr ⟨_, h2, rfl⟩))
    · exact .inl ⟨k, m, by simp [Std.TreeMap.getElem?_erase, hk, h1], h2⟩

theorem woken_drop (s : State J W) (line : Nat) (began : Bool) (now : Nat) : Woken s (s.drop line began now) := by
  unfold State.drop; split
  · exact .rfl
  · refine .trans ?_ (woken_start _)
    refine .trans ?_ (Woken.fold woken_reenter _ _)
    refine .trans ?_ (Woken.same (s := (State.lose _ _ _).2) rfl fun _ h => h)
    refine .trans ?_ (woken_lose _ _ _)
    split
    · exact .rfl
    · exact .same rfl fun _ h => h

theorem woken_dismiss (s : State J W) (id : Nat) (p : Execution.Performed) : Woken s (s.dismiss id p) := by
  unfold State.dismiss; repeat' split
  · exact .rfl
  · exact .rfl
  · refine .trans ?_ (woken_answer _ _ _)
    exact .same rfl fun _ h => h

theorem woken_giveUp (s : State J W) : Woken s s.giveUp := by
  have tell (s : State J W) (n : Nat) : Woken s (s.turnAway n) := by
    unfold State.turnAway; split
    · exact .rfl
    · refine .trans ?_ (woken_answer _ _ _)
      exact .same rfl fun _ h => h
  unfold State.giveUp
  refine .trans ?_ (Woken.fold tell _ _)
  exact .same rfl fun _ h => h

theorem woken_failing (s : State J W) (line : Nat) (began : Bool) (now : Nat) : Woken s (s.fail line began now) := by
  unfold State.fail; dsimp only; split
  · exact woken_drop _ _ _ _
  · exact .trans (woken_drop _ _ _ _) (.trans (woken_giveUp _) (woken_start _))

theorem woken_run (h : Good s g [] []) (step : Step J W) : Woken s (step.run s) := by
  cases step with
  | arrive to wanted left =>
    simp only [Step.run, State.arriveAndHear, State.arrive]
    split
    · exact .same rfl fun _ h => .tail _ h
    · refine .trans (.trans ?_ (woken_enter _ _)) (woken_start _)
      exact .same rfl fun _ h => h
  | withdraw id =>
    simp only [Step.run, State.withdraw]
    repeat' split
    · exact .rfl
    · exact .same rfl fun _ h => h
    · exact .trans (woken_dismiss _ _ _) (woken_start _)
  | join token items =>
    simp only [Step.run, State.join]
    split
    · exact .same rfl fun _ h => h
    repeat' split
    all_goals try exact .rfl
    refine .trans ?_ (woken_start _)
    refine ⟨fun _ h => h, fun line wake ⟨k, m, h1, h2⟩ => .inl ⟨k, m, ?_, h2⟩⟩
    -- The number of the new worker was nobody's.
    obtain ⟨events, e⟩ := h.past
    have := Schedule.here_before events (e ▸ (h.members k).mp ⟨m, h1⟩)
    rw [← e, ← h.queue] at this
    simp [State.newLine, Std.TreeMap.getElem?_insert, (Nat.ne_of_lt this).symm, h1]
  | look line wake gone now =>
    simp only [Step.run, State.look]
    split
    · exact .rfl
    split
    · exact .rfl
    split
    · exact .same rfl fun _ h => h
    rename_i member hm
    split
    · exact woken_failing _ _ _ _
    split
    · exact .insert hm rfl (fun _ h => h) fun _ h => .inl h
    · split
      · exact .rfl
      · exact .insert hm rfl (fun _ h => h) fun _ h => .inl (.tail _ h)
  | finish line performed =>
    simp only [Step.run, State.finish]
    split
    · exact .rfl
    split
    · exact .rfl
    · refine .trans (.trans ?_ (woken_answer _ _ _)) (woken_start _)
      exact .same rfl fun _ h => h
  | fail line began now => exact woken_failing _ _ _ _
  | expire now grace => exact .trans (woken_giveUp (s.forget now grace)) (woken_start _)

/-! ## What stays as it is -/

/-- What the workers that are there call themselves. -/
def State.token (s : State J W) (k : Nat) : Option ByteArray := s.members[k]?.map (·.token)

theorem token_put {m : Member W} {k : Nat} (hm : s.members[k]? = some m) {n : Member W} {t : State J W}
    (ht : t.members = s.members.insert k n) (hn : n.token = m.token) (i : Nat) : t.token i = s.token i := by
  simp only [State.token, ht, Std.TreeMap.getElem?_insert, Std.LawfulEqCmp.compare_eq_iff_eq]
  split
  · rename_i e; subst e; simp [hm, hn]
  · rfl

theorem token_start (s : State J W) (k : Nat) : s.start.token k = s.token k := by
  have : ∀ (l : List Start) (s : State J W), (l.foldl .give s).token k = s.token k := by
    intro l; induction l with
    | nil => exact fun _ => rfl
    | cons t l ih =>
      refine fun s => (ih _).trans ?_
      unfold State.give
      split
      · rename_i id m _ hm
        dsimp only
        split
        · exact token_put (n := { m with inbox := m.inbox ++ [⟨id, t⟩] }) hm rfl rfl k
        · rename_i idle _
          exact token_put (n := { m with idle }) hm rfl rfl k
      · rfl
  exact this _ _

theorem token_same {t : State J W} (h : t.members = s.members) (k : Nat) : t.token k = s.token k := by
  simp only [State.token, h]

/-- A line that fails leaves the workers that `drop` does. -/
theorem fail_token (s : State J W) (line : Nat) (began : Bool) (now k : Nat) :
    (s.fail line began now).token k = (s.drop line began now).token k := by
  unfold State.fail; dsimp only; split
  · rfl
  · rw [token_start]; exact token_same (giveUp_same _).1 k

/-- Which workers are there after a step: those that were, but for one that came, or one whose line failed. -/
theorem Settled.workers (h : Settled s g) (step : Step J W) : (∀ k, (step.run s).token k = s.token k) ∨
    (∃ token items, step = .join token items ∧
      ∀ k, (step.run s).token k = if k = s.queue.nextWorker then some token else s.token k) ∨
    ∃ (line : Nat) (l : Line), s.lines[line]? = some l ∧
      ((∃ began now, step = .fail line began now) ∨ ∃ wake now, step = .look line wake true now ∧ l.work = none) ∧
      ∀ k, (step.run s).token k = if k = l.worker then none else s.token k := by
  have failed {line : Nat} {l : Line} (hl : s.lines[line]? = some l) (began : Bool) (now : Nat) (k : Nat) :
      (s.fail line began now).token k = if k = l.worker then none else s.token k := by
    obtain ⟨ids, t, _, e, -, -, h1, -⟩ := h.failing hl began now
    rw [fail_token, e, token_start, token_same (enters_members ids t).1]
    simp only [State.token, h1 k]; split <;> rfl
  cases step with
  | arrive to wanted left =>
    refine .inl fun k => ?_
    simp only [Step.run, State.arriveAndHear, State.arrive]; split
    · rfl
    · rw [token_start]; exact token_same (enter_members _ _).1 k
  | withdraw id =>
    refine .inl fun k => ?_
    simp only [Step.run, State.withdraw]; repeat' split
    · rfl
    · rfl
    · rw [token_start]; exact token_same (dismiss_same _ _ _).1 k
  | join token items =>
    simp only [Step.run, State.join]; split
    · exact .inl fun _ => rfl
    repeat' split
    all_goals try exact .inl fun _ => rfl
    refine .inr (.inl ⟨token, items, rfl, fun k => ?_⟩)
    rw [token_start]
    simp only [State.token, State.newLine, Std.TreeMap.getElem?_insert, Std.LawfulEqCmp.compare_eq_iff_eq]
    by_cases e : s.queue.nextWorker = k
    · simp [e]
    · simp [e, Ne.symm e]
  | look line wake gone now =>
    simp only [Step.run, State.look]; split
    · exact .inl fun _ => rfl
    rename_i l hl
    split
    · exact .inl fun _ => rfl
    rename_i hw
    split
    · exact .inl fun _ => rfl
    rename_i m hm
    split
    · rename_i hg; subst hg
      exact .inr (.inr ⟨line, l, hl, .inr ⟨wake, now, rfl, hw⟩, failed hl false now⟩)
    split
    · exact .inl (token_put hm rfl rfl)
    · split
      · exact .inl fun _ => rfl
      · exact .inl (token_put hm rfl rfl)
  | finish line performed =>
    refine .inl fun k => ?_
    simp only [Step.run, State.finish]; repeat' split
    · rfl
    · rfl
    · rw [token_start]; exact token_same (answer_members _ _ _).1 k
  | fail line began now =>
    cases hl : s.lines[line]? with
    | none => exact .inl fun _ => by rw [Step.run, fail_token]; simp only [State.drop, hl]
    | some l => exact .inr (.inr ⟨line, l, hl, .inl ⟨began, now, rfl⟩, failed hl began now⟩)
  | expire now grace =>
    refine .inl fun k => ?_
    simp only [Step.run, State.expire]
    rw [token_start]; exact token_same (s := s) (giveUp_same (s.forget now grace)).1 k

/-- From one state to the next, lines have the same worker, if they are there. -/
def Lined (s t : State J W) : Prop :=
  ∀ (n : Nat) (l' : Line), t.lines[n]? = some l' → ∃ l, s.lines[n]? = some l ∧ l.worker = l'.worker

theorem Lined.trans {s t u : State J W} (h : Lined s t) (h' : Lined t u) : Lined s u := fun n l hl =>
  let ⟨_, h1, e1⟩ := h' n l hl; let ⟨x, h2, e2⟩ := h n _ h1; ⟨x, h2, e2.trans e1⟩

theorem Lined.same {s t : State J W} (h : t.lines = s.lines) : Lined s t := fun _ l hl => ⟨l, h ▸ hl, rfl⟩

theorem Lined.put {l : Line} {n : Nat} (hl : s.lines[n]? = some l) {l' : Line} {t : State J W}
    (ht : t.lines = s.lines.insert n l') (hk : l'.worker = l.worker) : Lined s t := by
  intro i x hx
  simp only [ht, Std.TreeMap.getElem?_insert, Std.LawfulEqCmp.compare_eq_iff_eq] at hx
  split at hx
  · rename_i e; subst e; obtain rfl := Option.some.inj hx; exact ⟨l, hl, hk.symm⟩
  · exact ⟨x, hx, rfl⟩

theorem Good.lined_start (h : Good s g [] loose) : Lined s s.start := by
  have : ∀ (l : List Start) (s : State J W), Good s { g with h := g.h.next .start } l loose →
      Lined s (l.foldl .give s) := by
    intro l; induction l with
    | nil => exact fun _ _ => .same rfl
    | cons t l ih =>
      refine fun s h => .trans ?_ (ih _ h.give)
      unfold State.give
      split
      · rename_i id m _ hm
        dsimp only
        split
        · exact .same rfl
        · rename_i line wake idle hi
          obtain ⟨x, h1, h2, -⟩ := h.idle _ _ hm (line, wake) (by simp [hi])
          exact .put h1 rfl h2.symm
      · exact .same rfl
  exact .trans (.same rfl) (this _ _ h.begin)

/-- An answer changes nothing of this, whatever the reason for it. -/
theorem Good.lined_answer {id : Nat} (h : Good s g [] (id :: loose)) (p : Execution.Performed) :
    Lined s (s.answer id p).start := by
  have h1 : Good s { g with why := fun _ => True } [] (id :: loose) :=
    { h with reason := fun _ _ => .inr (.inr trivial) }
  exact .trans (.same (answer_members _ _ _).2.1) (h1.answer p fun _ _ => .inr (.inr trivial)).lined_start

/-- From one state to the next, what waits keeps its number, if it is there. -/
def Numbered (s t : State J W) : Prop := ∀ (id : Nat) (j' : Job J), t.jobs[id]? = some j' →
  ∀ j : Job J, s.jobs[id]? = some j → j.number = none ∨ j'.number = j.number ∨ j'.number = none

theorem numbered_start (s : State J W) (id : Nat) (j' : Job J) (h : s.start.jobs[id]? = some j') :
    ∃ j : Job J, s.jobs[id]? = some j ∧ (j'.number = j.number ∨ j'.number = none) := by
  have : ∀ (l : List Start) (s : State J W), (l.foldl .give s).jobs[id]? = some j' →
      ∃ j : Job J, s.jobs[id]? = some j ∧ (j'.number = j.number ∨ j'.number = none) := by
    intro l; induction l with
    | nil => exact fun _ h => ⟨j', h, .inl rfl⟩
    | cons t l ih =>
      intro s h
      obtain ⟨x, hx, hn⟩ := ih _ h
      have : (s.give t).jobs[id]? = s.jobs[id]? ∨
          (s.give t).jobs[id]? = s.jobs[id]?.map ({ · with number := none }) := by
        unfold State.give
        split
        · rename_i i m _ _
          have : (s.jobs.modify i ({ · with number := none }))[id]? = s.jobs[id]? ∨
              (s.jobs.modify i ({ · with number := none }))[id]? = s.jobs[id]?.map ({ · with number := none }) := by
            simp only [Std.TreeMap.getElem?_modify, Std.LawfulEqCmp.compare_eq_iff_eq]
            split
            · rename_i e; subst e; exact .inr rfl
            · exact .inl rfl
          dsimp only
          split <;> exact this
        · exact .inl rfl
      rcases this with e | e
      · exact ⟨x, e ▸ hx, hn⟩
      · rw [e] at hx
        obtain ⟨y, hy, rfl⟩ := Option.map_eq_some_iff.mp hx
        exact ⟨y, hy, .inr (hn.elim (fun e => e) fun e => e)⟩
  exact this s.queue.start.2.reverse { s with queue := s.queue.start.1 } h

/-- The same, for parts before a `start`: nothing that has a number loses it, but by being answered. -/
def Firm (s t : State J W) : Prop := ∀ (id : Nat) (j' : Job J), t.jobs[id]? = some j' →
  ∃ j : Job J, s.jobs[id]? = some j ∧ (j.number = none ∨ j'.number = j.number)

theorem Firm.trans {s t u : State J W} (h : Firm s t) (h' : Firm t u) : Firm s u := fun id j hj => by
  obtain ⟨x, hx, e1⟩ := h' id j hj
  obtain ⟨y, hy, e2⟩ := h id x hx
  refine ⟨y, hy, ?_⟩
  rcases e2 with e2 | e2
  · exact .inl e2
  · rcases e1 with e1 | e1
    · exact .inl (e2 ▸ e1)
    · exact .inr (e1.trans e2)

theorem Firm.same {s t : State J W} (h : ∀ i : Nat, t.jobs[i]?.map (·.number) = s.jobs[i]?.map (·.number)) :
    Firm s t := fun id j hj => by
  have := h id
  rw [hj] at this
  obtain ⟨x, hx, e⟩ := Option.map_eq_some_iff.mp this.symm
  exact ⟨x, hx, .inr e.symm⟩

theorem firm_answer (s : State J W) (id : Nat) (p : Execution.Performed) : Firm s (s.answer id p) := by
  unfold State.answer; split
  · exact .same fun _ => rfl
  · intro i j hj
    simp only [Std.TreeMap.getElem?_erase] at hj
    split at hj
    · cases hj
    · exact ⟨j, hj, .inr rfl⟩

theorem firm_dismiss (s : State J W) (id : Nat) (p : Execution.Performed) : Firm s (s.dismiss id p) := by
  unfold State.dismiss; repeat' split
  · exact .same fun _ => rfl
  · exact .same fun _ => rfl
  · exact .trans (.same fun _ => rfl) (firm_answer _ _ _)

theorem firm_giveUp (s : State J W) : Firm s s.giveUp := fun i j hj => ⟨j, giveUp_sub s i j hj, .inr rfl⟩

theorem firm_enter {id : Nat} (h : ∀ j : Job J, s.jobs[id]? = some j → j.number = none) : Firm s (s.enter id) := by
  unfold State.enter
  repeat' split
  · exact .same fun _ => rfl
  · exact firm_answer _ _ _
  · exact firm_answer _ _ _
  · intro i j hj
    simp only [Std.TreeMap.getElem?_modify, Std.LawfulEqCmp.compare_eq_iff_eq] at hj
    split at hj
    · rename_i e; subst e
      obtain ⟨x, hx, -⟩ := Option.map_eq_some_iff.mp hj
      exact ⟨x, hx, .inl (h x hx)⟩
    · exact ⟨j, hj, .inr rfl⟩

theorem firm_reenter {id : Nat} (h : ∀ j : Job J, s.jobs[id]? = some j → j.number = none) : Firm s (s.reenter id) := by
  unfold State.reenter
  repeat' split
  · exact .same fun _ => rfl
  · exact firm_answer _ _ _
  · exact firm_enter h

theorem Good.firm_enters : ∀ {ids : List Nat} {s : State J W} {g : Past J}, Good s g [] ids →
    Firm s (ids.foldl State.reenter s)
  | [], _, _, _ => .same fun _ => rfl
  | id :: ids, s, g, h => by
    obtain ⟨⟨x, hx, hn⟩, -⟩ := h.nowhere id (.head _)
    have h1 : Good _ _ [] _ := Good.reenter (loose := ids) h.anyWhy fun _ _ _ => trivial
    exact (firm_reenter fun j hj => by rw [hx] at hj; exact Option.some.inj hj ▸ hn).trans h1.firm_enters

theorem Firm.start {s t : State J W} (h : Firm s t) : Numbered s t.start := fun id j' hj j hs => by
  obtain ⟨x, hx, e⟩ := numbered_start t id j' hj
  obtain ⟨y, hy, e'⟩ := h id x hx
  rw [hs] at hy; obtain rfl := Option.some.inj hy
  rcases e' with e' | e'
  · exact .inl e'
  · exact .inr (e.imp_left fun e => e.trans e')

theorem Firm.numbered {s t : State J W} (h : Firm s t) : Numbered s t := fun id j' hj j hs => by
  obtain ⟨y, hy, e⟩ := h id j' hj
  rw [hs] at hy; obtain rfl := Option.some.inj hy
  exact e.imp_right .inl

theorem Settled.numbered (h : Settled s g) (step : Step J W) : Numbered s (step.run s) := by
  have dropped (line : Nat) (began : Bool) (now : Nat) : Numbered s (s.drop line began now) := by
    cases hl : s.lines[line]? with
    | none => simp only [State.drop, hl]; exact (Firm.same fun _ => rfl).numbered
    | some l =>
      obtain ⟨ids, t, _, e, h1, h2, -⟩ := h.failing hl began now
      rw [e]; exact ((Firm.same h2).trans h1.firm_enters).start
  have failed (line : Nat) (began : Bool) (now : Nat) : Numbered s (s.fail line began now) := by
    have hd := dropped line began now
    unfold State.fail; dsimp only; split
    · exact hd
    · intro id j' hj j hs
      obtain ⟨j1, h1, e⟩ := numbered_start _ id j' hj
      rcases hd id j1 (giveUp_sub _ _ _ h1) j hs with a | a | a
      · exact .inl a
      · exact e.elim (fun e => .inr (.inl (e.trans a))) fun e => .inr (.inr e)
      · exact e.elim (fun e => .inr (.inr (e.trans a))) fun e => .inr (.inr e)
  cases step with
  | arrive to wanted left =>
    simp only [Step.run, State.arriveAndHear, State.arrive]; split
    · exact (Firm.same fun _ => rfl).numbered
    · rename_i request names hr
      intro id j' hj j hs
      obtain ⟨_, -, h⟩ := h
      have hlt := (h.known id).mpr (.inl ⟨j, hs⟩)
      obtain ⟨x, hx, e⟩ := numbered_start _ id j' hj
      obtain ⟨y, hy, e'⟩ := firm_enter (fun j hj => by
        simp only [Std.TreeMap.getElem?_insert_self, Option.some.injEq] at hj; exact hj ▸ rfl) id x hx
      simp only [Std.TreeMap.getElem?_insert, Std.LawfulEqCmp.compare_eq_iff_eq, (Nat.ne_of_lt hlt).symm, if_false]
        at hy
      rw [hs] at hy; obtain rfl := Option.some.inj hy
      rcases e' with e' | e'
      · exact .inl e'
      · exact .inr (e.imp_left fun e => e.trans e')
  | withdraw id =>
    simp only [Step.run, State.withdraw]; repeat' split
    · exact (Firm.same fun _ => rfl).numbered
    · refine (Firm.same fun i => ?_).numbered
      simp only [Std.TreeMap.getElem?_modify, Std.LawfulEqCmp.compare_eq_iff_eq]
      split
      · rename_i e; subst e; cases s.jobs[id]? <;> rfl
      · rfl
    · exact Firm.start (firm_dismiss _ _ _)
  | join token items =>
    simp only [Step.run, State.join]; split
    · exact (Firm.same fun _ => rfl).numbered
    repeat' split
    all_goals first
      | exact (Firm.same fun _ => rfl).numbered
      | exact Firm.start (.same fun _ => rfl)
  | look line wake gone now =>
    simp only [Step.run, State.look]; repeat' split
    all_goals first
      | exact (Firm.same fun _ => rfl).numbered
      | exact failed _ _ _
  | finish line performed =>
    simp only [Step.run, State.finish]; repeat' split
    · exact (Firm.same fun _ => rfl).numbered
    · exact (Firm.same fun _ => rfl).numbered
    · exact Firm.start (.trans (.same fun _ => rfl) (firm_answer _ _ _))
  | fail line began now => exact failed line began now
  | expire now grace => exact Firm.start (.trans (.same fun _ => rfl) (firm_giveUp (s.forget now grace)))

/-! ## Lines that are not idle -/

/-- What starts does not go to a line that does not wait for it. -/
theorem line_start {n : Nat} (h : ∀ (k : Nat) (m : Member W), s.members[k]? = some m → ∀ i ∈ m.idle, i.1 ≠ n) :
    s.start.lines[n]? = s.lines[n]? := by
  have : ∀ (l : List Start) (s : State J W),
      (∀ (k : Nat) (m : Member W), s.members[k]? = some m → ∀ i ∈ m.idle, i.1 ≠ n) →
      (l.foldl .give s).lines[n]? = s.lines[n]? := by
    intro l; induction l with
    | nil => exact fun _ _ => rfl
    | cons t l ih =>
      intro s h
      have put {k : Nat} {m x : Member W} (hm : s.members[k]? = some m) (hx : ∀ i ∈ x.idle, i ∈ m.idle)
          (i : Nat) (y : Member W) (hy : (s.members.insert k x)[i]? = some y) : ∀ i ∈ y.idle, i.1 ≠ n := by
        simp only [Std.TreeMap.getElem?_insert, Std.LawfulEqCmp.compare_eq_iff_eq] at hy
        split at hy
        · obtain rfl := Option.some.inj hy; exact fun i hi => h k m hm i (hx i hi)
        · exact h i y hy
      have : (∀ (k : Nat) (m : Member W), (s.give t).members[k]? = some m → ∀ i ∈ m.idle, i.1 ≠ n) ∧
          (s.give t).lines[n]? = s.lines[n]? := by
        unfold State.give
        split
        · rename_i id m _ hm
          dsimp only
          split
          · exact ⟨put hm fun _ h => h, rfl⟩
          · rename_i line wake idle hi
            refine ⟨put hm fun i h => hi ▸ .tail _ h, ?_⟩
            have : line ≠ n := h _ m hm (line, wake) (by simp [hi])
            simp [Std.TreeMap.getElem?_insert, this]
        · exact ⟨h, rfl⟩
      exact (ih _ this.1).trans this.2
  exact this _ _ h

/-- A line that fails is gone. -/
theorem Settled.drop_line (h : Settled s g) (line : Nat) (began : Bool) (now : Nat) : (s.drop line began now).lines[line]? = none := by
  cases hl : s.lines[line]? with
  | none => simp only [State.drop, hl]
  | some l =>
    obtain ⟨ids, t, _, e, h1, -, -, h2, -⟩ := h.failing hl began now
    have hn : t.lines[line]? = none := by simp [h2]
    obtain ⟨m1, m2, -⟩ := enters_members ids t
    rw [e, line_start, m2, hn]
    rintro k m hm i hi rfl
    rw [m1] at hm
    obtain ⟨x, hx, -⟩ := h1.idle k m hm i hi
    rw [hn] at hx; cases hx

theorem Settled.failed_line (h : Settled s g) (line : Nat) (began : Bool) (now : Nat) : (s.fail line began now).lines[line]? = none := by
  have hd := h.drop_line line began now
  unfold State.fail; dsimp only; split
  · exact hd
  · obtain ⟨_, h1⟩ := h.gaveUp line began now
    cases hx : (s.drop line began now).giveUp.start.lines[line]? with
    | none => rfl
    | some l' =>
      obtain ⟨l, hl, -⟩ := h1.lined_start line l' hx
      rw [(giveUp_same _).2, hd] at hl; cases hl

theorem Settled.lined (h : Settled s g) (step : Step J W) (n : Nat) (l l' : Line) (hl : s.lines[n]? = some l)
    (hl' : (step.run s).lines[n]? = some l') : l'.worker = l.worker := by
  have done (h : Lined s (step.run s)) : l'.worker = l.worker := by
    obtain ⟨x, hx, e⟩ := h n l' hl'; rw [hl] at hx; exact Option.some.inj hx ▸ e.symm
  have dropped (line : Nat) (began : Bool) (now : Nat) : Lined s (s.drop line began now) := by
    cases hl : s.lines[line]? with
    | none => simp only [State.drop, hl]; exact .same rfl
    | some l =>
      obtain ⟨ids, t, _, e, h1, -, -, h2, -⟩ := h.failing hl began now
      rw [← List.append_nil ids] at h1
      obtain ⟨_, h3⟩ := Good.enters h1
      rw [e]
      refine .trans (.trans (t := t) (fun i x hx => ?_) (.same (enters_members ids t).2.1)) h3.lined_start
      rw [h2] at hx; split at hx
      · cases hx
      · exact ⟨x, hx, rfl⟩
  have failed (line : Nat) (began : Bool) (now : Nat) : Lined s (s.fail line began now) := by
    have hd := dropped line began now
    unfold State.fail; dsimp only; split
    · exact hd
    · obtain ⟨_, h1⟩ := h.gaveUp line began now
      exact .trans hd (.trans (.same (giveUp_same _).2) h1.lined_start)
  obtain ⟨_, _, hg⟩ := h
  cases step with
  | arrive to wanted left =>
    refine done ?_
    simp only [Step.run, State.arriveAndHear, State.arrive]; split
    · exact .same rfl
    · rename_i request names hr
      obtain ⟨h1, h2⟩ := hg.named (Platform.fine_request _) (admit_ok hr)
      have h3 : Good _ _ [] _ := (h1.newJob to wanted left h2).enter
      have h4 := h3.lined_start
      refine .trans ?_ h4
      exact .same (enter_members _ _).2.1
  | withdraw id =>
    refine done ?_
    simp only [Step.run, State.withdraw]; repeat' split
    · exact .same rfl
    · exact .same rfl
    · rename_i hj _ _ hn
      refine .trans ?_ (hg.withdraw hj hn).lined_start
      exact .same (dismiss_same _ _ _).2
  | join token items =>
    -- The number of a new line was no line's.
    have hne : s.nextLine ≠ n := fun e => Nat.lt_irrefl _ (e ▸ hg.lines n l hl)
    simp only [Step.run, State.join] at hl'
    have old {l' : Line} (h : s.lines[n]? = some l') : l'.worker = l.worker := by
      rw [hl] at h; exact Option.some.inj h ▸ rfl
    split at hl'
    · simp only [State.newLine, Std.TreeMap.getElem?_insert, Std.LawfulEqCmp.compare_eq_iff_eq, hne, if_false] at hl'
      exact old hl'
    rename_i hf
    split at hl'
    · exact old hl'
    rename_i hg'
    split at hl'
    · exact old hl'
    rename_i shape names hn
    split at hl'
    · exact old hl'
    obtain ⟨h1, h2⟩ := hg.named (Platform.fine_shape _) hn
    have ht (k : Nat) (m : Member W) (hm : s.members[k]? = some m) : m.token ≠ token := by
      have := List.find?_eq_none.mp hf _ (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hm)
      simpa using this
    obtain ⟨x, hx, e⟩ :=
      ((h1.join shape token items h2 (by simpa using hg') ht).newLine (.head _) rfl).lined_start n l' hl'
    simp only [State.newLine, Std.TreeMap.getElem?_insert, Std.LawfulEqCmp.compare_eq_iff_eq, hne, if_false] at hx
    rw [← e]; exact old hx
  | look line wake gone now =>
    refine done ?_
    simp only [Step.run, State.look]; split
    · exact .same rfl
    rename_i x hx
    split
    · exact .same rfl
    split
    · intro i y hy
      simp only [Std.TreeMap.getElem?_erase] at hy
      split at hy
      · cases hy
      · exact ⟨y, hy, rfl⟩
    split
    · exact failed line false now
    split
    · exact .put hx rfl rfl
    · split <;> exact .same rfl
  | finish line performed =>
    refine done ?_
    simp only [Step.run, State.finish]; split
    · exact .same rfl
    rename_i x hx
    split
    · exact .same rfl
    rename_i work hw
    exact .trans (.put (l' := { x with work := none }) hx rfl rfl) ((hg.detach hx hw).1.lined_answer performed)
  | fail line began now => exact done (failed line began now)
  | expire now grace =>
    obtain ⟨_, h1⟩ := (hg.forget now grace).giveUp_any
    exact done (.trans (.same (giveUp_same (s.forget now grace)).2) h1.lined_start)

/-! ## What a step leaves to lines and inboxes -/

/-- From one state to the next, lines are there but for `gone` ones, with the action that they had but for `free` ones. Inboxes have what
they had but for what is `out`, and lines are idle that were, but for `new` ones. -/
structure Calm (gone free : Nat → Prop) (out : Nat → Work → Prop) (new : Nat → W → Prop) (s t : State J W) : Prop where
  lines : ∀ (n : Nat) (l : Line), ¬ gone n → s.lines[n]? = some l →
    ∃ l', t.lines[n]? = some l' ∧ (free n ∨ l.work = none ∨ l'.work = l.work)
  inboxes : ∀ (k : Nat) (m : Member W) (w : Work), ¬ out k w → s.members[k]? = some m → w ∈ m.inbox →
    ∃ m', t.members[k]? = some m' ∧ w ∈ m'.inbox
  idle : ∀ line wake, t.Idle line wake → s.Idle line wake ∨ new line wake

section Calm

variable {gone free : Nat → Prop} {out : Nat → Work → Prop} {new : Nat → W → Prop} {t u : State J W}

theorem Calm.same (hl : t.lines = s.lines) (hm : t.members = s.members) : Calm gone free out new s t :=
  ⟨fun _ l _ h => ⟨l, hl ▸ h, .inr (.inr rfl)⟩, fun _ m _ _ h h' => ⟨m, hm ▸ h, h'⟩,
    fun _ _ ⟨k, m, h1, h2⟩ => .inl ⟨k, m, hm ▸ h1, h2⟩⟩

theorem Calm.trans (h : Calm gone free out new s t) (h' : Calm gone free out new t u) :
    Calm gone free out new s u where
  lines n l hn hl := by
    obtain ⟨x, hx, e⟩ := h.lines n l hn hl
    obtain ⟨y, hy, e'⟩ := h'.lines n x hn hx
    refine ⟨y, hy, ?_⟩
    rcases e with e | e | e
    · exact .inl e
    · exact .inr (.inl e)
    · rcases e' with e' | e' | e'
      · exact .inl e'
      · exact .inr (.inl (e ▸ e'))
      · exact .inr (.inr (e'.trans e))
  inboxes k m w ho hm hw := let ⟨_, h1, h2⟩ := h.inboxes k m w ho hm hw; h'.inboxes k _ w ho h1 h2
  idle n w hi := (h'.idle n w hi).elim (h.idle n w) .inr

/-- One worker is not as it was, but has all that it had. -/
theorem Calm.member {k : Nat} {m n : Member W} (hm : s.members[k]? = some m) (hl : t.lines = s.lines)
    (ht : t.members = s.members.insert k n) (hi : ∀ w ∈ m.inbox, w ∈ n.inbox ∨ out k w)
    (hd : ∀ i ∈ n.idle, i ∈ m.idle ∨ new i.1 i.2) : Calm gone free out new s t where
  lines _ l _ h := ⟨l, hl ▸ h, .inr (.inr rfl)⟩
  inboxes i x w ho hx hw := by
    simp only [ht, Std.TreeMap.getElem?_insert, Std.LawfulEqCmp.compare_eq_iff_eq]
    split
    · rename_i e; subst e
      rw [hm] at hx; obtain rfl := Option.some.inj hx
      exact ⟨n, rfl, (hi w hw).resolve_right ho⟩
    · exact ⟨x, hx, hw⟩
  idle line wake := by
    rintro ⟨i, x, hx, hw⟩
    simp only [ht, Std.TreeMap.getElem?_insert, Std.LawfulEqCmp.compare_eq_iff_eq] at hx
    split at hx
    · obtain rfl := Option.some.inj hx
      exact (hd _ hw).imp_left fun h => ⟨k, m, hm, h⟩
    · exact .inl ⟨i, x, hx, hw⟩

/-- One line is not as it was. -/
theorem Calm.line {n : Nat} {l l' : Line} (hl : s.lines[n]? = some l) (hm : t.members = s.members)
    (ht : t.lines = s.lines.insert n l') (hw : free n ∨ l.work = none) : Calm gone free out new s t where
  lines i x _ hx := by
    simp only [ht, Std.TreeMap.getElem?_insert, Std.LawfulEqCmp.compare_eq_iff_eq]
    split
    · rename_i e; subst e
      rw [hl] at hx; obtain rfl := Option.some.inj hx
      exact ⟨l', rfl, hw.imp_right .inl⟩
    · exact ⟨x, hx, .inr (.inr rfl)⟩
  inboxes _ m _ _ h h' := ⟨m, hm ▸ h, h'⟩
  idle _ _ := fun ⟨k, m, h1, h2⟩ => .inl ⟨k, m, hm ▸ h1, h2⟩

theorem Good.calm_start (h : Good s g [] loose) : Calm gone free out new s s.start := by
  have : ∀ (l : List Start) (s : State J W), Good s { g with h := g.h.next .start } l loose →
      Calm gone free out new s (l.foldl .give s) := by
    intro l; induction l with
    | nil => exact fun _ _ => .same rfl rfl
    | cons t l ih =>
      refine fun s h => .trans ?_ (ih _ h.give)
      unfold State.give
      split
      · rename_i id m _ hm
        dsimp only
        split
        · exact .member (n := { m with inbox := m.inbox ++ [⟨id, t⟩] }) hm rfl rfl
            (fun _ h => .inl (List.mem_append_left _ h)) fun _ h => .inl h
        · rename_i line wake idle hi
          obtain ⟨x, h1, -, h2⟩ := h.idle _ _ hm (line, wake) (by simp [hi])
          exact .trans (.member (t := { s with members := s.members.insert t.worker.id { m with idle } })
              (n := { m with idle }) hm rfl rfl (fun _ h => .inl h) fun _ h => .inl (hi ▸ .tail _ h))
            (.line (l' := { worker := t.worker.id, devices := m.devices, work := some ⟨id, t⟩ }) h1 rfl rfl (.inr h2))
      · exact .same rfl rfl
  exact .trans (t := { s with queue := s.queue.start.1 }) (.same rfl rfl) (this _ _ h.begin)

end Calm

/-- The step is one that takes the line away. -/
@[expose] def Step.ends (s : State J W) (step : Step J W) (line : Nat) : Prop :=
  (∃ began now, step = .fail line began now) ∨ ∃ wake gone now e, step = .look line wake gone now ∧ (s.look line wake gone now).1 = .error e

theorem Settled.calm (h : Settled s g) (step : Step J W) : Calm (step.ends s) (fun n => ∃ p, step = .finish n p)
    (fun k w => (step.run s).members[k]? = none ∨ ∃ line wake gone now, step = .look line wake gone now ∧
      (step.run s).Has k (.line line) w)
    (fun line wake => ∃ gone now, step = .look line wake gone now) s (step.run s) := by
  have dropped {gone free : Nat → Prop} {out : Nat → Work → Prop} {new : Nat → W → Prop} (line : Nat) (began : Bool) (now : Nat)
      (hg : gone line) (ho : ∀ k w, (s.drop line began now).members[k]? = none → out k w) :
      Calm gone free out new s (s.drop line began now) := by
    cases hl : s.lines[line]? with
    | none => simp only [State.drop, hl]; exact .same rfl rfl
    | some l =>
      have hn := drop_member hl began now
      obtain ⟨ids, t, _, e, h1, -, hm, h2, -⟩ := h.failing hl began now
      rw [← List.append_nil ids] at h1
      obtain ⟨_, h3⟩ := Good.enters h1
      have first : Calm gone free out new s t := by
        refine ⟨fun n x hx h => ⟨x, ?_, .inr (.inr rfl)⟩, fun k m w hk h h' => ⟨m, ?_, h'⟩, fun n w => ?_⟩
        · rw [h2, if_neg (by rintro rfl; exact hx hg)]; exact h
        · rw [hm, if_neg (by rintro rfl; exact hk (ho _ _ hn))]; exact h
        · rintro ⟨k, m, h1, h2⟩
          rw [hm] at h1; split at h1
          · cases h1
          · exact .inl ⟨k, m, h1, h2⟩
      rw [e]
      exact .trans (.trans first (.same (enters_members ids t).2.1 (enters_members ids t).1)) h3.calm_start
  have failed {gone free : Nat → Prop} {out : Nat → Work → Prop} {new : Nat → W → Prop} (line : Nat) (began : Bool) (now : Nat)
      (hg : gone line) (ho : ∀ k w, (s.drop line began now).members[k]? = none → out k w) :
      Calm gone free out new s (s.fail line began now) := by
    have hd := dropped (free := free) (new := new) line began now hg ho
    unfold State.fail; dsimp only; split
    · exact hd
    · obtain ⟨_, h1⟩ := h.gaveUp line began now
      exact .trans hd (.trans (.same (giveUp_same _).2 (giveUp_same _).1) h1.calm_start)
  obtain ⟨_, _, hg⟩ := h
  cases step with
  | arrive to wanted left =>
    simp only [Step.run, State.arriveAndHear, State.arrive]; split
    · exact .same rfl rfl
    · rename_i request names hr
      obtain ⟨h1, h2⟩ := hg.named (Platform.fine_request _) (admit_ok hr)
      have h3 : Good _ _ [] _ := (h1.newJob to wanted left h2).enter
      refine .trans ?_ h3.calm_start
      exact .same (enter_members _ _).2.1 (enter_members _ _).1
  | withdraw id =>
    simp only [Step.run, State.withdraw]; split
    · exact .same rfl rfl
    split
    · exact .same rfl rfl
    · rename_i hj _ _ hn
      refine .trans ?_ (hg.withdraw hj hn).calm_start
      exact .same (dismiss_same _ _ _).2 (dismiss_same _ _ _).1
  | join token items =>
    have line {out : Nat → Work → Prop} {new : Nat → W → Prop} {gone free : Nat → Prop} (t : State J W) (k : Nat)
        (devices : Array String) (ht : t.lines = s.lines) (hn : t.nextLine = s.nextLine) :
        Calm gone free out new t (t.newLine k devices).2 := by
      refine ⟨fun n l _ hl => ⟨l, ?_, .inr (.inr rfl)⟩, fun _ m _ _ h h' => ⟨m, h, h'⟩, fun _ _ h => .inl h⟩
      have : s.nextLine ≠ n := fun e => Nat.lt_irrefl _ (e ▸ hg.lines n l (ht ▸ hl))
      simp only [State.newLine, hn, Std.TreeMap.getElem?_insert, Std.LawfulEqCmp.compare_eq_iff_eq, this, if_false, hl]
    simp only [Step.run, State.join]
    split
    · exact line s _ _ rfl rfl
    rename_i hf
    split
    · exact .same rfl rfl
    rename_i hg'
    split
    · exact .same rfl rfl
    rename_i shape names hn
    split
    · exact .same rfl rfl
    obtain ⟨h1, h2⟩ := hg.named (Platform.fine_shape _) hn
    have ht (k : Nat) (m : Member W) (hm : s.members[k]? = some m) : m.token ≠ token := by
      have := List.find?_eq_none.mp hf _ (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hm)
      simpa using this
    have hk : s.members[s.queue.nextWorker]? = none := by
      cases hl : s.members[s.queue.nextWorker]? with
      | none => rfl
      | some l =>
        obtain ⟨events, e⟩ := hg.past
        have := (hg.members _).mp ⟨l, hl⟩
        rw [hg.queue, e] at this
        exact absurd (Schedule.here_before events this) (Nat.lt_irrefl _)
    refine .trans ?_ ((h1.join shape token items h2 (by simpa using hg') ht).newLine (.head _) rfl).calm_start
    refine .trans ?_ (line _ _ _ rfl rfl)
    refine ⟨fun _ l _ h => ⟨l, h, .inr (.inr rfl)⟩, fun k m w _ h h' => ⟨m, ?_, h'⟩, fun n w => ?_⟩
    · have : s.queue.nextWorker ≠ k := by rintro rfl; rw [hk] at h; cases h
      simp only [Std.TreeMap.getElem?_insert, Std.LawfulEqCmp.compare_eq_iff_eq, this, if_false]; exact h
    · rintro ⟨k, m, h1, h2⟩
      simp only [Std.TreeMap.getElem?_insert, Std.LawfulEqCmp.compare_eq_iff_eq] at h1
      split at h1
      · obtain rfl := Option.some.inj h1; cases h2
      · exact .inl ⟨k, m, h1, h2⟩
  | look line wake gone now =>
    have run : (Step.look line wake gone now).run s = (s.look line wake gone now).2 := rfl
    rw [run]
    unfold Step.ends
    unfold State.look
    split
    · exact .same rfl rfl
    rename_i x hx
    split
    · exact .same rfl rfl
    rename_i hw
    split
    · refine ⟨fun n l hn hl => ⟨l, ?_, .inr (.inr rfl)⟩, fun _ m _ _ h h' => ⟨m, h, h'⟩, fun _ _ h => .inl h⟩
      have : line ≠ n := by
        rintro rfl
        exact hn (.inr ⟨wake, gone, now, _, rfl, by simp only [hx, hw, ‹s.members[x.worker]? = none›]; rfl⟩)
      simp only [Std.TreeMap.getElem?_erase, Std.LawfulEqCmp.compare_eq_iff_eq, this, if_false]; exact hl
    rename_i m hm
    split
    · rename_i hgo
      exact failed line false now (.inr ⟨wake, gone, now, _, rfl, by simp only [hx, hw, hm, hgo, if_true]; rfl⟩)
        fun k w hk => .inl (fail_none hk)
    split
    · rename_i work inbox hi
      refine .trans (.member (t := { s with members := s.members.insert x.worker { m with inbox } })
        (n := { m with inbox }) hm rfl rfl (fun w hin => ?_) fun _ h => .inl h)
        (.line (l' := { x with work := some work }) hx rfl rfl (.inr hw))
      rw [hi] at hin
      rcases List.mem_cons.mp hin with rfl | hin
      · exact .inr (.inr ⟨line, wake, gone, now, rfl, { x with work := some w }, by simp, rfl, rfl⟩)
      · exact .inl hin
    · split
      · exact .same rfl rfl
      · refine .member (n := { m with idle := (line, wake) :: m.idle }) hm rfl rfl (fun _ h => .inl h) fun i h => ?_
        rcases List.mem_cons.mp h with rfl | h
        · exact .inr ⟨gone, now, rfl⟩
        · exact .inl h
  | finish line performed =>
    simp only [Step.run, State.finish]; split
    · exact .same rfl rfl
    rename_i x hx
    split
    · exact .same rfl rfl
    rename_i work hw
    have h1 := (hg.detach hx hw).1
    have h2 : Good { s with queue := s.queue.leave work.start.action, lines := s.lines.insert line { x with work := none } }
        { g with h := g.h.next (.leave work.start.action), why := fun _ => True } [] [work.job] :=
      { h1 with reason := fun _ _ => .inr (.inr trivial) }
    refine .trans ?_ (h2.answer performed fun _ _ => .inr (.inr trivial)).calm_start
    refine .trans (t := { s with
        queue := s.queue.leave work.start.action, lines := s.lines.insert line { x with work := none } })
      (.line (l' := { x with work := none }) hx rfl rfl (.inl ⟨performed, rfl⟩)) ?_
    exact .same (answer_members _ _ _).2.1 (answer_members _ _ _).1
  | fail line began now => exact failed line began now (.inl ⟨began, now, rfl⟩) fun k w hk => .inl (fail_none hk)
  | expire now grace =>
    obtain ⟨_, h1⟩ := (hg.forget now grace).giveUp_any
    exact .trans (.same (giveUp_same (s.forget now grace)).2 (giveUp_same (s.forget now grace)).1) h1.calm_start

/-! ## What the files about a platform in `spec/claims/` say -/

theorem good (steps : List (Step J W)) : ∃ events, let h := Schedule.after (events ++ [.start])
    Good (after steps).state ((after steps).past h) [] [] := by
  obtain ⟨_, ⟨before, rfl⟩, hg, -⟩ := after_good steps
  exact ⟨before, hg⟩

/-- The queue of a platform is that after what happened to it, which ends with a `start`, and so are its workers, and what waits and
runs. -/
theorem the_queue (steps : List (Step J W)) :
    let s := (after steps).state
    let h := Schedule.after (after steps).queued
    (∃ before, (after steps).queued = before ++ [.start]) ∧ s.queue = h.queue ∧
    (∀ number request, h.waits number request ↔
      ∃ (id : Nat) (job : Job J), s.jobs[id]? = some job ∧ job.number = some number ∧ job.request = request) ∧
    (∀ worker, (∃ w ∈ h.queue.workers, w.id = worker) ↔ ∃ m, s.members[worker]? = some m) ∧
    (∀ start ∈ h.running, ∃ place work, s.Has start.worker.id place work ∧ work.start = start) ∧
    (∀ worker place work, s.Has worker place work → work.start ∈ h.starts ∧ work.start.worker.id = worker ∧
      ((∃ m, s.members[worker]? = some m) → work.start ∈ h.running)) := by
  obtain ⟨⟨events, he⟩, hg, -, -⟩ := histories steps
  rw [he] at hg ⊢
  refine ⟨⟨events, rfl⟩, hg.queue, fun n r => ?_, fun k => (hg.members k).symm, fun r hr => ?_, fun k p w hp => ?_⟩
  · have h1 : (∃ id, (after steps).state.waiting[n]? = some id) ↔ _ := hg.inQueue n
    simp only [List.not_mem_nil, false_and, exists_false, or_false] at h1
    -- The number that an action has is its own, and so is what came with it.
    have h2 {r : device_request} {id : Nat} {j : Job J} (hr : (Schedule.after (events ++ [.start])).waits n r)
        (hj : (after steps).state.jobs[id]? = some j) (hn : j.number = some n) : j.request = r :=
      congrArg Prod.snd (same_of_first (b := (n, j.request)) (c := (n, r)) (Schedule.numbers_differ _)
        (hg.entry id j hj n hn) (Schedule.what_waits _ hr).1 rfl)
    constructor
    · intro hr
      obtain ⟨id, hw⟩ := h1.mpr ⟨r, hr⟩
      obtain ⟨j, hj, hn⟩ := (hg.waits n id).mp hw
      exact ⟨id, j, hj, hn, h2 hr hj hn⟩
    · rintro ⟨id, j, hj, hn, rfl⟩
      obtain ⟨r, hr⟩ := h1.mp ⟨id, (hg.waits n id).mpr ⟨j, hj, hn⟩⟩
      exact h2 hr hj hn ▸ hr
  · obtain ⟨k, p, w, hp, rfl⟩ := (hg.taken r hr).resolve_left (by simp)
    exact ⟨p, w, (hg.started _ _ _ hp).2 ▸ hp, rfl⟩
  · obtain ⟨h1, h2⟩ := hg.started k p w hp
    exact ⟨h1, h2, fun hk => hg.running k p w hp hk⟩

theorem devices_apart (steps : List (Step J W)) {k : Nat} (hk : ∃ w ∈ (after steps).state.queue.workers, w.id = k)
    {p q : Place} {v w : Work} (hv : (after steps).state.Has k p v) (hw : (after steps).state.Has k q w) {d : Nat}
    (hd : d < v.start.worker.shape.n_devices.toNat) (h1 : v.start.gets[d]! ≠ 0) (h2 : w.start.gets[d]! ≠ 0) :
    p = q ∧ v = w := by
  obtain ⟨events, hg⟩ := good steps
  have hm := (hg.members k).mpr (by rw [hg.queue] at hk; exact hk)
  have := Schedule.no_device_twice _ (hg.running _ _ _ hv hm) (hg.running _ _ _ hw hm)
    ((hg.started _ _ _ hv).2.trans (hg.started _ _ _ hw).2.symm) hd h1 h2
  exact (hg.apart _ _ _ _ _ _ hv hw (.inr this)).2

theorem answered_once (steps : List (Step J W)) : (after steps).answers.Pairwise (·.1 ≠ ·.1) ∧
    ∀ a ∈ (after steps).answers, ∃ wanted, (a.1, a.2.1, wanted) ∈ (after steps).arrived := by
  obtain ⟨events, hg⟩ := good steps
  obtain ⟨_, h⟩ := after_good steps
  refine ⟨List.pairwise_map.mp ?_, h.told⟩
  have := hg.once
  have h0 : (after steps).state.answers = [] := by simp [State.answers, h.out]
  rwa [h0, List.nil_append] at this

theorem arrived_once (steps : List (Step J W)) : (after steps).arrived.Pairwise (·.1 ≠ ·.1) :=
  let ⟨_, hg⟩ := good steps; hg.arrivedOnce

theorem none_lost (steps : List (Step J W)) : ∀ a ∈ (after steps).arrived,
    (∃ performed, (a.1, a.2.1, performed) ∈ (after steps).answers) ∨
    ∃ job : Job J, (after steps).state.jobs[a.1]? = some job ∧ job.to = a.2.1 ∧ job.wanted = a.2.2 ∧
      ((∃ number, job.number = some number) ∨
        ∃ worker place work, (after steps).state.Has worker place work ∧ work.job = a.1) := by
  intro a ha
  obtain ⟨events, hg⟩ := good steps
  obtain ⟨_, h⟩ := after_good steps
  rcases (hg.known a.1).mp (hg.arrivedBefore a ha) with ⟨job, hj⟩ | hm
  · have he := same_of_first hg.arrivedOnce (hg.still _ _ hj).2.1 ha rfl
    refine .inr ⟨job, hj, congrArg (·.2.1) he, congrArg (·.2.2) he, ?_⟩
    cases hn : job.number with
    | some n => exact .inl ⟨n, rfl⟩
    | none => exact .inr ((hg.placed _ _ hj hn).resolve_left (by simp))
  · have h0 : (after steps).state.answers = [] := by simp [State.answers, h.out]
    rw [h0, List.nil_append] at hm
    obtain ⟨⟨id, to, performed⟩, hb, rfl⟩ := List.mem_map.mp hm
    obtain ⟨wanted, hw⟩ := h.told _ hb
    exact .inl ⟨performed, congrArg (·.2.1) (same_of_first hg.arrivedOnce hw ha rfl) ▸ hb⟩

theorem one_place (steps : List (Step J W)) {k k' : Nat} {p q : Place} {v w : Work}
    (hv : (after steps).state.Has k p v) (hw : (after steps).state.Has k' q w) (he : v.job = w.job) :
    k = k' ∧ p = q ∧ v = w ∧ ∃ job : Job J, (after steps).state.jobs[v.job]? = some job ∧ job.number = none ∧
      ∀ a ∈ (after steps).answers, a.1 ≠ v.job := by
  obtain ⟨events, hg⟩ := good steps
  obtain ⟨h1, h2, h3⟩ := hg.apart _ _ _ _ _ _ hv hw (.inl he)
  obtain ⟨job, hj, hn⟩ := hg.works _ _ _ hv
  exact ⟨h1, h2, h3, job, hj, hn, fun a ha e =>
    (hg.still _ _ hj).1 (List.mem_append_right _ (e ▸ List.mem_map_of_mem ha))⟩

theorem idle_lines (steps : List (Step J W)) {k : Nat} {m : Member W} (hm : (after steps).state.members[k]? = some m)
    {i : Nat × W} (hi : i ∈ m.idle) :
    m.inbox = [] ∧ ∃ l : Line, (after steps).state.lines[i.1]? = some l ∧ l.worker = k ∧ l.work = none := by
  obtain ⟨events, hg⟩ := good steps
  exact ⟨hg.busy k m hm (List.ne_nil_of_mem hi), hg.idle k m hm i hi⟩

theorem idle_or_woken (steps : List (Step J W)) (step : Step J W) {line : Nat} {wake : W}
    (h : (after steps).state.Idle line wake) :
    (after (steps ++ [step])).state.Idle line wake ∨ .wake wake ∈ (step.run (after steps).state).flush.1 := by
  obtain ⟨events, hg⟩ := good steps
  have e : after (steps ++ [step]) = (after steps).next step := by simp [after]
  rw [e]
  exact ((woken_run hg step).2 line wake h).imp_right List.mem_reverse.mpr

theorem lost_few (steps : List (Step J W)) (id : Nat) : (after steps).failed.count id ≤ MAX_LOST_WORKERS.toNat :=
  let ⟨_, hg⟩ := good steps; hg.few id

theorem left_wait_not (steps : List (Step J W)) {id : Nat} (hl : id ∈ (after steps).left) {job : Job J}
    (hj : (after steps).state.jobs[id]? = some job) : job.number = none := by
  obtain ⟨events, hg⟩ := good steps
  have hu := (hg.left id hl).2 job hj
  cases hn : job.number with
  | none => rfl
  | some n => have := hg.wanted _ _ hj (by simp [hn]); rw [hu] at this; cases this

theorem names_right (steps : List (Step J W)) {line : Nat} {l : Line} (hl : (after steps).state.lines[line]? = some l) :
    (∃ items, (l.worker, items) ∈ (after steps).joined ∧ l.devices = Platform.deviceNames items) ∧
      (after steps).joined.Pairwise (·.1 ≠ ·.1) :=
  let ⟨_, hg⟩ := good steps; ⟨hg.lineNames _ _ hl, hg.joinedOnce⟩

/-- What a line is told to run is what it has then. -/
theorem look_gives (steps : List (Step J W)) (line : Nat) (wake : W) (gone : Bool) (now : Nat) {to : J} {devices : String}
    (h : ((after steps).state.look line wake gone now).1 = .ok (some (to, devices))) :
    ∃ (l : Line) (work : Work) (job : Job J),
      (after (steps ++ [.look line wake gone now])).state.lines[line]? = some l ∧ l.work = some work ∧
      (after steps).state.jobs[work.job]? = some job ∧ job.to = to ∧
      devices = if job.wanted.says then State.view.deviceList l.devices work.start else "" := by
  have e : (after (steps ++ [.look line wake gone now])).state.lines = ((after steps).state.look line wake gone now).2.lines := by
    simp [after]; rfl
  rw [e]
  generalize (after steps).state = s at h
  have view {l : Line} {work : Work} (h : s.view l work = some (to, devices)) : ∃ job : Job J,
      s.jobs[work.job]? = some job ∧ job.to = to ∧
      devices = if job.wanted.says then State.view.deviceList l.devices work.start else "" := by
    simp only [State.view, Option.map_eq_some_iff, Prod.mk.injEq] at h
    obtain ⟨job, h1, h2, h3⟩ := h
    exact ⟨job, h1, h2, h3.symm⟩
  unfold State.look at h ⊢
  split at h
  · cases h
  rename_i l hl
  split at h
  · rename_i work hw
    obtain ⟨job, hj⟩ := view (Except.ok.inj h)
    exact ⟨l, work, job, by simp [hw, hl], hw, hj⟩
  rename_i hw
  split at h
  · cases h
  rename_i member hm
  split at h
  · cases h
  rename_i hg
  split at h
  · rename_i work inbox hi
    obtain ⟨job, hj⟩ := view (Except.ok.inj h)
    exact ⟨{ l with work := some work }, work, job, by simp [hw, hm, hg, hi], rfl, hj⟩
  · split at h <;> cases Except.ok.inj h

/-- The answer that a line gives goes to whoever is to have it. -/
theorem finish_answers (steps : List (Step J W)) {line : Nat} {l : Line} {work : Work}
    (hl : (after steps).state.lines[line]? = some l) (hw : l.work = some work) (performed : Execution.Performed) :
    ∃ job : Job J, (after steps).state.jobs[work.job]? = some job ∧
      (after (steps ++ [.finish line performed])).answers = (work.job, job.to, performed) :: (after steps).answers := by
  obtain ⟨events, hg⟩ := good steps
  obtain ⟨job, hj, -⟩ := hg.works l.worker (.line line) work ⟨l, hl, rfl, hw⟩
  refine ⟨job, hj, ?_⟩
  have ho := let ⟨_, h⟩ := after_good steps; h.out
  have e : after (steps ++ [.finish line performed]) = (after steps).next (.finish line performed) := by simp [after]
  rw [e]
  have give (t : Start) (s : State J W) : (s.give t).out.filterMap Effect.answered = s.out.filterMap Effect.answered := by
    unfold State.give; repeat' split
    all_goals rfl
  have start (s : State J W) : s.start.out.filterMap Effect.answered = s.out.filterMap Effect.answered := by
    have : ∀ (l : List Start) (s : State J W),
        (l.foldl .give s).out.filterMap Effect.answered = s.out.filterMap Effect.answered := by
      intro l; induction l with
      | nil => exact fun _ => rfl
      | cons t l ih => exact fun s => (ih _).trans (give t s)
    exact this _ _
  simp only [World.next, State.flush, Step.run, State.finish, hl, hw, List.reverse_reverse, start, State.answer, hj, ho]
  rfl

theorem after_step (steps : List (Step J W)) (step : Step J W) : after (steps ++ [step]) = (after steps).next step := by
  simp [after]

theorem settled (steps : List (Step J W)) : ∃ h, Settled (after steps).state ((after steps).past h) :=
  let ⟨_, ⟨before, e⟩, h, _, _⟩ := after_good steps
  ⟨_, before, ⟨congrArg _ e, List.nil_prefix⟩, h⟩

theorem arrive_number (s : State J W) (to : J) (wanted : Platform.Wanted) (left : Bool) :
    (s.arrive to wanted left).1 = s.nextJob := by
  unfold State.arrive; dsimp only; split <;> rfl

theorem arrive_gives (steps : List (Step J W)) (to : J) (wanted : Platform.Wanted) (left : Bool) :
    (after (steps ++ [.arrive to wanted left])).arrived =
      (((after steps).state.arrive to wanted left).1, to, wanted) :: (after steps).arrived := by
  rw [after_step, arrive_number]; rfl

theorem join_gives (steps : List (Step J W)) {token : ByteArray} {items : List Platform.Item} {line : Nat}
    (h : ((after steps).state.join token items).1 = .ok line) :
    let next := (after (steps ++ [.join token items])).state
    (after steps).state.lines[line]? = none ∧ ∃ (l : Line) (m : Member W), next.lines[line]? = some l ∧
      l.work = none ∧ next.members[l.worker]? = some m ∧ m.token = token := by
  obtain ⟨_, _, _, hg⟩ := settled steps
  rw [after_step]
  show (after steps).state.lines[line]? = none ∧ ∃ (l : Line) (m : Member W),
    ((after steps).state.join token items).2.lines[line]? = some l ∧ l.work = none ∧
      ((after steps).state.join token items).2.members[l.worker]? = some m ∧ m.token = token
  generalize (after steps).state = s at h hg ⊢
  have hn : s.lines[s.nextLine]? = none := by
    cases hl : s.lines[s.nextLine]? with
    | none => rfl
    | some l => exact absurd (hg.lines _ _ hl) (Nat.lt_irrefl _)
  unfold State.join at h ⊢
  split at h
  · rename_i worker member hf
    obtain rfl := Except.ok.inj h
    have hm := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp (List.mem_of_find?_eq_some hf)
    have ht := List.find?_some hf
    simp only [hf]
    exact ⟨hn, { worker, devices := member.devices }, member, by simp [State.newLine], rfl, hm, by simpa using ht⟩
  rename_i hf
  simp only [hf]
  split at h
  · cases h
  rename_i hc
  rw [if_neg hc]
  split at h
  · cases h
  rename_i shape names hs
  split at h
  · cases h
  rename_i hv
  rw [if_neg hv]
  obtain rfl := Except.ok.inj h
  refine ⟨hn, { worker := s.queue.nextWorker, devices := Platform.deviceNames items }, ?_⟩
  let t : State J W := (State.newLine { s with
    names, queue := s.queue.join shape
    members := s.members.insert s.queue.nextWorker { token, devices := Platform.deviceNames items } }
    s.queue.nextWorker (Platform.deviceNames items)).2
  have hm (k : Nat) : t.members[k]? = if s.queue.nextWorker = k
      then some { token, devices := Platform.deviceNames items } else s.members[k]? := by
    simp only [t, State.newLine, Std.TreeMap.getElem?_insert, Std.LawfulEqCmp.compare_eq_iff_eq]
  have h1 : t.start.lines[s.nextLine]? = some { worker := s.queue.nextWorker, devices := Platform.deviceNames items } := by
    rw [line_start]
    · simp [t, State.newLine]
    · rintro k m hk i hi e
      rw [hm] at hk; split at hk
      · obtain rfl := Option.some.inj hk; cases hi
      · obtain ⟨x, hx, -⟩ := hg.idle k m hk i hi
        rw [e, hn] at hx; cases hx
  have h2 : t.start.token s.queue.nextWorker = some token := by
    rw [token_start]; simp only [State.token, hm, if_true, Option.map_some]
  obtain ⟨m, h3, h4⟩ := Option.map_eq_some_iff.mp h2
  exact ⟨m, h1, rfl, h3, h4⟩

theorem join_refuses (steps : List (Step J W)) {token : ByteArray} (items : List Platform.Item)
    (h : token ∈ (after steps).lost.take maxGone) :
    ∃ e, (after steps).state.join token items = (.error e, (after steps).state) := by
  obtain ⟨_, _, _, hg⟩ := settled steps
  have hgone : token ∈ (after steps).state.gone := hg.gone ▸ h
  have hf : (after steps).state.members.toList.find? (·.2.token == token) = none := by
    refine List.find?_eq_none.mpr fun p hp e => ?_
    have := hg.fresh _ _ (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hp)
    exact this (by rw [show p.2.token = token by simpa using e]; exact hgone)
  exact ⟨_, by simp only [State.join, hf, List.contains_iff_mem.mpr hgone, if_true]; rfl⟩

theorem join_error (steps : List (Step J W)) {token : ByteArray} {items : List Platform.Item} {e : String}
    (h : ((after steps).state.join token items).1 = .error e) :
    token ∈ (after steps).lost.take maxGone ∨
    (∃ e, (after steps).state.named (Platform.shapeOf items) = .error e) ∨
    ∃ shape names, (after steps).state.named (Platform.shapeOf items) = .ok (shape, names) ∧
      (shape_valid shape = false ∨ shape.n_devices = 0) := by
  obtain ⟨_, _, _, hg⟩ := settled steps
  unfold State.join at h
  split at h
  · cases h
  split at h
  · rename_i hc; exact .inl (hg.gone ▸ List.contains_iff_mem.mp hc)
  split at h
  · rename_i e he; exact .inr (.inl ⟨e, he⟩)
  · rename_i shape names hs
    split at h
    · rename_i hv; exact .inr (.inr ⟨shape, names, hs, by simpa using hv⟩)
    · cases h

/-- Names are refused only if there are too many, with those in use, and one of them is new. Then something is said. -/
theorem named_error (steps : List (Step J W)) {α : Type} {act : StateT Platform.Names (Except String) α}
    {l : List String} (hf : Platform.Takes act l) {most : Nat} (hmost : most ≤ Platform.maxNames) {e : String}
    (h : (after steps).state.named act most = .error e) :
    e ≠ "" ∧ ∃ all : List String, all.Nodup ∧ (∀ name ∈ all, (after steps).state.Uses name ∨ name ∈ l) ∧
      (∃ name ∈ l, ¬ (after steps).state.Uses name) ∧
      (most < all.length ∨ UInt32.size ≤ (after steps).state.names.next + all.length) := by
  generalize (after steps).state = s at h ⊢
  unfold State.named at h
  dsimp only at h
  split at h
  · cases h
  generalize hu : (s.queue.workers.flatMap (Platform.numbersOfShape ·.shape) ++
    s.jobs.toList.flatMap (Platform.numbersOfRequest ·.2.request) ++ s.went.flatMap (Platform.numbersOfShape ·.1)) = used at h
  have uses (name : String) : name ∈ (s.names.only used).numbers ↔ s.Uses name := by
    rw [Std.HashMap.mem_iff_isSome_getElem?, Option.isSome_iff_exists]
    simp only [Platform.Names.only_iff, ← hu, List.mem_append, List.mem_flatMap, State.Uses]
    refine exists_congr fun x => and_congr_right fun _ => or_assoc.trans (or_congr Iff.rfl (or_congr ?_ Iff.rfl))
    constructor
    · rintro ⟨⟨id, j⟩, hj, hx⟩; exact ⟨id, j, Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp hj, hx⟩
    · rintro ⟨id, j, hj, hx⟩; exact ⟨(id, j), Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr hj, hx⟩
  have ht := hf (s.names.only used)
  simp only [StateT.run, bind, Except.bind] at h
  split at h
  · rename_i e' he
    rw [he] at ht
    obtain ⟨said, all, h1, -, h2, ⟨x, hx, hnew⟩, h3⟩ := ht
    rw [Platform.Names.only_next] at h3
    exact ⟨Except.error.inj h ▸ said, all, h1, fun name hn => (h2 name hn).imp_left (uses name).mp, ⟨x, hx, fun h => hnew ((uses x).mpr h)⟩,
      h3.imp (fun h => Nat.lt_of_le_of_lt hmost h) fun h => Nat.le_trans (Nat.le_add_right _ _) h⟩
  · rename_i r he
    rw [he] at ht
    split at h
    · rename_i hc
      have hsize := r.2.numbers.length_keys
      refine ⟨Except.error.inj h ▸ by decide, r.2.numbers.keys, by simpa [List.Nodup] using r.2.numbers.distinct_keys,
        fun name hn => ?_, ?_, ?_⟩
      · exact ((ht.1 name).mp (Std.HashMap.mem_keys.mp hn)).imp_left (uses name).mp
      · obtain ⟨x, hx, hnew⟩ := Platform.new_name ht.1 (Nat.lt_of_le_of_lt (Nat.le_max_right _ _) hc)
        exact ⟨x, hx, fun h => hnew ((uses x).mpr h)⟩
      · rw [hsize]; exact .inl (Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hc)
    · cases h

theorem tokens_apart (steps : List (Step J W)) {k k' : Nat} {m m' : Member W}
    (h : (after steps).state.members[k]? = some m) (h' : (after steps).state.members[k']? = some m')
    (he : m.token = m'.token) : k = k' :=
  let ⟨_, _, _, hg⟩ := settled steps; hg.tokens k k' m m' h h' he

theorem line_stays (steps : List (Step J W)) (step : Step J W) {line : Nat} {l l' : Line}
    (h : (after steps).state.lines[line]? = some l) (h' : (after (steps ++ [step])).state.lines[line]? = some l') :
    l'.worker = l.worker := by
  obtain ⟨_, hs⟩ := settled steps
  rw [after_step] at h'
  exact hs.lined step line l l' h h'

theorem line_there (steps : List (Step J W)) (step : Step J W) {line : Nat} {l : Line}
    (h : (after steps).state.lines[line]? = some l) :
    (∃ l', (after (steps ++ [step])).state.lines[line]? = some l') ∨ step.ends (after steps).state line := by
  obtain ⟨_, hs⟩ := settled steps
  rw [after_step]
  by_cases he : step.ends (after steps).state line
  · exact .inr he
  · obtain ⟨x, hx, -⟩ := (hs.calm step).lines line l he h
    exact .inl ⟨x, hx⟩

theorem work_stays (steps : List (Step J W)) (step : Step J W) {worker : Nat} {place : Place} {work : Work}
    (h : (after steps).state.Has worker place work) :
    let next := (after (steps ++ [step])).state
    next.Has worker place work ∨
    (∃ line, place = .line line ∧ ((∃ p, step = .finish line p) ∨ ∃ began now, step = .fail line began now)) ∨
    (place = .inbox ∧ ((∃ line wake gone now, step = .look line wake gone now ∧ next.Has worker (.line line) work) ∨
      next.members[worker]? = none)) := by
  obtain ⟨_, hs⟩ := settled steps
  have hc := hs.calm step
  cases place with
  | line n =>
    obtain ⟨l, hl, hk, hw⟩ := h
    rcases line_there steps step hl with ⟨x, hx⟩ | ⟨began, now, he⟩ | ⟨wake, gone, now, e, -, he⟩
    · have hne : ¬ step.ends (after steps).state n ∨ step.ends (after steps).state n := (Classical.em _).symm
      rcases hne with hne | ⟨began, now, he⟩ | ⟨wake, gone, now, e, -, he⟩
      · obtain ⟨y, hy, h1 | h1 | h1⟩ := hc.lines n l hne hl
        · exact .inr (.inl ⟨n, rfl, .inl h1⟩)
        · rw [hw] at h1; cases h1
        · have hy' : (after (steps ++ [step])).state.lines[n]? = some y := by rw [after_step]; exact hy
          exact .inl ⟨y, hy', (line_stays steps step hl hy').trans hk, h1.trans hw⟩
      · exact .inr (.inl ⟨n, rfl, .inr ⟨began, now, he⟩⟩)
      · obtain ⟨j, hj, -⟩ := let ⟨_, _, hg⟩ := hs; hg.works l.worker (.line n) work ⟨l, hl, rfl, hw⟩
        simp [State.look, hl, hw] at he
    · exact .inr (.inl ⟨n, rfl, .inr ⟨began, now, he⟩⟩)
    · simp [State.look, hl, hw] at he
  | inbox =>
    obtain ⟨m, hm, hw⟩ := h
    rw [after_step]
    by_cases ho : (step.run (after steps).state).members[worker]? = none ∨ ∃ line wake gone now, step = .look line wake gone now ∧
        (step.run (after steps).state).Has worker (.line line) work
    · exact .inr (.inr ⟨rfl, ho.symm⟩)
    · obtain ⟨m', h1, h2⟩ := hc.inboxes worker m work ho hm hw
      exact .inl ⟨m', h1, h2⟩

theorem idle_new (steps : List (Step J W)) (step : Step J W) {line : Nat} {wake : W}
    (h : (after (steps ++ [step])).state.Idle line wake) :
    (after steps).state.Idle line wake ∨ ∃ gone now, step = .look line wake gone now := by
  obtain ⟨_, hs⟩ := settled steps
  rw [after_step] at h
  exact (hs.calm step).idle line wake h

theorem worker_stays (steps : List (Step J W)) (step : Step J W) {k : Nat} {m : Member W}
    (h : (after steps).state.members[k]? = some m) :
    (∃ m', (after (steps ++ [step])).state.members[k]? = some m' ∧ m'.token = m.token) ∨
    ∃ (line : Nat) (l : Line), (after steps).state.lines[line]? = some l ∧ l.worker = k ∧
      ((∃ began now, step = .fail line began now) ∨ ∃ wake now, step = .look line wake true now ∧ l.work = none) := by
  obtain ⟨_, hs⟩ := settled steps
  rw [after_step]
  have hk : (after steps).state.token k = some m.token := by simp [State.token, h]
  have put (h : (step.run (after steps).state).token k = some m.token) :
      ∃ m', ((after steps).next step).state.members[k]? = some m' ∧ m'.token = m.token := Option.map_eq_some_iff.mp h
  rcases hs.workers step with h1 | ⟨token, items, -, h1⟩ | ⟨line, l, hl, h2, h1⟩
  · exact .inl (put ((h1 k).trans hk))
  · refine .inl (put ((h1 k).trans ?_))
    rw [if_neg, hk]
    obtain ⟨events, e, hg⟩ := hs
    have := Schedule.here_before _ (e.1 ▸ (hg.members k).mp ⟨m, h⟩)
    rw [← e.1, ← hg.queue] at this; exact Nat.ne_of_lt this
  · by_cases e : k = l.worker
    · exact .inr ⟨line, l, hl, e.symm, h2⟩
    · exact .inl (put ((h1 k).trans (by rw [if_neg e, hk])))

theorem worker_goes (steps : List (Step J W)) (step : Step J W) {line : Nat} {l : Line}
    (hl : (after steps).state.lines[line]? = some l)
    (h : (∃ began now, step = .fail line began now) ∨ ∃ wake now, step = .look line wake true now ∧ l.work = none) :
    (after (steps ++ [step])).state.members[l.worker]? = none := by
  rw [after_step]
  rcases h with ⟨began, now, rfl⟩ | ⟨wake, now, rfl, hw⟩
  · exact fail_member hl began now
  · show ((after steps).state.look line wake true now).2.members[l.worker]? = none
    simp only [State.look, hl, hw]
    split
    · assumption
    · exact fail_member hl false now

theorem look_none (steps : List (Step J W)) {line : Nat} {wake : W} {gone : Bool} {now : Nat}
    (h : ((after steps).state.look line wake gone now).1 = .ok none) :
    ∃ w, (after (steps ++ [.look line wake gone now])).state.Idle line w ∧
      (w = wake ∨ (after steps).state.Idle line w) := by
  obtain ⟨_, _, _, hg⟩ := settled steps
  rw [after_step]
  show ∃ w, ((after steps).state.look line wake gone now).2.Idle line w ∧ _
  generalize (after steps).state = s at h hg ⊢
  have view {l : Line} {k : Nat} {p : Place} {work : Work} (hp : s.Has k p work) : s.view l work ≠ none := by
    obtain ⟨j, hj, -⟩ := hg.works _ _ _ hp; simp [State.view, hj]
  unfold State.look at h ⊢
  split at h
  · cases h
  rename_i l hl
  split at h
  · rename_i work hw; exact absurd (Except.ok.inj h) (view (p := .line line) ⟨l, hl, rfl, hw⟩)
  rename_i hw
  split at h
  · cases h
  rename_i m hm
  split at h
  · cases h
  rename_i hgo
  split at h
  · rename_i work inbox hi
    exact absurd (Except.ok.inj h) (view (p := .inbox) ⟨m, hm, hi ▸ .head _⟩)
  rename_i hi
  simp only [hl, hw, hm, hgo, hi, Bool.false_eq_true, if_false]
  split
  · rename_i ha
    obtain ⟨⟨n, w⟩, h1, h2⟩ := List.any_eq_true.mp ha
    obtain rfl : n = line := by simpa using h2
    exact ⟨w, ⟨_, m, hm, h1⟩, .inr ⟨_, m, hm, h1⟩⟩
  · exact ⟨wake, ⟨l.worker, _, by simp; rfl, .head _⟩, .inl rfl⟩

theorem look_work (steps : List (Step J W)) {line : Nat} (wake : W) (gone : Bool) (now : Nat) {l : Line} {work : Work}
    (hl : (after steps).state.lines[line]? = some l) (hw : l.work = some work) :
    ∃ (job : Job J) (devices : String), (after steps).state.jobs[work.job]? = some job ∧
      (after steps).state.look line wake gone now = (.ok (some (job.to, devices)), (after steps).state) := by
  obtain ⟨_, _, _, hg⟩ := settled steps
  obtain ⟨j, hj, -⟩ := hg.works l.worker (.line line) work ⟨l, hl, rfl, hw⟩
  exact ⟨j, if j.wanted.says then State.view.deviceList l.devices work.start else "", hj,
    by simp only [State.look, hl, hw, State.view, hj, Option.map_some]⟩

theorem look_error (steps : List (Step J W)) {line : Nat} {wake : W} {gone : Bool} {now : Nat} {e : String}
    (h : ((after steps).state.look line wake gone now).1 = .error e) :
    (after (steps ++ [.look line wake gone now])).state.lines[line]? = none ∧
    ((after steps).state.lines[line]? = none ∨ ∃ l : Line, (after steps).state.lines[line]? = some l ∧
      l.work = none ∧ (gone = true ∨ (after steps).state.members[l.worker]? = none)) := by
  obtain ⟨_, hs⟩ := settled steps
  rw [after_step]
  show ((after steps).state.look line wake gone now).2.lines[line]? = none ∧ _
  generalize (after steps).state = s at h hs ⊢
  unfold State.look at h ⊢
  split at h
  · rename_i hl; simp only [hl]; exact ⟨trivial, .inl trivial⟩
  rename_i l hl
  split at h
  · cases h
  rename_i hw
  split at h
  · rename_i hm
    simp only [hl, hw, hm]; exact ⟨by simp, .inr ⟨l, rfl, hw, .inr hm⟩⟩
  rename_i m hm
  split at h
  · rename_i hgo
    simp only [hl, hw, hm, hgo, if_true]; exact ⟨hs.failed_line line false now, .inr ⟨l, rfl, hw, .inl trivial⟩⟩
  · split at h
    · cases h
    · split at h <;> cases h

theorem admit_without_workers {s : State J W} {wanted : Platform.Wanted} {request : device_request} {names : Platform.Names}
    (hn : s.named wanted.asked.request maxAskedNames = .ok (request, names)) (hw : s.queue.workers = [])
    (hg : s.went = []) : s.admit wanted = .error noWorkers := by
  simp [State.admit, hn, hw, hg]

theorem admit_error {s : State J W} {wanted : Platform.Wanted} {refusal : Execution.Performed}
    (h : s.admit wanted = .error refusal) :
    (∃ e, s.named wanted.asked.request maxAskedNames = .error e ∧ refusal = refused RPC_RESOURCE_EXHAUSTED e) ∨
    ∃ request names, s.named wanted.asked.request maxAskedNames = .ok (request, names) ∧
      ((refusal = noWorkers ∧ s.queue.workers = [] ∧ s.went = []) ∨
        (refusal = fitsNowhere ∧ s.couldRun request = false) ∨
        (refusal = tooManyDifferent ∧ maxDifferent ≤ s.queue.lines.length)) := by
  unfold State.admit at h
  split at h
  · rename_i e he; exact .inl ⟨e, he, (Except.error.inj h).symm⟩
  · rename_i request names he
    refine .inr ⟨request, names, he, ?_⟩
    split at h
    · rename_i hw; exact .inl ⟨(Except.error.inj h).symm, by simpa using hw⟩
    split at h
    · rename_i ha; exact .inr (.inl ⟨(Except.error.inj h).symm, by simpa using ha⟩)
    split at h
    · cases h
    split at h
    · rename_i hl; exact .inr (.inr ⟨(Except.error.inj h).symm, hl⟩)
    · cases h

theorem why_answered (steps : List (Step J W)) (step : Step J W) :
    ∀ a ∈ (after (steps ++ [step])).answers, a ∈ (after steps).answers ∨
      (a.2.2 = abandoned ∧ a.1 ∈ (after (steps ++ [step])).left) ∨
      (a.2.2 = tooManyLost MAX_LOST_WORKERS.toNat ∧
        (after (steps ++ [step])).failed.count a.1 = MAX_LOST_WORKERS.toNat) ∨
      step.why (after steps).state a := by
  intro a ha
  obtain ⟨_, hw⟩ := after_good steps
  obtain ⟨_, _, h⟩ := hw.run step
  rw [after_step] at ha ⊢
  have : ((after steps).next step).answers =
      (step.run (after steps).state).out.filterMap Effect.answered ++ (after steps).answers := by
    simp [World.next, State.flush]
  rw [this] at ha
  rcases List.mem_append.mp ha with ha | ha
  · exact .inr ((h.reason a ha).imp_right <| .imp_left fun ⟨h1, h2⟩ => ⟨h2, h1⟩)
  · exact .inl ha

theorem numbers_stay (steps : List (Step J W)) (step : Step J W) {id number : Nat} {job next : Job J}
    (hj : (after steps).state.jobs[id]? = some job) (hn : job.number = some number)
    (hj' : (after (steps ++ [step])).state.jobs[id]? = some next) : next.number = some number ∨ next.number = none := by
  obtain ⟨_, hs⟩ := settled steps
  rw [after_step] at hj'
  have := hs.numbered step id next hj' job hj
  rw [hn] at this
  exact this.resolve_left (by simp)

theorem names_mean (steps : List (Step J W)) : let s := (after steps).state
    (∀ (id : Nat) (job : Job J), s.jobs[id]? = some job →
      job.wanted.asked.request s.names = .ok (job.request, s.names)) ∧
    (∀ worker place work (job : Job J), s.Has worker place work → s.jobs[work.job]? = some job →
      work.start.request = job.request) ∧
    (∀ w ∈ s.queue.workers, ∃ items, (w.id, items) ∈ (after steps).joined ∧
      Platform.shapeOf items s.names = .ok (w.shape, s.names)) ∧
    (∀ x ∈ s.went, ∃ (worker : Nat) (items : List Platform.Item), (worker, items) ∈ (after steps).joined ∧
      Platform.shapeOf items s.names = .ok (x.1, s.names)) ∧
    (∀ (a b : String) (x : UInt32), s.names.numbers[a]? = some x → s.names.numbers[b]? = some x → a = b) ∧
    ∀ (a : String) (x : UInt32), s.names.numbers[a]? = some x → x ≠ 0 := by
  obtain ⟨_, _, _, hg⟩ := settled steps
  refine ⟨hg.asks, fun k p w j hp hj => (hg.workEntry k p w hp j hj).1,
    fun w hw => hg.shapes _ (List.mem_map_of_mem hw), hg.wentNames, hg.names.apart, fun a x hx e => ?_⟩
  have := (hg.names.below a x hx).1
  rw [e] at this; cases this

/-- The queue has for each job that waits the key that is wanted of it, and none if none is. -/
theorem keys_mean (steps : List (Step J W)) : let s := (after steps).state
    ∀ (id : Nat) (job : Job J), s.jobs[id]? = some job → ∀ n, job.number = some n → s.queue.keys[n]? = keyOf job.wanted := by
  obtain ⟨⟨events, he⟩, hg, -, -⟩ := histories steps
  rw [he] at hg
  intro s id job hj n hn
  have h1 : (∃ id, (after steps).state.waiting[n]? = some id) ↔ _ := hg.inQueue n
  simp only [List.not_mem_nil, false_and, exists_false, or_false] at h1
  obtain ⟨r, hr⟩ := h1.mp ⟨id, (hg.waits n id).mpr ⟨job, hj, hn⟩⟩
  obtain ⟨-, hl, hs⟩ := Schedule.what_waits _ hr
  refine Option.ext fun k => ?_
  show (after steps).state.queue.keys[n]? = some k ↔ _
  rw [hg.queue]
  show (Schedule.after (events ++ [.start])).queue.keys[n]? = some k ↔ _
  rw [(Schedule.after_keyed _).keys n k]
  exact ⟨fun h2 => (hg.keyed id job hj n hn k).1.mp h2.1, fun h2 => ⟨(hg.keyed id job hj n hn k).1.mpr h2, hl, hs⟩⟩

/-- The queue has each job that waits in a line with the claim that is wanted of it: its key if it says `exclusive`, and none
otherwise. -/
theorem claims_mean (steps : List (Step J W)) : let s := (after steps).state
    ∀ (id : Nat) (job : Job J), s.jobs[id]? = some job → ∀ n, job.number = some n →
      ∃ l ∈ s.queue.lines, n ∈ l.waiting ∧ l.claim = Affinity.claimOf job.wanted.said := by
  obtain ⟨⟨events, he⟩, hg, -, -⟩ := histories steps
  rw [he] at hg
  intro s id job hj n hn
  have h1 : (∃ id, (after steps).state.waiting[n]? = some id) ↔ _ := hg.inQueue n
  simp only [List.not_mem_nil, false_and, exists_false, or_false] at h1
  obtain ⟨r, l, hl, ha, -⟩ := h1.mp ⟨id, (hg.waits n id).mpr ⟨job, hj, hn⟩⟩
  have hq : (after steps).state.queue = (Schedule.after (events ++ [.start])).queue := hg.queue
  refine ⟨l, hq ▸ hl, ha, Option.ext fun k => ?_⟩
  rw [(Schedule.after_claimed _).lines l hl n ha k]
  exact (hg.keyed id job hj n hn k).2

/-- What a worker has came to the queue with the key that was wanted of it, and started with the claim: its key if it says `exclusive`, and
none otherwise. -/
theorem starts_mean (steps : List (Step J W)) {worker : Nat} {place : Place} {work : Work} {job : Job J}
    (h : (after steps).state.Has worker place work) (hj : (after steps).state.jobs[work.job]? = some job) :
    (∀ k, (work.start.action, k) ∈ (Schedule.after (after steps).queued).keyed ↔ keyOf job.wanted = some k) ∧
      work.start.claim = Affinity.claimOf job.wanted.said := by
  obtain ⟨-, hg, -, -⟩ := histories steps
  have h1 := (hg.workEntry worker place work h job hj).2
  exact ⟨fun k => (h1 k).1, Option.ext fun k => ((Schedule.after_claimed _).starts _ (hg.started worker place work h).1 k).trans (h1 k).2⟩

/-! ## Workers that went, and who waits for them -/

theorem give_same (t : Start) (s : State J W) :
    (s.give t).out.filterMap Effect.answered = s.out.filterMap Effect.answered ∧ (s.give t).went = s.went := by
  unfold State.give; repeat' split
  all_goals exact ⟨rfl, rfl⟩

/-- A start answers nobody, and forgets no worker that went. -/
theorem start_same (s : State J W) :
    s.start.out.filterMap Effect.answered = s.out.filterMap Effect.answered ∧ s.start.went = s.went := by
  have : ∀ (l : List Start) (s : State J W),
      (l.foldl .give s).out.filterMap Effect.answered = s.out.filterMap Effect.answered ∧ (l.foldl .give s).went = s.went := by
    intro l; induction l with
    | nil => exact fun _ => ⟨rfl, rfl⟩
    | cons t l ih => exact fun s => ⟨(ih _).1.trans (give_same t s).1, (ih _).2.trans (give_same t s).2⟩
  exact this _ _

theorem enter_went (s : State J W) (id : Nat) : (s.enter id).went = s.went := by
  unfold State.enter
  repeat' split
  · rfl
  · exact answer_went _ _ _
  · exact answer_went _ _ _
  · rfl

theorem enters_went (ids : List Nat) : ∀ s : State J W, (ids.foldl State.reenter s).went = s.went := by
  have reenter (s : State J W) (id : Nat) : (s.reenter id).went = s.went := by
    unfold State.reenter
    repeat' split
    · rfl
    · exact answer_went _ _ _
    · exact enter_went _ _
  induction ids with
  | nil => exact fun _ => rfl
  | cons id ids ih => exact fun s => (ih _).trans (reenter s id)

/-- What `couldRun` says. -/
theorem could_iff (s : State J W) (r : device_request) : s.couldRun r = true ↔ request_valid r = true ∧
    ((∃ w ∈ s.queue.workers, Schedule.couldRun w.shape r = true) ∨ ∃ g ∈ s.went, Schedule.couldRun g.1 r = true) := by
  simp only [State.couldRun, Schedule.Queue.accepts, Bool.or_eq_true, Bool.and_eq_true, List.any_eq_true]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨h1, .inl h2⟩
    · exact ⟨h1, .inr h2⟩
  · rintro ⟨h1, h2 | h2⟩
    · exact .inl ⟨h1, h2⟩
    · exact .inr ⟨h1, h2⟩

/-- An action that a worker could run which went of late is let in, unless too many different ones wait. -/
theorem admit_could {s : State J W} {wanted : Platform.Wanted} {request : device_request} {names : Platform.Names}
    (hn : s.named wanted.asked.request maxAskedNames = .ok (request, names)) (hc : s.couldRun request = true)
    (hl : s.queue.lines.length < maxDifferent) : s.admit wanted = .ok (request, names) := by
  have some : (s.queue.workers.isEmpty && s.went.isEmpty) = false := by
    obtain ⟨-, ⟨w, hw, -⟩ | ⟨g, hg, -⟩⟩ := (could_iff s request).mp hc
    · cases hq : s.queue.workers with
      | nil => rw [hq] at hw; cases hw
      | cons => rfl
    · cases hq : s.went with
      | nil => rw [hq] at hg; cases hg
      | cons => simp
  simp only [State.admit, hn, some, hc, Bool.false_eq_true, if_false, Bool.not_true, ge_iff_le, Nat.not_le.mpr hl, ite_self]

theorem dismiss_out (s : State J W) (id : Nat) (p : Execution.Performed) (e : Nat × J × Execution.Performed) :
    e ∈ (s.dismiss id p).out.filterMap Effect.answered ↔ e ∈ s.out.filterMap Effect.answered ∨
      ∃ j : Job J, s.jobs[id]? = some j ∧ j.number ≠ none ∧ e = (id, j.to, p) := by
  unfold State.dismiss
  split
  · rename_i hj
    exact ⟨.inl, fun h => h.elim (fun x => x) fun ⟨j, h, _⟩ => by rw [hj] at h; cases h⟩
  rename_i j hj
  split
  · rename_i hn
    exact ⟨.inl, fun h => h.elim (fun x => x) fun ⟨x, h, hx, _⟩ => by rw [hj] at h; exact absurd (Option.some.inj h ▸ hn) hx⟩
  rename_i number hn
  have out : (({ s with queue := s.queue.leave number, waiting := s.waiting.erase number } : State J W).answer id p).out =
      .answer id j.to p :: s.out := by simp only [State.answer, hj]
  rw [out]
  show e ∈ (id, j.to, p) :: s.out.filterMap Effect.answered ↔ _
  constructor
  · intro h
    rcases List.mem_cons.mp h with rfl | h
    · exact .inr ⟨j, hj, by rw [hn]; exact Option.some_ne_none _, rfl⟩
    · exact .inl h
  · rintro (h | ⟨x, hx, -, rfl⟩)
    · exact .tail _ h
    · obtain rfl : j = x := Option.some.inj (hj.symm.trans hx)
      exact .head _

theorem dismisses_jobs (p : Execution.Performed) (i : Nat) : ∀ (ids : List Nat) (s : State J W),
    (ids.foldl (·.dismiss · p) s).jobs[i]? =
      if i ∈ ids ∧ ∃ j : Job J, s.jobs[i]? = some j ∧ j.number ≠ none then none else s.jobs[i]? := by
  intro ids; induction ids with
  | nil => intro s; simp
  | cons id ids ih =>
    intro s
    rw [List.foldl_cons, ih, dismiss_jobs]
    by_cases e : i = id
    · subst e
      by_cases w : ∃ j : Job J, s.jobs[i]? = some j ∧ j.number ≠ none
      · simp [w]
      · simp [w]
    · simp [e]

theorem dismisses_out (p : Execution.Performed) (e : Nat × J × Execution.Performed) : ∀ (ids : List Nat) (s : State J W),
    e ∈ (ids.foldl (·.dismiss · p) s).out.filterMap Effect.answered ↔ e ∈ s.out.filterMap Effect.answered ∨
      e.1 ∈ ids ∧ ∃ j : Job J, s.jobs[e.1]? = some j ∧ j.number ≠ none ∧ e = (e.1, j.to, p) := by
  intro ids; induction ids with
  | nil => intro s; simp
  | cons id ids ih =>
    intro s
    rw [List.foldl_cons, ih, dismiss_out]
    constructor
    · rintro ((h | ⟨j, hj, hn, rfl⟩) | ⟨hi, j, hj, hn, he⟩)
      · exact .inl h
      · exact .inr ⟨.head _, j, hj, hn, rfl⟩
      · rw [dismiss_jobs] at hj; split at hj
        · cases hj
        · exact .inr ⟨.tail _ hi, j, hj, hn, he⟩
    · rintro (h | ⟨hi, j, hj, hn, he⟩)
      · exact .inl (.inl h)
      · by_cases h : e.1 = id
        · exact .inl (.inr ⟨j, h ▸ hj, hn, Prod.ext h (by rw [he])⟩)
        · refine .inr ⟨(List.mem_cons.mp hi).resolve_left h, j, ?_, hn, he⟩
          rw [dismiss_jobs, if_neg fun c => h c.1]; exact hj

/-- Which actions are there once those gave up that no worker could run. -/
theorem giveUp_jobs {g : Past J} {loose : List Nat} (hg : Good s g [] loose) (i : Nat) : s.giveUp.jobs[i]? =
    if ∃ j : Job J, s.jobs[i]? = some j ∧ j.number ≠ none ∧ s.couldRun j.request = false then none else s.jobs[i]? := by
  rw [hg.giveUp_eq, dismisses_jobs]
  by_cases h : ∃ j : Job J, s.jobs[i]? = some j ∧ j.number ≠ none ∧ s.couldRun j.request = false
  · rw [if_pos h, if_pos ⟨(hg.stuck_iff i).mpr h, let ⟨j, hj, hn, _⟩ := h; ⟨j, hj, hn⟩⟩]
  · rw [if_neg h]
    split
    · rename_i c
      obtain ⟨hi, j, hj, hn⟩ := c
      obtain ⟨x, hx, -, hc⟩ := (hg.stuck_iff i).mp hi
      obtain rfl : j = x := Option.some.inj (hj.symm.trans hx)
      exact absurd ⟨j, hj, hn, hc⟩ h
    · rfl

/-- And who is told so: they, and nobody else. -/
theorem giveUp_out {g : Past J} {loose : List Nat} (hg : Good s g [] loose) (e : Nat × J × Execution.Performed) :
    e ∈ s.giveUp.out.filterMap Effect.answered ↔ e ∈ s.out.filterMap Effect.answered ∨
      ∃ j : Job J, s.jobs[e.1]? = some j ∧ j.number ≠ none ∧ s.couldRun j.request = false ∧ e = (e.1, j.to, workersWent) := by
  rw [hg.giveUp_eq, dismisses_out]
  refine or_congr Iff.rfl ⟨fun ⟨hi, j, hj, hn, he⟩ => ?_,
    fun ⟨j, hj, hn, hc, he⟩ => ⟨(hg.stuck_iff e.1).mpr ⟨j, hj, hn, hc⟩, j, hj, hn, he⟩⟩
  obtain ⟨x, hx, -, hc⟩ := (hg.stuck_iff e.1).mp hi
  obtain rfl : j = x := Option.some.inj (hj.symm.trans hx)
  exact ⟨j, hj, hn, hc, he⟩

theorem expire_went (s : State J W) (now grace : Nat) :
    (s.expire now grace).went = s.went.filter fun g => now < g.2 + grace := by
  unfold State.expire
  rw [(start_same _).2]
  exact (giveUp_kept _).1

theorem expire_could (s : State J W) (now grace : Nat) (r : device_request) :
    (s.expire now grace).couldRun r = (s.forget now grace).couldRun r := by
  unfold State.expire
  refine could_same ?_ ?_ r
  · rw [start_queue, (Schedule.start_same _).2.1]
    exact (giveUp_kept _).2
  · rw [(start_same _).2]
    exact (giveUp_kept _).1

/-- What the step does that looks whether the time is over for workers that went. -/
theorem expired (steps : List (Step J W)) (now grace : Nat) :
    let s := (after steps).state
    let next := after (steps ++ [.expire now grace])
    (∀ g, g ∈ next.state.went ↔ g ∈ s.went ∧ now < g.2 + grace) ∧
    (∀ (id : Nat) (job : Job J), s.jobs[id]? = some job →
      (next.state.jobs[id]? = none ↔ job.number ≠ none ∧ next.state.couldRun job.request = false)) ∧
    (∀ (id : Nat) (job : Job J), next.state.jobs[id]? = some job → job.number ≠ none →
      next.state.couldRun job.request = true) ∧
    ∀ a, a ∈ next.answers ↔ a ∈ (after steps).answers ∨
      a.2.2 = workersWent ∧ ∃ job : Job J, s.jobs[a.1]? = some job ∧ job.to = a.2.1 ∧ next.state.jobs[a.1]? = none := by
  intro s next
  have ho : s.out = [] := let ⟨_, h⟩ := after_good steps; h.out
  have hnext : next = (after steps).next (.expire now grace) := after_step steps _
  obtain ⟨_, _, _, hgood⟩ := settled steps
  have hforget := hgood.forget now grace
  have hwent : next.state.went = (s.expire now grace).went := by rw [hnext]; rfl
  have hjobs : next.state.jobs = (s.expire now grace).jobs := by rw [hnext]; rfl
  have hcould (r : device_request) : next.state.couldRun r = (s.forget now grace).couldRun r := by
    rw [← expire_could]; rw [hnext]; rfl
  have hans : next.answers = (s.expire now grace).out.filterMap Effect.answered ++ (after steps).answers := by
    rw [hnext]; simp [World.next, State.flush, Step.run, s]
  -- Whether an action gives up.
  let stuck (i : Nat) : Prop := ∃ j : Job J, (s.forget now grace).jobs[i]? = some j ∧ j.number ≠ none ∧
    (s.forget now grace).couldRun j.request = false
  have gone (i : Nat) (job : Job J) (hj : s.jobs[i]? = some job) : (s.expire now grace).jobs[i]? = none ↔ stuck i := by
    have h1 := start_jobs (s.forget now grace).giveUp i
    have h2 := giveUp_jobs hforget i
    have h3 : (s.forget now grace).jobs[i]? = some job := hj
    constructor
    · intro hn
      refine Classical.byContradiction fun hs => ?_
      rw [if_neg hs, h3] at h2
      have : (s.expire now grace).jobs[i]? = (s.forget now grace).giveUp.start.jobs[i]? := rfl
      rw [this] at hn
      rw [hn, h2] at h1
      rcases h1 with h1 | h1 <;> cases h1
    · intro hs
      rw [if_pos hs] at h2
      rw [h2] at h1
      exact h1.elim id id
  have stuck_iff' (i : Nat) (job : Job J) (hj : s.jobs[i]? = some job) :
      stuck i ↔ job.number ≠ none ∧ (s.forget now grace).couldRun job.request = false :=
    ⟨fun ⟨x, hx, h⟩ => Option.some.inj (hx.symm.trans hj) ▸ h, fun h => ⟨job, hj, h⟩⟩
  refine ⟨fun g => ?_, fun id job hj => ?_, fun id job hj hn => ?_, fun a => ?_⟩
  · rw [hwent, expire_went]; simp
  · rw [hjobs, gone id job hj, stuck_iff' id job hj, hcould]
  · rw [hjobs] at hj
    have h1 := start_jobs (s.forget now grace).giveUp id
    have h2 := giveUp_jobs hforget id
    have h0 : (s.forget now grace).giveUp.start.jobs[id]? = some job := hj
    rw [h0] at h1
    rw [hcould]
    refine Classical.byContradiction fun hc => ?_
    have hc : (s.forget now grace).couldRun job.request = false := by simpa using hc
    split at h2
    · rw [h2] at h1; rcases h1 with h1 | h1 <;> cases h1
    · rename_i hs
      rw [h2] at h1
      rcases h1 with h1 | h1
      · exact hs ⟨job, h1.symm, hn, hc⟩
      · obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.mp h1.symm
        exact hn rfl
  · rw [hans, List.mem_append, or_comm]
    refine or_congr Iff.rfl ?_
    show a ∈ (s.forget now grace).giveUp.start.out.filterMap Effect.answered ↔ _
    rw [(start_same _).1, giveUp_out hforget]
    have : (s.forget now grace).out.filterMap Effect.answered = [] := by
      show s.out.filterMap Effect.answered = []
      rw [ho]; rfl
    rw [this]
    constructor
    · rintro (h | ⟨j, hj, hn, hc, he⟩)
      · cases h
      · refine ⟨by rw [he], j, hj, by rw [he], ?_⟩
        rw [hjobs]; exact (gone a.1 j hj).mpr ⟨j, hj, hn, hc⟩
    · rintro ⟨h1, j, hj, h2, h3⟩
      rw [hjobs] at h3
      obtain ⟨x, hx, hn, hc⟩ := (gone a.1 j hj).mp h3
      obtain rfl : x = j := Option.some.inj (hx.symm.trans hj)
      exact .inr ⟨x, hj, hn, hc, Prod.ext rfl (Prod.ext h2.symm h1)⟩

/-- A worker that is lost is remembered before all others, with what it had and the time. -/
theorem lose_went {k now : Nat} {m : Member W} (hm : s.members[k]? = some m) {w : Schedule.Worker}
    (hw : w ∈ s.queue.workers) (hid : w.id = k) :
    ∃ w' ∈ s.queue.workers, w'.id = k ∧ (s.lose k now).2.went = ((w'.shape, now) :: s.went).take maxGone := by
  unfold State.lose
  simp only [hm]
  cases hf : s.queue.workers.find? (·.id == k) with
  | none => exact absurd (List.find?_eq_none.mp hf w hw) (by simp [hid])
  | some w' =>
    exact ⟨w', List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf, by simp only [hf]⟩

/-- What `lose` remembers: nothing new, or the worker that it lost, which was there. -/
theorem lose_gains (s : State J W) (k now : Nat) : (s.lose k now).2.went = s.went ∨
    ∃ w ∈ s.queue.workers, w.id = k ∧ (∃ m, s.members[k]? = some m) ∧
      (s.lose k now).2.went = ((w.shape, now) :: s.went).take maxGone := by
  unfold State.lose
  split
  · exact .inl rfl
  rename_i m hm
  cases hf : s.queue.workers.find? (·.id == k) with
  | none => exact .inl (by simp only [hf])
  | some w =>
    exact .inr ⟨w, List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf, ⟨m, hm⟩, by simp only [hf]⟩

/-- A line that fails leaves remembered what `drop` does. -/
theorem fail_went_eq (s : State J W) (line : Nat) (began : Bool) (now : Nat) :
    (s.fail line began now).went = (s.drop line began now).went := by
  unfold State.fail; dsimp only; split
  · rfl
  · rw [(start_same _).2]; exact (giveUp_kept _).1

/-- The state in which a line that fails loses its worker has the workers and what is remembered of the state before. -/
theorem fail_parts {line : Nat} {l : Line} (hl : s.lines[line]? = some l) (began : Bool) (now : Nat) :
    ∃ (t : State J W) (own : List Nat), t.members = s.members ∧ t.went = s.went ∧
      t.queue.workers.map (fun w => (w.id, w.shape)) = s.queue.workers.map (fun w => (w.id, w.shape)) ∧
      s.drop line began now = (((t.lose l.worker now).1 ++ own).foldl State.reenter
        { (t.lose l.worker now).2 with lines := (t.lose l.worker now).2.lines.erase line }).start := by
  unfold State.drop State.takeBack
  simp only [hl]
  cases hw : l.work with
  | none => exact ⟨s, [], rfl, rfl, rfl, rfl⟩
  | some work =>
    exact ⟨{ s with
      queue := s.queue.leave work.start.action
      lines := s.lines.insert line { l with work := none }
      jobs := s.jobs.modify work.job fun job => { job with lost := job.lost + if began then 1 else 0 } },
      [work.job], rfl, rfl, Schedule.leave_same _ _, rfl⟩

theorem fail_gains {line : Nat} {l : Line} (hl : s.lines[line]? = some l) (began : Bool) (now : Nat) :
    (s.drop line began now).went = s.went ∨
    ∃ w ∈ s.queue.workers, w.id = l.worker ∧ (∃ m, s.members[l.worker]? = some m) ∧
      (s.drop line began now).went = ((w.shape, now) :: s.went).take maxGone := by
  obtain ⟨t, own, hm, hg, hq, e⟩ := fail_parts hl began now
  rw [e, (start_same _).2, enters_went]
  show (t.lose l.worker now).2.went = _ ∨ ∃ w ∈ s.queue.workers, _ ∧ _ ∧ (t.lose l.worker now).2.went = _
  rcases lose_gains t l.worker now with h | ⟨w, hw, hid, hmem, h⟩
  · exact .inl (h.trans hg)
  · have m1 : (w.id, w.shape) ∈ s.queue.workers.map (fun w => (w.id, w.shape)) := by rw [← hq]; exact List.mem_map_of_mem hw
    obtain ⟨w', hw', e'⟩ := List.mem_map.mp m1
    refine .inr ⟨w', hw', (congrArg Prod.fst e').trans hid, hm ▸ hmem, ?_⟩
    rw [h, hg, show w'.shape = w.shape from congrArg Prod.snd e']

theorem fail_went {line : Nat} {l : Line} (hl : s.lines[line]? = some l) {m : Member W} (hm : s.members[l.worker]? = some m)
    (began : Bool) (now : Nat) {w : Schedule.Worker} (hw : w ∈ s.queue.workers) (hid : w.id = l.worker) :
    ∃ w' ∈ s.queue.workers, w'.id = l.worker ∧ (s.drop line began now).went = ((w'.shape, now) :: s.went).take maxGone := by
  have key (own : List Nat) (t : State J W) (hm' : t.members = s.members) (hg : t.went = s.went)
      (hq : t.queue.workers.map (fun w => (w.id, w.shape)) = s.queue.workers.map (fun w => (w.id, w.shape))) :
      ∃ w' ∈ s.queue.workers, w'.id = l.worker ∧ (((t.lose l.worker now).1 ++ own).foldl State.reenter
        { (t.lose l.worker now).2 with lines := (t.lose l.worker now).2.lines.erase line }).start.went =
          ((w'.shape, now) :: s.went).take maxGone := by
    rw [(start_same _).2, enters_went]
    have m1 : (w.id, w.shape) ∈ t.queue.workers.map (fun w => (w.id, w.shape)) := by rw [hq]; exact List.mem_map_of_mem hw
    obtain ⟨w1, h1, e1⟩ := List.mem_map.mp m1
    obtain ⟨w2, h2, h3, h4⟩ := lose_went (s := t) (now := now) (hm' ▸ hm) h1 ((congrArg Prod.fst e1).trans hid)
    have m2 : (w2.id, w2.shape) ∈ s.queue.workers.map (fun w => (w.id, w.shape)) := by rw [← hq]; exact List.mem_map_of_mem h2
    obtain ⟨w3, h5, e3⟩ := List.mem_map.mp m2
    refine ⟨w3, h5, (congrArg Prod.fst e3).trans h3, ?_⟩
    rw [show w3.shape = w2.shape from congrArg Prod.snd e3, ← hg]; exact h4
  unfold State.drop State.takeBack
  simp only [hl]
  cases hw' : l.work with
  | none => exact key [] s rfl rfl rfl
  | some work => exact key [work.job] _ rfl rfl (Schedule.leave_same _ _)

/-- No two workers in the queue have one number. -/
theorem workers_once (steps : List (Step J W)) : (after steps).state.queue.workers.Pairwise (·.id ≠ ·.id) := by
  obtain ⟨_, events, e, hg⟩ := settled steps
  rw [hg.queue, e.1]; exact (Schedule.after_good _).workers.ids

/-- A worker that goes in a step is remembered after it, before all others, with what it had and the time of the step. -/
theorem lost_remembered (steps : List (Step J W)) (step : Step J W) {k : Nat} {m : Member W}
    (h : (after steps).state.members[k]? = some m) (hn : (after (steps ++ [step])).state.members[k]? = none) :
    ∃ w ∈ (after steps).state.queue.workers, w.id = k ∧ ∃ now,
      (after (steps ++ [step])).state.went = ((w.shape, now) :: (after steps).state.went).take maxGone ∧
      ((∃ line began, step = .fail line began now) ∨ ∃ line wake, step = .look line wake true now) := by
  obtain ⟨line, l, hl, rfl, h2⟩ := (worker_stays steps step h).resolve_left fun ⟨_, h1, _⟩ => by rw [hn] at h1; cases h1
  obtain ⟨_, events, e, hg⟩ := settled steps
  obtain ⟨w, hw, hid⟩ := (hg.members l.worker).mp ⟨m, h⟩
  rw [← hg.queue] at hw
  rw [after_step]
  rcases h2 with ⟨began, now, rfl⟩ | ⟨wake, now, rfl, hwork⟩
  · obtain ⟨w', h1, h2, h3⟩ := fail_went hl h began now hw hid
    exact ⟨w', h1, h2, now, (fail_went_eq _ line began now).trans h3, .inl ⟨line, began, rfl⟩⟩
  · obtain ⟨w', h1, h2, h3⟩ := fail_went hl h false now hw hid
    refine ⟨w', h1, h2, now, ?_, .inr ⟨line, wake, rfl⟩⟩
    show ((after steps).state.look line wake true now).2.went = _
    simp only [State.look, hl, hwork, h, if_true]; rw [fail_went_eq]; exact h3

/-- What is remembered of workers that went after a step that does not look whether their time is over: the same, or one more,
which is the worker that went in that step, and then the oldest are forgotten if that is too many. -/
theorem run_gains (s : State J W) (step : Step J W) (h : ∀ now grace, step ≠ .expire now grace) : (step.run s).went = s.went ∨
    ∃ (line : Nat) (l : Line) (now : Nat), s.lines[line]? = some l ∧
      ((∃ began, step = .fail line began now) ∨ ∃ wake, step = .look line wake true now ∧ l.work = none) ∧
      ∃ w ∈ s.queue.workers, w.id = l.worker ∧ (∃ m, s.members[l.worker]? = some m) ∧
        (step.run s).went = ((w.shape, now) :: s.went).take maxGone := by
  cases step with
  | arrive to wanted left =>
    refine .inl ?_
    simp only [Step.run, State.arriveAndHear, State.arrive]; split
    · rfl
    · rw [(start_same _).2]; exact enter_went _ _
  | withdraw id =>
    refine .inl ?_
    simp only [Step.run, State.withdraw]; repeat' split
    · rfl
    · rfl
    · rw [(start_same _).2]; exact (dismiss_kept _ _ _).1
  | join token items =>
    refine .inl ?_
    simp only [Step.run, State.join]; split
    · rfl
    repeat' split
    all_goals try rfl
    rw [(start_same _).2]; rfl
  | look line wake gone now =>
    simp only [Step.run, State.look]; split
    · exact .inl rfl
    rename_i l hl
    split
    · exact .inl rfl
    rename_i hw
    split
    · exact .inl rfl
    split
    · rename_i hg; subst hg
      rw [fail_went_eq]
      exact (fail_gains hl false now).imp_right fun h => ⟨line, l, now, hl, .inr ⟨wake, rfl, hw⟩, h⟩
    split
    · exact .inl rfl
    · split <;> exact .inl rfl
  | finish line performed =>
    refine .inl ?_
    simp only [Step.run, State.finish]; repeat' split
    · rfl
    · rfl
    · rw [(start_same _).2]; exact answer_went _ _ _
  | fail line began now =>
    cases hl : s.lines[line]? with
    | none => exact .inl (by rw [Step.run, fail_went_eq]; simp only [State.drop, hl])
    | some l =>
      rw [Step.run, fail_went_eq]
      exact (fail_gains hl began now).imp_right fun h => ⟨line, l, now, hl, .inl ⟨began, rfl⟩, h⟩
  | expire now grace => exact absurd rfl (h now grace)

/-- A worker that went stays remembered, until its time is over or too many are. -/
theorem stays_remembered (steps : List (Step J W)) (step : Step J W) {g : worker_shape × Nat}
    (h : g ∈ (after steps).state.went) : g ∈ (after (steps ++ [step])).state.went ∨
      (∃ now grace, step = .expire now grace ∧ g.2 + grace ≤ now) ∨ maxGone ≤ (after steps).state.went.length := by
  rw [after_step]
  show g ∈ (step.run (after steps).state).went ∨ _
  by_cases he : ∃ now grace, step = .expire now grace
  · obtain ⟨now, grace, rfl⟩ := he
    by_cases ht : now < g.2 + grace
    · refine .inl ?_
      show g ∈ ((after steps).state.expire now grace).went
      rw [expire_went]; exact List.mem_filter.mpr ⟨h, by simpa using ht⟩
    · exact .inr (.inl ⟨now, grace, rfl, Nat.le_of_not_lt ht⟩)
  · rcases run_gains (after steps).state step (fun now grace e => he ⟨now, grace, e⟩) with e | ⟨_, _, _, _, _, w, _, _, _, e⟩
    · exact .inl (e ▸ h)
    · by_cases hl : maxGone ≤ (after steps).state.went.length
      · exact .inr (.inr hl)
      · refine .inl ?_
        rw [e, List.take_of_length_le (by rw [List.length_cons]; omega)]
        exact .tail _ h

/-! ## Who waits could run -/

theorem next_could (steps : List (Step J W)) (step : Step J W) (r : device_request) :
    (after (steps ++ [step])).state.couldRun r = (step.run (after steps).state).couldRun r := by rw [after_step]; rfl

/-- Only a worker that goes in a step is remembered after it, if it was not before. -/
theorem remembered_went (steps : List (Step J W)) (step : Step J W) {x : worker_shape × Nat}
    (h : x ∈ (after (steps ++ [step])).state.went) :
    x ∈ (after steps).state.went ∨ ∃ (k : Nat) (m : Member W) (w : Schedule.Worker), (after steps).state.members[k]? = some m ∧
      (after (steps ++ [step])).state.members[k]? = none ∧ w ∈ (after steps).state.queue.workers ∧ w.id = k ∧ x.1 = w.shape ∧
      ((∃ line began, step = .fail line began x.2) ∨ ∃ line wake, step = .look line wake true x.2) := by
  have hw : (after (steps ++ [step])).state.went = (step.run (after steps).state).went := by rw [after_step]; rfl
  rw [hw] at h
  by_cases he : ∃ now grace, step = .expire now grace
  · obtain ⟨now, grace, rfl⟩ := he
    have : x ∈ ((after steps).state.expire now grace).went := h
    rw [expire_went] at this; exact .inl (List.mem_filter.mp this).1
  · rcases run_gains (after steps).state step (fun now grace e => he ⟨now, grace, e⟩) with
      e | ⟨line, l, now, hl, hs, w, hw, hid, ⟨m, hm⟩, e⟩
    · exact .inl (e ▸ h)
    · rw [e] at h
      rcases List.mem_cons.mp (List.mem_of_mem_take h) with rfl | h
      · refine .inr ⟨l.worker, m, w, hm, worker_goes steps step hl ?_, hw, hid, rfl, ?_⟩
        · exact hs.imp (fun ⟨b, e⟩ => ⟨b, now, e⟩) fun ⟨wk, e, h⟩ => ⟨wk, now, e, h⟩
        · exact hs.imp (fun ⟨b, e⟩ => ⟨line, b, e⟩) fun ⟨wk, e, _⟩ => ⟨line, wk, e⟩
      · exact .inl h

/-- From one state to the next, what could run still could, and what waits did so before, for the same, or could run. -/
def Ready (s t : State J W) : Prop :=
  (∀ r, s.couldRun r = true → t.couldRun r = true) ∧ ∀ (i : Nat) (j' : Job J), t.jobs[i]? = some j' → j'.number ≠ none →
    t.couldRun j'.request = true ∨ ∃ j : Job J, s.jobs[i]? = some j ∧ j.number ≠ none ∧ j.request = j'.request

theorem Ready.trans {s t u : State J W} (h : Ready s t) (h' : Ready t u) : Ready s u :=
  ⟨fun r hr => h'.1 r (h.1 r hr), fun i j'' hj hn => by
    rcases h'.2 i j'' hj hn with hc | ⟨j', hj', hn', e'⟩
    · exact .inl hc
    · rcases h.2 i j' hj' hn' with hc | ⟨j, hj0, hn0, e⟩
      · exact .inl (h'.1 _ (e' ▸ hc))
      · exact .inr ⟨j, hj0, hn0, e.trans e'⟩⟩

theorem Ready.same {s t : State J W} (hc : ∀ r, t.couldRun r = s.couldRun r)
    (hj : ∀ (i : Nat) (j' : Job J), t.jobs[i]? = some j' → j'.number ≠ none →
      ∃ j : Job J, s.jobs[i]? = some j ∧ j.number ≠ none ∧ j.request = j'.request) : Ready s t :=
  ⟨fun r hr => (hc r).trans hr, fun i j' h hn => .inr (hj i j' h hn)⟩

theorem Ready.eq {s t : State J W} (hq : t.queue = s.queue) (hw : t.went = s.went) (hj : t.jobs = s.jobs) : Ready s t :=
  .same (could_same (by rw [hq]) hw) fun i j' h hn => ⟨j', hj ▸ h, hn, rfl⟩

theorem ready_start (s : State J W) : Ready s s.start := .same (start_could s) fun i j' h hn => by
  rcases start_jobs s i with e | e
  · exact ⟨j', e ▸ h, hn, rfl⟩
  · rw [e] at h; obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.mp h; exact absurd rfl hn

theorem ready_answer (s : State J W) (id : Nat) (p : Execution.Performed) : Ready s (s.answer id p) :=
  .same (answer_kept s id p).1 fun i j' h hn => ⟨j', ((answer_kept s id p).2 i j' h).2, hn, rfl⟩

theorem ready_dismiss (s : State J W) (id : Nat) (p : Execution.Performed) : Ready s (s.dismiss id p) :=
  .same (could_same (dismiss_kept s id p).2 (dismiss_kept s id p).1) fun i j' h hn => by
    rw [dismiss_jobs] at h; split at h
    · cases h
    · exact ⟨j', h, hn, rfl⟩

theorem ready_enter {id : Nat} (hc : ∀ j : Job J, s.jobs[id]? = some j → s.couldRun j.request = true) : Ready s (s.enter id) :=
  ⟨fun r hr => ((enter_kept s id).1 r).trans hr, fun i j' h hn => by
    obtain ⟨j, hj, -, e2, e3 | ⟨rfl, -, -⟩⟩ := (enter_kept s id).2 i j' h
    · exact .inr ⟨j, hj, e3 ▸ hn, e2.symm⟩
    · exact .inl (by rw [(enter_kept s i).1, e2]; exact hc j hj)⟩

/-- A worker's number says what it has: no two that are there have one. -/
theorem Good.one_shape (h : Good s g todo loose) {p q : Nat × worker_shape}
    (hp : p ∈ s.queue.workers.map (fun w => (w.id, w.shape))) (hq : q ∈ s.queue.workers.map (fun w => (w.id, w.shape)))
    (e : p.1 = q.1) : p.2 = q.2 := by
  obtain ⟨i, h1, h2⟩ := h.shapes p hp
  obtain ⟨i', h1', h2'⟩ := h.shapes q hq
  have := same_of_first h.joinedOnce h1 h1' e
  obtain rfl : i = i' := congrArg (fun x => x.2) this
  rw [h2] at h2'; exact congrArg Prod.fst (Except.ok.inj h2')

/-- What could run before a worker is lost could after it, as the worker is remembered: if there is room to remember one more. -/
theorem lose_could {t : State J W}
    (hu : ∀ p ∈ t.queue.workers.map (fun w => (w.id, w.shape)), ∀ q ∈ t.queue.workers.map (fun w => (w.id, w.shape)),
      p.1 = q.1 → p.2 = q.2)
    (hcap : t.went.length < maxGone) (k now : Nat) (r : device_request) (hr : t.couldRun r = true) :
    (t.lose k now).2.couldRun r = true := by
  unfold State.lose
  split
  · exact hr
  rw [could_iff] at hr ⊢
  refine ⟨hr.1, ?_⟩
  obtain ⟨-, hr⟩ := hr
  have left {w : Schedule.Worker} (hw : w ∈ t.queue.workers) (e : w.id ≠ k) : w ∈ (t.queue.lose k).workers :=
    List.mem_filter.mpr ⟨hw, by simpa using e⟩
  dsimp only
  split
  · rename_i w' hf
    have hw' := List.mem_of_find?_eq_some hf
    have hid : w'.id = k := by simpa using List.find?_some hf
    rw [List.take_of_length_le (by rw [List.length_cons]; omega)]
    rcases hr with ⟨w, hw, hc⟩ | ⟨x, hx, hc⟩
    · by_cases e : w.id = k
      · have : w.shape = w'.shape := hu _ (List.mem_map_of_mem hw) _ (List.mem_map_of_mem hw') (e.trans hid.symm)
        exact .inr ⟨_, .head _, this ▸ hc⟩
      · exact .inl ⟨w, left hw e, hc⟩
    · exact .inr ⟨x, .tail _ hx, hc⟩
  · rename_i hf
    rcases hr with ⟨w, hw, hc⟩ | hr
    · have := List.find?_eq_none.mp hf w hw
      exact .inl ⟨w, left hw (by simpa using this), hc⟩
    · exact .inr hr

theorem fail_could (hu : ∀ p ∈ s.queue.workers.map (fun w => (w.id, w.shape)),
      ∀ q ∈ s.queue.workers.map (fun w => (w.id, w.shape)), p.1 = q.1 → p.2 = q.2)
    (hcap : s.went.length < maxGone) (line : Nat) (began : Bool) (now : Nat) (r : device_request) (hr : s.couldRun r = true) :
    (s.drop line began now).couldRun r = true := by
  cases hl : s.lines[line]? with
  | none => simp only [State.drop, hl]; exact hr
  | some l =>
    obtain ⟨t, own, -, hg, hq, e⟩ := fail_parts hl began now
    rw [e, start_could, (reenters_kept _ _).1]
    show (t.lose l.worker now).2.couldRun r = true
    exact lose_could (by rw [hq]; exact hu) (by rw [hg]; exact hcap) _ _ r ((could_same hq hg r).trans hr)

/-- An action for which no line waits is refused where as many lines wait as may. -/
theorem admit_too_many {s : State J W} {wanted : Platform.Wanted} {request : device_request} {names : Platform.Names}
    (hn : s.named wanted.asked.request maxAskedNames = .ok (request, names)) (hc : s.couldRun request = true)
    (hl : ¬ ∃ l ∈ s.queue.lines, l.request = request ∧
      (Affinity.claimOf wanted.said = none ∨ l.claim = Affinity.claimOf wanted.said))
    (hm : maxDifferent ≤ s.queue.lines.length) : s.admit wanted = .error tooManyDifferent := by
  have h1 : ¬ (s.queue.workers.isEmpty && s.went.isEmpty) = true := fun h => by
    obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
    obtain ⟨-, ⟨w, hw, -⟩ | ⟨g, hg, -⟩⟩ := (could_iff s request).mp hc
    · rw [List.isEmpty_iff.mp h1] at hw; cases hw
    · rw [List.isEmpty_iff.mp h2] at hg; cases hg
  have h2 : s.queue.lines.any (joins request (Affinity.claimOf wanted.said)) = false := by
    rw [← Bool.not_eq_true, List.any_eq_true]
    rintro ⟨l, h3, h4⟩
    exact hl ⟨l, h3, by simpa [joins, Option.isNone_iff_eq_none] using h4⟩
  simp only [State.admit, hn]
  rw [if_neg h1, if_neg (by simp [hc]), if_neg (by simp [h2]), if_pos hm]

/-- An action that a worker could run is let in where a line of its request and claim waits, however many lines wait. -/
theorem admit_to_line {wanted : Platform.Wanted} {request : device_request} {names : Platform.Names}
    (hn : s.named wanted.asked.request maxAskedNames = .ok (request, names)) (hc : s.couldRun request = true)
    (hl : ∃ l ∈ s.queue.lines, l.request = request ∧
      (Affinity.claimOf wanted.said = none ∨ l.claim = Affinity.claimOf wanted.said)) :
    s.admit wanted = .ok (request, names) := by
  have some : (s.queue.workers.isEmpty && s.went.isEmpty) = false := by
    obtain ⟨-, ⟨w, hw, -⟩ | ⟨g, hg, -⟩⟩ := (could_iff s request).mp hc
    · cases hq : s.queue.workers with
      | nil => rw [hq] at hw; cases hw
      | cons => rfl
    · cases hq : s.went with
      | nil => rw [hq] at hg; cases hg
      | cons => simp
  have line : (s.queue.lines.any (joins request (Affinity.claimOf wanted.said))) = true := by
    obtain ⟨l, h1, h2, h3⟩ := hl
    refine List.any_eq_true.mpr ⟨l, h1, ?_⟩
    rcases h3 with h3 | h3 <;> simp [joins, h2, h3]
  simp [State.admit, hn, some, hc, line]

theorem admit_runs {wanted : Platform.Wanted} {request : device_request} {names : Platform.Names}
    (h : s.admit wanted = .ok (request, names)) : s.couldRun request = true := by
  unfold State.admit at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  rename_i hc
  have hc := by simpa using hc
  repeat' split at h
  all_goals first
    | cases h; exact hc
    | cases h

theorem admit_hopeless {wanted : Platform.Wanted} {request : device_request} {names : Platform.Names}
    (hn : s.named wanted.asked.request maxAskedNames = .ok (request, names)) (hc : s.couldRun request = false) :
    s.admit wanted = .error noWorkers ∨ s.admit wanted = .error fitsNowhere := by
  simp only [State.admit, hn]
  split
  · exact .inl rfl
  · exact .inr (by simp [hc])

/-- A line that fails leaves what could run so, and has nothing wait that could not: if there is room to remember one more worker. -/
theorem Settled.ready_fail (h : Settled s g) (hcap : s.went.length < maxGone) (line : Nat) (began : Bool) (now : Nat) :
    Ready s (s.fail line began now) := by
  have hs := h
  obtain ⟨_, _, hg⟩ := h
  rw [show s.fail line began now = s.drop line began now by simp only [State.fail, hcap, if_true]]
  cases hl : s.lines[line]? with
  | none => simp only [State.drop, hl]; exact .eq rfl rfl rfl
  | some l =>
    obtain ⟨ids, t, _, e, -, hnum, -, -, hjobs, -⟩ := hs.failing hl began now
    have hc (r : device_request) : (s.drop line began now).couldRun r = t.couldRun r := by
      rw [e, start_could, (reenters_kept ids t).1]
    refine ⟨fun r hr => fail_could (fun p hp q hq => hg.one_shape hp hq) hcap line began now r hr, fun i j'' hj hn => ?_⟩
    rw [e] at hj
    obtain ⟨j', hj', hn', e'⟩ : ∃ j' : Job J, (ids.foldl State.reenter t).jobs[i]? = some j' ∧ j'.number ≠ none ∧
        j'.request = j''.request := by
      rcases start_jobs (ids.foldl State.reenter t) i with e1 | e1
      · exact ⟨j'', e1 ▸ hj, hn, rfl⟩
      · rw [e1] at hj; obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.mp hj; exact absurd rfl hn
    obtain ⟨j, hjt, -, e2, e3 | e3⟩ := (reenters_kept ids t).2 i j' hj'
    · obtain ⟨j0, hj0, -, e4⟩ := hjobs i j hjt
      have hn0 := hnum i
      rw [hjt, hj0] at hn0
      have hn0 : j.number = j0.number := Option.some.inj hn0
      exact .inr ⟨j0, hj0, by rw [← hn0, ← e3]; exact hn', e4.symm.trans (e2.symm.trans e')⟩
    · exact .inl (by rw [hc, ← e', e2]; exact e3)

/-- A step that does not look whether the time is over for workers that went leaves what could run so, and has nothing wait that
could not: unless a line fails in it. -/
theorem Settled.ready (h : Settled s g) (step : Step J W) (he : ∀ now grace, step ≠ .expire now grace) :
    Ready s (step.run s) ∨ ∃ line began now, step.run s = s.fail line began now := by
  cases step with
  | arrive to wanted left =>
    refine .inl ?_
    simp only [Step.run, State.arriveAndHear, State.arrive]; split
    · exact .eq rfl rfl rfl
    · rename_i request names hr
      refine .trans (.trans (t := { s with
        names, nextJob := s.nextJob + 1, jobs := s.jobs.insert s.nextJob { to, wanted, request, unwanted := left } })
        ?_ (ready_enter ?_)) (ready_start _)
      · refine .same (fun _ => rfl) fun i j' h hn => ?_
        simp only [Std.TreeMap.getElem?_insert, Std.LawfulEqCmp.compare_eq_iff_eq] at h
        split at h
        · obtain rfl := Option.some.inj h; exact absurd rfl hn
        · exact ⟨j', h, hn, rfl⟩
      · intro j hj
        simp only [Std.TreeMap.getElem?_insert_self, Option.some.injEq] at hj
        subst hj; exact admit_runs (s := s) hr
  | withdraw id =>
    refine .inl ?_
    simp only [Step.run, State.withdraw]; repeat' split
    · exact .eq rfl rfl rfl
    · refine .same (fun _ => rfl) fun i j' h hn => ?_
      simp only [Std.TreeMap.getElem?_modify, Std.LawfulEqCmp.compare_eq_iff_eq] at h
      split at h
      · rename_i e; subst e
        obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h
        exact ⟨x, hx, hn, rfl⟩
      · exact ⟨j', h, hn, rfl⟩
    · exact .trans (ready_dismiss _ _ _) (ready_start _)
  | join token items =>
    refine .inl ?_
    simp only [Step.run, State.join]; split
    · exact .eq rfl rfl rfl
    repeat' split
    all_goals try exact .eq rfl rfl rfl
    refine .trans ?_ (ready_start _)
    refine ⟨fun r hr => ?_, fun i j' h hn => .inr ⟨j', h, hn, rfl⟩⟩
    rw [could_iff] at hr ⊢
    obtain ⟨hv, ⟨w, hw, hc⟩ | hg⟩ := hr
    · exact ⟨hv, .inl ⟨w, List.mem_append_left _ hw, hc⟩⟩
    · exact ⟨hv, .inr hg⟩
  | look line wake gone now =>
    simp only [Step.run, State.look]; repeat' split
    all_goals first
      | exact .inl (.eq rfl rfl rfl)
      | exact .inr ⟨_, _, _, rfl⟩
  | finish line performed =>
    refine .inl ?_
    simp only [Step.run, State.finish]; split
    · exact .eq rfl rfl rfl
    rename_i l hl
    split
    · exact .eq rfl rfl rfl
    · rename_i work hw
      refine .trans (.trans (t := { s with
        queue := s.queue.leave work.start.action, lines := s.lines.insert line { l with work := none } })
        ?_ (ready_answer _ _ _)) (ready_start _)
      exact .same (could_same (Schedule.leave_same _ _) rfl) fun i j' h hn => ⟨j', h, hn, rfl⟩
  | fail line began now => exact .inr ⟨line, began, now, rfl⟩
  | expire now grace => exact absurd rfl (he now grace)

/-- Once what waits in vain gave up, each action that waits could run. -/
theorem giveUp_runnable {t : State J W} {g : Past J} (hg : Good t g [] []) (i : Nat) (j : Job J)
    (hj : t.giveUp.start.jobs[i]? = some j) (hn : j.number ≠ none) :
    t.giveUp.start.couldRun j.request = true := by
  rw [giveUp_could]
  have h1 := start_jobs t.giveUp i
  have h2 := giveUp_jobs hg i
  rw [hj] at h1
  refine Classical.byContradiction fun hc => ?_
  have hc : t.couldRun j.request = false := by simpa using hc
  split at h2
  · rw [h2] at h1; rcases h1 with h1 | h1 <;> cases h1
  · rename_i hs
    rw [h2] at h1
    rcases h1 with h1 | h1
    · exact hs ⟨j, h1.symm, hn, hc⟩
    · obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.mp h1.symm; exact hn rfl

/-- After any steps, each action that waits could run on a worker that is there or is remembered. -/
theorem runnable (steps : List (Step J W)) :
    ∀ (i : Nat) (j : Job J), (after steps).state.jobs[i]? = some j → j.number ≠ none →
      (after steps).state.couldRun j.request = true := by
  have one (pre : List (Step J W)) (st : Step J W)
      (hr : ∀ (i : Nat) (j : Job J), (after pre).state.jobs[i]? = some j → j.number ≠ none →
        (after pre).state.couldRun j.request = true) :
      ∀ (i : Nat) (j : Job J), (after (pre ++ [st])).state.jobs[i]? = some j → j.number ≠ none →
        (after (pre ++ [st])).state.couldRun j.request = true := by
    by_cases he : ∃ now grace, st = .expire now grace
    · obtain ⟨now, grace, rfl⟩ := he; exact (expired pre now grace).2.2.1
    have he' : ∀ now grace, st ≠ .expire now grace := fun now grace e => he ⟨now, grace, e⟩
    obtain ⟨_, hs⟩ := settled pre
    intro i j hj hn
    have hj' : (st.run (after pre).state).jobs[i]? = some j := by rw [after_step] at hj; exact hj
    rw [next_could]
    have ready (rd : Ready (after pre).state (st.run (after pre).state)) :
        (st.run (after pre).state).couldRun j.request = true := by
      rcases rd.2 i j hj' hn with hc | ⟨j0, hj0, hn0, e⟩
      · exact hc
      · exact rd.1 _ (e ▸ hr i j0 hj0 hn0)
    rcases hs.ready st he' with rd | ⟨line, began, now, e⟩
    · exact ready rd
    · by_cases hcap : (after pre).state.went.length < maxGone
      · exact ready (e ▸ hs.ready_fail hcap line began now)
      · rw [e] at hj' ⊢
        rw [show (after pre).state.fail line began now = ((after pre).state.drop line began now).giveUp.start by
          simp only [State.fail, hcap, if_false]] at hj' ⊢
        obtain ⟨_, hd⟩ := hs.dropped line began now
        exact giveUp_runnable hd i j hj' hn
  have all : ∀ (more pre : List (Step J W)),
      (∀ (i : Nat) (j : Job J), (after pre).state.jobs[i]? = some j → j.number ≠ none →
        (after pre).state.couldRun j.request = true) →
      ∀ (i : Nat) (j : Job J), (after (pre ++ more)).state.jobs[i]? = some j → j.number ≠ none →
        (after (pre ++ more)).state.couldRun j.request = true := by
    intro more; induction more with
    | nil => intro pre hp; rw [List.append_nil]; exact hp
    | cons st more ih =>
      intro pre hp
      rw [show pre ++ st :: more = (pre ++ [st]) ++ more by simp]
      exact ih _ (one pre st hp)
  exact all steps [] fun i j hj => by simp [after] at hj

/-- An action that is let in is not answered in that step, unless whoever asked had left. -/
theorem admitted_stays (steps : List (Step J W)) (to : J) {wanted : Platform.Wanted} {request : device_request}
    {names : Platform.Names} (h : (after steps).state.admit wanted = .ok (request, names)) :
    ∃ job : Job J, (after (steps ++ [.arrive to wanted false])).state.jobs[(after steps).state.nextJob]? = some job ∧
      job.to = to ∧ job.wanted = wanted := by
  have ha := arrive_gives steps to wanted false
  rw [arrive_number] at ha
  have hin : ((after steps).state.nextJob, to, wanted) ∈ (after (steps ++ [.arrive to wanted false])).arrived := by
    rw [ha]; exact .head _
  rcases none_lost (steps ++ [.arrive to wanted false]) _ hin with ⟨p, hp⟩ | ⟨job, hj, h1, h2, -⟩
  · exfalso
    obtain ⟨_, _, _, hg⟩ := settled steps
    have ho : (after steps).state.out = [] := let ⟨_, h⟩ := after_good steps; h.out
    have new (hlt : (after steps).state.nextJob < (after steps).state.nextJob) : False := Nat.lt_irrefl _ hlt
    rcases why_answered steps (.arrive to wanted false) _ hp with hold | ⟨-, hl⟩ | ⟨-, hf⟩ | ⟨hw, -⟩
    · refine new ((hg.known _).mpr (.inr ?_))
      have : (after steps).state.answers = [] := by simp [State.answers, ho]
      rw [this, List.nil_append]
      exact List.mem_map.mpr ⟨_, hold, rfl⟩
    · have : (after (steps ++ [.arrive to wanted false])).left = (after steps).left := by rw [after_step]; rfl
      rw [this] at hl
      exact new (hg.left _ hl).1
    · have : (after (steps ++ [.arrive to wanted false])).failed = (after steps).failed := by rw [after_step]; rfl
      rw [this] at hf
      have hpos : 0 < (after steps).failed.count (after steps).state.nextJob := by rw [hf]; decide
      exact new (hg.failedBefore _ (List.count_pos_iff.mp hpos))
    · rw [h] at hw; cases hw
  · exact ⟨job, hj, h1, h2⟩

/-- An action is there after the step in which it came just if it has no answer then. -/
theorem arrived_is_there_or_answered (steps : List (Step J W)) (to : J) (wanted : Platform.Wanted) (left : Bool) :
    let r := (after steps).state.arrive to wanted left
    r.2.has r.1 = true ↔ ∀ a ∈ (after (steps ++ [.arrive to wanted left])).answers, a.1 ≠ r.1 := by
  intro r
  obtain ⟨events, hg⟩ := good (steps ++ [.arrive to wanted left])
  obtain ⟨_, h⟩ := after_good (steps ++ [.arrive to wanted left])
  have h0 : (after (steps ++ [.arrive to wanted left])).state.answers = [] := by simp [State.answers, h.out]
  have hj : (after (steps ++ [.arrive to wanted left])).state.jobs = r.2.jobs := by rw [after_step]; rfl
  have hin : (r.1, to, wanted) ∈ (after (steps ++ [.arrive to wanted left])).arrived := by
    rw [arrive_gives]; exact .head _
  have hn : r.1 < (after (steps ++ [.arrive to wanted left])).state.nextJob := hg.arrivedBefore _ hin
  have hhas : r.2.has r.1 = true ↔ ∃ j : Job J, (after (steps ++ [.arrive to wanted left])).state.jobs[r.1]? = some j := by
    rw [hj, State.has, Std.TreeMap.contains_eq_isSome_getElem?, Option.isSome_iff_exists]
  rw [hhas]
  constructor
  · rintro ⟨j, hj'⟩ a ha e
    refine (hg.still _ _ hj').1 ?_
    rw [h0, List.nil_append]
    exact List.mem_map.mpr ⟨a, ha, e⟩
  · intro hno
    rcases (hg.known r.1).mp hn with hj' | hm
    · exact hj'
    · rw [h0, List.nil_append] at hm
      obtain ⟨a, ha, e⟩ := List.mem_map.mp hm
      exact absurd e (hno a ha)

/-- So whoever asked hears that it waits just then. -/
theorem arrived_hears (steps : List (Step J W)) (to : J) (wanted : Platform.Wanted) (left : Bool) :
    let r := (after steps).state.arrive to wanted left
    Progress.onArrival (r.2.has r.1) = some .queued ↔
      ∀ a ∈ (after (steps ++ [.arrive to wanted left])).answers, a.1 ≠ r.1 := by
  intro r
  refine Iff.trans ?_ (arrived_is_there_or_answered steps to wanted left)
  cases r.2.has r.1 <;> simp [Progress.onArrival]

/-- An action that is refused when it comes does not wait, and is told why. -/
theorem refused_stays_out (steps : List (Step J W)) (to : J) (wanted : Platform.Wanted) (left : Bool)
    {refusal : Execution.Performed} (h : (after steps).state.admit wanted = .error refusal) :
    (after (steps ++ [.arrive to wanted left])).state.jobs[(after steps).state.nextJob]? = none ∧
    (after (steps ++ [.arrive to wanted left])).answers =
      ((after steps).state.nextJob, to, refusal) :: (after steps).answers := by
  obtain ⟨_, _, _, hg⟩ := settled steps
  have ho : (after steps).state.out = [] := let ⟨_, h⟩ := after_good steps; h.out
  have hs : ((after steps).state.arrive to wanted left).2 = { (after steps).state with
      nextJob := (after steps).state.nextJob + 1
      out := .answer (after steps).state.nextJob to refusal :: (after steps).state.out } := by
    simp only [State.arrive, h]
  rw [after_step]
  constructor
  · show ((after steps).state.arrive to wanted left).2.jobs[(after steps).state.nextJob]? = none
    rw [hs]
    cases hx : (after steps).state.jobs[(after steps).state.nextJob]? with
    | none => rfl
    | some j => exact absurd ((hg.known _).mpr (.inl ⟨j, hx⟩)) (Nat.lt_irrefl _)
  · simp [World.next, State.flush, Step.run, State.arriveAndHear, hs, ho, Effect.answered]

/-- Which names each part of an action is told. -/
theorem device_list (names : Array String) (start : Start) : ∃ parts : List (List Nat),
    State.view.deviceList names start =
      ";".intercalate (parts.map fun devices => " ".intercalate (devices.map (names[·]!))) ∧
    parts.length = start.request.n_parts.toNat ∧
    ∀ (p : Nat) (devices : List Nat), parts[p]? = some devices → devices.Pairwise (· < ·) ∧
      ∀ d, d ∈ devices ↔ d < names.size ∧ start.gets[d]!.toNat = p + 1 := by
  refine ⟨(List.range start.request.n_parts.toNat).map fun part =>
    (List.range names.size).filter fun d => start.gets[d]! == (part + 1).toUInt32, ?_, by simp, fun p ds hp => ?_⟩
  · unfold State.view.deviceList
    rw [List.map_map]
    refine congrArg _ (List.map_congr_left fun part _ => congrArg _ ?_)
    have : ∀ l : List Nat, (∀ d ∈ l, d < names.size) →
        l.filterMap (fun d => if start.gets[d]! == (part + 1).toUInt32 then names[d]? else none) =
        (l.filter fun d => start.gets[d]! == (part + 1).toUInt32).map (names[·]!) := by
      intro l; induction l with
      | nil => exact fun _ => rfl
      | cons d l ih =>
        intro h
        have hd := h d (.head _)
        rw [List.filterMap_cons, List.filter_cons, ih fun d hd => h d (.tail _ hd)]
        split
        · rename_i hc; split at hc
          · simp [hd] at hc
          · rename_i hne; rw [if_neg hne]
        · rename_i x hc; split at hc
          · rename_i he
            rw [if_pos he, List.map_cons]
            simp only [hd, getElem?_pos, Option.some.injEq] at hc
            simp [hd, hc]
          · cases hc
    exact this _ fun d hd => List.mem_range.mp hd
  · obtain ⟨hlt, rfl⟩ : p < start.request.n_parts.toNat ∧
        ((List.range names.size).filter fun d => start.gets[d]! == (p + 1).toUInt32) = ds := by
      rw [List.getElem?_map, Option.map_eq_some_iff] at hp
      obtain ⟨a, ha, h⟩ := hp
      obtain ⟨h1, h2⟩ := List.getElem?_eq_some_iff.mp ha
      rw [List.getElem_range] at h2; subst h2
      exact ⟨by simpa using h1, h⟩
    refine ⟨List.pairwise_lt_range.filter _, fun d => ?_⟩
    have : (p + 1).toUInt32.toNat = p + 1 := by
      have := start.request.n_parts.toNat_lt
      simp only [Nat.toUInt32, UInt32.toNat_ofNat']; omega
    rw [List.mem_filter, List.mem_range, beq_iff_eq, ← UInt32.toNat_inj, this]

/-! ## What a client is told -/

theorem cut_short (line : String) : (cut line).length ≤ maxShown + 3 := by
  unfold cut
  split
  · omega
  · have : "...".length = 3 := by decide
    rw [String.length_append, String.length_ofList, List.length_take, this]
    omega

theorem whose_short (lines : List String) : (whose lines).length ≤ 232 := by
  unfold whose
  split
  · decide
  · have := cut_short (listed lines)
    have h : "with the platform properties ".length = 29 := by decide
    simp only [toString, String.length_append, h]; unfold maxShown at this
    omega

theorem noWorkersFor_short (lines : List String) : (noWorkersFor lines).length ≤ maxWords := by
  unfold noWorkersFor maxWords
  have := whose_short lines
  have h1 : "no worker ".length = 10 := by decide
  have h2 : " is there that could run this: start one ".length = 41 := by decide
  have h3 : " that has the devices that the action asks for, and a --node if it asks for nodes, or change the exec_properties of \
    the action".length = 126 := by rfl
  have h4 : "without --platform".length = 18 := by decide
  have h5 : "with these in --platform".length = 24 := by decide
  simp only [toString, String.length_append, h1, h2, h3]
  split <;> simp only [h4, h5] <;> omega

theorem fitsNowhereFor_short (lines : List String) : (fitsNowhereFor lines).length ≤ maxWords := by
  unfold fitsNowhereFor maxWords
  have := whose_short lines
  have h1 : "no worker ".length = 10 := by decide
  have h2 : " has the devices that this asks for, even with nothing else to do: ask for fewer in its exec_properties, or start a \
    worker with more in --devices".length = 145 := by rfl
  simp only [toString, String.length_append, h1, h2]
  omega

theorem worded_words (lines : List String) (p : Execution.Performed) :
    worded lines p = { p with executed := { p.executed with message := (worded lines p).executed.message } } := by
  unfold worded; repeat' split
  all_goals rfl

theorem worded_same (lines : List String) (p : Execution.Performed) (h1 : isRefusal noWorkers p = false)
    (h2 : isRefusal workersWent p = false) (h3 : isRefusal fitsNowhere p = false) : worded lines p = p := by
  simp [worded, h1, h2, h3]

theorem atTime_refusal (now started grace : Nat) : atTime now started grace noWorkers = noWorkersAt now started grace := by
  simp [atTime, isRefusal]

theorem atTime_same (now started grace : Nat) (p : Execution.Performed) (h : isRefusal noWorkers p = false) :
    atTime now started grace p = p := by
  simp [atTime, h]

/-- Each line is in the lines as one. -/
theorem listed_has (lines : List String) : ∀ line ∈ lines, ∃ a b, listed lines = a ++ line ++ b := by
  induction lines with
  | nil => intro _ h; cases h
  | cons x rest ih =>
    intro line h
    cases rest with
    | nil => simp at h; subst h; exact ⟨"", "", by simp [listed]⟩
    | cons y rest =>
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨"", ", " ++ listed (y :: rest), by simp [listed, String.append_assoc]⟩
      · obtain ⟨a, b, e⟩ := ih line h
        exact ⟨x ++ ", " ++ a, b, by simp [listed, e, String.append_assoc]⟩

/-- What is in `whose` is in both of the words. -/
theorem whose_in_words (lines : List String) (part a b : String) (h : whose lines = a ++ part ++ b) :
    (∃ a b, noWorkersFor lines = a ++ part ++ b) ∧ ∃ a b, fitsNowhereFor lines = a ++ part ++ b := by
  constructor
  · exact ⟨"no worker " ++ a, b ++ (" is there that could run this: start one " ++
      (if lines.isEmpty then "without --platform" else "with these in --platform") ++ " that has the devices that the action asks \
      for, and a --node if it asks for nodes, or change the exec_properties of the action"), by
        simp only [noWorkersFor, toString, h, String.append_assoc]⟩
  · exact ⟨"no worker " ++ a, b ++ " has the devices that this asks for, even with nothing else to do: ask for fewer in its \
      exec_properties, or start a worker with more in --devices", by
        simp only [fitsNowhereFor, toString, h, String.append_assoc]⟩

/-- What is in the lines as one, after they are cut, is in both of the words, if there are any lines. -/
theorem cut_in_words (lines : List String) (part a b : String) (some : lines ≠ []) (h : cut (listed lines) = a ++ part ++ b) :
    (∃ a b, noWorkersFor lines = a ++ part ++ b) ∧ ∃ a b, fitsNowhereFor lines = a ++ part ++ b := by
  refine whose_in_words lines part ("with the platform properties " ++ a) b ?_
  have : lines.isEmpty = false := by cases lines <;> simp_all
  simp only [whose, this, toString, h, String.append_assoc]; rfl

theorem words_have_lines (lines : List String) (fits : (listed lines).length ≤ maxShown) (line : String) (h : line ∈ lines) :
    (∃ a b, noWorkersFor lines = a ++ line ++ b) ∧ ∃ a b, fitsNowhereFor lines = a ++ line ++ b := by
  obtain ⟨a, b, e⟩ := listed_has lines line h
  exact cut_in_words lines line a b (List.ne_nil_of_mem h) (by simpa [cut, fits] using e)

/-- Each property is in both of the words, as `Platform.linesOf` writes it, if the lines fit. -/
theorem words_have_properties (properties : Array (String × String))
    (fits : (listed (Platform.linesOf properties)).length ≤ maxShown) (p : String × String) (one : p ∈ properties) :
    (∃ a b, noWorkersFor (Platform.linesOf properties) = a ++ (p.1.quote ++ "=" ++ p.2.quote) ++ b) ∧
      ∃ a b, fitsNowhereFor (Platform.linesOf properties) = a ++ (p.1.quote ++ "=" ++ p.2.quote) ++ b :=
  words_have_lines _ fits _ (by unfold Platform.linesOf; exact List.mem_map.mpr ⟨p, Array.mem_toList_iff.mpr one, rfl⟩)

theorem words_without_properties :
    (∃ a b, noWorkersFor [] = a ++ "without platform properties" ++ b) ∧
      ∃ a b, fitsNowhereFor [] = a ++ "without platform properties" ++ b :=
  whose_in_words [] _ "" "" (by simp [whose])

end Pool.Steps
