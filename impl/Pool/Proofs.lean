module

public import impl.Pool.History
public import impl.Schedule.Proofs
public import Std.Data.TreeMap.Lemmas
import all impl.Schedule
import all impl.Schedule.History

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
        | arrive r =>
          have : (((after b).next (.arrive r)).queue).nextWorker = (after b).queue.nextWorker := by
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

theorem here_arrive (h : History) (r : device_request) (k : Nat) : (h.next (.arrive r)).here k ↔ h.here k := by
  have : (h.queue.arrive r).workers = h.queue.workers := by simp only [Queue.arrive]; split <;> rfl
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

theorem waits_arrive (events : List Event) (r : device_request) (n : Nat) :
    (∃ q, ((after events).next (.arrive r)).waits n q) ↔
      (∃ q, (after events).waits n q) ∨ n = (after events).queue.nextAction := by
  have h2 := waits_iff (events ++ [.arrive r]) n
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
    have := arrived_before events _ h
    refine ⟨⟨⟨q, h⟩, h1, fun hm => h3 (by split <;> simp [hm])⟩, ?_⟩
    rintro rfl
    exact h3 (by simp [show n < _ from this])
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

variable {J W : Type}

/-! ## What is so between the parts of steps -/

/-- What came of the steps so far, and of the queue. -/
structure Past (J : Type) where
  h : History := {}
  /-- The jobs that were answered before this step. -/
  before : List Nat := []
  arrived : List (Nat × J × Platform.Wanted) := []
  failed : List Nat := []
  left : List Nat := []
  joined : List (Nat × List Platform.Item) := []

/-- The jobs that a step has answered so far. -/
def State.answers (s : State J W) : List Nat := (s.out.filterMap Effect.answered).map (·.1)

/-- What is so while a step is taken. `todo` has what starts and is not given to its worker yet, and `loose` the jobs
that are nowhere. After a step there are none of either. -/
structure Good (s : State J W) (g : Past J) (todo : List Start) (loose : List Nat) : Prop where
  past : ∃ events, g.h = Schedule.after events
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
    members := fun k => (h.members k).trans (hh k).symm }

theorem Good.start_running (h : Good s g todo loose) {r : Start} (hr : r ∈ g.h.running) :
    ∃ m, s.members[r.worker.id]? = some m := by
  obtain ⟨events, e⟩ := h.past
  exact (h.members _).mpr (e ▸ Schedule.running_here events r (e ▸ hr))

theorem Good.start_started (h : Good s g todo loose) {r : Start} (hr : r ∈ g.h.running) : r ∈ g.h.starts := by
  obtain ⟨events, e⟩ := h.past
  exact e ▸ Schedule.ran events r (e ▸ hr)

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
      (h5 : s'.nextLine = s.nextLine) (h6 : s'.out.filterMap Effect.answered = s.out.filterMap Effect.answered)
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
      past := h.past, queue := h3 ▸ h.queue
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
      failedBefore := h4 ▸ h.failedBefore, arrivedBefore := h4 ▸ h.arrivedBefore, arrivedOnce := h.arrivedOnce }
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
    refine key _ .inbox rfl rfl rfl rfl rfl rfl (by grind) ?_ (fun _ _ => .inr rfl) (fun k x hx => ?_) oldl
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
    refine key _ (.line line) rfl rfl rfl rfl rfl rfl (by grind) ?_ (fun k w => .inl ?_) (fun k x hx => ?_) ?_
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

/-- The same, but for the queue's history, which goes on. -/
def Grows (s : State J W) (g : Past J) (loose : List Nat) : Prop := ∃ h, Good s { g with h } [] loose

/-- All start that can. The queue's history then ends with that. -/
theorem Good.start (h : Good s g [] loose) :
    ∃ events, Good s.start { g with h := Schedule.after (events ++ [.start]) } [] loose := by
  obtain ⟨events, e⟩ := h.past
  have := h.begin.gives
  rw [e, ← Schedule.after_next] at this
  exact ⟨events, this⟩

/-- A job that is nowhere is answered. -/
theorem Good.answer {id : Nat} (h : Good s g [] (id :: loose)) (p : Execution.Performed) :
    Good (s.answer id p) g [] loose := by
  obtain ⟨⟨j, hj, hjn⟩, hno⟩ := h.nowhere id (.head _)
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
    looseOnce := l2 }

/-- Nor does it matter to an answer what else the state says of the job. -/
theorem Good.answer_same {id : Nat} {j j' : Job J} (h : Good { s with jobs := s.jobs.insert id j } g [] (id :: loose))
    (hj : s.jobs[id]? = some j') (hto : j.to = j'.to) (p : Execution.Performed) : Good (s.answer id p) g [] loose := by
  have := h.answer p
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
    nowhere := fun i => he i ▸ this.nowhere i }

/-- A job that is nowhere waits. -/
theorem Good.arrive {id : Nat} (h : Good s g [] (id :: loose)) (request : device_request) (names : Platform.Names)
    (hw : ∀ j, s.jobs[id]? = some j → j.unwanted = false ∧ j.lost < MAX_LOST_WORKERS.toNat) :
    Good { s with
      names, queue := s.queue.arrive request, waiting := s.waiting.insert s.queue.nextAction id
      jobs := s.jobs.modify id ({ · with number := some s.queue.nextAction }) }
      { g with h := g.h.next (.arrive request) } [] loose := by
  obtain ⟨⟨j, hj, hjn⟩, hno⟩ := h.nowhere id (.head _)
  obtain ⟨hw1, hw2⟩ := hw j hj
  obtain ⟨l1, l2⟩ := List.nodup_cons.mp h.looseOnce
  obtain ⟨events, e⟩ := h.past
  have hq := h.queue
  have hwa := Schedule.waits_arrive events request
  rw [← e, ← hq] at hwa
  have hh (k) := Schedule.here_arrive g.h request k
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
    past := ⟨events ++ [.arrive request], by rw [Schedule.after_next, e]⟩
    queue := by simp only [History.next, hq]
    known := fun i => by
      have a := h.known i
      have ha : State.answers { s with
        names, queue := s.queue.arrive request, waiting := s.waiting.insert s.queue.nextAction id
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
      have a := h.waits n i; have b := hnew n i
      have c := h.waits s.queue.nextAction i
      simp only [hjob]; grind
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
      have : (g.h.queue.arrive request).nextWorker = g.h.queue.nextWorker := by
        simp only [Schedule.Queue.arrive]; split <;> rfl
      exact this ▸ h.joinedBefore p hp }

theorem Good.enter {id : Nat} (h : Good s g [] (id :: loose)) (always : Bool) : Grows (s.enter always id) g loose := by
  obtain ⟨⟨j, hj, hjn⟩, hno⟩ := h.nowhere id (.head _)
  unfold State.enter
  simp only [hj]
  repeat' split
  all_goals first
    | exact ⟨_, h.answer _⟩
    | refine ⟨_, h.arrive _ _ fun x hx => ?_⟩
      rw [hj] at hx
      obtain rfl := Option.some.inj hx
      exact ⟨by simpa using ‹¬ j.unwanted = true›, Nat.lt_of_not_le ‹_›⟩

theorem Good.enters {always : Bool} : ∀ {ids : List Nat} {s : State J W} {g : Past J}, Good s g [] (ids ++ loose) →
    Grows (ids.foldl (State.enter always) s) g loose
  | [], _, _, h => ⟨_, h⟩
  | _ :: _, _, _, h => by
    obtain ⟨_, h⟩ := h.enter always
    exact h.enters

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
    lines := fun n x hx => by have := h.lines n; grind
    lineNames := fun n x hx => by have := h.lineNames n; have := h.lineNames _ _ hl; grind }, j, hj, h.fewer _ j hj hnl⟩

/-- A worker is lost, and what was in its inbox is nowhere. -/
theorem Good.lose (h : Good s g [] loose) (worker : Nat) :
    Grows (s.lose worker).2 g ((s.lose worker).1 ++ loose) ∧ (s.lose worker).2.members[worker]? = none ∧
      (s.lose worker).2.lines = s.lines ∧ (s.lose worker).2.jobs = s.jobs := by
  unfold State.lose
  split
  · rename_i hm; exact ⟨⟨_, h⟩, hm, rfl, rfl⟩
  rename_i member hm
  refine ⟨⟨g.h.next (.lose worker), ?_⟩, by simp, rfl, rfl⟩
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
  exact { h with
    past := ⟨events ++ [.lose worker], by rw [Schedule.after_next, e]⟩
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
    memberNames := fun k m hm => h.memberNames k m (by grind) }

/-- A line without an action goes, if its worker is lost. -/
theorem Good.erase (h : Good s g todo loose) {line : Nat} {l : Line} (hl : s.lines[line]? = some l) (hw : l.work = none)
    (hm : s.members[l.worker]? = none) : Good { s with lines := s.lines.erase line } g todo loose := by
  have has (k p w) : State.Has { s with lines := s.lines.erase line } k p w ↔ s.Has k p w := by
    cases p <;> simp only [State.Has] <;> grind
  have has : State.Has { s with lines := s.lines.erase line } = s.Has := by funext k p w; exact propext (has k p w)
  exact { h with
    works := has ▸ h.works, apart := has ▸ h.apart, placed := has ▸ h.placed, nowhere := has ▸ h.nowhere
    started := has ▸ h.started, running := has ▸ h.running, taken := has ▸ h.taken, todoRuns := has ▸ h.todoRuns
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
theorem Good.join (h : Good s g [] loose) (names : Platform.Names) (shape : worker_shape) (token : ByteArray)
    (items : List Platform.Item) :
    Good { s with
      names, queue := s.queue.join shape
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
      names, queue := s.queue.join shape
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
      · exact Nat.lt_succ_of_lt (h.joinedBefore p hp) }

/-- An action comes, and is nowhere. -/
theorem Good.newJob (h : Good s g todo loose) (to : J) (wanted : Platform.Wanted) (left : Bool) :
    Good { s with nextJob := s.nextJob + 1, jobs := s.jobs.insert s.nextJob { to, wanted, unwanted := left } }
      { g with arrived := (s.nextJob, to, wanted) :: g.arrived, left := if left then s.nextJob :: g.left else g.left }
      todo (s.nextJob :: loose) := by
  have hold (i : Nat) (x : Job J) (hx : s.jobs[i]? = some x) : i < s.nextJob := (h.known i).mpr (.inl ⟨x, hx⟩)
  have hjob (i : Nat) (x : Job J) :
      (s.jobs.insert s.nextJob ({ to, wanted, unwanted := left } : Job J))[i]? = some x ↔
      (i ≠ s.nextJob ∧ s.jobs[i]? = some x) ∨ i = s.nextJob ∧ x = { to, wanted, unwanted := left } := by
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
    arrivedOnce := List.pairwise_cons.mpr ⟨fun p hp => (Nat.ne_of_lt (h.arrivedBefore p hp)).symm, h.arrivedOnce⟩ }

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
      ⟨(keep (P := fun x => x.number = none) (fun _ => Iff.rfl) _).mpr (h.nowhere i hi).1, (h.nowhere i hi).2⟩ }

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
    few := fun i => by
      rw [hc i]
      have := h.few i
      split
      · rename_i e; subst e
        have := (h.still _ j hj).2.2
        split <;> omega
      · exact this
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
      · exact h.failedBefore i hi }

/-- A job that waits is answered, and waits no more. -/
theorem Good.withdraw (h : Good s g [] loose) {id number : Nat} {j : Job J} (hj : s.jobs[id]? = some j)
    (hn : j.number = some number) (p : Execution.Performed) :
    Good (({ s with queue := s.queue.leave number, waiting := s.waiting.erase number } : State J W).answer id p)
      { g with h := g.h.next (.leave number) } [] loose := by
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
  have hjob (i : Nat) (x : Job J) : (s.jobs.insert id { j with number := none })[i]? = some x ↔
      (i ≠ id ∧ s.jobs[i]? = some x) ∨ i = id ∧ x = { j with number := none } := by
    simp only [Std.TreeMap.getElem?_insert, Std.LawfulEqCmp.compare_eq_iff_eq]
    by_cases hk : id = i
    · simp [hk, eq_comm]
    · simp [hk, Ne.symm hk]
  have mid : Good { s with
      queue := s.queue.leave number, waiting := s.waiting.erase number, jobs := s.jobs.insert id { j with number := none } }
      { g with h := g.h.next (.leave number) } [] (id :: loose) := { h with
    past := ⟨events ++ [.leave number], by rw [Schedule.after_next, e]⟩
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
    left := fun i hi => ⟨(h.left i hi).1, fun x hx => by
      rcases (hjob i x).mp hx with ⟨-, hx⟩ | ⟨rfl, rfl⟩
      · exact (h.left i hi).2 x hx
      · exact (h.left i hi).2 j hj⟩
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
    members := fun k => (h.members k).trans (hh k).symm }
  exact Good.answer_same
    (s := { s with queue := s.queue.leave number, waiting := s.waiting.erase number }) mid hj rfl p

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
      · exact h.lineNames _ l hl }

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
      · exact h.memberNames _ member hm }

/-! ## Steps -/

/-- What is so after a step: the queue's history ends with a start. -/
def Settled (s : State J W) (g : Past J) : Prop :=
  ∃ events, g.h = Schedule.after (events ++ [.start]) ∧ Good s g [] []

/-- What is so of a state that a step makes, but for the queue's history. -/
def Steady (s : State J W) (g : Past J) : Prop := ∃ h, Settled s { g with h }

theorem Good.settle (h : Good s g [] []) : Steady s.start g :=
  let ⟨events, h⟩ := h.start; ⟨_, events, rfl, h⟩

theorem Settled.steady (h : Settled s g) : Steady s g := ⟨g.h, h⟩

theorem Settled.arrive (h : Settled s g) (to : J) (wanted : Platform.Wanted) (left : Bool) :
    Steady (s.arrive to wanted left).2 { g with
      arrived := (s.nextJob, to, wanted) :: g.arrived, left := if left then s.nextJob :: g.left else g.left } := by
  obtain ⟨_, -, h⟩ := h
  obtain ⟨_, h⟩ := (h.newJob to wanted left).enter false
  exact h.settle

theorem Good.leaves (h : Good s g todo loose) {id : Nat} (hj : s.jobs[id]? = none) :
    Good s { g with left := if id < s.nextJob then id :: g.left else g.left } todo loose := { h with
  left := fun i hi => by
    simp only at hi; split at hi
    · rename_i hlt
      rcases List.mem_cons.mp hi with rfl | hi
      · exact ⟨hlt, fun x hx => by rw [hj] at hx; cases hx⟩
      · exact h.left i hi
    · exact h.left i hi }

theorem Settled.withdraw (h : Settled s g) (id : Nat) :
    Steady (s.withdraw id) { g with left := if id < s.nextJob then id :: g.left else g.left } := by
  obtain ⟨events, e, h⟩ := h
  unfold State.withdraw
  split
  · rename_i hj; exact ⟨_, events, e, h.leaves hj⟩
  · rename_i job hj
    split
    · rename_i hn
      exact ⟨_, events, e, h.unwant fun x hx => by rw [hj] at hx; exact Option.some.inj hx ▸ hn⟩
    · rename_i n hn
      have hn : ({ s with queue := s.queue.leave n, waiting := s.waiting.erase n } : State J W).answer id abandoned =
          { s with queue := s.queue.leave n, waiting := s.waiting.erase n, jobs := s.jobs.erase id
                   out := .answer id job.to abandoned :: s.out } := by simp only [State.answer, hj]
      have h1 := h.withdraw hj ‹_› abandoned
      rw [hn] at h1 ⊢
      exact (h1.leaves (by simp)).settle

theorem Settled.finish (h : Settled s g) (line : Nat) (performed : Execution.Performed) :
    Steady (s.finish line performed) g := by
  unfold State.finish
  split
  · exact h.steady
  · rename_i l hl
    split
    · exact h.steady
    · rename_i work hw
      obtain ⟨_, -, h⟩ := h
      exact ((h.detach hl hw).1.answer performed).settle

/-- The job that a line has. -/
def State.jobOf (s : State J W) (line : Nat) : List Nat := ((s.lines[line]?.bind (·.work)).map (·.job)).toList

theorem Settled.fail (h : Settled s g) (line : Nat) (began : Bool) :
    Steady (s.fail line began) { g with failed := (if began then s.jobOf line else []) ++ g.failed } := by
  unfold State.fail
  split
  · rename_i hl
    have : (if began then s.jobOf line else []) = [] := by simp [State.jobOf, hl]
    rw [this]; exact h.steady
  rename_i l hl
  obtain ⟨_, -, h⟩ := h
  -- What is so once the line's own action is nowhere, or it had none.
  suffices go : ∀ (own : List Nat) (s' : State J W) (l' : Line) (g' : Past J), Good s' g' [] own →
      s'.lines[line]? = some l' → l'.worker = l.worker → l'.work = none →
      Steady (((s'.lose l.worker).1 ++ own).foldl (State.enter true)
        { (s'.lose l.worker).2 with lines := (s'.lose l.worker).2.lines.erase line }).start g' by
    cases hw : l.work with
    | none =>
      have : (if began then s.jobOf line else []) = [] := by simp [State.jobOf, hl, hw]
      rw [this]; exact go [] s l g h hl rfl hw
    | some work =>
      have : (if began then s.jobOf line else []) = if began then [work.job] else [] := by simp [State.jobOf, hl, hw]
      rw [this]
      obtain ⟨h1, j, hj, hf⟩ := h.detach hl hw
      have h2 := h1.blame hj hf began
      have := go [work.job] _ { l with work := none } _ h2 (by simp) rfl rfl
      exact this
  intro own s' l' g' h hl' hk hw
  obtain ⟨⟨_, h1⟩, h2, h3, -⟩ := h.lose l.worker
  have := h1.erase (line := line) (h3 ▸ hl') hw (hk ▸ h2)
  rw [← List.append_nil (_ ++ own)] at this
  obtain ⟨_, h⟩ := Good.enters (always := true) this
  exact h.settle

theorem Settled.look (h : Settled s g) (line : Nat) (wake : W) (gone : Bool) :
    Steady (s.look line wake gone).2 g := by
  unfold State.look
  split
  · exact h.steady
  rename_i l hl
  split
  · exact h.steady
  rename_i hw
  split
  · rename_i hm
    obtain ⟨events, e, h⟩ := h
    exact ⟨_, events, e, h.erase hl hw hm⟩
  rename_i member hm
  split
  · exact h.fail line false
  obtain ⟨events, e, h⟩ := h
  split
  · rename_i hi; exact ⟨_, events, e, h.pop hl hw hm hi⟩
  · rename_i hi
    split
    · exact ⟨_, events, e, h⟩
    · rename_i hn; exact ⟨_, events, e, h.rest wake hl hw hm hi (Bool.eq_false_iff.mpr hn)⟩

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
      else g.joined } := by
  unfold State.join
  split
  · rename_i worker member hf
    have hm := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp (List.mem_of_find?_eq_some hf)
    obtain ⟨events, e, h⟩ := h
    obtain ⟨_, h1, h2⟩ := h.memberNames _ _ hm
    simp only [State.newLine, Nat.lt_irrefl, if_false]
    exact ⟨_, events, e, h.newLine h1 h2⟩
  split
  · simp only [Nat.lt_irrefl, if_false]; exact h.steady
  split
  · simp only [Nat.lt_irrefl, if_false]; exact h.steady
  split
  · simp only [Nat.lt_irrefl, if_false]; exact h.steady
  rename_i shape names _ _
  obtain ⟨_, -, h⟩ := h
  have := (((h.join names shape token items).newLine (.head _) rfl).settle)
  rw [if_pos]
  · exact this
  · simp only [start_queue]; exact Nat.lt_succ_self _

/-! ## Any number of steps -/

def World.past (w : World J W) (h : History) : Past J :=
  { h, before := w.answers.map (·.1), arrived := w.arrived, failed := w.failed, left := w.left, joined := w.joined }

structure World.Good (w : World J W) : Prop where
  steady : Steady w.state (w.past {})
  out : w.state.out = []
  told : ∀ a ∈ w.answers, ∃ wanted, (a.1, a.2.1, wanted) ∈ w.arrived

theorem World.Good.next {w : World J W} (h : w.Good) (step : Step J W) : (w.next step).Good := by
  obtain ⟨⟨hist, h1⟩, h2, h3⟩ := h
  have key : ∃ a, (∀ x ∈ w.arrived, x ∈ a) ∧ (w.next step).arrived = a ∧
      Steady (step.run w.state) { ((w.next step).past {}) with before := w.answers.map (·.1) } := by
    cases step with
    | arrive to wanted left =>
      refine ⟨_, fun _ h => .tail _ h, rfl, ?_⟩
      have := h1.arrive to wanted left
      cases left <;> exact this
    | withdraw id => exact ⟨_, fun _ h => h, rfl, h1.withdraw id⟩
    | join token items => exact ⟨_, fun _ h => h, rfl, h1.join token items⟩
    | look line wake gone => exact ⟨_, fun _ h => h, rfl, h1.look line wake gone⟩
    | finish line performed => exact ⟨_, fun _ h => h, rfl, h1.finish line performed⟩
    | fail line began =>
      refine ⟨_, fun _ h => h, rfl, ?_⟩
      have := h1.fail line began
      cases began <;> exact this
  obtain ⟨a, ha, he, hist', events, e, h⟩ := key
  have hans : (w.next step).answers = (step.run w.state).out.filterMap Effect.answered ++ w.answers := by
    simp [World.next, State.flush]
  refine ⟨⟨hist', events, e, ?_⟩, rfl, ?_⟩
  · have hb : (w.next step).answers.map (·.1) = (step.run w.state).answers ++ w.answers.map (·.1) := by
      rw [hans, List.map_append]; rfl
    have h0 : (w.next step).state.answers = [] := rfl
    exact { h with
      known := fun i => by
        show _ ↔ _ ∨ i ∈ (w.next step).state.answers ++ (w.next step).answers.map (·.1)
        rw [h0, List.nil_append, hb]; exact h.known i
      once := by
        show ((w.next step).state.answers ++ (w.next step).answers.map (·.1)).Nodup
        rw [h0, List.nil_append, hb]; exact h.once
      still := fun i j hj => by
        show i ∉ (w.next step).state.answers ++ (w.next step).answers.map (·.1) ∧ _
        rw [h0, List.nil_append, hb]; exact h.still i j hj
      told := fun _ he => nomatch he }
  · intro x hx
    rw [hans] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact h.told x hx
    · obtain ⟨wanted, hw⟩ := h3 x hx; exact ⟨wanted, he ▸ ha _ hw⟩

theorem started_nothing : Schedule.after ([] ++ [.start]) = {} := by
  simp [Schedule.after, History.next, Schedule.Queue.start, Schedule.round]

theorem after_good (steps : List (Step J W)) : (after steps).Good := by
  have go : ∀ (steps : List (Step J W)) (w : World J W), w.Good → (steps.foldl .next w).Good := by
    intro steps; induction steps with
    | nil => exact fun _ h => h
    | cons step steps ih => exact fun _ h => ih _ (h.next step)
  refine go steps {} ⟨⟨{}, [], started_nothing.symm, ?_⟩, rfl, fun _ h => (nomatch h)⟩
  have no {α : Type} (k : Nat) (x : α) : ¬ (∅ : Std.TreeMap Nat α)[k]? = some x := by simp
  have hno (k p w) : ¬ ({} : State J W).Has k p w := by
    cases p <;> rintro ⟨x, hx, -⟩ <;> exact no _ _ hx
  exact {
    past := ⟨[], rfl⟩, queue := rfl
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
    arrivedBefore := fun _ h => (nomatch h), arrivedOnce := .nil }

/-! ## Idle lines are woken -/

/-- Whether a line waits to be woken, and how. -/
def State.Idle (s : State J W) (line : Nat) (wake : W) : Prop :=
  ∃ (k : Nat) (m : Member W), s.members[k]? = some m ∧ (line, wake) ∈ m.idle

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

theorem woken_enter (always : Bool) (s : State J W) (id : Nat) : Woken s (s.enter always id) := by
  unfold State.enter
  dsimp only
  repeat' split
  all_goals first
    | exact .rfl
    | exact woken_answer _ _ _
    | exact .same rfl fun _ h => h

theorem woken_lose (s : State J W) (worker : Nat) : Woken s (s.lose worker).2 := by
  unfold State.lose; split
  · exact .rfl
  · rename_i member hm
    refine ⟨fun e h => List.mem_append_right _ h, fun line wake ⟨k, m, h1, h2⟩ => ?_⟩
    by_cases hk : worker = k
    · subst hk
      rw [hm] at h1; obtain rfl := Option.some.inj h1
      exact .inr (List.mem_append_left _ (List.mem_map.mpr ⟨_, h2, rfl⟩))
    · exact .inl ⟨k, m, by simp [Std.TreeMap.getElem?_erase, hk, h1], h2⟩

theorem woken_fail (s : State J W) (line : Nat) (began : Bool) : Woken s (s.fail line began) := by
  unfold State.fail; split
  · exact .rfl
  · refine .trans ?_ (woken_start _)
    refine .trans ?_ (Woken.fold (woken_enter true) _ _)
    refine .trans ?_ (Woken.same (s := (State.lose _ _).2) rfl fun _ h => h)
    refine .trans ?_ (woken_lose _ _)
    split
    · exact .rfl
    · exact .same rfl fun _ h => h

theorem woken_run (h : Good s g [] []) (step : Step J W) : Woken s (step.run s) := by
  cases step with
  | arrive to wanted left =>
    refine .trans ?_ (woken_start _)
    refine .trans ?_ (woken_enter _ _ _)
    exact .same rfl fun _ h => h
  | withdraw id =>
    simp only [Step.run, State.withdraw]
    repeat' split
    · exact .rfl
    · exact .same rfl fun _ h => h
    · refine .trans (.trans ?_ (woken_answer _ _ _)) (woken_start _)
      exact .same rfl fun _ h => h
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
  | look line wake gone =>
    simp only [Step.run, State.look]
    split
    · exact .rfl
    split
    · exact .rfl
    split
    · exact .same rfl fun _ h => h
    rename_i member hm
    split
    · exact woken_fail _ _ _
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
  | fail line began => exact woken_fail _ _ _

/-! ## What `impl.Claims` says -/

theorem good (steps : List (Step J W)) : ∃ events, let h := Schedule.after (events ++ [.start])
    Good (after steps).state ((after steps).past h) [] [] := by
  obtain ⟨⟨h, events, e, hg⟩, -⟩ := after_good steps
  exact ⟨events, by subst e; exact hg⟩

theorem the_queue (steps : List (Step J W)) : ∃ events,
    let s := (after steps).state
    let h := Schedule.after (events ++ [.start])
    s.queue = h.queue ∧
    (∀ number, (∃ request, h.waits number request) ↔
      ∃ (id : Nat) (job : Job J), s.jobs[id]? = some job ∧ job.number = some number) ∧
    (∀ start ∈ h.running, ∃ place work, s.Has start.worker.id place work ∧ work.start = start) ∧
    (∀ worker place work, s.Has worker place work → work.start ∈ h.starts ∧ work.start.worker.id = worker ∧
      ((∃ w ∈ s.queue.workers, w.id = worker) → work.start ∈ h.running)) := by
  obtain ⟨events, hg⟩ := good steps
  refine ⟨events, hg.queue, fun n => ?_, fun r hr => ?_, fun k p w hp => ?_⟩
  · have := hg.inQueue n
    simp only [List.not_mem_nil, false_and, exists_false, or_false] at this
    exact this.symm.trans (exists_congr fun id => hg.waits n id)
  · obtain ⟨k, p, w, hp, rfl⟩ := (hg.taken r hr).resolve_left (by simp)
    exact ⟨p, w, (hg.started _ _ _ hp).2 ▸ hp, rfl⟩
  · obtain ⟨h1, h2⟩ := hg.started k p w hp
    exact ⟨h1, h2, fun hk => hg.running k p w hp ((hg.members k).mpr (by rw [hg.queue] at hk; exact hk))⟩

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
  have h := after_good steps
  refine ⟨List.pairwise_map.mp ?_, h.told⟩
  have := hg.once
  have h0 : (after steps).state.answers = [] := by simp [State.answers, h.out]
  rwa [h0, List.nil_append] at this

theorem arrived_once (steps : List (Step J W)) : (after steps).arrived.Pairwise (·.1 ≠ ·.1) :=
  let ⟨_, hg⟩ := good steps; hg.arrivedOnce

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

theorem none_lost (steps : List (Step J W)) : ∀ a ∈ (after steps).arrived,
    (∃ performed, (a.1, a.2.1, performed) ∈ (after steps).answers) ∨
    ∃ job : Job J, (after steps).state.jobs[a.1]? = some job ∧ job.to = a.2.1 ∧ job.wanted = a.2.2 ∧
      ((∃ number, job.number = some number) ∨
        ∃ worker place work, (after steps).state.Has worker place work ∧ work.job = a.1) := by
  intro a ha
  obtain ⟨events, hg⟩ := good steps
  have h := after_good steps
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
theorem look_gives (steps : List (Step J W)) (line : Nat) (wake : W) (gone : Bool) {to : J} {devices : String}
    (h : ((after steps).state.look line wake gone).1 = .ok (some (to, devices))) :
    ∃ (l : Line) (work : Work) (job : Job J),
      (after (steps ++ [.look line wake gone])).state.lines[line]? = some l ∧ l.work = some work ∧
      (after steps).state.jobs[work.job]? = some job ∧ job.to = to ∧
      devices = if job.wanted.says then State.view.deviceList l.devices work.start else "" := by
  have e : (after (steps ++ [.look line wake gone])).state.lines = ((after steps).state.look line wake gone).2.lines := by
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
  have ho := (after_good steps).out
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

end Pool.Steps
