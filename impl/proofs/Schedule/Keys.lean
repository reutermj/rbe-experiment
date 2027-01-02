module

public import impl.proofs.Schedule
import all impl.Schedule
import all spec.claims.Schedule.History
import all impl.proofs.Schedule

/-! Proofs about the keys of actions and where a key was last served, in the queue of a platform: that the queue has the keys of those
that wait, that what is remembered is small and of workers that are there, and that an action goes to the home of its key if it has
room there. -/

public section

namespace Schedule

open Placement

/-! ## What the steps do to keys and homes -/

theorem arrive_keys (q : Queue) (r : device_request) (key : Option Affinity.Said) : (q.arrive r key).keys =
    match key with
    | some said => q.keys.insert q.nextAction said.key
    | none => q.keys := by
  simp only [Queue.arrive]; split <;> rfl

theorem arrive_homes (q : Queue) (r : device_request) (key : Option Affinity.Said) : (q.arrive r key).homes = q.homes := by
  simp only [Queue.arrive]; split <;> rfl

theorem arrive_workers (q : Queue) (r : device_request) (key : Option Affinity.Said) : (q.arrive r key).workers = q.workers := by
  simp only [Queue.arrive]; split <;> rfl

theorem arrive_next (q : Queue) (r : device_request) (key : Option Affinity.Said) :
    (q.arrive r key).nextAction = q.nextAction + 1 := by
  simp only [Queue.arrive]; split <;> rfl

/-- The keys once some actions have started: those of the others. -/
theorem erased (starts : List Start) (keys : Std.TreeMap Nat Affinity.Key) (a : Nat) :
    (starts.foldl (fun keys s => keys.erase s.action) keys)[a]? = if starts.any (·.action == a) then none else keys[a]? := by
  induction starts generalizing keys with
  | nil => simp
  | cons s starts ih =>
    rw [List.foldl_cons, ih, Std.TreeMap.getElem?_erase]
    by_cases e : s.action = a
    · simp [e]
    · have : compare s.action a ≠ .eq := fun h => e (Nat.compare_eq_eq.mp h)
      simp [e, this]

theorem homed_length (homes : List (Affinity.Key × Nat)) (key : Affinity.Key) (worker : Nat) :
    (homed homes key worker).length ≤ maxHomes := by
  simp only [homed, List.length_take]; exact Nat.min_le_left ..

theorem mem_homed {homes : List (Affinity.Key × Nat)} {key : Affinity.Key} {worker : Nat} {p : Affinity.Key × Nat}
    (h : p ∈ homed homes key worker) : p = (key, worker) ∨ p ∈ homes := by
  rcases List.mem_cons.mp (List.mem_of_mem_take h) with h | h
  · exact .inl h
  · exact .inr (List.mem_filter.mp h).1

theorem homed_once {homes : List (Affinity.Key × Nat)} (once : homes.Pairwise (·.1 ≠ ·.1)) (key : Affinity.Key) (worker : Nat) :
    (homed homes key worker).Pairwise (·.1 ≠ ·.1) := by
  refine List.Pairwise.sublist (List.take_sublist ..) (.cons (fun p hp => ?_) (once.sublist List.filter_sublist))
  have := (List.mem_filter.mp hp).2
  exact fun e => by simp [← e] at this

/-- Where a key is looked up, if each key is there once: where it is remembered. -/
theorem lookup_iff {homes : List (Affinity.Key × Nat)} (once : homes.Pairwise (·.1 ≠ ·.1)) (key : Affinity.Key) (worker : Nat) :
    homes.lookup key = some worker ↔ (key, worker) ∈ homes := by
  induction once with
  | nil => simp
  | @cons p homes hp _ ih =>
    obtain ⟨k, w⟩ := p
    by_cases e : key = k
    · subst e
      simp only [List.lookup_cons_self, Option.some.injEq, List.mem_cons, Prod.mk.injEq, true_and]
      exact ⟨fun h => .inl h.symm, fun h => h.elim Eq.symm fun h => (hp (key, worker) h rfl).elim⟩
    · have : (key == k) = false := by simpa using e
      simp only [List.lookup_cons, this, ih, List.mem_cons, Prod.mk.injEq, e, false_and, false_or]

/-- What is remembered after some starts is few, each key once, and each is from before or of one of the starts. -/
theorem learned_right (q : Queue) (starts : List Start) (few : q.homes.length ≤ maxHomes) (once : q.homes.Pairwise (·.1 ≠ ·.1)) :
    (q.learned starts).length ≤ maxHomes ∧ (q.learned starts).Pairwise (·.1 ≠ ·.1) ∧
      (q.learned starts).length ≤ q.homes.length + starts.length ∧
      ∀ p ∈ q.learned starts, p ∈ q.homes ∨ ∃ s ∈ starts, s.worker.id = p.2 := by
  induction starts with
  | nil => exact ⟨few, once, Nat.le_refl _, fun p hp => .inl hp⟩
  | cons s starts ih =>
    simp only [Queue.learned, List.foldr_cons]
    split
    · next k _ =>
      refine ⟨homed_length .., homed_once ih.2.1 .., ?_, fun p hp => ?_⟩
      · have h1 := ih.2.2.1
        have h2 : (List.filter (fun x => x.1 != k) (q.learned starts)).length ≤ (q.learned starts).length := List.length_filter_le ..
        simp only [homed, List.length_take, List.length_cons, Queue.learned] at h1 h2 ⊢
        omega
      · rcases mem_homed hp with rfl | hp
        · exact .inr ⟨s, .head _, rfl⟩
        · exact (ih.2.2.2 p hp).imp_right fun ⟨t, ht, e⟩ => ⟨t, .tail _ ht, e⟩
    · exact ⟨ih.1, ih.2.1, Nat.le_trans ih.2.2.1 (by simp), fun p hp => (ih.2.2.2 p hp).imp_right fun ⟨t, ht, e⟩ => ⟨t, .tail _ ht, e⟩⟩

/-- A start of another key leaves a home as it is, while there is room. -/
theorem learned_keeps (q : Queue) (starts : List Start) (few : q.homes.length ≤ maxHomes) (once : q.homes.Pairwise (·.1 ≠ ·.1))
    {key : Affinity.Key} {worker : Nat} (h : (key, worker) ∈ q.homes) (others : ∀ s ∈ starts, q.keys[s.action]? ≠ some key)
    (room : q.homes.length + starts.length ≤ maxHomes) : (key, worker) ∈ q.learned starts := by
  induction starts with
  | nil => exact h
  | cons s starts ih =>
    have ih := ih (fun t ht => others t (.tail _ ht)) (by simp only [List.length_cons] at room; omega)
    have len := (learned_right q starts few once).2.2.1
    simp only [Queue.learned, List.foldr_cons] at ih ⊢
    split
    · next k hk =>
      have ne : key ≠ k := fun e => others s (.head _) (e ▸ hk)
      have h2 : (List.filter (fun x => x.1 != k) (q.learned starts)).length ≤ (q.learned starts).length := List.length_filter_le ..
      simp only [Queue.learned, List.length_cons] at len h2 room
      rw [homed, List.take_of_length_le (by simp only [List.length_cons]; omega)]
      exact .tail _ (List.mem_filter.mpr ⟨ih, by simpa using ne⟩)
    · exact ih

theorem mem_take_filter {α : Type} (p : α → Bool) {a : α} (ha : p a = true) : ∀ {l : List α} {n : Nat}, a ∈ l.take n →
    a ∈ (l.filter p).take n
  | [], _, h => by simp at h
  | x :: l, 0, h => by simp at h
  | x :: l, n + 1, h => by
    rw [List.take_succ_cons] at h
    rcases List.mem_cons.mp h with rfl | h
    · simp [List.filter_cons, ha]
    · by_cases hx : p x = true
      · simp only [List.filter_cons, hx, if_true, List.take_succ_cons]; exact .tail _ (mem_take_filter p ha h)
      · simp only [List.filter_cons, hx]
        exact (List.take_sublist_take_left (Nat.le_succ n)).subset (mem_take_filter p ha h)

/-- Where an action of a key started is where its key is remembered, if none of that key started after it and fewer than are
remembered did. -/
theorem learned_last (q : Queue) (later : List Start) (s : Start) (earlier : List Start) {key : Affinity.Key}
    (hk : q.keys[s.action]? = some key) (others : ∀ t ∈ later, q.keys[t.action]? ≠ some key) (few : later.length < maxHomes) :
    (key, s.worker.id) ∈ (q.learned (later ++ s :: earlier)).take (later.length + 1) := by
  induction later with
  | nil =>
    simp only [List.nil_append, Queue.learned, List.foldr_cons, hk, homed, List.length_nil]
    rw [List.take_take]
    exact List.mem_take_iff_getElem.mpr ⟨0, by simp [maxHomes], rfl⟩
  | cons t later ih =>
    have ih := ih (fun u hu => others u (.tail _ hu)) (by simp only [List.length_cons] at few; omega)
    simp only [List.cons_append, Queue.learned, List.foldr_cons, List.length_cons] at ih few ⊢
    split
    · next k hk' =>
      have ne : key ≠ k := fun e => others t (.head _) (e ▸ hk')
      rw [homed, List.take_take, Nat.min_eq_left (by omega), List.take_succ_cons]
      exact .tail _ (mem_take_filter _ (by simpa using ne) ih)
    · exact (List.take_sublist_take_left (Nat.le_succ _)).subset ih

/-! ## After any history -/

/-- What is so of the keys and homes of a queue, with what happened to it. -/
structure Keyed (h : History) : Prop where
  keys : ∀ a k, h.queue.keys[a]? = some k ↔ (a, k) ∈ h.keyed ∧ a ∉ h.left ∧ ∀ s ∈ h.starts, s.action ≠ a
  known : ∀ p ∈ h.keyed, p.1 < h.queue.nextAction
  came : ∀ p ∈ h.keyed, ∃ r, (p.1, r) ∈ h.arrived
  few : h.queue.homes.length ≤ maxHomes
  once : h.queue.homes.Pairwise (·.1 ≠ ·.1)
  there : ∀ p ∈ h.queue.homes, ∃ w ∈ h.queue.workers, w.id = p.2

theorem Keyed.next {h : History} (hk : Keyed h) (hg : Good h.queue h.arrived h.starts h.running h.left) (ht : Tied h)
    (e : Event) : Keyed (h.next e) := by
  cases e with
  | arrive request key =>
    have fresh : h.queue.nextAction ∉ h.left ∧ ∀ s ∈ h.starts, s.action ≠ h.queue.nextAction :=
      ⟨fun hm => Nat.lt_irrefl _ (ht.left _ hm), fun s hs => Nat.ne_of_lt (starts_known hg hs)⟩
    have old : ∀ p ∈ (h.next (.arrive request key)).keyed, p ∈ h.keyed ∨ p.1 = h.queue.nextAction := fun p hp => by
      simp only [History.next] at hp
      split at hp
      · exact (List.mem_cons.mp hp).elim (fun e => .inr (by rw [e])) .inl
      · exact .inl hp
    refine ⟨fun a k => ?_, fun p hp => ?_, fun p hp => ?_, ?_, ?_, ?_⟩
    · show (h.queue.arrive request key).keys[a]? = some k ↔ _
      rw [arrive_keys]
      cases key with
      | none => exact hk.keys a k
      | some said =>
        simp only [History.next, List.mem_cons, Prod.mk.injEq]
        rw [Std.TreeMap.getElem?_insert]
        by_cases e : h.queue.nextAction = a
        · subst e
          simp only [Nat.compare_eq_eq, if_true, Option.some.injEq, true_and]
          constructor
          · rintro rfl; exact ⟨.inl rfl, fresh⟩
          · rintro ⟨rfl | hm, -⟩
            · rfl
            · exact absurd (hk.known _ hm) (Nat.lt_irrefl _)
        · have : compare h.queue.nextAction a ≠ .eq := fun h => e (Nat.compare_eq_eq.mp h)
          simp only [this, if_false, hk.keys a k]
          exact ⟨fun ⟨h1, h2⟩ => ⟨.inr h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1.resolve_left fun h3 => e h3.1.symm, h2⟩⟩
    · show p.1 < (h.queue.arrive request key).nextAction
      rw [arrive_next]
      rcases old p hp with hp | e
      · exact Nat.lt_succ_of_lt (hk.known p hp)
      · omega
    · rcases old p hp with hp | e
      · exact (hk.came p hp).imp fun r hr => .tail _ hr
      · exact ⟨request, e ▸ .head _⟩
    · show (h.queue.arrive request key).homes.length ≤ _
      rw [arrive_homes]; exact hk.few
    · show (h.queue.arrive request key).homes.Pairwise _
      rw [arrive_homes]; exact hk.once
    · show ∀ p ∈ (h.queue.arrive request key).homes, ∃ w ∈ (h.queue.arrive request key).workers, _
      rw [arrive_homes, arrive_workers]; exact hk.there
  | leave action =>
    refine ⟨fun a k => ?_, hk.known, hk.came, hk.few, hk.once, fun p hp => ?_⟩
    · simp only [History.next, Queue.leave]
      rw [Std.TreeMap.getElem?_erase]
      by_cases e : action = a
      · subst e
        simp only [Nat.compare_eq_eq, if_true, reduceCtorEq, false_iff]
        rintro ⟨h1, h2, -⟩
        split at h2
        · exact h2 (.head _)
        · next hany =>
          obtain ⟨r, hr⟩ := hk.came _ h1
          exact hany (List.any_eq_true.mpr ⟨_, hr, by simp⟩)
      · have : compare action a ≠ .eq := fun h => e (Nat.compare_eq_eq.mp h)
        simp only [this, if_false, hk.keys a k]
        refine and_congr_right fun _ => and_congr_left fun _ => ?_
        split
        · simp [Ne.symm e]
        · rfl
    · obtain ⟨w, hw, e⟩ := hk.there p hp
      exact ⟨w.release action, List.mem_map_of_mem hw, e⟩
  | join shape =>
    exact ⟨hk.keys, hk.known, hk.came, hk.few, hk.once, fun p hp => (hk.there p hp).imp fun w hw => ⟨List.mem_append_left _ hw.1, hw.2⟩⟩
  | lose worker =>
    refine ⟨hk.keys, hk.known, hk.came, Nat.le_trans (List.length_filter_le ..) hk.few, hk.once.sublist List.filter_sublist, fun p hp => ?_⟩
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hp
    obtain ⟨w, hw, e⟩ := hk.there p h1
    exact ⟨w, List.mem_filter.mpr ⟨hw, by simpa [e] using h2⟩, e⟩
  | start =>
    obtain ⟨-, same, from_⟩ := start_same h.queue
    obtain ⟨few, once, -, there⟩ := learned_right h.queue h.queue.start.2 hk.few hk.once
    refine ⟨fun a k => ?_, hk.known, hk.came, few, once, fun p hp => ?_⟩
    · show (h.queue.start.2.foldl (fun keys s => keys.erase s.action) h.queue.keys)[a]? = some k ↔ _
      rw [erased]
      simp only [History.next, List.mem_append]
      by_cases hs : h.queue.start.2.any (·.action == a) = true
      · simp only [hs, if_true, reduceCtorEq, false_iff]
        obtain ⟨s, hs, e⟩ := List.any_eq_true.mp hs
        exact fun ⟨_, _, h3⟩ => h3 s (.inl hs) (by simpa using e)
      · have hs' : h.queue.start.2.any (·.action == a) = false := by simpa using hs
        rw [hs']
        simp only [Bool.false_eq_true, if_false, hk.keys a k]
        refine and_congr_right fun _ => and_congr_right fun _ => ?_
        constructor
        · intro h1 s h2
          rcases h2 with h2 | h2
          · exact fun e => hs (List.any_eq_true.mpr ⟨s, h2, by simpa using e⟩)
          · exact h1 s h2
        · intro h1 s h2
          exact h1 s (.inr h2)
    · have ids (id : Nat) (hm : ∃ w ∈ h.queue.workers, w.id = id) : ∃ w ∈ h.queue.start.1.workers, w.id = id := by
        obtain ⟨w, hw, e⟩ := hm
        have : (w.id, w.shape) ∈ h.queue.start.1.workers.map fun w => (w.id, w.shape) := by
          rw [same]; exact List.mem_map_of_mem hw
        obtain ⟨v, hv, e'⟩ := List.mem_map.mp this
        exact ⟨v, hv, (Prod.mk.inj e').1.trans e⟩
      rcases there p hp with hp | ⟨s, hs, e⟩
      · exact ids _ (hk.there p hp)
      · obtain ⟨w, hw, e'⟩ := List.mem_map.mp (from_ s hs).2
        exact ids _ ⟨w, hw, (Prod.mk.inj e').1.trans e⟩

theorem after_keyed (events : List Event) : Keyed (after events) := by
  have : ∀ (h : History), Keyed h → Good h.queue h.arrived h.starts h.running h.left → Tied h → Keyed (events.foldl .next h) := by
    induction events with
    | nil => exact fun _ h _ _ => h
    | cons e events ih => exact fun h hk hg ht => ih _ (hk.next hg ht e) (hg.next e) (ht.next hg e)
  have first : Keyed {} :=
    ⟨fun a k => (by simp), (fun _ h => nomatch h), (fun _ h => nomatch h), Nat.zero_le _, .nil, (fun _ h => nomatch h)⟩
  exact this {} first (after_good []) (after_tied [])

/-! ## An action goes to the home of its key -/

/-- With a home that is one of the workers and able, that worker is chosen, or has no room among what is open. -/
theorem choose_home {request : device_request} {able : List Nat} {holds : List Hold} {workers : List Worker} {w0 w : Worker}
    {gets : Array UInt32} (h : choose request able holds (some w.id) workers = some (w0, gets))
    (hi : workers.Pairwise (·.id ≠ ·.id)) (hw : w ∈ workers) (ha : w.id ∈ able) :
    w0 = w ∨ place w.shape (w.open holds) request = none := by
  have found : workers.find? (fun v => v.id == w.id && able.contains v.id) = some w := by
    cases hf : workers.find? (fun v => v.id == w.id && able.contains v.id) with
    | none => exact absurd (List.find?_eq_none.mp hf w hw) (by simp [ha])
    | some v =>
      have := List.find?_some hf
      simp only [Bool.and_eq_true, beq_iff_eq] at this
      rw [unique_id hi (List.mem_of_find?_eq_some hf) hw this.1]
  simp only [choose, Option.bind_some, found] at h
  cases hp : place w.shape (w.open holds) request with
  | none => exact .inr rfl
  | some g =>
    simp only [hp] at h
    exact .inl (Prod.mk.inj (Option.some.inj h)).1.symm

/-- Of what has started: on a worker that is the home of its key and could run it, it started there, or there is no room for it among
what is open, with what is held for those older than it. -/
def Passed (home : Nat → Option Nat) (now : List Start) (stuck : List Line) (workers : List Worker) : Prop :=
  ∀ s ∈ now, ∀ w ∈ workers, home s.action = some w.id → couldRun w.shape s.request = true →
    s.worker.id = w.id ∨ place w.shape (w.open (holdsOf stuck s.action)) s.request = none ∨
      w.closed stuck s.action s.claim = true

theorem next_able {l m : Line} (h : l.next = some m) : m.able = l.able := by
  simp only [Line.next, Line.of] at h
  split at h
  · obtain rfl := Option.some.inj h; rfl
  · split at h
    · obtain rfl := Option.some.inj h; rfl
    · cases h

/-- That stays so through a round, and is so of what starts in it. -/
theorem round_homed (freed : List Nat) (home : Nat → Option Nat) (stuck : List Line) (workers : List Worker) (now : List Start)
    (todo : List Line) (hz : Sized workers)
    (hable : ∀ l ∈ todo, ∀ w ∈ workers, couldRun w.shape l.request = true → w.id ∈ l.able)
    (hp : Passed home now stuck workers) :
    let r := round freed home stuck workers now todo
    Passed home r.starts r.lines r.workers := by
  -- One start, and what was so before it.
  have step {stuck : List Line} {workers : List Worker} {now : List Start} {l : Line} {w0 : Worker} {gets : Array UInt32}
      (hz : Sized workers) (hl : ∀ w ∈ workers, couldRun w.shape l.request = true → w.id ∈ l.able)
      (hp : Passed home now stuck workers)
      (hf : l.place home stuck workers = some (w0, gets)) :
      let s : Start := { action := l.first, request := l.request, claim := l.claim, worker := w0, gets }
      Passed home (s :: now) (overtake stuck (started workers s) s) (started workers s) := by
    intro s t ht v hv hh hc
    obtain ⟨w, hw, rfl⟩ := mem_started.mp hv
    obtain ⟨e1, e2, -⟩ := started_same w s
    rw [e1] at hh ⊢
    rw [e2] at hc
    have more := More.holdsOf (More.passed stuck (started workers s) s) (Nat.le_refl t.action)
    have closed (h : place w.shape (w.open (holdsOf stuck t.action)) t.request = none) := open_started hz hw s more h
    have shut (h : w.closed stuck t.action t.claim = true) :=
      closed_mono (fun _ => started_tenants w s) e1 (Among.passed stuck (started workers s) s) (Nat.le_refl _) h
    rcases List.mem_cons.mp ht with rfl | ht
    · by_cases hx : w.closed stuck l.first l.claim = true
      · exact .inr (.inr (shut hx))
      have hf' : choose l.request l.able (holdsOf stuck l.first) (some w.id) (l.takers stuck workers) = some (w0, gets) := by
        rw [← hh]; exact hf
      have hsub : (l.takers stuck workers).Sublist workers := by
        unfold Line.takers; split
        · exact .refl _
        · exact List.filter_sublist
      rcases choose_home hf' (hz.ids.sublist hsub) (mem_takers.mpr ⟨hw, Bool.eq_false_iff.mpr hx⟩) (hl w hw hc) with e | h
      · exact .inl (congrArg Worker.id e)
      · exact .inr (.inl (closed h))
    · exact (hp t ht w hw hh hc).imp_right fun h => h.imp closed shut
  have shapes {workers : List Worker} (s : Start) {l : Line} (hl : ∀ w ∈ workers, couldRun w.shape l.request = true → w.id ∈ l.able) :
      ∀ w ∈ started workers s, couldRun w.shape l.request = true → w.id ∈ l.able := by
    intro v hv hc
    obtain ⟨w, hw, rfl⟩ := mem_started.mp hv
    obtain ⟨e1, e2, -⟩ := started_same w s
    rw [e1]; rw [e2] at hc; exact hl w hw hc
  induction stuck, workers, now, todo using round.induct (freed := freed) (home := home) with
  | case1 stuck workers now => rw [round]; exact hp
  | case2 stuck workers now l todo holds hf ih =>
    rw [round]
    simp only [show l.place home stuck workers = none from hf]
    refine ih hz (fun m hm => hable m (.tail _ hm)) fun s hs w hw hh hc => (hp s hs w hw hh hc).imp_right fun h => h.imp ?_ ?_
    · exact place_open_mono rfl rfl (hz.size w hw) (hz.size w hw) (fun _ _ h => h) ((More.cons stuck _).holdsOf (Nat.le_refl _))
    · exact closed_mono (fun _ h => h) rfl (Among.cons stuck _) (Nat.le_refl _)
  | case3 stuck workers now l todo w gets hf s hn ih =>
    rw [round]
    simp only [show l.place home stuck workers = some (w, gets) from hf]
    split
    case h_2 => simp_all
    exact ih (hz.started s) (fun m hm => shapes s (hable m (.tail _ hm))) (step hz (hable l (.head _)) hp hf)
  | case4 stuck workers now l todo w gets hf s m hn ih =>
    rw [round]
    simp only [show l.place home stuck workers = some (w, gets) from hf]
    split
    case h_1 => simp_all
    next m' hn' =>
    obtain rfl : m = m' := Option.some.inj (hn.symm.trans hn')
    refine ih (hz.started s) (fun n hm => ?_) (step hz (hable l (.head _)) hp hf)
    rcases List.mem_cons.mp ((insert_perm m todo).mem_iff.mp hm) with rfl | hm
    · have := shapes s (hable l (.head _))
      rw [next_request hn, next_able hn]; exact this
    · exact shapes s (hable n (.tail _ hm))

/-! ## Who says `exclusive` -/

/-- What ties the claims in a queue to who came and said `exclusive`: a line has the claim that each of its actions came with, and
so has a start. -/
structure Claimed (h : History) : Prop where
  lines : ∀ l ∈ h.queue.lines, ∀ a ∈ l.waiting, ∀ k, l.claim = some k ↔ (a, k) ∈ h.claimed
  starts : ∀ s ∈ h.starts, ∀ k, s.claim = some k ↔ (s.action, k) ∈ h.claimed
  known : ∀ p ∈ h.claimed, p.1 < h.queue.nextAction

/-- What waits once an action came did before, in a line with the same claim, or is that action, in a line with its claim. -/
theorem arrive_lines (q : Queue) (r : device_request) (said : Option Affinity.Said) :
    ∀ m ∈ (q.arrive r said).lines, ∀ a ∈ m.waiting,
      (∃ l ∈ q.lines, a ∈ l.waiting ∧ l.claim = m.claim) ∨ (a = q.nextAction ∧ m.claim = Affinity.claimOf said) := by
  intro m hm a ha
  simp only [Queue.arrive] at hm
  split at hm
  · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hm
    have same : (if (l.request == r && l.claim == Affinity.claimOf said) = true then
        { l with back := q.nextAction :: l.back } else l).claim = l.claim := by split <;> rfl
    rw [same]
    split at ha
    · next hc =>
      simp only [Line.waiting, List.reverse_cons, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at ha
      have hc : l.claim = Affinity.claimOf said := by
        simp only [Bool.and_eq_true, beq_iff_eq] at hc; exact hc.2
      rcases ha with ha | ha | ha | ha
      · exact .inl ⟨l, hl, by simp [Line.waiting, ha], rfl⟩
      · exact .inl ⟨l, hl, by simp [Line.waiting, ha], rfl⟩
      · exact .inl ⟨l, hl, by simp [Line.waiting] at ha ⊢; simp [ha], rfl⟩
      · exact .inr ⟨ha, hc⟩
    · exact .inl ⟨l, hl, ha, rfl⟩
  · rcases List.mem_append.mp hm with hm | hm
    · exact .inl ⟨m, hm, ha, rfl⟩
    · rw [List.mem_singleton.mp hm] at ha ⊢
      exact .inr ⟨List.mem_singleton.mp ha, rfl⟩

theorem Claimed.next {h : History} (hc : Claimed h) (hg : Good h.queue h.arrived h.starts h.running h.left) (e : Event) :
    Claimed (h.next e) := by
  -- With lines that have the actions and claims of those before, and the same that came.
  have same {q : Queue} (hl : ∀ m ∈ q.lines, ∀ a ∈ m.waiting, ∃ l ∈ h.queue.lines, a ∈ l.waiting ∧ l.claim = m.claim) :
      ∀ m ∈ q.lines, ∀ a ∈ m.waiting, ∀ k, m.claim = some k ↔ (a, k) ∈ h.claimed := fun m hm a ha k => by
    obtain ⟨l, hl, h1, h2⟩ := hl m hm a ha
    rw [← h2]; exact hc.lines l hl a h1 k
  cases e with
  | arrive request said =>
    have fresh : ∀ k, (h.queue.nextAction, k) ∉ h.claimed := fun k hm => Nat.lt_irrefl _ (hc.known _ hm)
    have mem (a : Nat) (k : Affinity.Key) : (a, k) ∈ (h.next (.arrive request said)).claimed ↔
        (a, k) ∈ h.claimed ∨ (a = h.queue.nextAction ∧ Affinity.claimOf said = some k) := by
      simp only [History.next]
      split
      · simp only [List.mem_cons, Prod.mk.injEq, Affinity.claimOf, Option.some.injEq]; exact ⟨fun h => h.symm.imp_right
          fun h => ⟨h.1, h.2.symm⟩, fun h => h.symm.imp_left fun h => ⟨h.1, h.2.symm⟩⟩
      · next hk =>
        have : Affinity.claimOf said = none := by
          unfold Affinity.claimOf; split
          · exact absurd rfl (hk _)
          · rfl
        simp [this]
    refine ⟨fun m hm a ha k => ?_, fun s hs k => ?_, fun p hp => ?_⟩
    · rw [mem]
      rcases arrive_lines h.queue request said m hm a ha with ⟨l, hl, h1, h2⟩ | ⟨rfl, h2⟩
      · rw [← h2, hc.lines l hl a h1 k]
        exact ⟨.inl, fun h => h.resolve_right fun h3 => Nat.lt_irrefl _ (h3.1 ▸ waiting_known hg hl h1)⟩
      · rw [h2]
        exact ⟨fun h => .inr ⟨rfl, h⟩, fun h => h.elim (fun h => absurd h (fresh k)) (·.2)⟩
    · rw [mem, hc.starts s hs k]
      exact ⟨.inl, fun h => h.resolve_right fun h3 => Nat.lt_irrefl _ (h3.1 ▸ starts_known hg hs)⟩
    · show p.1 < (h.queue.arrive request said).nextAction
      rw [arrive_next]
      rcases (mem p.1 p.2).mp hp with hp | hp
      · exact Nat.lt_succ_of_lt (hc.known p hp)
      · omega
  | leave action =>
    refine ⟨same fun m hm a ha => ?_, hc.starts, hc.known⟩
    obtain ⟨l, hl, e⟩ := List.mem_filterMap.mp hm
    rw [(without_sub (hg.lines l hl) e).1] at ha
    exact ⟨l, hl, (List.mem_filter.mp ha).1, (without_claim e).symm⟩
  | join shape =>
    refine ⟨same fun m hm a ha => ?_, hc.starts, hc.known⟩
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hm
    refine ⟨l, hl, ?_, ?_⟩
    · split at ha <;> exact ha
    · split <;> rfl
  | lose worker =>
    refine ⟨same fun m hm a ha => ?_, hc.starts, hc.known⟩
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hm
    exact ⟨l, hl, ha, rfl⟩
  | start =>
    obtain ⟨h1, h2⟩ := start_claims h.queue
    refine ⟨same h1, fun s hs k => ?_, hc.known⟩
    rcases List.mem_append.mp hs with hs | hs
    · obtain ⟨l, hl, h3, h4⟩ := h2 s hs
      rw [← h4]; exact hc.lines l hl _ h3 k
    · exact hc.starts s hs k

theorem after_claimed (events : List Event) : Claimed (after events) := by
  have go (events : List Event) : ∀ h : History, Good h.queue h.arrived h.starts h.running h.left → Claimed h →
      Claimed (events.foldl .next h) := by
    induction events with
    | nil => exact fun h _ hc => hc
    | cons e events ih => exact fun h hg hc => ih _ (hg.next e) (hc.next hg e)
  refine go events {} (after_good []) ⟨?_, ?_, ?_⟩ <;> intro _ h <;> cases h

/-- An action that starts does so at the home of its key, if that is a worker which could run it, or there is no room for it there
among what is open after the round, with what is held for those older than it, or that worker is closed to it. -/
theorem starts_at_home (events : List Event) {s : Start} (hs : s ∈ (after events).queue.start.2) {w : Worker}
    (hw : w ∈ (after (events ++ [.start])).queue.workers) (hh : (after events).queue.home s.action = some w.id)
    (hc : couldRun w.shape s.request = true) :
    s.worker.id = w.id ∨
      place w.shape (w.open (holdsOf (after (events ++ [.start])).queue.lines s.action)) s.request = none ∨
      w.closed (after (events ++ [.start])).queue.lines s.action s.claim = true := by
  have hg := after_good events
  have hz' := (after_good (events ++ [.start])).workers.size w hw
  rw [after_start] at hw ⊢
  have := round_homed (after events).queue.freed (after events).queue.home [] (after events).queue.workers []
    ((after events).queue.lines.foldr insert []) hg.workers.sized
    (fun l hl v hv hc => ((hg.lines l ((sort_perm _).mem_iff.mp hl)).able _).mpr ⟨v, hv, rfl, hc⟩) (fun _ h => nomatch h)
  refine (this s hs w hw hh hc).imp_right fun h => h.imp (fun h => ?_) fun h => ?_
  · exact place_open_mono rfl rfl hz' hz' (fun _ _ h => h) (fun k hk => by
      obtain ⟨b, hb, h1, h2⟩ := mem_holdsOf.mp hk
      exact mem_holdsOf.mpr ⟨b, List.mem_reverse.mpr hb, h1, h2⟩) h
  · exact closed_mono (fun _ h => h) rfl (fun b hb => ⟨b, List.mem_reverse.mpr hb, rfl, rfl, rfl⟩) (Nat.le_refl _) h

/-! ## Who is before an action that says `exclusive` -/

/-- What starts in a round could run on its worker. -/
theorem round_could (freed : List Nat) (home : Nat → Option Nat) (stuck : List Line) (workers : List Worker)
    (now : List Start) (todo : List Line) (hn : ∀ s ∈ now, couldRun s.worker.shape s.request = true) :
    ∀ s ∈ (round freed home stuck workers now todo).starts, couldRun s.worker.shape s.request = true := by
  induction stuck, workers, now, todo using round.induct (freed := freed) (home := home) with
  | case1 stuck workers now => rw [round]; exact hn
  | case2 stuck workers now l todo holds hf ih =>
    rw [round]; simp only [show l.place home stuck workers = none from hf]; exact ih hn
  | case3 stuck workers now l todo w gets hf s hn' ih =>
    rw [round]
    simp only [show l.place home stuck workers = some (w, gets) from hf]
    split
    case h_2 => simp_all
    exact ih (List.forall_mem_cons.mpr ⟨couldRun_of_place (placed_some hf).2.2.1, hn⟩)
  | case4 stuck workers now l todo w gets hf s m hn' ih =>
    rw [round]
    simp only [show l.place home stuck workers = some (w, gets) from hf]
    split
    case h_1 => simp_all
    next m' hn2 =>
    obtain rfl : m = m' := Option.some.inj (hn'.symm.trans hn2)
    exact ih (List.forall_mem_cons.mpr ⟨couldRun_of_place (placed_some hf).2.2.1, hn⟩)

/-- What an event adds to what is remembered: the action that comes, and what starts. Nothing is taken from it. -/
theorem history_grows (h : History) (e : Event) :
    (∀ p ∈ (h.next e).arrived, p ∈ h.arrived ∨ p.1 = h.queue.nextAction) ∧ (∀ p ∈ h.arrived, p ∈ (h.next e).arrived) ∧
    (∀ p ∈ (h.next e).claimed, p ∈ h.claimed ∨ p.1 = h.queue.nextAction) ∧ (∀ p ∈ h.claimed, p ∈ (h.next e).claimed) ∧
    (∀ s ∈ h.starts, s ∈ (h.next e).starts) ∧ (∀ a ∈ h.left, a ∈ (h.next e).left) ∧
    ∀ r ∈ (h.next e).running, r ∈ h.running ∨ (e = .start ∧ r ∈ h.queue.start.2) := by
  cases e with
  | arrive request said =>
    refine ⟨fun p hp => ?_, fun p hp => .tail _ hp, fun p hp => ?_, fun p hp => ?_, fun _ h => h, fun _ h => h, fun _ h => .inl h⟩
    · exact (List.mem_cons.mp hp).elim (fun e => .inr (by rw [e])) .inl
    · simp only [History.next] at hp
      split at hp
      · exact (List.mem_cons.mp hp).elim (fun e => .inr (by rw [e])) .inl
      · exact .inl hp
    · simp only [History.next]
      split
      · exact .tail _ hp
      · exact hp
  | leave action =>
    refine ⟨fun _ h => .inl h, fun _ h => h, fun _ h => .inl h, fun _ h => h, fun _ h => h, fun a ha => ?_,
      fun r hr => .inl (List.mem_filter.mp hr).1⟩
    simp only [History.next]; split
    · exact .tail _ ha
    · exact ha
  | join shape => exact ⟨fun _ h => .inl h, fun _ h => h, fun _ h => .inl h, fun _ h => h, fun _ h => h, fun _ h => h, fun _ h => .inl h⟩
  | lose worker =>
    exact ⟨fun _ h => .inl h, fun _ h => h, fun _ h => .inl h, fun _ h => h, fun _ h => h, fun _ h => h,
      fun r hr => .inl (List.mem_filter.mp hr).1⟩
  | start =>
    refine ⟨fun _ h => .inl h, fun _ h => h, fun _ h => .inl h, fun _ h => h, fun s hs => List.mem_append_right _ hs,
      fun _ h => h, fun r hr => ?_⟩
    exact (List.mem_append.mp hr).elim (fun h => .inr ⟨rfl, h⟩) .inl

theorem after_and (events : List Event) (e : Event) : after (events ++ [e]) = (after events).next e := by simp [after]

/-- What waits after an event, and had come before it, waited before it. -/
theorem waited_before (events : List Event) (e : Event) {b : Nat} {r : device_request} (h : (after (events ++ [e])).waits b r)
    (hb : b < (after events).queue.nextAction) : (after events).waits b r := by
  obtain ⟨h1, h2, h3⟩ := what_waits _ h
  rw [after_and] at h1 h2 h3
  obtain ⟨g1, -, -, -, g5, g6, -⟩ := history_grows (after events) e
  have h4 : (b, r) ∈ (after events).arrived := (g1 _ h1).resolve_right fun e => by simp only at e; omega
  rcases nothing_forgotten events _ h4 with h | ⟨s, hs, e⟩ | h
  · exact h
  · exact absurd e (h3 s (g5 s hs))
  · exact absurd (g6 b h) h2

/-- The worker of what starts next is there after that, with the shape that the start says. -/
theorem start_worker (events : List Event) {s : Start} (hs : s ∈ (after events).queue.start.2) :
    ∃ v ∈ (after (events ++ [.start])).queue.workers, v.id = s.worker.id ∧ v.shape = s.worker.shape := by
  obtain ⟨-, hsame, h3⟩ := start_same (after events).queue
  have h4 := (h3 s hs).2
  have hq : (after (events ++ [.start])).queue = (after events).queue.start.1 := by rw [after_start]; rfl
  rw [← hsame, ← hq] at h4
  obtain ⟨v, hv, e⟩ := List.mem_map.mp h4
  exact ⟨v, hv, (Prod.mk.inj e).1, (Prod.mk.inj e).2⟩

/-- Whoever is before an action that waits with a claim, on a worker that could run it, after an event, was so before the event:
an action with a claim of another key that runs there ran there already, or is older and waited for what that worker could run;
and one that is older and waits for that did so already. -/
theorem before_was_before (events : List Event) (e : Event) {a b : Nat} {k k' : Affinity.Key} {w : Worker} {r r' : device_request}
    (ha : (after events).waits a r) (hak : (a, k) ∈ (after events).claimed) (ha' : (after (events ++ [e])).waits a r')
    (hw : w ∈ (after (events ++ [e])).queue.workers) (hc : couldRun w.shape r = true) (hne : k' ≠ k) :
    (∀ s ∈ (after (events ++ [e])).running, s.action = b → s.worker.id = w.id → s.claim = some k' →
      s ∈ (after events).running ∨ (b < a ∧ ∃ l ∈ (after events).queue.lines,
        b ∈ l.waiting ∧ l.claim = some k' ∧ couldRun w.shape l.request = true)) ∧
    (∀ l' ∈ (after (events ++ [e])).queue.lines, b ∈ l'.waiting → b < a → l'.claim = some k' →
      couldRun w.shape l'.request = true → ∃ l ∈ (after events).queue.lines,
        b ∈ l.waiting ∧ l.claim = some k' ∧ couldRun w.shape l.request = true) := by
  have hg := after_good events
  have hg' := after_good (events ++ [e])
  have hc0 := after_claimed events
  have hc' := after_claimed (events ++ [e])
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := history_grows (after events) e
  rw [← after_and] at g1 g2 g3 g4 g5 g6 g7
  obtain ⟨la, hla, ha1, rfl⟩ := ha
  have hknown := waiting_known hg hla ha1
  constructor
  · intro s hs hsb hsw hsk
    rcases g7 s hs with h | ⟨rfl, hs'⟩
    · exact .inl h
    right
    obtain ⟨la', hla', ha2, rfl⟩ := ha'
    -- After the round it waits with the same claim, for the same.
    have hk2 : la'.claim = some k := (hc'.lines la' hla' a ha2 k).mpr (g4 _ hak)
    have hr2 : la'.request = la.request := by
      have := one_request hg'.numbers ((hg'.lines la' hla').asked a ha2) (g2 _ ((hg.lines la hla).asked a ha1)) rfl
      exact (Prod.mk.inj this).2
    obtain ⟨v, hv, e1, e2⟩ := start_worker events hs'
    obtain rfl := unique_id hg'.workers.ids hv hw (e1.trans hsw)
    have hne' : b ≠ a := fun e => hg'.fresh la' hla' a ha2 s (hg'.ran s hs) (hsb.trans e)
    by_cases hlt : a < b
    · have := keys_take_turns events hs' hsk hla' ha2 (hsb ▸ hlt) hk2 (Ne.symm hne)
      rw [← e2, hr2, hc] at this; cases this
    · obtain ⟨l, hl, h1, h2⟩ := (start_claims (after events).queue).2 s hs'
      refine ⟨by omega, l, hl, hsb ▸ h1, h2.trans hsk, ?_⟩
      have h3 := one_request hg'.numbers (g2 _ ((hg.lines l hl).asked _ h1)) (hg'.does s (hg'.ran s hs)).1 rfl
      rw [(Prod.mk.inj h3).2, e2]
      exact round_could _ _ [] _ [] _ (fun _ h => nomatch h) s hs'
  · intro l' hl' hb hlt hk' hcr
    obtain ⟨l, hl, h1, h2⟩ := waited_before events e ⟨l', hl', hb, rfl⟩ (by omega)
    refine ⟨l, hl, h1, ?_, h2 ▸ hcr⟩
    have h3 := (hc'.lines l' hl' b hb k').mp hk'
    exact (hc0.lines l hl b h1 k').mpr ((g3 _ h3).resolve_right fun e => by simp only at e; omega)

end Schedule
