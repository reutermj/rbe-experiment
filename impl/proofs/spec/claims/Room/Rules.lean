module

public import spec.claims.Room.Rules
public import Std.Data.TreeMap.Lemmas
import all spec.claims.Room.Rules

/-! What is so after any steps of `Room.State`, in Lean: `impl.proofs.spec.claims.Room` proves the properties from that. -/

public section

namespace Room

def roomSum (t : Std.TreeMap Nat Nat) : Nat := (t.toList.map fun p => p.2).sum

theorem nodup (t : Std.TreeMap Nat Nat) : t.toList.Nodup :=
  t.distinct_keys_toList.imp fun h he => by simp [he] at h

theorem roomSum_erase {t : Std.TreeMap Nat Nat} {i n : Nat} (h : t[i]? = some n) : roomSum t = n + roomSum (t.erase i) := by
  have hp : t.toList.Perm ((i, n) :: (t.erase i).toList) := by
    rw [List.perm_ext_iff_of_nodup (nodup t)]
    · intro ⟨a, b⟩
      simp only [List.mem_cons, Std.TreeMap.mem_toList_iff_getElem?_eq_some, Std.TreeMap.getElem?_erase, Prod.mk.injEq,
        Std.LawfulEqCmp.compare_eq_iff_eq]
      by_cases ha : i = a
      · subst ha; simp [h, eq_comm]
      · simp [ha, Ne.symm ha]
    · refine List.nodup_cons.mpr ⟨?_, nodup _⟩
      simp [Std.TreeMap.mem_toList_iff_getElem?_eq_some]
  simp only [roomSum]
  rw [(hp.map _).sum_nat]; simp

theorem roomSum_insert {t : Std.TreeMap Nat Nat} {i : Nat} (n : Nat) (h : t[i]? = none) : roomSum (t.insert i n) = n + roomSum t := by
  rw [roomSum_erase (t := t.insert i n) (i := i) (n := n) (by simp)]
  congr 1
  simp only [roomSum]
  refine (List.Perm.map _ ((List.perm_ext_iff_of_nodup (nodup _) (nodup _)).mpr fun ⟨a, b⟩ => ?_)).sum_nat
  simp only [Std.TreeMap.mem_toList_iff_getElem?_eq_some, Std.TreeMap.getElem?_erase, Std.TreeMap.getElem?_insert,
    Std.LawfulEqCmp.compare_eq_iff_eq]
  by_cases ha : i = a
  · subst ha; simp [h]
  · simp [ha]

/-- What is so of a state before those are let in that wait, which are `l`. -/
structure Sound (s : State) (l : List Waiter) : Prop where
  taken : s.taken ≤ s.limit
  total : roomSum s.given = s.taken
  sizes : ∀ w ∈ l, w.size ≤ s.limit
  fresh : ∀ w ∈ l, w.id < s.next ∧ s.given[w.id]? = none
  known : ∀ i n, s.given[i]? = some n → i < s.next
  sorted : l.Pairwise (·.id < ·.id)
  few : l.length ≤ maxWaiting

/-- What is so after any steps. -/
structure Good (s : State) : Prop extends Sound s s.waiting where
  first : ∀ w rest, s.waiting = w :: rest → s.limit < s.taken + w.size

/-- What letting in does: the first ones of `l` have their room then, and the others wait. -/
structure LetIn (s : State) (l : List Waiter) (r : State × List Told) (front : List Waiter) : Prop where
  all : l = front ++ r.1.waiting
  told : r.2 = front.map (.given ·.id)
  given : ∀ w ∈ front, r.1.given[w.id]? = some w.size
  others : ∀ i, (∀ w ∈ front, w.id ≠ i) → r.1.given[i]? = s.given[i]?
  limit : r.1.limit = s.limit
  next : r.1.next = s.next

theorem Sound.give {s : State} {w : Waiter} {l : List Waiter} (h : Sound s (w :: l)) (hf : s.taken + w.size ≤ s.limit) :
    Sound (s.give w.id w.size) l := by
  have hw := h.fresh w (by simp)
  have hs := List.pairwise_cons.mp h.sorted
  refine ⟨hf, ?_, fun v hv => h.sizes v (by simp [hv]), fun v hv => ?_, fun i n hi => ?_, hs.2, ?_⟩
  · simp only [State.give, roomSum_insert w.size hw.2, h.total]; omega
  · have hne : w.id ≠ v.id := Nat.ne_of_lt (hs.1 v hv)
    have hv := h.fresh v (by simp [hv])
    exact ⟨hv.1, by simp [State.give, Std.TreeMap.getElem?_insert, hne, hv.2]⟩
  · simp only [State.give, Std.TreeMap.getElem?_insert, Std.LawfulEqCmp.compare_eq_iff_eq] at hi
    split at hi
    · next he => subst he; exact hw.1
    · exact h.known i n hi
  · have := h.few; simp only [List.length_cons] at this; omega

theorem letIn_spec (l : List Waiter) : ∀ s : State, Sound s l → Good (s.letIn l).1 ∧ ∃ front, LetIn s l (s.letIn l) front := by
  induction l with
  | nil =>
    intro s h
    exact ⟨⟨⟨h.taken, h.total, by simp [State.letIn], by simp [State.letIn], h.known, by simp [State.letIn], by simp [State.letIn]⟩,
      by simp [State.letIn]⟩, [], by simp [State.letIn], by simp [State.letIn], by simp, by simp [State.letIn], rfl, rfl⟩
  | cons w l ih =>
    intro s h
    by_cases hf : s.taken + w.size ≤ s.limit
    · have hg := h.give hf
      obtain ⟨good, front, hl⟩ := ih _ hg
      have he : s.letIn (w :: l) = (((s.give w.id w.size).letIn l).1, .given w.id :: ((s.give w.id w.size).letIn l).2) := by
        simp [State.letIn, hf]
      have hs := List.pairwise_cons.mp h.sorted
      have hn : ∀ v ∈ front, v.id ≠ w.id := fun v hv => by
        have := hs.1 v (by rw [hl.all]; simp [hv]); omega
      rw [he]
      refine ⟨good, w :: front, ?_, by simp [hl.told], ?_, ?_, hl.limit, hl.next⟩
      · simp only [List.cons_append, List.cons.injEq, true_and]; exact hl.all
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hv
        · rw [hl.others _ hn]; simp [State.give]
        · exact hl.given v hv
      · intro i hi
        rw [hl.others i fun v hv => hi v (by simp [hv])]
        have := hi w (by simp)
        simp [State.give, Std.TreeMap.getElem?_insert, this]
    · have he : s.letIn (w :: l) = ({ s with waiting := w :: l }, []) := by simp [State.letIn, hf]
      rw [he]
      refine ⟨⟨⟨h.taken, h.total, h.sizes, h.fresh, h.known, h.sorted, h.few⟩, ?_⟩, [], by simp, by simp, by simp, by simp, rfl, rfl⟩
      intro v rest hv
      simp only [List.cons.injEq] at hv
      obtain ⟨rfl, rfl⟩ := hv
      show s.limit < s.taken + w.size
      omega

theorem free_sound {s : State} (h : Sound s s.waiting) (i : Nat) : Sound (s.free i) (s.free i).waiting := by
  unfold State.free
  split
  · exact h
  · next n hn =>
    have ht := roomSum_erase hn
    have := h.total; have := h.taken
    refine ⟨by simp only; omega, by simp only; omega, h.sizes, fun w hw => ⟨(h.fresh w hw).1, ?_⟩, fun j m hj => ?_, h.sorted, h.few⟩
    · simp only [Std.TreeMap.getElem?_erase]; split <;> simp [(h.fresh w hw).2]
    · simp only [Std.TreeMap.getElem?_erase] at hj
      split at hj
      · simp at hj
      · exact h.known j m hj

@[simp] theorem free_waiting (s : State) (i : Nat) : (s.free i).waiting = s.waiting := by unfold State.free; split <;> rfl
@[simp] theorem free_limit (s : State) (i : Nat) : (s.free i).limit = s.limit := by unfold State.free; split <;> rfl
@[simp] theorem free_next (s : State) (i : Nat) : (s.free i).next = s.next := by unfold State.free; split <;> rfl

theorem free_given (s : State) (i j : Nat) : (s.free i).given[j]? = if i = j then none else s.given[j]? := by
  unfold State.free
  split
  · next h => split <;> simp_all
  · simp [Std.TreeMap.getElem?_erase]

theorem Sound.filter {s : State} {l : List Waiter} (h : Sound s l) (p : Waiter → Bool) : Sound s (l.filter p) :=
  ⟨h.taken, h.total, fun w hw => h.sizes w (List.mem_filter.mp hw).1, fun w hw => h.fresh w (List.mem_filter.mp hw).1, h.known,
    h.sorted.filter _, Nat.le_trans (List.length_filter_le ..) h.few⟩

/-- What is so of a step that only has some not wait any more, and lets in others: `gone` says who. -/
structure Parted (s : State) (gone : Waiter → Bool) (r : State × List Told) (front : List Waiter) : Prop where
  all : s.waiting.filter (!gone ·) = front ++ r.1.waiting
  told : r.2 = (s.waiting.filter gone).map (.refused ·.id) ++ front.map (.given ·.id)
  given : ∀ w ∈ front, r.1.given[w.id]? = some w.size
  others : ∀ i, (∀ w ∈ front, w.id ≠ i) → r.1.given[i]? = s.given[i]?
  limit : r.1.limit = s.limit
  next : r.1.next = s.next

theorem without_spec {s : State} (h : Sound s s.waiting) (gone : Waiter → Bool) :
    Good (s.without gone).1 ∧ ∃ front, Parted s gone (s.without gone) front := by
  obtain ⟨good, front, hl⟩ := letIn_spec _ s (h.filter (!gone ·))
  exact ⟨good, front, hl.all, by simp [State.without, hl.told], hl.given, hl.others, hl.limit, hl.next⟩

theorem step_good {s : State} (h : Good s) (e : Event) : Good (s.step e).1 := by
  cases e with
  | ask size =>
    have hk : ∀ i n, s.given[i]? = some n → i < s.next + 1 := fun i n hi => by have := h.known i n hi; omega
    have hf : ∀ w ∈ s.waiting, w.id < s.next + 1 ∧ s.given[w.id]? = none := fun w hw => by
      have := h.fresh w hw; exact ⟨by omega, this.2⟩
    have hn : s.given[s.next]? = none := by
      cases hx : s.given[s.next]? with
      | none => rfl
      | some n => have := h.known _ _ hx; omega
    simp only [State.step]
    split
    · exact ⟨⟨h.taken, h.total, h.sizes, hf, hk, h.sorted, h.few⟩, h.first⟩
    · next hs =>
      split
      · next hg =>
        simp only [Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq] at hg
        have : Sound { s with next := s.next + 1 } [{ id := s.next, size }] :=
          ⟨h.taken, h.total, by simp; omega, by intro w hw; simp at hw; subst hw; exact ⟨by simp, hn⟩, hk, by simp, by simp [maxWaiting]⟩
        have hg' := this.give hg.2
        exact ⟨⟨hg'.taken, hg'.total, by simp [State.give, hg.1], by simp [State.give, hg.1], hg'.known, by simp [State.give, hg.1],
          by simp [State.give, hg.1]⟩, by simp [State.give, hg.1]⟩
      · next hg =>
        split
        · exact ⟨⟨h.taken, h.total, h.sizes, hf, hk, h.sorted, h.few⟩, h.first⟩
        · next hm =>
          refine ⟨⟨h.taken, h.total, ?_, ?_, hk, ?_, by simp only [List.length_append, List.length_singleton]; omega⟩, ?_⟩
          · intro w hw
            rcases List.mem_append.mp hw with hw | hw
            · exact h.sizes w hw
            · simp only [List.mem_singleton] at hw; subst hw; simp only; omega
          · intro w hw
            rcases List.mem_append.mp hw with hw | hw
            · exact hf w hw
            · simp only [List.mem_singleton] at hw; subst hw; exact ⟨by simp, hn⟩
          · refine List.pairwise_append.mpr ⟨h.sorted, by simp, fun a ha b hb => ?_⟩
            simp only [List.mem_singleton] at hb; subst hb; exact (h.fresh a ha).1
          · intro w rest hw
            simp only at hw ⊢
            cases hl : s.waiting with
            | nil =>
              simp [hl] at hw hg
              obtain ⟨rfl, rfl⟩ := hw; simp only; omega
            | cons v vs =>
              simp only [hl, List.cons_append, List.cons.injEq] at hw
              obtain ⟨rfl, -⟩ := hw; exact h.first v vs hl
  | done i => exact (without_spec (free_sound h.toSound i) _).1
  | left i => exact (without_spec h.toSound _).1

theorem new_good (limit : Nat) : Good { limit } :=
  ⟨⟨Nat.zero_le _, rfl, by simp, by simp, by simp, by simp, by simp⟩, by simp⟩

theorem after_append (limit : Nat) (events : List Event) (e : Event) :
    after limit (events ++ [e]) = ((after limit events).step e).1 := by simp [after]

theorem after_good (limit : Nat) (events : List Event) : Good (after limit events) := by
  unfold after
  generalize hs : ({ limit } : State) = s
  have h : Good s := hs ▸ new_good limit
  clear hs
  induction events generalizing s with
  | nil => exact h
  | cons e es ih => exact ih _ (step_good h e)

theorem step_limit (s : State) (h : Good s) (e : Event) : (s.step e).1.limit = s.limit := by
  cases e with
  | ask size =>
    simp only [State.step]
    repeat' split
    all_goals rfl
  | done i => obtain ⟨_, _, hp⟩ := without_spec (free_sound h.toSound i) (·.id == i); exact hp.limit.trans (free_limit s i)
  | left i => obtain ⟨_, _, hp⟩ := without_spec h.toSound (·.id == i); exact hp.limit

theorem after_limit (limit : Nat) (events : List Event) : (after limit events).limit = limit := by
  unfold after
  generalize hs : ({ limit } : State) = s
  have h : Good s := hs ▸ new_good limit
  have hl : s.limit = limit := hs ▸ rfl
  clear hs
  induction events generalizing s with
  | nil => exact hl
  | cons e es ih => exact ih _ (step_good h e) (by rw [step_limit s h e, hl])

theorem id_eq {l : List Waiter} (hs : l.Pairwise (·.id < ·.id)) {v w : Waiter} (hv : v ∈ l) (hw : w ∈ l) (h : v.id = w.id) :
    v = w := by
  induction l with
  | nil => simp at hv
  | cons u l ih =>
    have hs := List.pairwise_cons.mp hs
    rcases List.mem_cons.mp hv with rfl | hv <;> rcases List.mem_cons.mp hw with rfl | hw
    · rfl
    · exact absurd h (Nat.ne_of_lt (hs.1 w (by assumption)))
    · exact absurd h.symm (Nat.ne_of_lt (hs.1 v (by assumption)))
    · exact ih hs.2 hv hw

/-- What became of a call that waited. -/
inductive Fate (r : State × List Told) (w : Waiter) : Prop where
  | waits (h : w ∈ r.1.waiting) (g : Told.given w.id ∉ r.2) (f : Told.refused w.id ∉ r.2)
  | given (h : ∀ v ∈ r.1.waiting, v.id ≠ w.id) (g : Told.given w.id ∈ r.2) (f : Told.refused w.id ∉ r.2)
      (has : r.1.given[w.id]? = some w.size)
  | refused (h : ∀ v ∈ r.1.waiting, v.id ≠ w.id) (g : Told.given w.id ∉ r.2) (f : Told.refused w.id ∈ r.2)
      (has : r.1.given[w.id]? = none)

theorem Parted.front_mem {s : State} {gone : Waiter → Bool} {r : State × List Told} {front : List Waiter} (h : Parted s gone r front)
    {v : Waiter} (hv : v ∈ front) : v ∈ s.waiting ∧ gone v = false := by
  have : v ∈ s.waiting.filter (!gone ·) := by rw [h.all]; simp [hv]
  simpa using this

theorem Parted.waiting_mem {s : State} {gone : Waiter → Bool} {r : State × List Told} {front : List Waiter} (h : Parted s gone r front)
    {v : Waiter} (hv : v ∈ r.1.waiting) : v ∈ s.waiting ∧ gone v = false := by
  have : v ∈ s.waiting.filter (!gone ·) := by rw [h.all]; simp [hv]
  simpa using this

theorem Parted.fate {s : State} {gone : Waiter → Bool} {r : State × List Told} {front : List Waiter} (h : Parted s gone r front)
    (hs : Sound s s.waiting) {w : Waiter} (hw : w ∈ s.waiting) : Fate r w ∧ (Told.refused w.id ∈ r.2 ↔ gone w = true) := by
  have hf : ∀ v ∈ front, v.id = w.id → v = w := fun v hv he => id_eq hs.sorted (h.front_mem hv).1 hw he
  have hr : ∀ v ∈ r.1.waiting, v.id = w.id → v = w := fun v hv he => id_eq hs.sorted (h.waiting_mem hv).1 hw he
  have hgiven : Told.given w.id ∈ r.2 ↔ w ∈ front := by
    rw [h.told]; simp only [List.mem_append, List.mem_map, reduceCtorEq, and_false, exists_false, false_or, Told.given.injEq]
    exact ⟨fun ⟨v, hv, he⟩ => hf v hv he ▸ hv, fun hv => ⟨w, hv, rfl⟩⟩
  have hrefused : Told.refused w.id ∈ r.2 ↔ gone w = true := by
    rw [h.told]
    simp only [List.mem_append, List.mem_map, reduceCtorEq, and_false, exists_false, or_false, Told.refused.injEq, List.mem_filter]
    exact ⟨fun ⟨v, hv, he⟩ => id_eq hs.sorted hv.1 hw he ▸ hv.2, fun hg => ⟨w, ⟨hw, hg⟩, rfl⟩⟩
  refine ⟨?_, hrefused⟩
  cases hg : gone w with
  | true =>
    have hn : w ∉ front := fun hv => by simp [(h.front_mem hv).2] at hg
    refine .refused (fun v hv he => ?_) (fun hx => hn (hgiven.mp hx)) (hrefused.mpr hg) ?_
    · have := (h.waiting_mem hv).2; rw [hr v hv he, hg] at this; simp at this
    · rw [h.others _ fun v hv he => hn (hf v hv he ▸ hv)]; exact (hs.fresh w hw).2
  | false =>
    have hr' : Told.refused w.id ∉ r.2 := by rw [hrefused, hg]; simp
    have hm : w ∈ front ++ r.1.waiting := by rw [← h.all]; simp [hw, hg]
    have hd : ∀ v ∈ front, ∀ u ∈ r.1.waiting, v.id < u.id := by
      have := hs.sorted.filter (!gone ·)
      rw [h.all] at this
      exact (List.pairwise_append.mp this).2.2
    rcases List.mem_append.mp hm with hm | hm
    · exact .given (fun v hv he => by have := hd w hm v hv; omega) (hgiven.mpr hm) hr' (h.given w hm)
    · exact .waits hm (fun hx => by have := hd w (hgiven.mp hx) w hm; omega) hr'

/-- Whether an event has a call that waits not wait any more. -/
def Event.ends (e : Event) (w : Waiter) : Bool := match e with
  | .ask .. => false
  | .done i | .left i => w.id == i

theorem step_fate {s : State} (h : Good s) (e : Event) {w : Waiter} (hw : w ∈ s.waiting) :
    Fate (s.step e) w ∧ (Told.refused w.id ∈ (s.step e).2 ↔ e.ends w = true) := by
  cases e with
  | ask size =>
    have hn : w.id ≠ s.next := Nat.ne_of_lt (h.fresh w hw).1
    have he : s.waiting.isEmpty = false := by cases hl : s.waiting <;> simp_all
    simp only [State.step, he, Bool.false_and, Bool.false_eq_true, if_false, Event.ends, iff_false]
    repeat' split
    all_goals refine ⟨.waits ?_ ?_ ?_, ?_⟩ <;> simp [hw, hn]
  | done i =>
    obtain ⟨_, front, hp⟩ := without_spec (free_sound h.toSound i) (·.id == i)
    exact hp.fate (free_sound h.toSound i) (by simpa using hw)
  | left i => obtain ⟨_, front, hp⟩ := without_spec h.toSound (·.id == i); exact hp.fate h.toSound hw

/-- A call that has room keeps it, but for one that is done, which has none. -/
theorem Parted.keeps {s : State} {gone : Waiter → Bool} {r : State × List Told} {front : List Waiter} (h : Parted s gone r front)
    (hs : Sound s s.waiting) {i n : Nat} (hi : s.given[i]? = some n) : r.1.given[i]? = some n := by
  rw [h.others i fun w hw he => ?_]; exact hi
  have := (hs.fresh w (h.front_mem hw).1).2; rw [he, hi] at this; simp at this

theorem step_keeps {s : State} (h : Good s) (e : Event) {i n : Nat} (hi : s.given[i]? = some n) (hd : e ≠ .done i) :
    (s.step e).1.given[i]? = some n := by
  cases e with
  | ask size =>
    have hn : s.next ≠ i := (Nat.ne_of_lt (h.known i n hi)).symm
    simp only [State.step]
    repeat' split
    all_goals simp [State.give, Std.TreeMap.getElem?_insert, hi, hn]
  | done j =>
    have hj : j ≠ i := fun he => hd (he ▸ rfl)
    obtain ⟨_, front, hp⟩ := without_spec (free_sound h.toSound j) (·.id == j)
    exact hp.keeps (free_sound h.toSound j) (by rw [free_given, if_neg hj]; exact hi)
  | left j => obtain ⟨_, front, hp⟩ := without_spec h.toSound (·.id == j); exact hp.keeps h.toSound hi

theorem step_done {s : State} (h : Good s) {i n : Nat} (hi : s.given[i]? = some n) :
    (s.step (.done i)).1.given[i]? = none ∧ ∀ w ∈ (s.step (.done i)).1.waiting, w.id ≠ i := by
  obtain ⟨_, front, hp⟩ := without_spec (free_sound h.toSound i) (·.id == i)
  have hw : ∀ w ∈ s.waiting, w.id ≠ i := fun w hw he => by have := (h.fresh w hw).2; rw [he, hi] at this; simp at this
  refine ⟨?_, fun w hm => hw w (by simpa using (hp.waiting_mem hm).1)⟩
  have := hp.others i fun w hm => hw w (by simpa using (hp.front_mem hm).1)
  simp only [State.step]; rw [this, free_given]; simp

/-- Of two that wait, the earlier one does not wait any more once the later one has room. -/
theorem Parted.order {s : State} {gone : Waiter → Bool} {r : State × List Told} {front : List Waiter} (h : Parted s gone r front)
    (hs : Sound s s.waiting) {v w : Waiter} (hw : w ∈ s.waiting) (hv : v ∈ r.1.waiting) (hl : v.id < w.id) :
    r.1.given[w.id]? = none := by
  rw [h.others _ fun u hu he => ?_]; exact (hs.fresh w hw).2
  have := hs.sorted.filter (!gone ·)
  rw [h.all] at this
  have := (List.pairwise_append.mp this).2.2 u hu v hv
  omega

theorem step_order {s : State} (h : Good s) (e : Event) {v w : Waiter} (hw : w ∈ s.waiting) (hv : v ∈ (s.step e).1.waiting)
    (hl : v.id < w.id) : (s.step e).1.given[w.id]? = none := by
  cases e with
  | ask size =>
    have he : s.waiting.isEmpty = false := by cases hl : s.waiting <;> simp_all
    have := (h.fresh w hw).2
    simp only [State.step, he, Bool.false_and, Bool.false_eq_true, if_false]
    repeat' split
    all_goals exact this
  | done j =>
    obtain ⟨_, front, hp⟩ := without_spec (free_sound h.toSound j) (·.id == j)
    exact hp.order (free_sound h.toSound j) (by simpa using hw) hv hl
  | left j => obtain ⟨_, front, hp⟩ := without_spec h.toSound (·.id == j); exact hp.order h.toSound hw hv hl

end Room
