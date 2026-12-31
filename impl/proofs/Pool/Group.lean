module

public import spec.claims.Pool.Group
import all spec.claims.Pool.Group

/-! Proof of what `spec.claims.Claims` says of an action on several machines. -/

public section

namespace Pool.Group

@[simp] theorem begun_append (a b : List Effect) : begun (a ++ b) = begun a ++ begun b := by simp [begun]
@[simp] theorem begun_nil : begun [] = [] := by simp [begun]
@[simp] theorem begun_begin (go : Bool) (l : List Effect) : begun (.begin go :: l) = go :: begun l := by simp [begun]
@[simp] theorem begun_stop (l : List Effect) : begun (.stop :: l) = begun l := by simp [begun]
@[simp] theorem begun_withdraw (l : List Effect) : begun (.withdraw :: l) = begun l := by simp [begun]
@[simp] theorem begun_answer (f : Final) (l : List Effect) : begun (.answer f :: l) = begun l := by simp [begun]
@[simp] theorem answers_append (a b : List Effect) : answers (a ++ b) = answers a ++ answers b := by simp [answers]
@[simp] theorem answers_nil : answers [] = [] := by simp [answers]
@[simp] theorem answers_begin (go : Bool) (l : List Effect) : answers (.begin go :: l) = answers l := by simp [answers]
@[simp] theorem answers_stop (l : List Effect) : answers (.stop :: l) = answers l := by simp [answers]
@[simp] theorem answers_withdraw (l : List Effect) : answers (.withdraw :: l) = answers l := by simp [answers]
@[simp] theorem answers_answer (f : Final) (l : List Effect) : answers (.answer f :: l) = f :: answers l := by
  simp [answers]

/-- What is so at all times, but that the answer is there once all have said something, which is so after each step. -/
structure Inv (s : State) (done : List Effect) : Prop where
  begins : begun done = s.began.toList
  answered : answers done = s.final.toList
  stops : .stop ∈ done ↔ s.stopping = true
  withdraws : .withdraw ∈ done ↔ s.withdrawn = true
  ready : s.ready.Nodup ∧ (∀ r ∈ s.ready, r < s.count) ∧ (s.began = some true → s.ready.length = s.count)
  early : s.began = none → s.said = []
  time : s.final.isSome → s.allSaid = true
  all : s.final = some .all → s.began = some true ∧ ∀ p ∈ s.said, p.2 ≠ .unwanted
  failed : s.began = some true → (∃ p ∈ s.said, p.2 ≠ .succeeded) → s.stopping = true
  left : s.left = true → s.began.isSome ∧ s.stopping = true ∧ s.withdrawn = true

variable {s : State} {done : List Effect}

theorem said_of_all (h : s.allSaid = true) {rank : Nat} (hr : rank < s.count) : s.said.any (·.1 == rank) = true := by
  simp only [State.allSaid, List.all_eq_true, List.mem_range] at h
  exact h rank hr

/-- Calling it off, whatever was said before. -/
theorem callOff_inv (h1 : begun done = s.began.toList) (h2 : answers done = s.final.toList)
    (h3 : .stop ∈ done ↔ s.stopping = true) (h4 : .withdraw ∈ done ↔ s.withdrawn = true)
    (h5 : s.ready.Nodup ∧ (∀ r ∈ s.ready, r < s.count) ∧ (s.began = some true → s.ready.length = s.count))
    (h7 : s.final.isSome → s.allSaid = true)
    (h8 : s.final = some .all → s.began = some true ∧ ∀ p ∈ s.said, p.2 ≠ .unwanted) :
    Inv s.callOff.1 (done ++ s.callOff.2) := by
  refine ⟨?_, ?_, ?_, ?_, ⟨h5.1, h5.2.1, ?_⟩, ?_, h7, ?_, ?_, ?_⟩
  · cases hb : s.began <;> cases hs : s.stopping <;> cases hw : s.withdrawn <;> simp [State.callOff, h1, hb, hs, hw]
  · cases hb : s.began <;> cases hs : s.stopping <;> cases hw : s.withdrawn <;> simp [State.callOff, h2, hb, hs, hw]
  · cases hb : s.began <;> cases hs : s.stopping <;> cases hw : s.withdrawn <;> simp [State.callOff, h3, hb, hs, hw]
  · cases hb : s.began <;> cases hs : s.stopping <;> cases hw : s.withdrawn <;> simp [State.callOff, h4, hb, hs, hw]
  · intro hb
    refine h5.2.2 ?_
    cases hb' : s.began <;> simp [State.callOff, hb'] at hb ⊢
    exact hb
  · intro hb; simp [State.callOff] at hb
  · intro hf
    obtain ⟨hb, hu⟩ := h8 hf
    exact ⟨by simp [State.callOff, hb], hu⟩
  · intro _ _; rfl
  · intro _; exact ⟨by simp [State.callOff], rfl, rfl⟩

theorem Inv.take (h : Inv s done) (e : Event) : Inv (s.take e).1 (done ++ (s.take e).2) := by
  have h' := h
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  cases e with
  | ready rank =>
    simp only [State.take]
    split
    · simpa using h'
    · next hc =>
      simp only [Bool.or_eq_true, not_or, Option.isSome_iff_ne_none, ne_eq, Decidable.not_not, decide_eq_true_eq,
        Nat.not_le, List.contains_iff_mem] at hc
      obtain ⟨⟨hb, hr⟩, hm⟩ := hc
      have hs := h6 hb
      have hl0 : s.left = false := by
        cases hl : s.left with
        | false => rfl
        | true => have := (h10 hl).1; simp [hb] at this
      have hf : s.final ≠ some .all := fun hf => by rw [(h8 hf).1] at hb; cases hb
      have ready' : (rank :: s.ready).Nodup ∧ ∀ r ∈ rank :: s.ready, r < s.count :=
        ⟨List.nodup_cons.mpr ⟨hm, h5.1⟩, fun r hr' => by
          rcases List.mem_cons.mp hr' with rfl | hr'
          · exact hr
          · exact h5.2.1 r hr'⟩
      split
      · next hl =>
        exact ⟨by simp [h1, hb], by simpa using h2, by simpa using h3, by simpa using h4,
          ⟨ready'.1, ready'.2, fun _ => by simpa using hl⟩, (fun hb' => by cases hb'), h7,
          fun hf' => absurd hf' hf, (fun _ ⟨p, hp, _⟩ => by rw [hs] at hp; cases hp),
          fun hl' => by rw [hl0] at hl'; cases hl'⟩
      · exact ⟨by simpa using h1, by simpa using h2, by simpa using h3, by simpa using h4,
          ⟨ready'.1, ready'.2, (fun hb' => by rw [hb] at hb'; cases hb')⟩, h6, h7, h8, h9, h10⟩
  | said rank what =>
    simp only [State.take]
    split
    · simpa using h'
    · next hc =>
      simp only [Bool.or_eq_true, not_or, decide_eq_true_eq, Nat.not_le] at hc
      obtain ⟨hr, hm⟩ := hc
      -- Nothing more is said once all have said something.
      have hf : s.final = none := by
        cases hf : s.final with
        | none => rfl
        | some f => exact absurd (said_of_all (h7 (by simp [hf])) hr) hm
      have t0 : s.final.isSome = true → False := by simp [hf]
      have a0 : s.final = some .all → False := by simp [hf]
      split
      · exact callOff_inv (s := { s with said := (rank, what) :: s.said }) h1 h2 h3 h4 h5 (fun h => (t0 h).elim)
          (fun h => (a0 h).elim)
      · next hb =>
        have hb : s.began = some true := by simpa using hb
        split
        · next hw =>
          exact ⟨by simpa using h1, by simpa using h2, by simp, by simpa using h4, h5,
            (fun hn => by rw [hb] at hn; cases hn), (fun h => (t0 h).elim), (fun h => (a0 h).elim), fun _ _ => rfl,
            fun hl => ⟨(h10 hl).1, rfl, (h10 hl).2.2⟩⟩
        · next hw =>
          refine ⟨by simpa using h1, by simpa using h2, by simpa using h3, by simpa using h4, h5,
            (fun hn => by rw [hb] at hn; cases hn), (fun h => (t0 h).elim), (fun h => (a0 h).elim), ?_, h10⟩
          intro _ ⟨p, hp, hne⟩
          rcases List.mem_cons.mp hp with rfl | hp
          · cases hs : s.stopping with
            | true => rfl
            | false => exact absurd (by simpa [hs] using hne) hw
          · exact h9 hb ⟨p, hp, hne⟩
  | lost => exact callOff_inv (s := { s with lost := true }) h1 h2 h3 h4 h5 h7 h8
  | left => exact callOff_inv (s := { s with left := true }) h1 h2 h3 h4 h5 h7 h8

/-- Once all have said something, the answer is there. -/
structure Good (s : State) (done : List Effect) : Prop extends Inv s done where
  there : s.allSaid = true → s.final.isSome

theorem Inv.finish (h : Inv s done) : Good s.finish.1 (done ++ s.finish.2) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  simp only [State.finish]
  split
  · next hc =>
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hc
    refine ⟨⟨by simpa using h1, by simp [h2, hc.1], by simpa using h3, by simpa using h4, h5, h6, fun _ => hc.2, ?_, h9,
      h10⟩, fun _ => rfl⟩
    intro hv
    have hv : s.verdict = .all := Option.some.inj hv
    simp only [State.verdict] at hv
    split at hv
    · split at hv <;> cases hv
    · next hb =>
      split at hv
      · cases hv
      · next hu =>
        refine ⟨by simpa using hb, fun p hp e => hu ?_⟩
        have hp' : p ∈ s.said := hp
        exact Bool.or_eq_true_iff.mpr (.inr (List.any_eq_true.mpr ⟨p, hp', by simp [e]⟩))
  · next hc =>
    refine ⟨⟨by simpa using h1, by simpa using h2, by simpa using h3, by simpa using h4, h5, h6, h7, h8, h9, h10⟩, ?_⟩
    intro ha
    cases hf : s.final with
    | none => simp [hf, ha] at hc
    | some f => rfl

theorem Good.step (h : Good s done) (e : Event) : Good (s.step e).1 (done ++ (s.step e).2) := by
  have := (h.toInv.take e).finish
  simpa [State.step, List.append_assoc] using this

/-- After one step or more, from anything that may be. -/
theorem steps_good (h : Inv s done) (e : Event) (events : List Event) :
    let r := (e :: events).foldl (init := (s, done)) fun (p : State × List Effect) e =>
      ((p.1.step e).1, p.2 ++ (p.1.step e).2)
    Good r.1 r.2 := by
  induction events generalizing s done e with
  | nil =>
    have := (h.take e).finish
    simpa [State.step, List.append_assoc] using this
  | cons e' events ih =>
    have := (h.take e).finish
    have h1 : Inv (s.step e).1 (done ++ (s.step e).2) := by
      simpa [State.step, List.append_assoc] using this.toInv
    exact ih h1 e'

theorem start_inv (count : Nat) : Inv { count } [] :=
  ⟨by simp, by simp, by simp, by simp, ⟨.nil, (fun _ h => nomatch h), (fun h => nomatch h)⟩, (fun _ => rfl),
    (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h), (fun h => nomatch h)⟩

theorem after_eq (count : Nat) (events : List Event) : after count events =
    events.foldl (init := (({ count } : State), [])) fun (p : State × List Effect) e =>
      ((p.1.step e).1, p.2 ++ (p.1.step e).2) := by unfold after; rfl

theorem after_inv (count : Nat) (events : List Event) : Inv (after count events).1 (after count events).2 := by
  cases events with
  | nil => exact start_inv count
  | cons e events => rw [after_eq]; exact (steps_good (start_inv count) e events).toInv

theorem after_there (count : Nat) (events : List Event) (some : events ≠ []) :
    (after count events).1.allSaid = true → (after count events).1.final.isSome := by
  cases events with
  | nil => exact absurd rfl some
  | cons e events => rw [after_eq]; exact (steps_good (start_inv count) e events).there

/-! ## What the state says of the events -/

theorem finish_same (s : State) : s.finish.1.count = s.count ∧ s.finish.1.ready = s.ready ∧ s.finish.1.said = s.said ∧
    s.finish.1.began = s.began ∧ s.finish.1.stopping = s.stopping ∧ s.finish.1.withdrawn = s.withdrawn := by
  simp only [State.finish]; split <;> simp

theorem take_from (s : State) (e : Event) : (s.take e).1.count = s.count ∧
    (∀ r ∈ (s.take e).1.ready, r ∈ s.ready ∨ e = .ready r) ∧
    (∀ p ∈ (s.take e).1.said, p ∈ s.said ∨ e = .said p.1 p.2) := by
  cases e <;> simp only [State.take, State.callOff] <;> (repeat' split) <;> simp_all

theorem step_from (s : State) (e : Event) : (s.step e).1.count = s.count ∧
    (∀ r ∈ (s.step e).1.ready, r ∈ s.ready ∨ e = .ready r) ∧
    (∀ p ∈ (s.step e).1.said, p ∈ s.said ∨ e = .said p.1 p.2) := by
  obtain ⟨h1, h2, h3, -⟩ := finish_same (s.take e).1
  obtain ⟨g1, g2, g3⟩ := take_from s e
  simp only [State.step]
  exact ⟨h1.trans g1, fun r hr => g2 r (h2 ▸ hr), fun p hp => g3 p (h3 ▸ hp)⟩

theorem callOff_said (s : State) : s.callOff.1.said = s.said := by simp [State.callOff]

/-- What is said is added, once for each machine. -/
theorem take_adds (s : State) (e : Event) : (s.take e).1.said = s.said ∨
    ∃ rank what, e = .said rank what ∧ (s.take e).1.said = (rank, what) :: s.said := by
  cases e with
  | ready rank =>
    refine .inl ?_
    simp only [State.take]
    split
    · rfl
    · split <;> rfl
  | said rank what =>
    simp only [State.take]
    split
    · exact .inl rfl
    · refine .inr ⟨rank, what, rfl, ?_⟩
      split
      · exact callOff_said _
      · split <;> rfl
  | lost => exact .inl (callOff_said _)
  | left => exact .inl (callOff_said _)

/-- Who has said something has, also later, and a machine that says something has. -/
theorem take_said (s : State) (e : Event) (rank : Nat) :
    (s.said.any (·.1 == rank) = true ∨ ∃ what, e = .said rank what ∧ rank < s.count) →
      (s.take e).1.said.any (·.1 == rank) = true := by
  rintro (h | ⟨what, rfl, hlt⟩)
  · rcases take_adds s e with e1 | ⟨r, w, -, e1⟩ <;> rw [e1]
    · exact h
    · simp [h]
  · by_cases hs : s.said.any (·.1 == rank) = true
    · rcases take_adds s (.said rank what) with e1 | ⟨r, w, -, e1⟩ <;> rw [e1]
      · exact hs
      · simp [hs]
    · have : (s.take (.said rank what)).1.said = (rank, what) :: s.said := by
        simp only [State.take]
        rw [if_neg (by simp [hs]; omega)]
        split
        · exact callOff_said _
        · split <;> rfl
      rw [this]; simp

theorem step_said (s : State) (e : Event) (rank : Nat)
    (h : s.said.any (·.1 == rank) = true ∨ ∃ what, e = .said rank what ∧ rank < s.count) :
    (s.step e).1.said.any (·.1 == rank) = true := by
  have := take_said s e rank h
  simp only [State.step]
  rw [(finish_same _).2.2.1]; exact this

/-- It is called off: it has begun or will not, and is told to stop wherever it may be. -/
def Off (s : State) : Prop := s.began.isSome ∧ s.stopping = true ∧ s.withdrawn = true

theorem take_off (s : State) (e : Event) : (Off s ∨ e = .lost ∨ e = .left) → Off (s.take e).1 := by
  cases e <;> simp only [State.take, State.callOff, Off] <;> (repeat' split) <;> simp_all

theorem step_off (s : State) (e : Event) (h : Off s ∨ e = .lost ∨ e = .left) : Off (s.step e).1 := by
  obtain ⟨-, -, -, h4, h5, h6⟩ := finish_same (s.take e).1
  have := take_off s e h
  simp only [State.step, Off] at this ⊢
  rw [h4, h5, h6]; exact this

theorem fold_from (events : List Event) (s : State) (done : List Effect) :
    let r := events.foldl (init := (s, done)) fun (p : State × List Effect) e =>
      ((p.1.step e).1, p.2 ++ (p.1.step e).2)
    r.1.count = s.count ∧ (∀ rank ∈ r.1.ready, rank ∈ s.ready ∨ .ready rank ∈ events) ∧
      (∀ p ∈ r.1.said, p ∈ s.said ∨ .said p.1 p.2 ∈ events) ∧
      ((Off s ∨ .lost ∈ events ∨ .left ∈ events) → Off r.1) ∧
      ∀ rank, (s.said.any (·.1 == rank) = true ∨ ∃ what, .said rank what ∈ events ∧ rank < s.count) →
        r.1.said.any (·.1 == rank) = true := by
  induction events generalizing s done with
  | nil => exact ⟨rfl, fun _ h => .inl h, fun _ h => .inl h, (fun h => h.elim id fun h => by simp at h),
      fun _ h => h.elim id fun ⟨_, h, _⟩ => nomatch h⟩
  | cons e events ih =>
    obtain ⟨g1, g2, g3⟩ := step_from s e
    obtain ⟨h1, h2, h3, h4, h5⟩ := ih (s.step e).1 (done ++ (s.step e).2)
    refine ⟨h1.trans g1, fun r hr => ?_, fun p hp => ?_, fun h => h4 ?_, fun rank h => h5 rank ?_⟩
    · rcases h2 r hr with h | h
      · exact (g2 r h).imp_right fun e' => by rw [e']; exact .head _
      · exact .inr (.tail _ h)
    · rcases h3 p hp with h | h
      · exact (g3 p h).imp_right fun e' => by rw [e']; exact .head _
      · exact .inr (.tail _ h)
    · rcases h with h | h | h
      · exact .inl (step_off s e (.inl h))
      · rcases List.mem_cons.mp h with rfl | h
        · exact .inl (step_off s _ (.inr (.inl rfl)))
        · exact .inr (.inl h)
      · rcases List.mem_cons.mp h with rfl | h
        · exact .inl (step_off s _ (.inr (.inr rfl)))
        · exact .inr (.inr h)
    · rcases h with h | ⟨what, h, hlt⟩
      · exact .inl (step_said s e rank (.inl h))
      · rcases List.mem_cons.mp h with rfl | h
        · exact .inl (step_said s _ rank (.inr ⟨what, rfl, hlt⟩))
        · exact .inr ⟨what, h, g1 ▸ hlt⟩

/-! ## What `spec.claims.Claims` says -/

theorem begins_together (count : Nat) (events : List Event) :
    (begun (after count events).2).length ≤ 1 ∧
    (true ∈ begun (after count events).2 →
      (after count events).1.ready.Nodup ∧ (after count events).1.ready.length = count ∧
      ∀ rank ∈ (after count events).1.ready, rank < count ∧ .ready rank ∈ events) := by
  have h := after_inv count events
  obtain ⟨hc, hr, -, -, -⟩ := fold_from events { count } []
  rw [← after_eq] at hc hr
  have hc : (after count events).1.count = count := hc
  rw [h.begins]
  refine ⟨by cases (after count events).1.began <;> simp, fun hb => ?_⟩
  have hb : (after count events).1.began = some true := by
    cases hb' : (after count events).1.began <;> simp_all
  refine ⟨h.ready.1, (h.ready.2.2 hb).trans hc, fun rank hm =>
    ⟨by have := h.ready.2.1 rank hm; rw [hc] at this; exact this, ?_⟩⟩
  exact (hr rank hm).resolve_left (fun h => nomatch h)

theorem answers_once (count : Nat) (events : List Event) (some : events ≠ []) :
    (answers (after count events).2).length ≤ 1 ∧
    ((answers (after count events).2 ≠ []) ↔ ∀ rank < count, ∃ what, .said rank what ∈ events) := by
  have h := after_inv count events
  have ht := after_there count events some
  obtain ⟨hc, -, hs, -, hk⟩ := fold_from events { count } []
  rw [← after_eq] at hc hs hk
  have hc : (after count events).1.count = count := hc
  rw [h.answered]
  refine ⟨by cases (after count events).1.final <;> simp, ?_⟩
  have iff : (after count events).1.final.toList ≠ [] ↔ (after count events).1.final.isSome = true := by
    cases (after count events).1.final <;> simp
  rw [iff]
  constructor
  · intro hf rank hr
    have := said_of_all (h.time hf) (hc ▸ hr)
    obtain ⟨p, hp, e⟩ := List.any_eq_true.mp this
    have e : p.1 = rank := by simpa using e
    exact ⟨p.2, e ▸ (hs p hp).resolve_left (fun h => nomatch h)⟩
  · intro hall
    refine ht ?_
    simp only [State.allSaid, List.all_eq_true, List.mem_range, hc]
    intro rank hr
    obtain ⟨what, hw⟩ := hall rank hr
    exact hk rank (.inr ⟨what, hw, hr⟩)

/-- What it is answered with: that of all machines only if it began on all, and each ran it. -/
theorem answer_right (count : Nat) (events : List Event) (h : Final.all ∈ answers (after count events).2) :
    true ∈ begun (after count events).2 ∧
      ∀ rank < count, .said rank .succeeded ∈ events ∨ .said rank .failed ∈ events := by
  have hi := after_inv count events
  obtain ⟨hc, -, hs, -, -⟩ := fold_from events { count } []
  rw [← after_eq] at hc hs
  have hc : (after count events).1.count = count := hc
  rw [hi.answered] at h
  have hf : (after count events).1.final = some .all := by
    cases hf : (after count events).1.final <;> simp_all
  obtain ⟨hb, hu⟩ := hi.all hf
  refine ⟨by rw [hi.begins, hb]; simp, fun rank hr => ?_⟩
  obtain ⟨p, hp, e⟩ := List.any_eq_true.mp (said_of_all (hi.time (by simp [hf])) (hc ▸ hr))
  have e : p.1 = rank := by simpa using e
  have hev := (hs p hp).resolve_left (fun h => nomatch h)
  have hne := hu p hp
  rw [e] at hev
  cases hw : p.2 with
  | succeeded => exact .inl (hw ▸ hev)
  | failed => exact .inr (hw ▸ hev)
  | unwanted => exact absurd hw hne

/-- It is stopped where it runs once it fails on one machine, and wherever it is once it cannot go on. -/
theorem stops_right (count : Nat) (events : List Event) :
    (true ∈ begun (after count events).2 → (∃ p ∈ (after count events).1.said, p.2 ≠ .succeeded) →
      .stop ∈ (after count events).2) ∧
    ((.lost ∈ events ∨ .left ∈ events) → (begun (after count events).2).length = 1 ∧
      .stop ∈ (after count events).2 ∧ .withdraw ∈ (after count events).2) := by
  have h := after_inv count events
  obtain ⟨-, -, -, hoff, -⟩ := fold_from events { count } []
  rw [← after_eq] at hoff
  refine ⟨fun hb hf => h.stops.mpr (h.failed ?_ hf), fun hl => ?_⟩
  · rw [h.begins] at hb
    cases hb' : (after count events).1.began <;> simp_all
  · obtain ⟨o1, o2, o3⟩ := hoff (.inr hl)
    refine ⟨?_, h.stops.mpr o2, h.withdraws.mpr o3⟩
    rw [h.begins]
    cases hb' : (after count events).1.began <;> simp_all

/-! ## One step, from any state -/

theorem finish_effects (s : State) (x : Effect) : x ∈ s.finish.2 ↔
    s.final = none ∧ s.allSaid = true ∧ x = .answer s.verdict := by
  simp only [State.finish]
  split
  · next h => simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h; simp [h]
  · next h =>
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at h
    simp only [List.not_mem_nil, false_iff]
    exact fun ⟨h1, h2, _⟩ => h ⟨h1, h2⟩

theorem take_no_answer (s : State) (e : Event) : (s.take e).1.final = s.final ∧ ∀ f, .answer f ∉ (s.take e).2 := by
  cases e <;> simp only [State.take, State.callOff] <;> (repeat' split) <;> simp

theorem step_mem (s : State) (e : Event) (x : Effect) :
    x ∈ (s.step e).2 ↔ x ∈ (s.take e).2 ∨ x ∈ (s.take e).1.finish.2 := by
  simp [State.step]

/-- When the last machine has it, it begins. -/
theorem ready_begins (s : State) (rank : Nat) (h0 : s.began = none) (hr : rank < s.count) (hm : rank ∉ s.ready)
    (hl : s.ready.length + 1 = s.count) : .begin true ∈ (s.step (.ready rank)).2 := by
  refine (step_mem ..).mpr (.inl ?_)
  simp only [State.take]
  rw [if_neg (by simp [h0, hm]; omega), if_pos (by simp [hl])]
  simp

/-- It begins just when the last machine has it, and nothing was decided before. -/
theorem begin_when (s : State) (e : Event) : .begin true ∈ (s.step e).2 ↔
    ∃ rank, e = .ready rank ∧ s.began = none ∧ rank < s.count ∧ rank ∉ s.ready ∧ s.ready.length + 1 = s.count := by
  constructor
  · intro h
    have h := ((step_mem ..).mp h).resolve_right fun h => nomatch ((finish_effects _ _).mp h).2.2
    cases e with
    | ready rank =>
      refine ⟨rank, rfl, ?_⟩
      simp only [State.take] at h
      split at h
      · simp at h
      · next hc =>
        simp only [Bool.or_eq_true, not_or, Option.isSome_iff_ne_none, ne_eq, Decidable.not_not, decide_eq_true_eq,
          Nat.not_le, List.contains_iff_mem] at hc
        split at h
        · next hl => exact ⟨hc.1.1, hc.1.2, hc.2, by simpa using hl⟩
        · simp at h
    | said rank what =>
      simp only [State.take, State.callOff] at h
      repeat' split at h
      all_goals simp at h
    | lost =>
      simp only [State.take, State.callOff] at h
      repeat' split at h
      all_goals simp at h
    | left =>
      simp only [State.take, State.callOff] at h
      repeat' split at h
      all_goals simp at h
  · rintro ⟨rank, rfl, h0, hr, hm, hl⟩
    exact ready_begins s rank h0 hr hm hl

/-- What the answer is. -/
theorem verdict_right (s : State) :
    (s.verdict = .all ↔ s.began = some true ∧ s.lost = false ∧ ∀ p ∈ s.said, p.2 ≠ .unwanted) ∧
    (s.verdict = .nobody ↔ s.began ≠ some true ∧ s.left = true) := by
  simp only [State.verdict]
  by_cases hb : s.began = some true <;> cases hl : s.left <;> cases hk : s.lost <;>
    by_cases hu : s.said.any (·.2 == .unwanted) = true <;> simp_all <;>
    exact fun a b hab e => hu a (e ▸ hab)

/-- It is answered just when the last machine has said something, with what `verdict` says then. -/
theorem answer_when (s : State) (e : Event) (f : Final) : .answer f ∈ (s.step e).2 ↔
    s.final = none ∧ (s.take e).1.allSaid = true ∧ f = (s.take e).1.verdict := by
  obtain ⟨h1, h2⟩ := take_no_answer s e
  rw [step_mem, finish_effects, h1]
  constructor
  · rintro (h | ⟨h3, h4, h5⟩)
    · exact absurd h (h2 f)
    · exact ⟨h3, h4, Effect.answer.inj h5⟩
  · exact fun ⟨h3, h4, h5⟩ => .inr ⟨h3, h4, by rw [h5]⟩

/-- What a machine says is what is known of it, and once it has begun, anything but success stops the others. -/
theorem failed_stops (s : State) (rank : Nat) (what : Said) (hr : rank < s.count)
    (hn : s.said.any (·.1 == rank) = false) :
    (rank, what) ∈ (s.step (.said rank what)).1.said ∧
      (s.began = some true → what ≠ .succeeded → s.stopping = false → .stop ∈ (s.step (.said rank what)).2) := by
  have ht : (s.take (.said rank what)).1.said = (rank, what) :: s.said := by
    simp only [State.take]
    rw [if_neg (by simp [hn]; omega)]
    split
    · exact callOff_said _
    · split <;> rfl
  refine ⟨?_, fun hb hw hs => (step_mem ..).mpr (.inl ?_)⟩
  · simp only [State.step]
    rw [(finish_same _).2.2.1, ht]; exact .head _
  · simp only [State.take]
    rw [if_neg (by simp [hn]; omega), if_neg (by simp [hb]), if_pos (by simp [hw, hs])]
    simp

/-- What an event leaves in the state: no more and no less than it says. -/
theorem records (s : State) (e : Event) :
    -- That a machine went, or whoever asked left, is known from then on.
    ((s.step e).1.lost = true ↔ s.lost = true ∨ e = .lost) ∧
    ((s.step e).1.left = true ↔ s.left = true ∨ e = .left) ∧
    -- A machine is ready from when it says so, if nothing is decided yet, and no other becomes ready.
    ((s.step e).1.ready = s.ready ∨ ∃ rank, e = .ready rank ∧ s.began = none ∧ rank < s.count ∧ rank ∉ s.ready ∧
      (s.step e).1.ready = rank :: s.ready) ∧
    (∀ rank, e = .ready rank → s.began = none → rank < s.count → rank ∉ s.ready →
      (s.step e).1.ready = rank :: s.ready) ∧
    -- What a machine says first is added, and nothing else.
    ((s.step e).1.said = s.said ∨ ∃ rank what, e = .said rank what ∧ rank < s.count ∧
      s.said.any (·.1 == rank) = false ∧ (s.step e).1.said = (rank, what) :: s.said) ∧
    -- It has begun just if it had, or is told to now. It is decided that it does not just if it was, or it is told so.
    ((s.step e).1.began = some true ↔ s.began = some true ∨ .begin true ∈ (s.step e).2) ∧
    ((s.step e).1.began = some false ↔ s.began = some false ∨ .begin false ∈ (s.step e).2) := by
  have fs := finish_same (s.take e).1
  have fl : ∀ t : State, t.finish.1.lost = t.lost ∧ t.finish.1.left = t.left := fun t => by
    simp only [State.finish]; split <;> simp
  have mem (x : Effect) (hx : ∀ f, x ≠ .answer f) : x ∈ (s.step e).2 ↔ x ∈ (s.take e).2 := by
    rw [step_mem]
    exact ⟨fun h => h.resolve_right fun h => hx _ ((finish_effects _ x).mp h).2.2, .inl⟩
  simp only [State.step]
  rw [(fl _).1, (fl _).2, fs.2.1, fs.2.2.1, fs.2.2.2.1]
  have m1 := mem (.begin true) (fun f h => nomatch h)
  have m2 := mem (.begin false) (fun f h => nomatch h)
  simp only [State.step] at m1 m2
  rw [m1, m2]
  cases e with
  | ready rank =>
    simp only [State.take]
    split
    · next hc =>
      simp only [Bool.or_eq_true, Option.isSome_iff_ne_none, ne_eq, decide_eq_true_eq, List.contains_iff_mem] at hc
      refine ⟨by simp, by simp, .inl rfl, ?_, .inl rfl, by simp, by simp⟩
      intro r hr h0 hlt hm
      obtain rfl := Event.ready.inj hr
      rcases hc with (hc | hc) | hc
      · exact absurd h0 hc
      · omega
      · exact absurd hc hm
    · next hc =>
      simp only [Bool.or_eq_true, not_or, Option.isSome_iff_ne_none, ne_eq, Decidable.not_not, decide_eq_true_eq,
        Nat.not_le, List.contains_iff_mem] at hc
      split
      · exact ⟨by simp, by simp, .inr ⟨rank, rfl, hc.1.1, hc.1.2, hc.2, rfl⟩,
          (fun r hr _ _ _ => by obtain rfl := Event.ready.inj hr; rfl), .inl rfl, by simp, by simp [hc.1.1]⟩
      · exact ⟨by simp, by simp, .inr ⟨rank, rfl, hc.1.1, hc.1.2, hc.2, rfl⟩,
          (fun r hr _ _ _ => by obtain rfl := Event.ready.inj hr; rfl), .inl rfl, by simp [hc.1.1], by simp [hc.1.1]⟩
  | said rank what =>
    simp only [State.take]
    split
    · exact ⟨by simp, by simp, .inl rfl, (fun _ h => nomatch h), .inl rfl, by simp, by simp⟩
    · next hc =>
      simp only [Bool.or_eq_true, not_or, decide_eq_true_eq, Nat.not_le, Bool.not_eq_true] at hc
      split
      · next hb =>
        refine ⟨by simp [State.callOff], by simp [State.callOff], .inl rfl, (fun _ h => nomatch h),
          .inr ⟨rank, what, rfl, hc.1, hc.2, rfl⟩, ?_, ?_⟩ <;>
        cases hb' : s.began <;> cases hs : s.stopping <;> cases hw : s.withdrawn <;>
          simp_all [State.callOff]
      · next hb =>
        have hb : s.began = some true := by simpa using hb
        split
        · exact ⟨by simp, by simp, .inl rfl, (fun _ h => nomatch h), .inr ⟨rank, what, rfl, hc.1, hc.2, rfl⟩,
            by simp [hb], by simp [hb]⟩
        · exact ⟨by simp, by simp, .inl rfl, (fun _ h => nomatch h), .inr ⟨rank, what, rfl, hc.1, hc.2, rfl⟩,
            by simp [hb], by simp [hb]⟩
  | lost =>
    refine ⟨by simp [State.take, State.callOff], by simp [State.take, State.callOff], .inl rfl,
      (fun _ h => nomatch h), .inl rfl, ?_, ?_⟩ <;>
    cases hb' : s.began <;> cases hs : s.stopping <;> cases hw : s.withdrawn <;>
      simp_all [State.take, State.callOff]
  | left =>
    refine ⟨by simp [State.take, State.callOff], by simp [State.take, State.callOff], .inl rfl,
      (fun _ h => nomatch h), .inl rfl, ?_, ?_⟩ <;>
    cases hb' : s.began <;> cases hs : s.stopping <;> cases hw : s.withdrawn <;>
      simp_all [State.take, State.callOff]

theorem callOff_mem (s : State) (x : Effect) : x ∈ s.callOff.2 ↔
    (x = .begin false ∧ s.began = none) ∨ (x = .stop ∧ s.stopping = false) ∨ (x = .withdraw ∧ s.withdrawn = false) := by
  cases hb : s.began <;> cases hs : s.stopping <;> cases hw : s.withdrawn <;> simp [State.callOff, hb, hs, hw] <;>
    try (constructor <;> rintro (h | h | h) <;> simp_all)

/-- Just when it is told not to begin, to stop, and that it is taken back. -/
theorem called_off_when (s : State) (e : Event) :
    (.begin false ∈ (s.step e).2 ↔ s.began = none ∧ (e = .lost ∨ e = .left ∨ First s e fun _ => True)) ∧
    (.stop ∈ (s.step e).2 ↔ s.stopping = false ∧
      (e = .lost ∨ e = .left ∨ First s e fun what => s.began ≠ some true ∨ what ≠ .succeeded)) ∧
    (.withdraw ∈ (s.step e).2 ↔ s.withdrawn = false ∧
      (e = .lost ∨ e = .left ∨ First s e fun _ => s.began ≠ some true)) := by
  have mem (x : Effect) (hx : ∀ f, x ≠ .answer f) : x ∈ (s.step e).2 ↔ x ∈ (s.take e).2 := by
    rw [step_mem]
    exact ⟨fun h => h.resolve_right fun h => hx _ ((finish_effects _ x).mp h).2.2, .inl⟩
  rw [mem (.begin false) (fun f h => nomatch h), mem .stop (fun f h => nomatch h),
    mem .withdraw (fun f h => nomatch h)]
  cases e with
  | ready rank =>
    have none (x : Effect) (hx : x ≠ .begin true) : x ∉ (s.take (.ready rank)).2 := by
      simp only [State.take]; repeat' split
      all_goals simp [hx]
    simp [none, First]
  | said rank what =>
    by_cases hc : rank < s.count ∧ s.said.any (·.1 == rank) = false
    · have hf (which : Said → Prop) : First s (.said rank what) which ↔ which what :=
        ⟨fun ⟨r, w, he, _, _, h⟩ => by cases he; exact h, fun h => ⟨rank, what, rfl, hc.1, hc.2, h⟩⟩
      simp only [hf, State.take]
      rw [if_neg (by simp [hc.2]; omega)]
      by_cases hb : s.began = some true
      · rw [if_neg (by simp [hb])]
        by_cases hw : what = .succeeded <;> cases hs : s.stopping <;> simp [hb, hw, hs]
      · rw [if_pos (by simpa using hb)]
        simp only [callOff_mem]
        cases hb' : s.began <;> simp_all
    · have hf (which : Said → Prop) : ¬First s (.said rank what) which :=
        fun ⟨r, w, he, h1, h2, _⟩ => by cases he; exact hc ⟨h1, h2⟩
      simp only [hf, State.take]
      rw [if_pos (by
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        by_cases h1 : rank < s.count
        · exact .inr (by cases h : s.said.any (·.1 == rank) <;> simp_all)
        · exact .inl (by omega))]
      simp
  | lost => simp only [State.take, callOff_mem]; simp
  | left => simp only [State.take, callOff_mem]; simp

/-- That it was told to stop, and taken back, is known from then on, and not before. -/
theorem flags (s : State) (e : Event) :
    ((s.step e).1.stopping = true ↔ s.stopping = true ∨ .stop ∈ (s.step e).2) ∧
    ((s.step e).1.withdrawn = true ↔ s.withdrawn = true ∨ .withdraw ∈ (s.step e).2) := by
  have fs := finish_same (s.take e).1
  have mem (x : Effect) (hx : ∀ f, x ≠ .answer f) : x ∈ (s.step e).2 ↔ x ∈ (s.take e).2 := by
    rw [step_mem]
    exact ⟨fun h => h.resolve_right fun h => hx _ ((finish_effects _ x).mp h).2.2, .inl⟩
  have m1 := mem .stop (fun f h => nomatch h)
  have m2 := mem .withdraw (fun f h => nomatch h)
  simp only [State.step] at m1 m2 ⊢
  rw [fs.2.2.2.2.1, fs.2.2.2.2.2, m1, m2]
  cases e <;> simp only [State.take, State.callOff] <;> (repeat' split) <;>
    (cases hs : s.stopping <;> cases hw : s.withdrawn <;> cases hb : s.began <;> simp_all)

/-- The answer is known from when it is given. -/
theorem final_then (s : State) (e : Event) (f : Final) :
    (s.step e).1.final = some f ↔ s.final = some f ∨ .answer f ∈ (s.step e).2 := by
  rw [answer_when]
  obtain ⟨h1, -⟩ := take_no_answer s e
  simp only [State.step, State.finish]
  split
  · next hc =>
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none] at hc
    rw [h1] at hc
    simp [hc.1, hc.2, eq_comm]
  · next hc =>
    simp only [Bool.and_eq_true, Option.isNone_iff_eq_none, h1] at hc
    rw [h1]
    constructor
    · exact .inl
    · rintro (h | ⟨h2, h3, -⟩)
      · exact h
      · exact absurd ⟨h2, h3⟩ hc

/-- The verdict and whether all have said something are of the state without the answer. -/
theorem step_verdict (s : State) (e : Event) :
    (s.step e).1.verdict = (s.take e).1.verdict ∧ (s.step e).1.allSaid = (s.take e).1.allSaid := by
  simp only [State.step, State.finish]
  split <;> simp [State.verdict, State.allSaid]

theorem callOff_count (s : State) : s.callOff.2.length =
    (if .begin true ∈ s.callOff.2 then 1 else 0) + (if .begin false ∈ s.callOff.2 then 1 else 0) +
      (if .stop ∈ s.callOff.2 then 1 else 0) + (if .withdraw ∈ s.callOff.2 then 1 else 0) := by
  cases hs : s.stopping <;> cases hw : s.withdrawn <;> cases hb : s.began <;> simp [State.callOff, hs, hw, hb]

theorem take_count (s : State) (e : Event) : (s.take e).2.length =
    (if .begin true ∈ (s.take e).2 then 1 else 0) + (if .begin false ∈ (s.take e).2 then 1 else 0) +
      (if .stop ∈ (s.take e).2 then 1 else 0) + (if .withdraw ∈ (s.take e).2 then 1 else 0) := by
  cases e with
  | ready rank =>
    simp only [State.take]
    split
    · simp
    · split <;> simp
  | said rank what =>
    simp only [State.take]
    split
    · simp
    · split
      · exact callOff_count _
      · split <;> simp
  | lost => exact callOff_count _
  | left => exact callOff_count _

/-- Each thing is told once in a step: as many effects as there are kinds of them among these. -/
theorem told_once (s : State) (e : Event) : (s.step e).2.length =
    (if .begin true ∈ (s.step e).2 then 1 else 0) + (if .begin false ∈ (s.step e).2 then 1 else 0) +
      (if .stop ∈ (s.step e).2 then 1 else 0) + (if .withdraw ∈ (s.step e).2 then 1 else 0) +
      (if .answer .all ∈ (s.step e).2 ∨ .answer .nobody ∈ (s.step e).2 ∨ .answer .lost ∈ (s.step e).2 then 1 else 0) := by
  have mem (x : Effect) (hx : ∀ f, x ≠ .answer f) : x ∈ (s.step e).2 ↔ x ∈ (s.take e).2 := by
    rw [step_mem]
    exact ⟨fun h => h.resolve_right fun h => hx _ ((finish_effects _ x).mp h).2.2, .inl⟩
  have ans (f : Final) : .answer f ∈ (s.step e).2 ↔ .answer f ∈ (s.take e).1.finish.2 := by
    rw [step_mem]
    exact ⟨fun h => h.resolve_left ((take_no_answer s e).2 f), .inr⟩
  simp only [mem (.begin true) (fun f h => nomatch h), mem (.begin false) (fun f h => nomatch h),
    mem .stop (fun f h => nomatch h), mem .withdraw (fun f h => nomatch h), ans, ← take_count]
  simp only [State.step, List.length_append, State.finish]
  split
  · cases (s.take e).1.verdict <;> simp
  · simp

/-- That a machine went, or whoever asked left, is known just if it happened. -/
theorem lost_left_iff (count : Nat) (events : List Event) :
    ((after count events).1.lost = true ↔ .lost ∈ events) ∧ ((after count events).1.left = true ↔ .left ∈ events) := by
  have key : ∀ (s : State) (done : List Effect),
      let r := events.foldl (init := (s, done)) fun (p : State × List Effect) e => ((p.1.step e).1, p.2 ++ (p.1.step e).2)
      (r.1.lost = true ↔ s.lost = true ∨ .lost ∈ events) ∧ (r.1.left = true ↔ s.left = true ∨ .left ∈ events) := by
    induction events with
    | nil => intro s done; simp
    | cons e events ih =>
      intro s done
      obtain ⟨h1, h2⟩ := ih (s.step e).1 (done ++ (s.step e).2)
      obtain ⟨r1, r2, -⟩ := records s e
      simp only [List.foldl_cons, List.mem_cons]
      rw [h1, h2, r1, r2]
      constructor
      · constructor
        · rintro ((h | h) | h)
          · exact .inl h
          · exact .inr (.inl h.symm)
          · exact .inr (.inr h)
        · rintro (h | h | h)
          · exact .inl (.inl h)
          · exact .inl (.inr h.symm)
          · exact .inr h
      · constructor
        · rintro ((h | h) | h)
          · exact .inl h
          · exact .inr (.inl h.symm)
          · exact .inr (.inr h)
        · rintro (h | h | h)
          · exact .inl (.inl h)
          · exact .inl (.inr h.symm)
          · exact .inr h
  have := key { count } []
  rw [← after_eq] at this
  simpa using this

/-- All of some different numbers below a count, if there are that many, are all numbers below it. -/
theorem all_of_them {l : List Nat} {n : Nat} (hd : l.Nodup) (hb : ∀ x ∈ l, x < n) (hl : l.length = n) {r : Nat} (hr : r < n) :
    r ∈ l := by
  refine Decidable.byContradiction fun hm => ?_
  have hsub : ∀ x ∈ l, x ∈ (List.range n).erase r := fun x hx =>
    (List.mem_erase_of_ne (fun e => hm (by rw [← e]; exact hx))).mpr (List.mem_range.mpr (hb x hx))
  have h1 := hd.length_le_of_subset hsub
  rw [List.length_erase_of_mem (List.mem_range.mpr hr), List.length_range] at h1
  omega

end Pool.Group
