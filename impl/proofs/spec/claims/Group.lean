module

public import spec.claims.Group
public import impl.proofs.Pool.Group
import all spec.claims.Group
import all spec.claims.Pool.Group
import all impl.proofs.Pool.Group

/-! Proves the properties of `spec.claims.Group`. The build checks these proofs: review the properties. -/

open CStyle.Ext.Api Pool.Group

public section

theorem state_then (h : group_history) (e : group_event) :
    stateOf (and_then h e) = ((stateOf h).step (.ofC e)).1 := by
  simp [stateOf, and_then, after, List.foldl_append]

theorem state_count (h : group_history) : (stateOf h).count = h.count.toNat := by
  have := (fold_from (h.events.toList.map .ofC) { count := h.count.toNat } []).1
  rwa [← after_eq] at this

theorem state_inv (h : group_history) : ∃ done, Inv (stateOf h) done := ⟨_, after_inv _ _⟩

theorem below_three (k : UInt32) (h : k ≤ 3) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
  have := UInt32.le_iff_toNat_le.mp h
  simp at this
  rcases (by omega : k.toNat = 0 ∨ k.toNat = 1 ∨ k.toNat = 2 ∨ k.toNat = 3) with h | h | h | h
  · exact .inl (UInt32.toNat_inj.mp h)
  · exact .inr (.inl (UInt32.toNat_inj.mp h))
  · exact .inr (.inr (.inl (UInt32.toNat_inj.mp h)))
  · exact .inr (.inr (.inr (UInt32.toNat_inj.mp h)))

theorem below_two (k : UInt32) (h : k ≤ 2) : k = 0 ∨ k = 1 ∨ k = 2 := by
  rcases below_three k (UInt32.le_trans h (by decide)) with h1 | h1 | h1 | h1
  · exact .inl h1
  · exact .inr (.inl h1)
  · exact .inr (.inr h1)
  · subst h1; exact absurd h (by decide)

/-- What a valid event is in Lean. -/
theorem event_cases (e : group_event) (hv : is_event e = true) :
    (e.kind = EVENT_READY ∧ Event.ofC e = .ready e.rank.toNat) ∨
    (e.kind = EVENT_SAID ∧ Event.ofC e = .said e.rank.toNat (.ofC e.what) ∧ e.what ≤ SAID_UNWANTED) ∨
    (e.kind = EVENT_LOST ∧ Event.ofC e = .lost) ∨ (e.kind = EVENT_LEFT ∧ Event.ofC e = .left) := by
  simp [is_event, EVENT_LEFT, SAID_UNWANTED] at hv
  rcases below_three _ hv.1 with h | h | h | h <;>
    simp [Event.ofC, h, EVENT_READY, EVENT_SAID, EVENT_LOST, EVENT_LEFT, SAID_UNWANTED, hv.2]

theorem said_inj {a b : said_what} (ha : a ≤ SAID_UNWANTED) (hb : b ≤ SAID_UNWANTED) : Said.ofC a = Said.ofC b ↔ a = b := by
  simp only [SAID_UNWANTED] at ha hb
  rcases below_two a ha with rfl | rfl | rfl <;> rcases below_two b hb with rfl | rfl | rfl <;>
    simp [Said.ofC, SAID_SUCCEEDED, SAID_FAILED]

theorem said_succeeded {a : said_what} (ha : a ≤ SAID_UNWANTED) : Said.ofC a = .succeeded ↔ a = SAID_SUCCEEDED := by
  simp only [SAID_UNWANTED] at ha
  rcases below_two a ha with rfl | rfl | rfl <;> simp [Said.ofC, SAID_SUCCEEDED, SAID_FAILED]

#property prop_that_a_machine_of_an_action_went_is_known by
  intro h e
  simp only [prop_that_a_machine_of_an_action_went_is_known]
  split
  · rfl
  · next hv =>
    have hv : is_event e = true := by simpa [CStyle.CCond.isTrue] using hv
    obtain ⟨r1, r2, -⟩ := records (stateOf h) (.ofC e)
    have l : knows_lost (and_then h e) = (knows_lost h || e.kind == EVENT_LOST) := by
      rw [Bool.eq_iff_iff]; simp only [knows_lost, state_then, r1, Bool.or_eq_true, beq_iff_eq]
      rcases event_cases e hv with ⟨hk, he⟩ | ⟨hk, he, -⟩ | ⟨hk, he⟩ | ⟨hk, he⟩ <;>
        simp [hk, he, EVENT_READY, EVENT_SAID, EVENT_LOST, EVENT_LEFT]
    simp [l]

#property prop_that_whoever_asked_for_an_action_on_machines_left_is_known by
  intro h e
  simp only [prop_that_whoever_asked_for_an_action_on_machines_left_is_known]
  split
  · rfl
  · next hv =>
    have hv : is_event e = true := by simpa [CStyle.CCond.isTrue] using hv
    obtain ⟨r1, r2, -⟩ := records (stateOf h) (.ofC e)
    have l : knows_left (and_then h e) = (knows_left h || e.kind == EVENT_LEFT) := by
      rw [Bool.eq_iff_iff]; simp only [knows_left, state_then, r2, Bool.or_eq_true, beq_iff_eq]
      rcases event_cases e hv with ⟨hk, he⟩ | ⟨hk, he, -⟩ | ⟨hk, he⟩ | ⟨hk, he⟩ <;>
        simp [hk, he, EVENT_READY, EVENT_SAID, EVENT_LOST, EVENT_LEFT]
    simp [l]

/-! ## Readers, as what they say of the state -/

theorem begun_iff (h : group_history) : has_begun h = true ↔ (stateOf h).began = some true := by simp [has_begun]
theorem will_not_iff (h : group_history) : will_not_begin h = true ↔ (stateOf h).began = some false := by
  simp [will_not_begin]
theorem undecided_iff (h : group_history) : (is_undecided h) = true ↔ (stateOf h).began = none := by
  simp only [is_undecided, CStyle.CCond.isTrue, has_begun, will_not_begin]
  cases hb : (stateOf h).began with
  | none => simp
  | some b => cases b <;> simp
theorem ready_iff (h : group_history) (rank : UInt32) : is_ready h rank = true ↔ rank.toNat ∈ (stateOf h).ready := by
  simp [is_ready]
theorem rank_iff (h : group_history) (rank : UInt32) : rank < h.count ↔ rank.toNat < (stateOf h).count := by
  rw [state_count]; exact UInt32.lt_iff_toNat_lt

theorem ready_of {e : group_event} {rank : Nat} (hv : is_event e = true) (h : Event.ofC e = .ready rank) :
    e.kind = EVENT_READY ∧ rank = e.rank.toNat := by
  rcases event_cases e hv with ⟨hk, he⟩ | ⟨hk, he, -⟩ | ⟨hk, he⟩ | ⟨hk, he⟩ <;> rw [he] at h <;> cases h
  exact ⟨hk, rfl⟩

/-- What one more event does to the machines that are ready. -/
theorem ready_then (h : group_history) (e : group_event) (hv : is_event e = true) :
    (stateOf (and_then h e)).ready =
      if e.kind = EVENT_READY ∧ (stateOf h).began = none ∧ e.rank.toNat < (stateOf h).count ∧
          e.rank.toNat ∉ (stateOf h).ready then e.rank.toNat :: (stateOf h).ready else (stateOf h).ready := by
  obtain ⟨-, -, r3, r4, -⟩ := records (stateOf h) (.ofC e)
  rw [state_then]
  split
  · next hc =>
    rcases event_cases e hv with ⟨hk, he⟩ | ⟨hk, he, -⟩ | ⟨hk, he⟩ | ⟨hk, he⟩
    · exact r4 _ he hc.2.1 hc.2.2.1 hc.2.2.2
    all_goals exact absurd (hc.1.symm.trans hk) (by decide)
  · next hc =>
    rcases r3 with r | ⟨rank, he, h1, h2, h3, -⟩
    · exact r
    · obtain ⟨hk, rfl⟩ := ready_of hv he
      exact absurd ⟨hk, h1, h2, h3⟩ hc

theorem ready_bound (h : group_history) : (stateOf h).ready.length ≤ h.count.toNat := by
  obtain ⟨done, hi⟩ := state_inv h
  have := hi.ready.1.length_le_of_subset (l₂ := List.range (stateOf h).count) fun x hx =>
    List.mem_range.mpr (hi.ready.2.1 x hx)
  simpa [state_count] using this

theorem count_eq (h : group_history) (n : Nat) (hn : n ≤ h.count.toNat) : (n.toUInt32 = h.count) ↔ n = h.count.toNat := by
  have := UInt32.toNat_lt h.count
  constructor
  · intro e
    have := congrArg UInt32.toNat e
    simp [Nat.toUInt32] at this; omega
  · intro e; rw [e]; simp

#property prop_a_machine_that_says_it_is_ready_is_known_to_be by
  intro h rank
  simp only [prop_a_machine_that_says_it_is_ready_is_known_to_be]
  split
  · rfl
  · next hc =>
    have hc : rank < h.count ∧ is_undecided h = true := by simpa [CStyle.CCond.isTrue] using hc
    have key : ∀ e : group_event, e.kind = EVENT_READY → e.rank = rank → is_event e = true →
        is_ready (and_then h e) rank = true := by
      intro e hk hr hv
      rw [ready_iff, ready_then h e hv, ← hr]
      split
      · exact .head _
      · next hn =>
        refine Decidable.byContradiction fun hm => hn ⟨hk, (undecided_iff h).mp hc.2, ?_, hm⟩
        rw [hr]; exact (rank_iff h rank).mp hc.1
    exact key _ (by simp) (by simp) (by simp [is_event, EVENT_READY, EVENT_LEFT, SAID_UNWANTED]; decide)

#property prop_a_machine_is_ready_only_if_it_says_so by
  intro h e rank
  simp only [prop_a_machine_is_ready_only_if_it_says_so]
  split
  · rfl
  · next hv =>
    have hv : is_event e = true := by simpa [CStyle.CCond.isTrue] using hv
    split
    · rfl
    · next hc =>
      have hc : is_ready (and_then h e) rank = true ∧ is_ready h rank = false := by simpa [CStyle.CCond.isTrue] using hc
      rw [ready_iff, ready_then h e hv] at hc
      have hnot : rank.toNat ∉ (stateOf h).ready := fun hm => by
        have := (ready_iff h rank).mpr hm; rw [hc.2] at this; cases this
      split at hc
      · next hcond =>
        have hr : e.rank = rank := by
          rcases List.mem_cons.mp hc.1 with h1 | h1
          · exact (UInt32.toNat_inj.mp h1).symm
          · exact absurd h1 hnot
        have hlt : rank < h.count := (rank_iff h rank).mpr (hr ▸ hcond.2.2.1)
        have hu := (undecided_iff h).mpr hcond.2.1
        simp [CStyle.CCond.isTrue, hcond.1, hr, hlt, hu]
      · exact absurd hc.1 hnot

#property prop_machines_that_are_ready_are_counted by
  intro h e
  simp only [prop_machines_that_are_ready_are_counted]
  split
  · rfl
  · next hv =>
    have hv : is_event e = true := by simpa [CStyle.CCond.isTrue] using hv
    have hr := ready_then h e hv
    by_cases hcond : e.kind = EVENT_READY ∧ (stateOf h).began = none ∧ e.rank.toNat < (stateOf h).count ∧
        e.rank.toNat ∉ (stateOf h).ready
    · rw [if_pos hcond] at hr
      have h1 : e.rank < h.count := (rank_iff h _).mpr hcond.2.2.1
      have h2 := (undecided_iff h).mpr hcond.2.1
      have h3 : is_ready h e.rank = false := by
        cases hx : is_ready h e.rank with
        | false => rfl
        | true => exact absurd ((ready_iff h _).mp hx) hcond.2.2.2
      simp [CStyle.CCond.isTrue, makes_ready, ready_count, hr, hcond.1, h1, h2, h3, Nat.toUInt32]
    · rw [if_neg hcond] at hr
      by_cases hx : (e.kind = EVENT_READY ∧ e.rank < h.count) ∧ is_undecided h = true
      · have h3 : is_ready h e.rank = true := by
          cases hy : is_ready h e.rank with
          | true => rfl
          | false =>
            refine absurd ⟨hx.1.1, (undecided_iff h).mp hx.2, (rank_iff h _).mp hx.1.2, fun hm => ?_⟩ hcond
            have := (ready_iff h _).mpr hm; rw [hy] at this; cases this
        simp [CStyle.CCond.isTrue, makes_ready, ready_count, hr, hx, h3]
      · simp [CStyle.CCond.isTrue, makes_ready, ready_count, hr, hx]

#property prop_an_action_on_machines_that_has_begun_has_all_of_them_ready by
  intro h rank
  simp only [prop_an_action_on_machines_that_has_begun_has_all_of_them_ready]
  split
  · rfl
  · next hb =>
    have hb : has_begun h = true := by simpa [CStyle.CCond.isTrue] using hb
    obtain ⟨done, hi⟩ := state_inv h
    have hl := hi.ready.2.2 ((begun_iff h).mp hb)
    have h1 : ready_count h = h.count := by simp [ready_count, hl, state_count]
    by_cases hr : rank < h.count
    · have := all_of_them hi.ready.1 hi.ready.2.1 hl ((rank_iff h rank).mp hr)
      simp [CStyle.CCond.isTrue, h1, (ready_iff h rank).mpr this]
    · simp [CStyle.CCond.isTrue, h1, UInt32.not_lt.mp hr]

#property prop_a_machine_that_is_ready_stays_ready by
  intro h e rank
  simp only [prop_a_machine_that_is_ready_stays_ready]
  split
  · rfl
  · next hc =>
    have hc : is_event e = true ∧ is_ready h rank = true := by simpa [CStyle.CCond.isTrue] using hc
    show is_ready (and_then h e) rank = true
    rw [ready_iff, ready_then h e hc.1]
    have := (ready_iff h rank).mp hc.2
    split
    · exact .tail _ this
    · exact this

theorem count_succ (h : group_history) (n : Nat) (hn : n ≤ h.count.toNat) :
    n.toUInt32 + 1 = h.count ↔ n + 1 = h.count.toNat := by
  have h1 := UInt32.toNat_lt h.count
  rw [← UInt32.toNat_inj]
  simp [Nat.toUInt32, UInt32.toNat_add]
  constructor <;> intro e <;> omega

theorem effect_iff (h : group_history) (e : group_event) (x : Effect) :
    (effectsOf h e).contains x = true ↔ x ∈ ((stateOf h).step (.ofC e)).2 := by simp [effectsOf]

theorem not_ready_iff (h : group_history) (rank : UInt32) : is_ready h rank = false ↔ rank.toNat ∉ (stateOf h).ready := by
  rw [← ready_iff]; cases is_ready h rank <;> simp

/-- Exactly when it is told to begin. -/
theorem begins_iff (h : group_history) (e : group_event) (hv : is_event e = true) :
    tells_to_begin h e = true ↔ e.kind = EVENT_READY ∧ e.rank < h.count ∧ is_undecided h = true ∧ is_ready h e.rank = false ∧
      ready_count h + 1 = h.count := by
  rw [tells_to_begin, effect_iff, begin_when, rank_iff, undecided_iff, not_ready_iff, ready_count, count_succ h _ (ready_bound h),
    ← state_count]
  constructor
  · rintro ⟨rank, he, h1, h2, h3, h4⟩
    obtain ⟨hk, rfl⟩ := ready_of hv he
    exact ⟨hk, h2, h1, h3, h4⟩
  · rintro ⟨hk, h2, h1, h3, h4⟩
    rcases event_cases e hv with ⟨-, he⟩ | ⟨hk', -⟩ | ⟨hk', -⟩ | ⟨hk', -⟩
    · exact ⟨_, he, h1, h2, h3, h4⟩
    all_goals exact absurd (hk.symm.trans hk') (by decide)

#property prop_an_action_on_machines_begins_with_the_last_that_is_ready by
  intro h e
  simp only [prop_an_action_on_machines_begins_with_the_last_that_is_ready]
  split
  · rfl
  · next hv =>
    have hv : is_event e = true := by simpa [CStyle.CCond.isTrue] using hv
    have hb : tells_to_begin h e = decide (e.kind = EVENT_READY ∧ e.rank < h.count ∧ is_undecided h = true ∧
        is_ready h e.rank = false ∧ ready_count h + 1 = h.count) := by
      rw [Bool.eq_iff_iff]; simpa using begins_iff h e hv
    rw [hb]
    by_cases a1 : e.kind = EVENT_READY <;> by_cases a2 : e.rank < h.count <;> cases a3 : is_undecided h <;>
      cases a4 : is_ready h e.rank <;> by_cases a5 : ready_count h + 1 = h.count <;>
      simp [CStyle.CCond.isTrue, makes_ready, a1, a2, a3, a4, a5]

#property prop_an_action_on_machines_has_begun_from_when_it_is_told_to by
  intro h e
  simp only [prop_an_action_on_machines_has_begun_from_when_it_is_told_to]
  split
  · rfl
  · next hv =>
    obtain ⟨-, -, -, -, -, r6, -⟩ := records (stateOf h) (.ofC e)
    have l1 : has_begun (and_then h e) = (has_begun h || tells_to_begin h e) := by
      rw [Bool.eq_iff_iff, Bool.or_eq_true, begun_iff, begun_iff, state_then, tells_to_begin, effect_iff]; exact r6
    simp [l1]

#property prop_an_action_on_machines_will_not_begin_from_when_it_is_told_not_to by
  intro h e
  simp only [prop_an_action_on_machines_will_not_begin_from_when_it_is_told_not_to]
  split
  · rfl
  · next hv =>
    obtain ⟨-, -, -, -, -, -, r7⟩ := records (stateOf h) (.ofC e)
    have l2 : will_not_begin (and_then h e) = (will_not_begin h || tells_not_to_begin h e) := by
      rw [Bool.eq_iff_iff, Bool.or_eq_true, will_not_iff, will_not_iff, state_then, tells_not_to_begin, effect_iff]; exact r7
    simp [l2]

/-! ## What is said, and calling it off -/

theorem has_said_iff (h : group_history) (rank : UInt32) :
    has_said h rank = false ↔ (stateOf h).said.any (·.1 == rank.toNat) = false := by simp [has_said]

theorem said_iff (h : group_history) (rank : UInt32) (what : said_what) :
    said_that h rank what = true ↔ (rank.toNat, Said.ofC what) ∈ (stateOf h).said := by simp [said_that]

theorem says_first_iff (h : group_history) (e : group_event) :
    says_first h e = true ↔ e.kind = EVENT_SAID ∧ e.rank < h.count ∧ has_said h e.rank = false := by
  by_cases a1 : e.kind = EVENT_SAID <;> by_cases a2 : e.rank < h.count <;> cases a3 : has_said h e.rank <;>
    simp [says_first, CStyle.CCond.isTrue, a1, a2, a3]

theorem said_of {e : group_event} {rank : Nat} {what : Said} (hv : is_event e = true) (h : Event.ofC e = .said rank what) :
    e.kind = EVENT_SAID ∧ rank = e.rank.toNat ∧ what = .ofC e.what := by
  rcases event_cases e hv with ⟨hk, he⟩ | ⟨hk, he, -⟩ | ⟨hk, he⟩ | ⟨hk, he⟩ <;> rw [he] at h <;> cases h
  exact ⟨hk, rfl, rfl⟩

theorem lost_iff (e : group_event) (hv : is_event e = true) : Event.ofC e = .lost ↔ e.kind = EVENT_LOST := by
  rcases event_cases e hv with ⟨hk, he⟩ | ⟨hk, he, -⟩ | ⟨hk, he⟩ | ⟨hk, he⟩ <;>
    simp [hk, he, EVENT_READY, EVENT_SAID, EVENT_LOST, EVENT_LEFT]

theorem left_iff (e : group_event) (hv : is_event e = true) : Event.ofC e = .left ↔ e.kind = EVENT_LEFT := by
  rcases event_cases e hv with ⟨hk, he⟩ | ⟨hk, he, -⟩ | ⟨hk, he⟩ | ⟨hk, he⟩ <;>
    simp [hk, he, EVENT_READY, EVENT_SAID, EVENT_LOST, EVENT_LEFT]

/-- A machine says something for the first time, in Lean and in C. -/
theorem first_iff (h : group_history) (e : group_event) (hv : is_event e = true) (which : Said → Prop) :
    First (stateOf h) (.ofC e) which ↔ says_first h e = true ∧ which (.ofC e.what) := by
  rw [says_first_iff, rank_iff, has_said_iff]
  constructor
  · rintro ⟨rank, what, he, h1, h2, h3⟩
    obtain ⟨hk, rfl, rfl⟩ := said_of hv he
    exact ⟨⟨hk, h1, h2⟩, h3⟩
  · rintro ⟨⟨hk, h1, h2⟩, h3⟩
    rcases event_cases e hv with ⟨hk', -⟩ | ⟨-, he, -⟩ | ⟨hk', -⟩ | ⟨hk', -⟩
    · exact absurd (hk.symm.trans hk') (by decide)
    · exact ⟨_, _, he, h1, h2, h3⟩
    all_goals exact absurd (hk.symm.trans hk') (by decide)

theorem what_valid {e : group_event} (hv : is_event e = true) : e.what ≤ SAID_UNWANTED := by
  simp [is_event] at hv; exact hv.2

#property prop_what_a_machine_says_first_is_known by
  intro h e rank what
  simp only [prop_what_a_machine_says_first_is_known]
  split
  · rfl
  · next hv =>
    have hvw : is_event e = true ∧ what ≤ SAID_UNWANTED := by simpa [CStyle.CCond.isTrue] using hv
    clear hv
    obtain ⟨hv, hw⟩ := hvw
    have key : said_that (and_then h e) rank what = (said_that h rank what || (says_first h e && e.rank == rank && e.what == what)) := by
      rw [Bool.eq_iff_iff]
      simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, said_iff, state_then]
      obtain ⟨-, -, -, -, r5, -⟩ := records (stateOf h) (.ofC e)
      constructor
      · intro hm
        rcases r5 with r | ⟨rk, wt, he, h1, h2, r⟩
        · exact .inl (r ▸ hm)
        · rw [r] at hm
          obtain ⟨hk, rfl, rfl⟩ := said_of hv he
          rcases List.mem_cons.mp hm with h3 | h3
          · obtain ⟨h4, h5⟩ := Prod.mk.inj h3
            refine .inr ⟨⟨(says_first_iff h e).mpr ⟨hk, (rank_iff h _).mpr h1, (has_said_iff h _).mpr h2⟩, ?_⟩, ?_⟩
            · exact (UInt32.toNat_inj.mp h4).symm
            · exact ((said_inj hw (what_valid hv)).mp h5).symm
          · exact .inl h3
      · rintro (hm | ⟨⟨hf, rfl⟩, rfl⟩)
        · rcases r5 with r | ⟨rk, wt, he, h1, h2, r⟩
          · rw [r]; exact hm
          · rw [r]; exact .tail _ hm
        · obtain ⟨hk, h1, h2⟩ := (says_first_iff h e).mp hf
          rcases event_cases e hv with ⟨hk', -⟩ | ⟨-, he, -⟩ | ⟨hk', -⟩ | ⟨hk', -⟩
          · exact absurd (hk.symm.trans hk') (by decide)
          · rw [he]
            exact (failed_stops _ _ _ ((rank_iff h _).mp h1) ((has_said_iff h _).mp h2)).1
          all_goals exact absurd (hk.symm.trans hk') (by decide)
    rw [key]
    cases a1 : says_first h e <;> by_cases a2 : e.rank = rank <;> by_cases a3 : e.what = what <;>
      simp [CStyle.CCond.isTrue, a1, a2, a3]

/-- Exactly when it is called off, in C's words. -/
theorem called_off_iff (h : group_history) (e : group_event) (hv : is_event e = true) :
    (tells_not_to_begin h e = true ↔
      is_undecided h = true ∧ (e.kind = EVENT_LOST ∨ e.kind = EVENT_LEFT ∨ says_first h e = true)) ∧
    (tells_to_stop h e = true ↔ told_to_stop h = false ∧ (e.kind = EVENT_LOST ∨ e.kind = EVENT_LEFT ∨
      (says_first h e = true ∧ (has_begun h = false ∨ e.what ≠ SAID_SUCCEEDED)))) ∧
    (takes_back h e = true ↔ was_taken_back h = false ∧ (e.kind = EVENT_LOST ∨ e.kind = EVENT_LEFT ∨
      (says_first h e = true ∧ has_begun h = false))) := by
  obtain ⟨c1, c2, c3⟩ := called_off_when (stateOf h) (.ofC e)
  have nb : has_begun h = false ↔ (stateOf h).began ≠ some true := by
    simp [has_begun]
  refine ⟨?_, ?_, ?_⟩
  · rw [tells_not_to_begin, effect_iff, c1, undecided_iff, lost_iff e hv, left_iff e hv, first_iff h e hv]
    simp
  · rw [tells_to_stop, effect_iff, c2, lost_iff e hv, left_iff e hv, first_iff h e hv, nb]
    simp only [ne_eq, said_succeeded (what_valid hv)]
    simp [told_to_stop]
  · rw [takes_back, effect_iff, c3, lost_iff e hv, left_iff e hv, first_iff h e hv, nb]
    simp [was_taken_back]

#property prop_an_action_on_machines_is_called_off_for_a_reason by
  intro h e
  simp only [prop_an_action_on_machines_is_called_off_for_a_reason]
  split
  · rfl
  · next hv =>
    have hv : is_event e = true := by simpa [CStyle.CCond.isTrue] using hv
    have hb : tells_not_to_begin h e = decide (is_undecided h = true ∧
        (e.kind = EVENT_LOST ∨ e.kind = EVENT_LEFT ∨ says_first h e = true)) := by
      rw [Bool.eq_iff_iff]; simpa using (called_off_iff h e hv).1
    rw [hb]
    by_cases a1 : e.kind = EVENT_LOST <;> by_cases a2 : e.kind = EVENT_LEFT <;> cases a3 : says_first h e <;>
      cases a4 : is_undecided h <;> cases a5 : has_begun h <;> simp_all [CStyle.CCond.isTrue, calls_off, is_undecided]

#property prop_an_action_on_machines_is_stopped_for_a_reason by
  intro h e
  simp only [prop_an_action_on_machines_is_stopped_for_a_reason]
  split
  · rfl
  · next hv =>
    have hv : is_event e = true := by simpa [CStyle.CCond.isTrue] using hv
    have hb : tells_to_stop h e = decide (told_to_stop h = false ∧ (e.kind = EVENT_LOST ∨ e.kind = EVENT_LEFT ∨
        (says_first h e = true ∧ (has_begun h = false ∨ e.what ≠ SAID_SUCCEEDED)))) := by
      rw [Bool.eq_iff_iff]; simpa using (called_off_iff h e hv).2.1
    rw [hb]
    by_cases a1 : e.kind = EVENT_LOST <;> by_cases a2 : e.kind = EVENT_LEFT <;> cases a3 : says_first h e <;>
      cases a4 : has_begun h <;> by_cases a5 : e.what = SAID_SUCCEEDED <;> cases a6 : told_to_stop h <;>
      simp [CStyle.CCond.isTrue, calls_off, a1, a2, a3, a4, a5, a6]

#property prop_that_an_action_on_machines_was_told_to_stop_is_known by
  intro h e
  simp only [prop_that_an_action_on_machines_was_told_to_stop_is_known]
  split
  · rfl
  · next hv =>
    have ht : told_to_stop (and_then h e) = (told_to_stop h || tells_to_stop h e) := by
      rw [Bool.eq_iff_iff, Bool.or_eq_true, told_to_stop, told_to_stop, state_then, tells_to_stop, effect_iff]
      exact (flags _ _).1
    simp [ht]

#property prop_an_action_on_machines_is_taken_back_for_a_reason by
  intro h e
  simp only [prop_an_action_on_machines_is_taken_back_for_a_reason]
  split
  · rfl
  · next hv =>
    have hv : is_event e = true := by simpa [CStyle.CCond.isTrue] using hv
    have hb : takes_back h e = decide (was_taken_back h = false ∧ (e.kind = EVENT_LOST ∨ e.kind = EVENT_LEFT ∨
        (says_first h e = true ∧ has_begun h = false))) := by
      rw [Bool.eq_iff_iff]; simpa using (called_off_iff h e hv).2.2
    rw [hb]
    by_cases a1 : e.kind = EVENT_LOST <;> by_cases a2 : e.kind = EVENT_LEFT <;> cases a3 : says_first h e <;>
      cases a4 : has_begun h <;> cases a6 : was_taken_back h <;> simp [CStyle.CCond.isTrue, calls_off, a1, a2, a3, a4, a6]

#property prop_that_an_action_on_machines_was_taken_back_is_known by
  intro h e
  simp only [prop_that_an_action_on_machines_was_taken_back_is_known]
  split
  · rfl
  · next hv =>
    have ht : was_taken_back (and_then h e) = (was_taken_back h || takes_back h e) := by
      rw [Bool.eq_iff_iff, Bool.or_eq_true, was_taken_back, was_taken_back, state_then, takes_back, effect_iff]
      exact (flags _ _).2
    simp [ht]

/-! ## The answer -/

theorem small {h : group_history} {n : Nat} (hn : n < h.count.toNat) : n.toUInt32.toNat = n ∧ n.toUInt32 < h.count := by
  have := UInt32.toNat_lt h.count
  have e : n.toUInt32.toNat = n := by simp [Nat.toUInt32]; omega
  exact ⟨e, UInt32.lt_iff_toNat_lt.mpr (by rw [e]; exact hn)⟩

#property prop_all_machines_have_said_something_if_each_has by
  intro h rank
  simp only [prop_all_machines_have_said_something_if_each_has]
  split
  · next ha =>
    have ha : (stateOf h).allSaid = true := by simpa [CStyle.CCond.isTrue, has_heard_all] using ha
    by_cases hr : rank < h.count
    · have := said_of_all ha ((rank_iff h rank).mp hr)
      simp [CStyle.CCond.isTrue, has_said, this]
    · simp [CStyle.CCond.isTrue, UInt32.not_lt.mp hr]
  · next ha =>
    have ha : (stateOf h).allSaid = false := by simpa [CStyle.CCond.isTrue, has_heard_all] using ha
    have : ∃ rank < h.count.toNat, (stateOf h).said.any (·.1 == rank) = false := by
      simp only [State.allSaid, state_count] at ha
      have := List.all_eq_false.mp ha
      obtain ⟨r, hr, hp⟩ := this
      refine ⟨r, List.mem_range.mp hr, ?_⟩
      cases hx : (stateOf h).said.any (·.1 == r) with
      | false => rfl
      | true => exact absurd hx hp
    have nd : ∀ k : Nat, ((stateOf h).said.any (·.1 == k) = false) = ((!(stateOf h).said.any (·.1 == k)) = true) := by
      intro k; cases (stateOf h).said.any (·.1 == k) <;> simp
    obtain ⟨r, hr, hp⟩ := this
    cases hf : (List.range h.count.toNat).find? fun rank => !(stateOf h).said.any (·.1 == rank) with
    | none =>
      have := List.find?_eq_none.mp hf r (List.mem_range.mpr hr)
      rw [nd] at hp; exact absurd hp this
    | some k =>
      have hk := List.mem_range.mp (List.mem_of_find?_eq_some hf)
      have hq := List.find?_some hf
      obtain ⟨e1, e2⟩ := small hk
      simp only [one_that_is_silent, hf, Option.getD_some]
      have hq' : (stateOf h).said.any (·.1 == k) = false := by rw [nd]; exact hq
      simp only [CStyle.CCond.isTrue, has_said, e1, hq', e2]
      rfl

#property prop_an_action_on_machines_is_answered_when_all_have_said by
  intro h e answer
  simp only [prop_an_action_on_machines_is_answered_when_all_have_said]
  split
  · rfl
  · have key : answers_with h e answer = (!was_answered h && has_heard_all (and_then h e) && has_verdict (and_then h e) answer) := by
      rw [Bool.eq_iff_iff]
      simp only [answers_with, effect_iff, answer_when, Bool.and_eq_true, Bool.not_eq_true', was_answered, has_heard_all,
        has_verdict, state_then, (step_verdict _ _).1, (step_verdict _ _).2, beq_iff_eq]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨by simp [h1], h2⟩, h3.symm⟩
      · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨by simpa using h1, h2, h3.symm⟩
    rw [key]
    cases a1 : was_answered h <;> cases a2 : has_heard_all (and_then h e) <;> cases a3 : has_verdict (and_then h e) answer <;>
      simp [CStyle.CCond.isTrue, a1, a2, a3]

#property prop_the_answer_of_an_action_on_machines_is_known by
  intro h e answer
  simp only [prop_the_answer_of_an_action_on_machines_is_known]
  split
  · rfl
  · have l1 : was_answered_with (and_then h e) answer = (was_answered_with h answer || answers_with h e answer) := by
      rw [Bool.eq_iff_iff]
      simp only [was_answered_with, Bool.or_eq_true, beq_iff_eq, state_then, answers_with, effect_iff]
      exact final_then _ _ _
    simp [l1]

#property prop_an_action_on_machines_is_answered_once by
  intro h e answer
  simp only [prop_an_action_on_machines_is_answered_once]
  split
  · rfl
  · next hc =>
    have l2 : was_answered h = true → answers_with h e answer = false := by
      intro hw
      refine Bool.eq_false_iff.mpr fun ha => ?_
      have := ((answer_when _ _ _).mp ((effect_iff h e _).mp ha)).1
      simp [was_answered, this] at hw
    have hw : was_answered h = true := by
      cases a : was_answered h with
      | true => rfl
      | false => simp [CStyle.CCond.isTrue, a] at hc
    simp [CStyle.CCond.isTrue, l2 hw]

#property prop_an_action_on_machines_is_answered_with_one_of_three by
  intro h
  have l3 : was_answered h = (was_answered_with h ANSWER_ALL || was_answered_with h ANSWER_NOBODY
      || was_answered_with h ANSWER_LOST) := by
    simp only [was_answered, was_answered_with, Final.ofC, ANSWER_ALL, ANSWER_NOBODY, ANSWER_LOST]
    cases hf : (stateOf h).final with
    | none => rfl
    | some f => cases f <;> decide
  simp [prop_an_action_on_machines_is_answered_with_one_of_three, l3]

#property prop_the_verdict_on_an_action_is_nobody_if_whoever_asked_left_before_it_began by
  intro h
  have hn : has_verdict h ANSWER_NOBODY = (!has_begun h && knows_left h) := by
    rw [Bool.eq_iff_iff]
    simp only [has_verdict, Final.ofC, ANSWER_NOBODY, ANSWER_ALL, beq_iff_eq, Bool.and_eq_true, Bool.not_eq_true', knows_left]
    rw [if_neg (by decide), if_pos trivial, (verdict_right _).2]
    simp [has_begun]
  simp [prop_the_verdict_on_an_action_is_nobody_if_whoever_asked_left_before_it_began, CStyle.CCond.isTrue, hn]

#property prop_the_verdict_on_an_action_is_one_of_three by
  intro h
  have hall : (has_verdict h ANSWER_ALL || has_verdict h ANSWER_NOBODY || has_verdict h ANSWER_LOST) = true := by
    simp only [has_verdict, Final.ofC, ANSWER_NOBODY, ANSWER_ALL, ANSWER_LOST]
    cases (stateOf h).verdict <;> decide
  simpa [prop_the_verdict_on_an_action_is_one_of_three, CStyle.CCond.isTrue] using hall

/-- The rank of a machine that said something is a number that C has. -/
theorem said_rank (h : group_history) {p : Nat × Said} (hp : p ∈ (stateOf h).said) : p.1.toUInt32.toNat = p.1 := by
  have := (fold_from (h.events.toList.map .ofC) { count := h.count.toNat } []).2.2.1 p (by rw [← after_eq]; exact hp)
  rcases this with h0 | h1
  · cases h0
  · obtain ⟨e, -, he⟩ := List.mem_map.mp h1
    have : p.1 = e.rank.toNat := by
      unfold Event.ofC at he
      split at he
      · cases he
      · split at he
        · exact (Event.said.inj he).1.symm
        · split at he <;> cases he
    rw [this]; simp [Nat.toUInt32]

theorem unwanted_is : Said.ofC SAID_UNWANTED = .unwanted := by decide

#property prop_the_verdict_on_an_action_is_its_result_if_it_ran_on_all_machines by
  intro h rank
  simp only [prop_the_verdict_on_an_action_is_its_result_if_it_ran_on_all_machines]
  have hall : has_verdict h ANSWER_ALL = true ↔ (stateOf h).verdict = .all := by
    simp [has_verdict, Final.ofC, ANSWER_ALL]
  split
  · next hv =>
    have hv : has_verdict h ANSWER_ALL = true := by simpa [CStyle.CCond.isTrue] using hv
    obtain ⟨hb, hl, hu⟩ := (verdict_right _).1.mp (hall.mp hv)
    have hs : said_that h rank SAID_UNWANTED = false := by
      refine Bool.eq_false_iff.mpr fun hx => ?_
      have := (said_iff h rank SAID_UNWANTED).mp hx
      rw [unwanted_is] at this
      exact hu _ this rfl
    simp [CStyle.CCond.isTrue, has_begun, hb, knows_lost, hl, hs]
  · next hv =>
    have hv : ¬(stateOf h).verdict = .all := fun hx => hv (by simpa [CStyle.CCond.isTrue] using hall.mpr hx)
    split
    · rfl
    · next hc =>
      have hc : has_begun h = true ∧ knows_lost h = false := by simpa [CStyle.CCond.isTrue] using hc
      have hb := (begun_iff h).mp hc.1
      have hl : (stateOf h).lost = false := hc.2
      have : ¬∀ p ∈ (stateOf h).said, p.2 ≠ .unwanted := fun hu => hv ((verdict_right _).1.mpr ⟨hb, hl, hu⟩)
      cases hf : (stateOf h).said.find? (·.2 == .unwanted) with
      | none =>
        refine absurd (fun p hp e => ?_) this
        have := List.find?_eq_none.mp hf p hp
        simp [e] at this
      | some q =>
        have hq := List.mem_of_find?_eq_some hf
        have hw : q.2 = .unwanted := by simpa using List.find?_some hf
        have e1 := said_rank h hq
        show said_that h (one_that_was_unwanted h) SAID_UNWANTED = true
        rw [said_iff, unwanted_is]
        have e2 : one_that_was_unwanted h = q.1.toUInt32 := by simp [one_that_was_unwanted, hf]
        rw [e2, e1, ← hw]
        exact hq


/-! ## At first, once, and after any history -/

theorem state_first (count : UInt32) (h : group_history) (hc : h.count = count) (he : h.events = #[]) :
    stateOf h = { count := count.toNat } := by
  simp [stateOf, after, hc, he]

#property prop_nothing_is_known_of_an_action_on_machines_at_first by
  intro count rank
  have key : ∀ h : group_history, h.count = count → h.events = #[] →
      has_no_events h = true ∧ is_undecided h = true ∧ told_to_stop h = false ∧ was_taken_back h = false ∧ knows_lost h = false ∧
      knows_left h = false ∧ was_answered h = false ∧ ready_count h = 0 ∧ is_ready h rank = false ∧ has_said h rank = false := by
    intro h hc he
    have hs := state_first count h hc he
    exact ⟨by rw [has_no_events, he]; rfl, (undecided_iff h).mpr (by rw [hs]), by rw [told_to_stop, hs],
      by rw [was_taken_back, hs], by rw [knows_lost, hs], by rw [knows_left, hs], by rw [was_answered, hs]; rfl,
      by rw [ready_count, hs]; rfl, by rw [is_ready, hs]; rfl, by rw [has_said, hs]; rfl⟩
  simp only [prop_nothing_is_known_of_an_action_on_machines_at_first]
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10⟩ :=
    key ((default : group_history).modify_count fun _ => count) rfl rfl
  simp [CStyle.CCond.isTrue, k1, k2, k3, k4, k5, k6, k7, k8, k9, k10]

#property prop_what_a_machine_says_is_one_of_three by
  intro h rank
  simp only [prop_what_a_machine_says_is_one_of_three]
  have key : has_said h rank = (said_that h rank SAID_SUCCEEDED || said_that h rank SAID_FAILED || said_that h rank SAID_UNWANTED) := by
    rw [Bool.eq_iff_iff]
    simp only [has_said, Bool.or_eq_true, said_iff, List.any_eq_true, beq_iff_eq]
    have e1 : Said.ofC SAID_SUCCEEDED = .succeeded := by decide
    have e2 : Said.ofC SAID_FAILED = .failed := by decide
    rw [e1, e2, unwanted_is]
    constructor
    · rintro ⟨⟨r, w⟩, hp, rfl⟩
      cases w
      · exact .inl (.inl hp)
      · exact .inl (.inr hp)
      · exact .inr hp
    · rintro ((hp | hp) | hp) <;> exact ⟨_, hp, rfl⟩
  simp [CStyle.CCond.isTrue, key]

#property prop_an_event_tells_an_action_on_machines_nothing_twice by
  intro h e
  simp only [prop_an_event_tells_an_action_on_machines_nothing_twice]
  split
  · rfl
  · have hlen := told_once (stateOf h) (.ofC e)
    have a1 : Final.ofC ANSWER_ALL = .all := by decide
    have a2 : Final.ofC ANSWER_NOBODY = .nobody := by decide
    have a3 : Final.ofC ANSWER_LOST = .lost := by decide
    have key : told_count h e = (if tells_to_begin h e then 1 else 0) + (if tells_not_to_begin h e then 1 else 0) +
        (if tells_to_stop h e then 1 else 0) + (if takes_back h e then 1 else 0) +
        (if (answers_with h e ANSWER_ALL || answers_with h e ANSWER_NOBODY || answers_with h e ANSWER_LOST) then 1 else 0) := by
      simp only [told_count, tells_to_begin, tells_not_to_begin, tells_to_stop, takes_back, answers_with, a1, a2, a3, effectsOf,
        hlen]
      by_cases c1 : .begin true ∈ ((stateOf h).step (.ofC e)).2 <;>
        by_cases c2 : .begin false ∈ ((stateOf h).step (.ofC e)).2 <;>
        by_cases c3 : .stop ∈ ((stateOf h).step (.ofC e)).2 <;>
        by_cases c4 : .withdraw ∈ ((stateOf h).step (.ofC e)).2 <;>
        by_cases c5 : .answer .all ∈ ((stateOf h).step (.ofC e)).2 <;>
        by_cases c6 : .answer .nobody ∈ ((stateOf h).step (.ofC e)).2 <;>
        by_cases c7 : .answer .lost ∈ ((stateOf h).step (.ofC e)).2 <;>
        simp [c1, c2, c3, c4, c5, c6, c7] <;> rfl
    rw [key]
    cases tells_to_begin h e <;> cases tells_not_to_begin h e <;> cases tells_to_stop h e <;> cases takes_back h e <;>
      cases answers_with h e ANSWER_ALL <;> cases answers_with h e ANSWER_NOBODY <;> cases answers_with h e ANSWER_LOST <;> rfl

#property prop_an_action_on_machines_is_called_off_if_one_went_or_whoever_asked_left by
  intro h
  simp only [prop_an_action_on_machines_is_called_off_if_one_went_or_whoever_asked_left]
  split
  · rfl
  · next hc =>
    have hc : knows_lost h = true ∨ knows_left h = true := by
      cases a : knows_lost h <;> cases b : knows_left h <;> simp_all [CStyle.CCond.isTrue]
    have hi := after_inv h.count.toNat (h.events.toList.map .ofC)
    obtain ⟨l1, l2⟩ := lost_left_iff h.count.toNat (h.events.toList.map .ofC)
    obtain ⟨hb, hs, hw⟩ := (stops_right h.count.toNat (h.events.toList.map .ofC)).2 (hc.imp l1.mp l2.mp)
    have h1 : told_to_stop h = true := hi.stops.mp hs
    have h2 : was_taken_back h = true := hi.withdraws.mp hw
    have h3 : is_undecided h = false := by
      refine Bool.eq_false_iff.mpr fun hu => ?_
      have := (undecided_iff h).mp hu
      rw [hi.begins] at hb
      simp [stateOf] at this
      simp [this] at hb
    simp [CStyle.CCond.isTrue, h1, h2, h3]

#property prop_an_action_on_machines_has_its_answer_once_all_have_said by
  intro h
  simp only [prop_an_action_on_machines_has_its_answer_once_all_have_said]
  split
  · rfl
  · next hn =>
    have hne : h.events.toList.map Event.ofC ≠ [] := by
      intro e
      have : h.events = #[] := by simpa using e
      simp [CStyle.CCond.isTrue, has_no_events, this] at hn
    have hi := after_inv h.count.toNat (h.events.toList.map .ofC)
    have ht := after_there h.count.toNat _ hne
    have key : was_answered h = has_heard_all h := by
      rw [Bool.eq_iff_iff]; exact ⟨hi.time, ht⟩
    simp [CStyle.CCond.isTrue, key]

#property prop_an_action_that_has_a_result_ran_on_all_machines by
  intro h rank
  simp only [prop_an_action_that_has_a_result_ran_on_all_machines]
  split
  · rfl
  · next hc =>
    have hc : was_answered_with h ANSWER_ALL = true ∧ rank < h.count := by simpa [CStyle.CCond.isTrue] using hc
    have hf : (stateOf h).final = some .all := by simpa [was_answered_with, Final.ofC, ANSWER_ALL] using hc.1
    obtain ⟨done, hi⟩ := state_inv h
    obtain ⟨hb, hu⟩ := hi.all hf
    obtain ⟨p, hp, e⟩ := List.any_eq_true.mp (said_of_all (hi.time (by simp [hf])) ((rank_iff h rank).mp hc.2))
    have e : p.1 = rank.toNat := by simpa using e
    have e1 : Said.ofC SAID_SUCCEEDED = .succeeded := by decide
    have e2 : Said.ofC SAID_FAILED = .failed := by decide
    have hone : said_that h rank SAID_SUCCEEDED = true ∨ said_that h rank SAID_FAILED = true := by
      rw [said_iff, said_iff, e1, e2, ← e]
      cases hw : p.2 with
      | succeeded => exact .inl (hw ▸ hp)
      | failed => exact .inr (hw ▸ hp)
      | unwanted => exact absurd hw (hu p hp)
    rcases hone with h1 | h1 <;> simp [CStyle.CCond.isTrue, (begun_iff h).mpr hb, h1]

#witness witness_it_runs_on_two_machines
#witness witness_a_failure_stops_the_other
#witness witness_a_lost_machine_calls_it_off
