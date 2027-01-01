module

public import spec.claims.Progress
public import impl.proofs.spec.claims.Progress.Rules
import all spec.claims.Progress
import all spec.claims.Progress.Rules

/-! Proves the properties of `spec.claims.Progress`. The build checks these proofs: review the properties. -/

open CStyle.Ext.Api Progress

public section

-- Each proof by cases gives the same lemmas to every case, and a case uses some of them.
set_option linter.unusedSimpArgs false

theorem progress_state_then (h : progress_history) (e : progress_event) :
    stateOf (with_event h e) = ((stateOf h).step (.ofC e)).1 := by
  simp [stateOf, with_event, after_append]

theorem progress_told_then (h : progress_history) (e : progress_event) :
    toldOf (with_event h e) = toldOf h ++ ((stateOf h).step (.ofC e)).2.toList := by
  simp [toldOf, stateOf, with_event, after_append]

/-- A number below four is one of four. -/
theorem progress_kind_cases (k : UInt32) (h : k ≤ 3) : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by
  have := UInt32.le_iff_toNat_le.mp h
  simp at this
  rcases (by omega : k.toNat = 0 ∨ k.toNat = 1 ∨ k.toNat = 2 ∨ k.toNat = 3) with h | h | h | h
  · exact .inl (UInt32.toNat_inj.mp h)
  · exact .inr (.inl (UInt32.toNat_inj.mp h))
  · exact .inr (.inr (.inl (UInt32.toNat_inj.mp h)))
  · exact .inr (.inr (.inr (UInt32.toNat_inj.mp h)))

/-- What a valid event is in Lean. -/
theorem progress_event_cases (e : progress_event) (hv : is_event e = true) :
    (e.kind = PROGRESS_HEARD ∧ e.stage = STAGE_QUEUED ∧ Event.ofC e = .heard .queued) ∨
    (e.kind = PROGRESS_HEARD ∧ e.stage = STAGE_EXECUTING ∧ Event.ofC e = .heard .executing) ∨
    (e.kind = PROGRESS_ANSWERED ∧ Event.ofC e = .answered) ∨ (e.kind = PROGRESS_LEFT ∧ Event.ofC e = .left) ∨
    (e.kind = PROGRESS_LOOK ∧ Event.ofC e = .look) := by
  simp [is_event, PROGRESS_LOOK] at hv
  rcases progress_kind_cases _ hv.1 with h | h | h | h
  · have h2 := hv.2
    simp [h, PROGRESS_HEARD] at h2
    rcases h2 with h' | h'
    · exact .inl ⟨h, h', by simp [Event.ofC, h, h', PROGRESS_HEARD]⟩
    · exact .inr (.inl ⟨h, h', by simp [Event.ofC, h, h', PROGRESS_HEARD, STAGE_QUEUED, STAGE_EXECUTING]⟩)
  · exact .inr (.inr (.inl ⟨h, by simp [Event.ofC, h, PROGRESS_HEARD, PROGRESS_ANSWERED]⟩))
  · exact .inr (.inr (.inr (.inl ⟨h, by simp [Event.ofC, h, PROGRESS_HEARD, PROGRESS_ANSWERED, PROGRESS_LEFT]⟩)))
  · exact .inr (.inr (.inr (.inr ⟨h, by simp [Event.ofC, h, PROGRESS_HEARD, PROGRESS_ANSWERED, PROGRESS_LEFT]⟩)))

/-- The state after a history, in its parts. -/
theorem progress_state_cases (s : State) : ∃ heard told over, s = { heard, told, over } := ⟨s.heard, s.told, s.over, rfl⟩

#property prop_an_action_that_is_let_in_is_heard_to_wait by
  intro let_in
  cases let_in <;>
    simp [prop_an_action_that_is_let_in_is_heard_to_wait, heard_on_arrival, onArrival, toC, rank, CStyle.CCond.isTrue] <;> rfl

#property prop_an_action_that_a_line_takes_is_heard_to_run by
  simp [prop_an_action_that_a_line_takes_is_heard_to_run, heard_on_taking, onTaken, toC, rank]

#property prop_machines_that_begin_are_heard_to_run by
  intro go
  cases go <;>
    simp [prop_machines_that_begin_are_heard_to_run, heard_on_begin, onBegin, toC, rank, CStyle.CCond.isTrue] <;> rfl

#property prop_the_furthest_stage_heard_is_known by
  intro h e
  simp only [prop_the_furthest_stage_heard_is_known]
  split
  · rfl
  · next hv =>
    have hv1 : is_event e = true := by
      cases hx : is_event e with
      | true => rfl
      | false => simp [CStyle.CCond.isTrue, hx] at hv
    obtain ⟨heard, told, over, hs⟩ := progress_state_cases (stateOf h)
    rcases progress_event_cases e hv1 with ⟨hk, hst, he⟩ | ⟨hk, hst, he⟩ | ⟨hk, he⟩ | ⟨hk, he⟩ | ⟨hk, he⟩ <;>
      rcases heard with _ | _ | _ <;> rcases told with _ | _ | _ <;> cases over <;>
      first
      | simp [CStyle.CCond.isTrue, hv1, heard_stage, told_stage, times_told, is_over, tells_stage, progress_state_then,
          progress_told_then, hs, he, hk, hst, State.step, toC, rank, STAGE_NONE, STAGE_QUEUED, STAGE_EXECUTING, PROGRESS_HEARD,
          PROGRESS_ANSWERED, PROGRESS_LEFT, PROGRESS_LOOK] at hv ⊢
      | simp [CStyle.CCond.isTrue, hv1, heard_stage, told_stage, times_told, is_over, tells_stage, progress_state_then,
          progress_told_then, hs, he, hk, State.step, toC, rank, STAGE_NONE, STAGE_QUEUED, STAGE_EXECUTING, PROGRESS_HEARD,
          PROGRESS_ANSWERED, PROGRESS_LEFT, PROGRESS_LOOK] at hv ⊢

#property prop_telling_a_client_is_over_once_answered_or_left by
  intro h e
  simp only [prop_telling_a_client_is_over_once_answered_or_left]
  split
  · rfl
  · next hv =>
    have hv : is_event e = true := by simpa [CStyle.CCond.isTrue] using hv
    obtain ⟨heard, told, over, hs⟩ := progress_state_cases (stateOf h)
    rcases progress_event_cases e hv with ⟨hk, hst, he⟩ | ⟨hk, hst, he⟩ | ⟨hk, he⟩ | ⟨hk, he⟩ | ⟨hk, he⟩ <;>
      rcases heard with _ | _ | _ <;> rcases told with _ | _ | _ <;> cases over <;>
      first
      | simp [CStyle.CCond.isTrue, heard_stage, told_stage, times_told, is_over, tells_stage, progress_state_then, progress_told_then,
          hs, he, hk, hst, State.step, toC, rank, STAGE_NONE, STAGE_QUEUED, STAGE_EXECUTING, PROGRESS_HEARD, PROGRESS_ANSWERED,
          PROGRESS_LEFT, PROGRESS_LOOK]
      | simp [CStyle.CCond.isTrue, heard_stage, told_stage, times_told, is_over, tells_stage, progress_state_then, progress_told_then,
          hs, he, hk, State.step, toC, rank, STAGE_NONE, STAGE_QUEUED, STAGE_EXECUTING, PROGRESS_HEARD, PROGRESS_ANSWERED,
          PROGRESS_LEFT, PROGRESS_LOOK]

#property prop_a_look_tells_the_furthest_stage_if_it_is_new by
  intro h e
  simp only [prop_a_look_tells_the_furthest_stage_if_it_is_new]
  split
  · rfl
  · next hv =>
    have hv : is_event e = true := by simpa [CStyle.CCond.isTrue] using hv
    obtain ⟨heard, told, over, hs⟩ := progress_state_cases (stateOf h)
    rcases progress_event_cases e hv with ⟨hk, hst, he⟩ | ⟨hk, hst, he⟩ | ⟨hk, he⟩ | ⟨hk, he⟩ | ⟨hk, he⟩ <;>
      rcases heard with _ | _ | _ <;> rcases told with _ | _ | _ <;> cases over <;>
      first
      | simp [CStyle.CCond.isTrue, heard_stage, told_stage, times_told, is_over, tells_stage, progress_state_then, progress_told_then,
          hs, he, hk, hst, State.step, toC, rank, STAGE_NONE, STAGE_QUEUED, STAGE_EXECUTING, PROGRESS_HEARD, PROGRESS_ANSWERED,
          PROGRESS_LEFT, PROGRESS_LOOK]
      | simp [CStyle.CCond.isTrue, heard_stage, told_stage, times_told, is_over, tells_stage, progress_state_then, progress_told_then,
          hs, he, hk, State.step, toC, rank, STAGE_NONE, STAGE_QUEUED, STAGE_EXECUTING, PROGRESS_HEARD, PROGRESS_ANSWERED,
          PROGRESS_LEFT, PROGRESS_LOOK]

#property prop_the_stage_that_a_client_is_told_is_known by
  intro h e
  simp only [prop_the_stage_that_a_client_is_told_is_known]
  split
  · rfl
  · next hv =>
    have hv : is_event e = true := by simpa [CStyle.CCond.isTrue] using hv
    obtain ⟨heard, told, over, hs⟩ := progress_state_cases (stateOf h)
    rcases progress_event_cases e hv with ⟨hk, hst, he⟩ | ⟨hk, hst, he⟩ | ⟨hk, he⟩ | ⟨hk, he⟩ | ⟨hk, he⟩ <;>
      rcases heard with _ | _ | _ <;> rcases told with _ | _ | _ <;> cases over <;>
      first
      | simp [CStyle.CCond.isTrue, heard_stage, told_stage, times_told, is_over, tells_stage, progress_state_then, progress_told_then,
          hs, he, hk, hst, State.step, toC, rank, STAGE_NONE, STAGE_QUEUED, STAGE_EXECUTING, PROGRESS_HEARD, PROGRESS_ANSWERED,
          PROGRESS_LEFT, PROGRESS_LOOK]
      | simp [CStyle.CCond.isTrue, heard_stage, told_stage, times_told, is_over, tells_stage, progress_state_then, progress_told_then,
          hs, he, hk, State.step, toC, rank, STAGE_NONE, STAGE_QUEUED, STAGE_EXECUTING, PROGRESS_HEARD, PROGRESS_ANSWERED,
          PROGRESS_LEFT, PROGRESS_LOOK]

#property prop_what_a_client_is_told_is_counted by
  intro h e
  simp only [prop_what_a_client_is_told_is_counted]
  split
  · rfl
  · next hv =>
    have hv : is_event e = true := by simpa [CStyle.CCond.isTrue] using hv
    obtain ⟨heard, told, over, hs⟩ := progress_state_cases (stateOf h)
    rcases progress_event_cases e hv with ⟨hk, hst, he⟩ | ⟨hk, hst, he⟩ | ⟨hk, he⟩ | ⟨hk, he⟩ | ⟨hk, he⟩ <;>
      rcases heard with _ | _ | _ <;> rcases told with _ | _ | _ <;> cases over <;>
      first
      | simp [CStyle.CCond.isTrue, heard_stage, told_stage, times_told, is_over, tells_stage, progress_state_then, progress_told_then,
          hs, he, hk, hst, State.step, toC, rank, STAGE_NONE, STAGE_QUEUED, STAGE_EXECUTING, PROGRESS_HEARD, PROGRESS_ANSWERED,
          PROGRESS_LEFT, PROGRESS_LOOK]
      | simp [CStyle.CCond.isTrue, heard_stage, told_stage, times_told, is_over, tells_stage, progress_state_then, progress_told_then,
          hs, he, hk, State.step, toC, rank, STAGE_NONE, STAGE_QUEUED, STAGE_EXECUTING, PROGRESS_HEARD, PROGRESS_ANSWERED,
          PROGRESS_LEFT, PROGRESS_LOOK]

#property prop_stages_are_told_in_order by
  intro h e
  simp only [prop_stages_are_told_in_order]
  split
  · rfl
  · next hv =>
    have hv1 : is_event e = true := by
      cases hx : is_event e with
      | true => rfl
      | false => simp [CStyle.CCond.isTrue, hx] at hv
    obtain ⟨heard, told, over, hs⟩ := progress_state_cases (stateOf h)
    rcases progress_event_cases e hv1 with ⟨hk, hst, he⟩ | ⟨hk, hst, he⟩ | ⟨hk, he⟩ | ⟨hk, he⟩ | ⟨hk, he⟩ <;>
      rcases heard with _ | _ | _ <;> rcases told with _ | _ | _ <;> cases over <;>
      first
      | simp [CStyle.CCond.isTrue, hv1, heard_stage, told_stage, times_told, is_over, tells_stage, progress_state_then,
          progress_told_then, hs, he, hk, hst, State.step, toC, rank, STAGE_NONE, STAGE_QUEUED, STAGE_EXECUTING, PROGRESS_HEARD,
          PROGRESS_ANSWERED, PROGRESS_LEFT, PROGRESS_LOOK] at hv ⊢
      | simp [CStyle.CCond.isTrue, hv1, heard_stage, told_stage, times_told, is_over, tells_stage, progress_state_then,
          progress_told_then, hs, he, hk, State.step, toC, rank, STAGE_NONE, STAGE_QUEUED, STAGE_EXECUTING, PROGRESS_HEARD,
          PROGRESS_ANSWERED, PROGRESS_LEFT, PROGRESS_LOOK] at hv ⊢

#property prop_a_client_is_told_nothing_once_it_is_over by
  intro h e
  simp only [prop_a_client_is_told_nothing_once_it_is_over]
  split
  · rfl
  · next hv =>
    have hv1 : is_event e = true := by
      cases hx : is_event e with
      | true => rfl
      | false => simp [CStyle.CCond.isTrue, hx] at hv
    obtain ⟨heard, told, over, hs⟩ := progress_state_cases (stateOf h)
    rcases progress_event_cases e hv1 with ⟨hk, hst, he⟩ | ⟨hk, hst, he⟩ | ⟨hk, he⟩ | ⟨hk, he⟩ | ⟨hk, he⟩ <;>
      rcases heard with _ | _ | _ <;> rcases told with _ | _ | _ <;> cases over <;>
      first
      | simp [CStyle.CCond.isTrue, hv1, heard_stage, told_stage, times_told, is_over, tells_stage, progress_state_then,
          progress_told_then, hs, he, hk, hst, State.step, toC, rank, STAGE_NONE, STAGE_QUEUED, STAGE_EXECUTING, PROGRESS_HEARD,
          PROGRESS_ANSWERED, PROGRESS_LEFT, PROGRESS_LOOK] at hv ⊢
      | simp [CStyle.CCond.isTrue, hv1, heard_stage, told_stage, times_told, is_over, tells_stage, progress_state_then,
          progress_told_then, hs, he, hk, State.step, toC, rank, STAGE_NONE, STAGE_QUEUED, STAGE_EXECUTING, PROGRESS_HEARD,
          PROGRESS_ANSWERED, PROGRESS_LEFT, PROGRESS_LOOK] at hv ⊢

theorem progress_state_first (h : progress_history) (he : h.events = #[]) : stateOf h = {} ∧ toldOf h = [] := by
  simp [stateOf, toldOf, he, after]

#property prop_no_stage_is_heard_or_told_at_first by
  have key : ∀ h : progress_history, h.events = #[] → has_no_events h = true ∧ is_over h = false ∧
      heard_stage h = STAGE_NONE ∧ told_stage h = STAGE_NONE ∧ times_told h = 0 := by
    intro h he
    obtain ⟨hs, ht⟩ := progress_state_first h he
    exact ⟨by rw [has_no_events, he]; rfl, by rw [is_over, hs], by rw [heard_stage, hs]; rfl, by rw [told_stage, hs]; rfl,
      by rw [times_told, ht]; rfl⟩
  simp only [prop_no_stage_is_heard_or_told_at_first]
  obtain ⟨k1, k2, k3, k4, k5⟩ := key (default : progress_history) rfl
  simp [CStyle.CCond.isTrue, k1, k2, k3, k4, k5]

theorem progress_toC_le {a b : Option Stage} (h : rank a ≤ rank b) : toC a ≤ toC b := by
  have ha := rank_le_two a
  have hb := rank_le_two b
  rw [toC, toC, UInt32.le_iff_toNat_le]
  simp only [Nat.toUInt32, UInt32.toNat_ofNat']
  omega

#property prop_a_client_is_told_no_stage_that_was_not_heard by
  intro h
  have key : told_stage h ≤ heard_stage h := progress_toC_le (after_inv (h.events.toList.map .ofC)).heard
  simp [prop_a_client_is_told_no_stage_that_was_not_heard, key]

#property prop_a_client_is_told_twice_at_most by
  intro h
  obtain ⟨-, few⟩ := after_inv (h.events.toList.map .ofC)
  have two := rank_le_two (stateOf h).told
  have h1 : times_told h ≤ told_stage h := by
    rw [times_told, told_stage, toC, UInt32.le_iff_toNat_le]
    simp only [Nat.toUInt32, UInt32.toNat_ofNat', toldOf, stateOf] at two ⊢
    omega
  have h2 : told_stage h ≤ STAGE_EXECUTING := progress_toC_le (b := some .executing) (by simpa [rank] using two)
  simp [prop_a_client_is_told_twice_at_most, CStyle.CCond.isTrue, h1, h2]

#witness witness_a_client_is_told_that_its_action_runs
