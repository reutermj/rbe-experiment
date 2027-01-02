module

public import spec.claims.Room
public import impl.proofs.spec.claims.Room.Rules
import all spec.claims.Room
import all spec.claims.Room.Rules
import all impl.proofs.spec.claims.Room.Rules

/-! Proves the properties of `spec.claims.Room`. The build checks these proofs: review the properties. -/

open CStyle.Ext.Api Room

public section

theorem room_state_then (limit : UInt64) (h : room_history) (e : room_event) :
    stateOf limit (with_event h e) = ((stateOf limit h).step (.ofC e)).1 := by
  simp [stateOf, with_event, Room.after_append]

theorem room_good (limit : UInt64) (h : room_history) : Good (stateOf limit h) := after_good _ _
theorem room_limit (limit : UInt64) (h : room_history) : (stateOf limit h).limit = limit.toNat := after_limit _ _

theorem room_small {limit : UInt64} {n : Nat} (h : n ≤ limit.toNat) : n.toUInt64.toNat = n := by
  have := limit.toNat_lt
  simp [Nat.toUInt64]; omega

theorem room_taken_le (limit : UInt64) (h : room_history) : (stateOf limit h).taken ≤ limit.toNat := by
  have := (room_good limit h).taken; rwa [room_limit] at this

theorem room_taken (limit : UInt64) (h : room_history) : (taken limit h).toNat = (stateOf limit h).taken :=
  room_small (room_taken_le limit h)

theorem room_waiters (limit : UInt64) (h : room_history) : (waiters limit h).toNat = (stateOf limit h).waiting.length := by
  have := (room_good limit h).few
  simp [waiters, Nat.toUInt64, maxWaiting] at this ⊢; omega

theorem room_given_le (limit : UInt64) (h : room_history) {i n : Nat} (hi : (stateOf limit h).given[i]? = some n) :
    n ≤ limit.toNat := by
  have := roomSum_erase hi; have := (room_good limit h).total; have := room_taken_le limit h; omega

/-- A call that is found among those that wait is the only one with its number. -/
theorem room_find {l : List Waiter} (hs : l.Pairwise (·.id < ·.id)) {w : Waiter} (hw : w ∈ l) :
    l.find? (·.id == w.id) = some w := by
  induction l with
  | nil => simp at hw
  | cons v l ih =>
    have hs := List.pairwise_cons.mp hs
    rcases List.mem_cons.mp hw with rfl | hw
    · simp
    · have : v.id ≠ w.id := Nat.ne_of_lt (hs.1 w hw)
      simp [this, ih hs.2 hw]

theorem room_find_some {l : List Waiter} {i : Nat} {w : Waiter} (h : l.find? (·.id == i) = some w) : w ∈ l ∧ w.id = i :=
  ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

/-- A call that waits, by its number, and one that does not. -/
theorem room_waiter {limit : UInt64} {h : room_history} {call : UInt64} {w : Waiter} (hw : w ∈ (stateOf limit h).waiting)
    (hi : w.id = call.toNat) : waiter limit h call = some w := by
  rw [waiter, ← hi]; exact room_find (room_good limit h).sorted hw

theorem room_waits {limit : UInt64} {h : room_history} {call : UInt64} (hw : waits limit h call = true) :
    ∃ w ∈ (stateOf limit h).waiting, w.id = call.toNat ∧ waiter limit h call = some w := by
  simp only [waits, Option.isSome_iff_exists] at hw
  obtain ⟨w, hw⟩ := hw
  obtain ⟨hm, hi⟩ := room_find_some hw
  exact ⟨w, hm, hi, hw⟩

theorem room_no_waiter {limit : UInt64} {h : room_history} {call : UInt64} (hn : ∀ w ∈ (stateOf limit h).waiting, w.id ≠ call.toNat) :
    waiter limit h call = none := by
  simp only [waiter, List.find?_eq_none]; intro w hw; simpa using hn w hw

theorem room_size_small {limit : UInt64} {h : room_history} {w : Waiter} (hw : w ∈ (stateOf limit h).waiting) :
    w.size ≤ limit.toNat := by
  have := (room_good limit h).sizes w hw; rwa [room_limit] at this

theorem room_next {limit : UInt64} {h : room_history} (hn : is_numbered limit h = true) :
    (next_call limit h).toNat = (stateOf limit h).next := by
  simp only [is_numbered, decide_eq_true_eq] at hn
  simp [next_call, Nat.toUInt64]; omega

theorem room_toNat_ofNat {n : Nat} (h : n < 2 ^ 64) : n.toUInt64.toNat = n := by simp [Nat.toUInt64]; omega

/-- What asking does, in the three cases. -/
theorem room_asked (limit : UInt64) (h : room_history) (size : UInt64) :
    let s := stateOf limit h
    let r := s.step (.ask size.toNat)
    (s.given[s.next]? = none ∧ ∀ w ∈ s.waiting, w.id ≠ s.next) ∧
    (if size.toNat > limit.toNat then r = ({ s with next := s.next + 1 }, [.refused s.next])
     else if s.waiting = [] ∧ s.taken + size.toNat ≤ limit.toNat then
       r = (({ s with next := s.next + 1 } : State).give s.next size.toNat, [.given s.next])
     else if s.waiting.length ≥ maxWaiting then r = ({ s with next := s.next + 1 }, [.refused s.next])
     else r = ({ s with next := s.next + 1, waiting := s.waiting ++ [⟨s.next, size.toNat⟩] }, [])) := by
  intro s r
  have hg := room_good limit h
  have hl : s.limit = limit.toNat := room_limit limit h
  refine ⟨⟨?_, fun w hw => Nat.ne_of_lt (hg.fresh w hw).1⟩, ?_⟩
  · cases hx : s.given[s.next]? with
    | none => rfl
    | some n => exact absurd (hg.known _ _ hx) (Nat.lt_irrefl _)
  · simp only [r, State.step, hl, Bool.and_eq_true, List.isEmpty_iff, decide_eq_true_eq]
    repeat' split
    all_goals first | rfl | (exfalso; omega)

theorem room_ofC_ask (size : UInt64) :
    Event.ofC (((default : room_event).modify_kind fun _ => ROOM_ASK).modify_size fun _ => size) =
      .ask size.toNat := by simp [Event.ofC]

theorem room_bool {a : Bool} (h : CStyle.CCond.isTrue (!a) = false) : a = true := by cases a <;> simp_all [CStyle.CCond.isTrue]

/-! ## The properties -/

#property prop_no_room_is_taken_at_first by
  intro limit
  have h0 : stateOf limit (default : room_history) = { limit := limit.toNat } := rfl
  simp [prop_no_room_is_taken_at_first, taken, waiters, h0]

#property prop_no_more_room_is_taken_than_there_is by
  intro limit h
  have := room_taken_le limit h
  simp [prop_no_more_room_is_taken_than_there_is, UInt64.le_iff_toNat_le, room_taken, this]

#property prop_the_room_taken_is_what_calls_have by
  intro limit h
  have := (room_good limit h).total
  simp only [roomSum] at this
  simp [prop_the_room_taken_is_what_calls_have, taken, sum_of_rooms, sizes, this]

#property prop_only_so_many_calls_wait_for_room by
  intro limit h
  have := (room_good limit h).few
  have hm : MAX_WAITING.toNat = maxWaiting := rfl
  simp [prop_only_so_many_calls_wait_for_room, UInt64.le_iff_toNat_le, room_waiters, hm, this]

#property prop_nobody_waits_while_the_first_fits by
  intro limit h
  simp only [prop_nobody_waits_while_the_first_fits, first_waiter_fits]
  have hg := room_good limit h
  cases hl : (stateOf limit h).waiting with
  | nil => simp
  | cons w rest => have := hg.first w rest hl; rw [room_limit] at this; simp; omega

#property prop_nobody_waits_if_no_room_is_taken by
  intro limit h
  simp only [prop_nobody_waits_if_no_room_is_taken]
  have hg := room_good limit h
  cases hl : (stateOf limit h).waiting with
  | nil => simp [waiters, hl]
  | cons w rest =>
    have h1 := hg.first w rest hl
    have h2 := hg.sizes w (by simp [hl])
    have h3 := room_taken limit h
    have : taken limit h ≠ 0 := fun h0 => by rw [h0] at h3; simp at h3; omega
    simp [this]

theorem room_has (limit : UInt64) (h : room_history) (call : UInt64) :
    (has_room limit h call = true ↔ ∃ n, (stateOf limit h).given[call.toNat]? = some n) := by
  rw [has_room, Option.isSome_iff_exists]

theorem room_kinds (e : room_event) : (e.kind = ROOM_DONE ∧ Event.ofC e = .done e.call.toNat) ∨
    (e.kind ≠ ROOM_DONE ∧ ∀ i, Event.ofC e ≠ .done i) := by
  by_cases h : e.kind = ROOM_DONE
  · exact .inl ⟨h, by simp [Event.ofC, h, ROOM_DONE, ROOM_ASK]⟩
  · refine .inr ⟨h, fun i => ?_⟩
    simp only [Event.ofC, beq_iff_eq, h, if_false]
    repeat' split
    all_goals simp

#property prop_a_call_has_its_room_until_it_is_done by
  intro limit h e call
  simp only [prop_a_call_has_its_room_until_it_is_done]
  by_cases hr : has_room limit h call = true
  · obtain ⟨n, hn⟩ := (room_has ..).mp hr
    have hg := room_good limit h
    rcases room_kinds e with ⟨hk, he⟩ | ⟨hk, he⟩
    · by_cases hc : e.call = call
      · obtain ⟨h1, h2⟩ := step_done hg hn
        rw [← hc, ← he, ← room_state_then] at h1 h2
        have hw : waits limit (with_event h e) call = false := by simp [waits, room_no_waiter (hc ▸ h2)]
        have hh : has_room limit (with_event h e) call = false := by simp [has_room, ← hc, h1]
        simp [CStyle.CCond.isTrue, hr, hk, hc, hw, hh]
      · have := step_keeps hg (.ofC e) hn (by rw [he]; simpa using fun hx => hc (UInt64.toNat_inj.mp hx))
        rw [← room_state_then] at this
        simp [CStyle.CCond.isTrue, hr, hc, has_room, room_of, this, hn]
    · have := step_keeps hg (.ofC e) hn (he _)
      rw [← room_state_then] at this
      simp [CStyle.CCond.isTrue, hr, hk, has_room, room_of, this, hn]
  · simp [CStyle.CCond.isTrue, hr]

theorem room_fate {limit : UInt64} {h : room_history} {w : Waiter} (e : room_event) (hw : w ∈ (stateOf limit h).waiting) :
    Fate ((stateOf limit h).step (.ofC e)) w ∧ (Told.refused w.id ∈ toldBy limit h e ↔ (Event.ofC e).ends w = true) :=
  step_fate (room_good limit h) _ hw

#property prop_a_call_that_waits_is_not_forgotten by
  intro limit h e call
  simp only [prop_a_call_that_waits_is_not_forgotten]
  by_cases hw : waits limit h call = true
  · obtain ⟨w, hm, hi, hf⟩ := room_waits hw
    have hs := room_size_small hm
    have hst := room_state_then limit h e
    rcases (room_fate e hm).1 with ⟨a, b, c⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ <;> rw [← hst] at a
    · have h1 := room_waiter a hi
      have h2 := ((room_good limit (with_event h e)).fresh w a).2
      rw [hi] at b c h2
      simp [CStyle.CCond.isTrue, waits, h1, hf, asked_for, has_room, h2, is_told_given, is_told_refused, toldBy, b, c]
    · have h1 := room_no_waiter (limit := limit) (h := with_event h e) (call := call) (by rw [← hi]; exact a)
      rw [← hst] at d
      rw [hi] at b c d
      simp [CStyle.CCond.isTrue, waits, h1, hf, asked_for, has_room, room_of, d, is_told_given, is_told_refused, toldBy, b, c]
    · have h1 := room_no_waiter (limit := limit) (h := with_event h e) (call := call) (by rw [← hi]; exact a)
      rw [← hst] at d
      rw [hi] at b c d
      simp [CStyle.CCond.isTrue, waits, h1, hf, has_room, d, is_told_given, is_told_refused, toldBy, b, c]
  · simp [CStyle.CCond.isTrue, hw]

theorem room_kind_cases (e : room_event) (h : e.kind ≤ ROOM_LEFT) : (e.kind = ROOM_ASK ∧ Event.ofC e = .ask e.size.toNat) ∨
    (e.kind = ROOM_DONE ∧ Event.ofC e = .done e.call.toNat) ∨ (e.kind = ROOM_LEFT ∧ Event.ofC e = .left e.call.toNat) := by
  have hn : e.kind.toNat ≤ 2 := by simpa [ROOM_LEFT, UInt32.le_iff_toNat_le] using h
  rcases (by omega : e.kind.toNat = 0 ∨ e.kind.toNat = 1 ∨ e.kind.toNat = 2) with h | h | h
  · have h : e.kind = 0 := UInt32.toNat_inj.mp h
    simp [Event.ofC, h, ROOM_ASK, ROOM_DONE, ROOM_LEFT]
  · have h : e.kind = 1 := UInt32.toNat_inj.mp h
    simp [Event.ofC, h, ROOM_ASK, ROOM_DONE, ROOM_LEFT]
  · have h : e.kind = 2 := UInt32.toNat_inj.mp h
    simp [Event.ofC, h, ROOM_ASK, ROOM_DONE, ROOM_LEFT]

#property prop_a_call_waits_until_its_client_gives_it_up by
  intro limit h e call
  simp only [prop_a_call_waits_until_its_client_gives_it_up]
  by_cases hk : e.kind ≤ ROOM_LEFT
  · by_cases hw : waits limit h call = true
    · obtain ⟨w, hm, hi, hf⟩ := room_waits hw
      have hr := (room_fate e hm).2
      rw [hi] at hr
      have hcall : ∀ c : UInt64, (call.toNat = c.toNat) = (c = call) := fun c => by
        rw [UInt64.toNat_inj]; exact propext eq_comm
      have hb : is_told_refused limit h e call = (Event.ofC e).ends w := by
        rw [Bool.eq_iff_iff]; simpa [is_told_refused] using hr
      rcases room_kind_cases e hk with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ <;>
        simp [CStyle.CCond.isTrue, hw, hb, a, b, Event.ends, hi, hcall, ROOM_ASK, ROOM_DONE, ROOM_LEFT, Bool.beq_eq_decide_eq]
    · simp [CStyle.CCond.isTrue, hw]
  · simp [CStyle.CCond.isTrue, UInt32.not_le.mp hk]

#property prop_calls_that_wait_get_room_in_order by
  intro limit h e earlier later
  simp only [prop_calls_that_wait_get_room_in_order]
  by_cases hl : earlier < later
  · by_cases hw : waits limit h later = true
    · obtain ⟨w, hm, hi, hf⟩ := room_waits hw
      have hnl : ¬ (later ≤ earlier) := UInt64.not_le.mpr hl
      by_cases hv : waits limit (with_event h e) earlier = true
      · obtain ⟨v, hvm, hvi, -⟩ := room_waits hv
        rw [room_state_then] at hvm
        have := step_order (room_good limit h) (.ofC e) hm hvm (by rw [hvi, hi]; exact UInt64.lt_iff_toNat_lt.mp hl)
        rw [← room_state_then, hi] at this
        simp [has_room, this]
      · simp [hv]
    · simp [CStyle.CCond.isTrue, hw]
  · simp [CStyle.CCond.isTrue, UInt64.not_lt.mp hl]

#property prop_a_call_has_or_waits_for_what_it_asked_for by
  intro limit h size
  simp only [prop_a_call_has_or_waits_for_what_it_asked_for]
  by_cases hn : is_numbered limit h = true
  · have hx := room_next hn
    obtain ⟨⟨h1, h2⟩, h3⟩ := room_asked limit h size
    have hst := room_state_then limit h
      (((default : room_event).modify_kind fun _ => ROOM_ASK).modify_size fun _ => size)
    rw [room_ofC_ask] at hst
    have hfind : (stateOf limit h).waiting.find? (·.id == (stateOf limit h).next) = none := by
      simp only [List.find?_eq_none]; intro w hw; simpa using h2 w hw
    repeat' split at h3
    all_goals
      simp [h3, State.give] at hst
      simp [CStyle.CCond.isTrue, hn, has_room, room_of, waits, asked_for, waiter, hst, hx, h1, hfind, List.find?_append]
  · simp [CStyle.CCond.isTrue, hn]

#property prop_a_call_that_asks_gets_room_if_it_fits by
  intro limit h size
  simp only [prop_a_call_that_asks_gets_room_if_it_fits]
  by_cases hn : is_numbered limit h = true
  · have hx := room_next hn
    obtain ⟨⟨h1, h2⟩, h3⟩ := room_asked limit h size
    have hst := room_state_then limit h
      (((default : room_event).modify_kind fun _ => ROOM_ASK).modify_size fun _ => size)
    rw [room_ofC_ask] at hst
    have hfind : (stateOf limit h).waiting.find? (·.id == (stateOf limit h).next) = none := by
      simp only [List.find?_eq_none]; intro w hw; simpa using h2 w hw
    have ht := room_taken_le limit h
    have c1 : (limit < size) = (limit.toNat < size.toNat) := propext UInt64.lt_iff_toNat_lt
    have c2 : (size ≤ limit - taken limit h) = ((stateOf limit h).taken + size.toNat ≤ limit.toNat) := propext <| by
      rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, room_taken]; exact ht), room_taken]; omega
    have c3 : (waiters limit h = 0) = ((stateOf limit h).waiting = []) := propext <| by
      rw [← UInt64.toNat_inj, room_waiters]; simp
    have c4 : (MAX_WAITING ≤ waiters limit h) = (maxWaiting ≤ (stateOf limit h).waiting.length) := propext <| by
      rw [UInt64.le_iff_toNat_le, room_waiters]; exact Iff.rfl
    have hto : toldBy limit h (((default : room_event).modify_kind fun _ => ROOM_ASK).modify_size fun _ => size)
      = ((stateOf limit h).step (.ask size.toNat)).2 := by rw [toldBy, room_ofC_ask]
    by_cases d1 : limit.toNat < size.toNat
    · rw [if_pos d1] at h3
      rw [h3] at hst hto
      simp [CStyle.CCond.isTrue, hn, has_room, waits, waiter, is_told_given, is_told_refused, hst, hto, hx, h1, hfind, c1, d1,
        ROOM_GIVEN, ROOM_WAITS, ROOM_REFUSED]
    · rw [if_neg d1] at h3
      by_cases d2 : (stateOf limit h).waiting = [] ∧ (stateOf limit h).taken + size.toNat ≤ limit.toNat
      · rw [if_pos d2] at h3
        rw [h3] at hst hto
        simp [CStyle.CCond.isTrue, hn, has_room, waits, waiter, is_told_given, is_told_refused, hst, hto, hx, c1, c2, c3, d1, d2,
          State.give, ROOM_GIVEN, ROOM_WAITS, ROOM_REFUSED]
      · rw [if_neg d2] at h3
        by_cases d3 : maxWaiting ≤ (stateOf limit h).waiting.length
        · rw [if_pos d3] at h3
          rw [h3] at hst hto
          simp only [CStyle.CCond.isTrue, hn, has_room, waits, waiter, is_told_given, is_told_refused, hst, hto, hx, h1, hfind, c1, c2,
            c3, c4, d1, d3, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
          simp [d2, d3, ROOM_GIVEN, ROOM_WAITS, ROOM_REFUSED]
        · rw [if_neg d3] at h3
          rw [h3] at hst hto
          simp only [CStyle.CCond.isTrue, hn, has_room, waits, waiter, is_told_given, is_told_refused, hst, hto, hx, h1, c1, c2,
            c3, c4, d1, d3, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
          simp [d2, d3, hfind, List.find?_append, ROOM_GIVEN, ROOM_WAITS, ROOM_REFUSED]
  · simp [CStyle.CCond.isTrue, hn]

theorem room_seen_then (h : window_history) (e : window_event) : seen (with_window_event h e) = (seen h).step e := by
  simp [seen, with_window_event]

/-- What is so of a window after any history. -/
structure SeenGood (s : Seen) : Prop where
  most : s.window.left ≤ fullWindow
  wide : s.window.wide = true → s.window.left + windowStep > fullWindow
  first : s.window.wide = false → s.window.left ≤ firstWindow
  alike : s.came + s.window.left = firstWindow + s.told

theorem room_seen_step {s : Seen} (h : SeenGood s) (e : window_event) : SeenGood (s.step e) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have k1 : firstWindow ≤ fullWindow := by decide
  have k2 : 0 < windowStep := by decide
  unfold Seen.step
  split
  · unfold Window.widen
    split
    · exact ⟨h1, h2, h3, by simp only; omega⟩
    · next hw =>
      have := h3 (by simpa using hw)
      exact ⟨by simp only; omega, fun _ => by simp only; omega, by simp, by simp only; omega⟩
  · split
    · exact ⟨h1, h2, h3, h4⟩
    · next w more ht =>
      unfold Window.take at ht
      split at ht
      · simp at ht
      · next hl =>
        split at ht <;> simp only [Option.some.injEq, Prod.mk.injEq] at ht <;> obtain ⟨rfl, rfl⟩ := ht
        · next hw =>
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
          exact ⟨Nat.le_refl _, fun _ => by simp only; omega, by simp [hw.1], by simp only; omega⟩
        · next hw =>
          simp only [Bool.and_eq_true, decide_eq_true_eq, not_and] at hw
          exact ⟨by simp only; omega, fun hx => by have := hw hx; simp only; omega, fun hx => by have := h3 hx; simp only; omega,
            by simp only; omega⟩

theorem room_seen_good (h : window_history) : SeenGood (seen h) := by
  unfold seen
  have h0 : SeenGood {} := ⟨by decide, by simp, by simp, by simp⟩
  generalize ({} : Seen) = s at h0
  induction h.events.toList generalizing s with
  | nil => exact h0
  | cons e es ih => exact ih _ (room_seen_step h0 e)

theorem room_left (h : window_history) : (window_left h).toNat = (seen h).window.left := by
  have := (room_seen_good h).most
  simp only [fullWindow] at this
  simp [window_left, Nat.toUInt64]; omega

theorem room_takes (h : window_history) (bytes : UInt64) : takes_bytes h bytes = decide (bytes.toNat ≤ (seen h).window.left) := by
  unfold takes_bytes Window.take
  repeat' split
  all_goals simp <;> omega

#property prop_a_client_may_send_what_it_was_told by
  intro h bytes
  have : (bytes ≤ window_left h) = (bytes.toNat ≤ (seen h).window.left) := propext (by rw [UInt64.le_iff_toNat_le, room_left])
  simp [prop_a_client_may_send_what_it_was_told, room_takes, this]

#property prop_a_client_may_send_a_mebibyte_at_most by
  intro h
  have := (room_seen_good h).most
  simp only [fullWindow] at this
  have : window_left h ≤ 1048576 := by rw [UInt64.le_iff_toNat_le, room_left]; simpa using this
  simp [prop_a_client_may_send_a_mebibyte_at_most, this]

#property prop_a_window_that_is_kept_open_is_never_used_up by
  intro h
  have h2 := (room_seen_good h).wide
  simp only [fullWindow, windowStep] at h2
  by_cases hw : is_wide h = true
  · have : window_left h > 0 := by have := h2 hw; rw [GT.gt, UInt64.lt_iff_toNat_lt, room_left]; simp; omega
    simp [prop_a_window_that_is_kept_open_is_never_used_up, CStyle.CCond.isTrue, this]
  · simp [prop_a_window_that_is_kept_open_is_never_used_up, CStyle.CCond.isTrue, hw]

#property prop_client_and_server_count_a_window_alike by
  intro h
  simp [prop_client_and_server_count_a_window_alike, is_counted_alike, (room_seen_good h).alike]

theorem room_widens (h : window_history) (e : window_event) : is_wide (with_window_event h e) = (is_wide h || e.widens) := by
  simp only [is_wide, room_seen_then, Seen.step]
  split
  · next he => unfold Window.widen; split <;> simp_all
  · next he =>
    split
    · simp [he]
    · next w more ht =>
      unfold Window.take at ht
      repeat' split at ht
      all_goals simp at ht
      all_goals obtain ⟨rfl, rfl⟩ := ht; simp [he]

#property prop_a_window_is_first_what_the_client_takes_it_for by
  have h0 : is_wide (default : window_history) = false ∧ window_left (default : window_history) = 65535 := ⟨rfl, rfl⟩
  simp [prop_a_window_is_first_what_the_client_takes_it_for, h0]

#property prop_a_window_is_kept_open_once_it_is_widened by
  intro h e
  simp [prop_a_window_is_kept_open_once_it_is_widened, room_widens]

#property prop_a_stream_without_room_gets_no_more_than_the_first_window by
  intro h bytes
  simp only [prop_a_stream_without_room_gets_no_more_than_the_first_window]
  by_cases hw : is_wide h = true
  · simp [CStyle.CCond.isTrue, hw]
  · by_cases ht : takes_bytes h bytes = true
    · have hle := ht
      rw [room_takes, decide_eq_true_eq] at hle
      have hw' : (seen h).window.wide = false := by simpa [is_wide] using hw
      have h1 := (room_seen_good h).first hw'
      have h2 : window_left h ≤ 65535 := by rw [UInt64.le_iff_toNat_le, room_left]; simpa [firstWindow] using h1
      have h3 : ∀ e : window_event, e.widens = false → e.bytes = bytes →
          window_left (with_window_event h e) = window_left h - bytes := fun e he hb => by
        rw [← UInt64.toNat_inj, room_left, UInt64.toNat_sub_of_le _ _ (by rw [UInt64.le_iff_toNat_le, room_left]; exact hle), room_left,
          room_seen_then]
        simp [Seen.step, he, hb, Window.take, hw', Nat.not_lt.mpr hle]
      simp [CStyle.CCond.isTrue, hw, ht, h2, h3]
    · simp [CStyle.CCond.isTrue, hw, ht]

/-! ### A call for which bytes came in -/

#property prop_a_call_whose_client_cannot_go_on_asks_for_room by
  rintro ⟨receiving, waits, has, room, left, there, message, more, held⟩
  have h2 : (left = 0) = (left.toNat = 0) := propext (by rw [← UInt64.toNat_inj]; rfl)
  cases receiving <;> cases waits <;> cases has <;>
    simp [prop_a_call_whose_client_cannot_go_on_asks_for_room, asks_for_room, cannot_go_on, Incoming.ofC, review, CStyle.CCond.isTrue]
  rw [Bool.eq_iff_iff]
  simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, h2]
  split <;> simp <;> omega

#property prop_only_a_call_with_room_is_refused_for_its_bytes by
  rintro ⟨receiving, waits, has, room, left, there, message, more, held⟩
  cases receiving <;> cases waits <;> cases has <;>
    simp only [prop_only_a_call_with_room_is_refused_for_its_bytes, is_refused_for_bytes, Incoming.ofC, review]
  all_goals
    repeat' split
    all_goals simp_all [CStyle.CCond.isTrue]

#property prop_a_call_holds_no_more_than_its_room_and_the_first_window by
  rintro ⟨receiving, waits, has, room, left, there, message, more, held⟩
  by_cases h : held.toNat + message.toNat > room.toNat + firstWindow
  · cases receiving <;> cases waits <;> cases has <;> simp [prop_a_call_holds_no_more_than_its_room_and_the_first_window,
      is_refused_for_bytes, fits_its_room, Incoming.ofC, review, CStyle.CCond.isTrue, h, Nat.not_le.mpr h]
  · cases receiving <;> cases waits <;> cases has <;> simp [prop_a_call_holds_no_more_than_its_room_and_the_first_window,
      is_refused_for_bytes, fits_its_room, Incoming.ofC, review, CStyle.CCond.isTrue, h, Nat.not_lt.mp h]

#property prop_a_call_asks_for_room_once by
  rintro ⟨receiving, waits, has, room, left, there, message, more, held⟩
  by_cases h : held.toNat + message.toNat > room.toNat + firstWindow <;>
    cases receiving <;> cases waits <;> cases has <;>
    simp [prop_a_call_asks_for_room_once, asks_for_room, Incoming.ofC, review, CStyle.CCond.isTrue, h]

#property prop_a_call_that_cannot_say_what_it_needs_is_refused by
  intro left
  have h2 : (left = 0) = (left.toNat = 0) := propext (by rw [← UInt64.toNat_inj]; rfl)
  rw [prop_a_call_that_cannot_say_what_it_needs_is_refused]
  by_cases h : left.toNat = 0
  · have : left = 0 := h2 ▸ h
    subst this; rfl
  · have h' : ¬ left = 0 := h2 ▸ h
    have h'' : (left == 0) = false := by simpa using h'
    simp only [is_refused_unnamed, reviewUnnamed, Nat.pos_of_ne_zero h, if_true, h'']
    rfl

#property prop_calls_that_waited_go_on_as_they_were_told by
  intro h call
  have key : ∀ a : Option Bool, (((h.calls.toList.map fun w => (w.call.toNat, toldOf w.told)).filter (·.2 == a)).map (·.1)).contains
      call.toNat = h.calls.toList.any fun w => w.call == call && toldOf w.told == a := fun a => by
    induction h.calls.toList with
    | nil => rfl
    | cons w ws ih =>
      have e : (call.toNat == w.call.toNat) = (w.call == call) := by
        rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, UInt64.toNat_inj]; exact eq_comm
      by_cases ht : toldOf w.told = a
      · simp only [List.map_cons, ht, beq_self_eq_true, List.filter_cons_of_pos, List.contains_cons, e, ih, List.any_cons, Bool.and_true]
      · have : (toldOf w.told == a) = false := by simpa using ht
        simp only [List.map_cons, this, Bool.false_eq_true, not_false_eq_true, List.filter_cons_of_neg, ih, List.any_cons, Bool.and_false,
          Bool.false_or]
  have g : ∀ a : room_answer, was_told h call a = h.calls.toList.any fun w => w.call == call && toldOf w.told == toldOf a := fun a => by
    simp [was_told]
  have a1 : toldOf ROOM_GIVEN = some true := rfl
  have a2 : toldOf ROOM_REFUSED = some false := rfl
  have a3 : toldOf ROOM_WAITS = none := rfl
  have k1 := key (some true); have k2 := key (some false); have k3 := key none
  simp only [prop_calls_that_waited_go_on_as_they_were_told, goes_on, is_turned_away, waits_on, admitted, admit, k1, k2, k3, g, a1, a2, a3]
  simp

/-! ### Clients that do nothing -/

theorem room_quiet_then (h : look_history) (l : call_look) :
    quietAfter (with_look h l) = some (Quiet.look (quietAfter h) (.ofC l)).1 := by simp [quietAfter, with_look]

/-- What is known of a call fits a `uint64_t`, as it was in a look. -/
theorem room_quiet_small (h : look_history) : ∀ q, quietAfter h = some q → q.own < 2 ^ 64 ∧ q.all < 2 ^ 64 ∧ q.since < 2 ^ 64 := by
  unfold quietAfter
  have h0 : ∀ q, (none : Option Quiet) = some q → q.own < 2 ^ 64 ∧ q.all < 2 ^ 64 ∧ q.since < 2 ^ 64 := by simp
  generalize (none : Option Quiet) = s at h0
  induction h.looks.toList generalizing s with
  | nil => exact h0
  | cons l ls ih =>
    refine ih _ fun q hq => ?_
    have hl : (Look.ofC l).own < 2 ^ 64 ∧ (Look.ofC l).all < 2 ^ 64 ∧ (Look.ofC l).now < 2 ^ 64 :=
      ⟨l.own.toNat_lt, l.all.toNat_lt, l.now.toNat_lt⟩
    simp only [Option.some.injEq] at hq
    subst hq
    cases s with
    | none => exact hl
    | some q => simp only [Quiet.look]; split
                · exact hl
                · exact h0 q rfl

theorem room_restarts {h : look_history} {q : Quiet} (hq : quietAfter h = some q) (l : call_look) :
    q.restarts (.ofC l) = !is_idle h l := by
  obtain ⟨h1, h2, -⟩ := room_quiet_small h q hq
  have e1 : (l.own.toNat = q.own) = (l.own = own_then h) := by
    simp only [own_then, hq, Option.getD_some, ← UInt64.toNat_inj, room_toNat_ofNat h1]
  have e2 : (l.all.toNat = q.all) = (l.all = all_then h) := by
    simp only [all_then, hq, Option.getD_some, ← UInt64.toNat_inj, room_toNat_ofNat h2]
  have e3 : (0 < l.window.toNat) = ¬ (l.window = 0) := by rw [← UInt64.toNat_inj]; exact propext Nat.pos_iff_ne_zero
  have e4 : was_owed h = q.owed := by simp [was_owed, hq]
  rw [Bool.eq_iff_iff]
  simp only [Quiet.restarts, Look.ofC, Look.of, is_owed, is_idle, CStyle.CCond.isTrue, e4, bne_iff_ne, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, e1, e2, e3, ne_eq]
  cases l.receiving <;> cases l.waits <;> cases l.answers <;> cases q.owed <;> simp <;> grind

#property prop_a_call_is_ended_once_its_client_did_nothing_for_a_minute by
  intro h l
  simp only [prop_a_call_is_ended_once_its_client_did_nothing_for_a_minute]
  cases hq : quietAfter h with
  | none => simp [was_looked_at, is_ended_by, hq, Quiet.look]
  | some q =>
    obtain ⟨-, -, h3⟩ := room_quiet_small h q hq
    have hs : (last_moved h).toNat = q.since := by simp only [last_moved, hq, Option.getD_some, room_toNat_ofNat h3]
    have ht : (decide (l.now ≥ last_moved h) && decide (l.now - last_moved h ≥ 60000)) = decide (q.since + silence ≤ l.now.toNat) := by
      rw [Bool.eq_iff_iff]
      rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]
      have hk : silence = 60000 := rfl
      have hn := l.now.toNat_lt
      constructor
      · rintro ⟨a, b⟩
        rw [ge_iff_le] at a b
        rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ a] at b
        rw [UInt64.le_iff_toNat_le] at a
        simp at b; omega
      · intro a
        have a' : last_moved h ≤ l.now := by rw [UInt64.le_iff_toNat_le]; omega
        refine ⟨a', ?_⟩
        show (60000 : UInt64) ≤ _
        rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ a']
        have : (60000 : UInt64).toNat = 60000 := rfl
        omega
    have he : is_ended_by h l = (is_idle h l && decide (q.since + silence ≤ l.now.toNat)) := by
      simp only [is_ended_by, hq, Quiet.look, room_restarts hq]
      cases is_idle h l <;> simp [Look.ofC, Look.of]
    rw [he, ← ht]
    simp [was_looked_at, hq, CStyle.CCond.isTrue]

#property prop_the_minute_counts_from_when_it_is_the_clients_turn by
  intro h l
  simp only [prop_the_minute_counts_from_when_it_is_the_clients_turn]
  have hw : was_looked_at (with_look h l) = true := by simp [was_looked_at, room_quiet_then]
  have ho : (Look.ofC l).owes = is_owed l := by simp [Look.ofC, Look.of, is_owed, CStyle.CCond.isTrue]
  cases hq : quietAfter h with
  | none =>
    have hi : is_idle h l = false := by cases h1 : is_owed l <;> simp [is_idle, was_owed, hq, h1, CStyle.CCond.isTrue]
    simp [hw, hi, was_owed, last_moved, own_then, all_then, room_quiet_then, hq, Quiet.look, CStyle.CCond.isTrue, ho]
    simp [Look.ofC, Look.of]
  | some q =>
    have hr := room_restarts hq l
    cases hm : is_idle h l with
    | false =>
      simp [hw, hm, hr, was_owed, hq, last_moved, own_then, all_then, room_quiet_then, Quiet.look, CStyle.CCond.isTrue, ho]
      simp [Look.ofC, Look.of]
    | true =>
      have hi : q.owed = true ∧ is_owed l = true := by
        have : was_owed h = q.owed := by simp [was_owed, hq]
        cases h1 : is_owed l <;> cases h2 : q.owed <;> simp [is_idle, CStyle.CCond.isTrue, h1, h2, this] at hm ⊢
      simp [hw, hm, hr, hi, was_owed, hq, last_moved, own_then, all_then, room_quiet_then, Quiet.look, CStyle.CCond.isTrue]

#witness witness_an_upload_that_stops_is_ended

#property prop_a_thousand_clients_are_connected_at_most by
  simp [prop_a_thousand_clients_are_connected_at_most, most_connections, maxConnections]

/-- The next pieces, by how many they are: one after the other, and as far as they go. -/
theorem room_pieces (size : Nat) (count : Nat) : ∀ pos, pos ≤ size →
    are_pieces_from pos (pieces size pos count) = true ∧ (pieces size pos count).length ≤ count ∧
      pos ≤ (((pieces size pos count).getLast?.map (·.2)).getD pos) ∧
      (((pieces size pos count).getLast?.map (·.2)).getD pos) ≤ size := by
  induction count with
  | zero => intro pos h; simp [pieces, are_pieces_from, h]
  | succ n ih =>
    intro pos h
    unfold pieces
    split
    · next hp =>
      have hm : min size (pos + readPiece) ≤ size := Nat.min_le_left ..
      obtain ⟨a, b, c, d⟩ := ih _ hm
      have h1 : pos < min size (pos + readPiece) ∧ min size (pos + readPiece) ≤ pos + 65536 := by simp only [readPiece]; omega
      have hl : ∀ x : Nat × Nat, ∀ l : List (Nat × Nat), ((x :: l).getLast?.map (·.2)).getD pos = (l.getLast?.map (·.2)).getD x.2 := by
        intro x l; cases l <;> simp [List.getLast?_cons]
      refine ⟨by simp only [are_pieces_from, a]; simp [h1], by simp only [List.length_cons]; omega, ?_, ?_⟩
      · rw [hl]; simp only; omega
      · rw [hl]; exact d
    · simp [are_pieces_from, h]

theorem room_piecesFor (most : Nat) : 1 ≤ piecesFor most := by simp only [piecesFor]; omega

theorem room_pieces_none {size pos : Nat} (h : size ≤ pos) (count : Nat) : pieces size pos count = [] := by
  cases count <;> simp [pieces]; omega

#property prop_pieces_of_a_blob_follow_each_other by
  intro size pos most
  simp only [prop_pieces_of_a_blob_follow_each_other, are_next_pieces]
  rcases Nat.le_total pos.toNat size.toNat with h | h
  · simp [(room_pieces _ (piecesFor most.toNat) _ h).1]
  · simp [room_pieces_none h, are_pieces_from]

#property prop_pieces_of_a_blob_come_to_its_end by
  intro size pos most
  simp only [prop_pieces_of_a_blob_come_to_its_end]
  by_cases h : size ≤ pos
  · have h' := UInt64.le_iff_toNat_le.mp h
    simp [CStyle.CCond.isTrue, h, count_of_pieces, end_of_pieces, room_pieces_none h']
  · have h' : pos.toNat < size.toNat := UInt64.lt_iff_toNat_lt.mp (UInt64.not_le.mp h)
    obtain ⟨-, -, -, hd⟩ := room_pieces size.toNat (piecesFor most.toNat) pos.toNat (Nat.le_of_lt h')
    have hc : pos.toNat < (((pieces size.toNat pos.toNat (piecesFor most.toNat)).getLast?.map (·.2)).getD pos.toNat) := by
      obtain ⟨n, hn⟩ : ∃ n, piecesFor most.toNat = n + 1 := ⟨piecesFor most.toNat - 1, by have := room_piecesFor most.toNat; omega⟩
      rw [hn]; unfold pieces; rw [if_pos h']
      have hm : min size.toNat (pos.toNat + readPiece) ≤ size.toNat := Nat.min_le_left ..
      obtain ⟨-, -, hx, -⟩ := room_pieces size.toNat n _ hm
      have h1 : pos.toNat < min size.toNat (pos.toNat + readPiece) := by simp only [readPiece]; omega
      have hl : ∀ x : Nat × Nat, ∀ l : List (Nat × Nat), ∀ p, ((x :: l).getLast?.map (·.2)).getD p = (l.getLast?.map (·.2)).getD x.2 := by
        intro x l p; cases l <;> simp [List.getLast?_cons]
      rw [hl]; simp only; omega
    have he := room_small hd
    have h1 : pos < end_of_pieces size pos most := by rw [UInt64.lt_iff_toNat_lt, end_of_pieces, he]; exact hc
    have h2 : end_of_pieces size pos most ≤ size := by rw [UInt64.le_iff_toNat_le, end_of_pieces, he]; exact hd
    simp [CStyle.CCond.isTrue, h, h1, h2]

/-- The pieces end no further than as many of them reach. -/
theorem room_pieces_reach (size : Nat) (count : Nat) : ∀ pos,
    (((pieces size pos count).getLast?.map (·.2)).getD pos) ≤ pos + count * readPiece := by
  induction count with
  | zero => intro pos; simp [pieces]
  | succ n ih =>
    intro pos
    unfold pieces
    split
    · have := ih (min size (pos + readPiece))
      have hl : ∀ x : Nat × Nat, ∀ l : List (Nat × Nat), ((x :: l).getLast?.map (·.2)).getD pos = (l.getLast?.map (·.2)).getD x.2 := by
        intro x l; cases l <;> simp [List.getLast?_cons]
      rw [hl, Nat.add_mul]; simp only; omega
    · simp

#property prop_pieces_of_a_blob_are_what_the_client_can_take by
  intro size pos most
  simp only [prop_pieces_of_a_blob_are_what_the_client_can_take]
  have hl : (pieces size.toNat pos.toNat (piecesFor most.toNat)).length ≤ piecesFor most.toNat := by
    rcases Nat.le_total pos.toNat size.toNat with h | h
    · exact (room_pieces _ _ _ h).2.1
    · simp [room_pieces_none h]
  have hp : piecesFor most.toNat = max 1 (most.toNat / 65552) := rfl
  have hm := most.toNat_lt
  by_cases h : most.toNat / 65552 ≤ 1
  · have : count_of_pieces size pos most ≤ 1 := by
      rw [UInt64.le_iff_toNat_le, count_of_pieces, Nat.toUInt64]; simp; omega
    simp [this]
  · have hr := room_pieces_reach size.toNat (piecesFor most.toNat) pos.toNat
    have he : (end_of_pieces size pos most).toNat ≤ pos.toNat + most.toNat ∧ pos.toNat ≤ (end_of_pieces size pos most).toNat := by
      have hk : piecesFor most.toNat * readPiece ≤ most.toNat := by rw [hp]; simp only [readPiece]; omega
      rcases Nat.le_total pos.toNat size.toNat with h | h
      · obtain ⟨-, -, hx, hd⟩ := room_pieces size.toNat (piecesFor most.toNat) pos.toNat h
        rw [end_of_pieces, room_small hd]; omega
      · simp [end_of_pieces, room_pieces_none h]
    have : end_of_pieces size pos most - pos ≤ most := by
      rw [UInt64.le_iff_toNat_le, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr he.2)]; omega
    simp [this]

/-! ### What is made of several answers -/

/-- What goes out of an answer in a round if the connection takes enough: none counts here that is asked for more. -/
def room_old (a : Answer) : Nat := min (min a.unsent sendStep) a.window

/-- What happens to the answers of a round, one by one: `r` is left to offer, and `l` to send. -/
def room_walk : Nat → Nat → List round_answer → List Outcome
  | _, _, [] => []
  | r, l, a :: rest =>
    let offer := min sendStep (min (if a.is_made then takes (.ofC a) else 0) r)
    let made := if offer = 0 then none else some (offer, a.makes.toNat)
    let bytes := (Answer.ofC a).unsent + (made.map (·.2)).getD 0
    let out := min (min bytes sendStep) (min (Answer.ofC a).window l)
    { answer := .ofC a, made, out } :: room_walk (r - (made.map (·.2)).getD 0) (l - out) rest

theorem room_outcomes_walk (answers : List round_answer) : ∀ r l : Nat,
    let made := (Id.run <| feed (m := Id) (·.2) (fun a offer => pure (offer, a.makes.toNat)) { left := r }
      (answers.map fun a => (if a.is_made then takes (.ofC a) else 0, a))).map
        fun (a, made) => { answer := .ofC a, made, out := 0 : Outcome }
    (made.zip (goOut l (made.map fun o => { o.answer with unsent := o.bytes }))).map (fun (o, out) => { o with out }) =
      room_walk r l answers := by
  induction answers with
  | nil => intro r l; rfl
  | cons a rest ih =>
    intro r l
    by_cases ho : min sendStep (min (if a.is_made then takes (.ofC a) else 0) r) = 0
    · have := ih r (l - min (min (Answer.ofC a).unsent sendStep) (min (Answer.ofC a).window l))
      simp only [List.map_cons, feed, Round.offer, ho, if_true, room_walk]
      simpa [goOut, sends, Outcome.bytes, Outcome.new] using this
    · have := ih (r - a.makes.toNat) (l - min (min ((Answer.ofC a).unsent + a.makes.toNat) sendStep) (min (Answer.ofC a).window l))
      simp only [List.map_cons, feed, Round.offer, ho, if_false, room_walk]
      simpa [goOut, sends, Outcome.bytes, Outcome.new, Round.made] using this

theorem room_outcomes (h : send_round) : outcomes h =
    room_walk (Round.begin h.connection.toNat (h.answers.toList.map .ofC)).left h.connection.toNat h.answers.toList :=
  room_outcomes_walk _ _ _

/-- What is left at the beginning, after what goes out of what is there. -/
theorem room_begin (answers : List Answer) :
    ∀ connection, (Round.begin connection answers).left = connection - (answers.map room_old).sum := by
  induction answers with
  | nil => intro c; rfl
  | cons a rest ih =>
    intro c
    have : (Round.begin c (a :: rest)).left = (Round.begin (c - sends c a) rest).left := rfl
    rw [this, ih]
    simp only [sends, room_old, List.map_cons, List.sum_cons]
    omega

/-- As long as there is something left to offer, there is as much to send, and what goes out of the answers to come. -/
theorem room_walk_good (answers : List round_answer) : ∀ r l : Nat, (r = 0 ∨ r + ((answers.map .ofC).map room_old).sum ≤ l) →
    ∀ i (hi : i < answers.length), ∃ o, (room_walk r l answers)[i]? = some o ∧ o.answer = .ofC answers[i] ∧
      (∀ offer bytes, o.made = some (offer, bytes) → (bytes ≤ offer → o.out = bytes) ∧ answers[i].unsent.toNat = 0 ∧ 0 < offer ∧
        offer ≤ answers[i].window.toNat ∧ bytes < 2 ^ 64) ∧ o.out ≤ answers[i].window.toNat := by
  induction answers with
  | nil => intro r l _ i hi; simp at hi
  | cons a rest ih =>
    intro r l hr i hi
    have hw := a.window.toNat_lt
    have hm := a.makes.toNat_lt
    have ht : (if a.is_made then takes (.ofC a) else 0) ≤ a.window.toNat ∧
        (0 < (if a.is_made then takes (.ofC a) else 0) → a.unsent.toNat = 0) := by
      simp only [takes, Answer.ofC]
      cases a.is_made <;> by_cases h0 : a.unsent.toNat > 0 <;> simp [h0] <;> omega
    have e1 : (Answer.ofC a).unsent = a.unsent.toNat := rfl
    have e2 : (Answer.ofC a).window = a.window.toNat := rfl
    have hs : 0 < sendStep := by decide
    simp only [List.map_cons, List.sum_cons, room_old, e1, e2] at hr
    generalize hx : (if a.is_made then takes (.ofC a) else 0) = x at ht
    cases i with
    | zero =>
      refine ⟨_, rfl, rfl, ?_, ?_⟩
      · intro offer bytes hb
        simp only [hx] at hb
        split at hb
        · simp at hb
        · next ho =>
          simp only [Option.some.injEq, Prod.mk.injEq] at hb
          obtain ⟨rfl, rfl⟩ := hb
          have h0 := ht.2 (by omega)
          refine ⟨fun hc => ?_, by simpa using h0, by omega, by simp only [List.getElem_cons_zero]; omega, hm⟩
          simp only [hx, ho, if_false, e1, e2, Option.map_some, Option.getD_some]
          omega
      · simp only [e2, List.getElem_cons_zero]; omega
    | succ i =>
      simp only [room_walk, List.getElem?_cons_succ, List.getElem_cons_succ]
      refine ih _ _ ?_ i (by simpa using hi)
      simp only [hx, e1, e2]
      split
      · simp only [Option.map_none, Option.getD_none]; omega
      · next ho =>
        have h0 := ht.2 (by omega)
        simp only [Option.map_some, Option.getD_some]; omega

/-- If an answer that could go on is not asked, nothing was left to offer: the answers have all that the connection takes. -/
theorem room_walk_used (answers : List round_answer) : ∀ r l : Nat, ∀ i (hi : i < answers.length), answers[i].is_made = true →
    answers[i].unsent.toNat = 0 → 0 < answers[i].window.toNat → (∀ o, (room_walk r l answers)[i]? = some o → o.made = none) →
      r + ((answers.map .ofC).map room_old).sum ≤ ((room_walk r l answers).map (·.bytes)).sum := by
  have all : ∀ (answers : List round_answer) (l : Nat),
      ((answers.map .ofC).map room_old).sum ≤ ((room_walk 0 l answers).map (·.bytes)).sum := by
    intro answers
    induction answers with
    | nil => intro l; simp [room_walk]
    | cons a rest ih =>
      intro l
      simp only [room_walk, Nat.min_zero, if_true, Option.map_none, Option.getD_none, Nat.add_zero, Nat.sub_zero, List.map_cons,
        List.sum_cons, Outcome.bytes, Outcome.new, room_old]
      have := ih (l - min (min (Answer.ofC a).unsent sendStep) (min (Answer.ofC a).window l))
      simp only [Outcome.bytes, Outcome.new] at this
      omega
  induction answers with
  | nil => intro r l i hi; simp at hi
  | cons a rest ih =>
    intro r l i hi h1 h2 h3 h4
    have hs : 0 < sendStep := by decide
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero] at h1 h2 h3
      have := h4 _ rfl
      have ht : takes (.ofC a) = a.window.toNat := by simp [takes, Answer.ofC, h2]
      simp only [h1, if_true, ht] at this
      split at this
      · next ho =>
        have : r = 0 := by omega
        subst this
        simpa using all (a :: rest) l
      · simp at this
    | succ i =>
      simp only [List.getElem_cons_succ] at h1 h2 h3
      simp only [room_walk, List.getElem?_cons_succ] at h4
      have := ih _ _ i (by simpa using hi) h1 h2 h3 h4
      simp only [Outcome.bytes, Outcome.new] at this
      simp only [room_walk, List.map_cons, List.sum_cons, Outcome.bytes, Outcome.new, room_old]
      omega

/-- All that goes out is no more than what there is to send. -/
theorem room_walk_out (answers : List round_answer) : ∀ r l : Nat, ((room_walk r l answers).map (·.out)).sum ≤ l := by
  induction answers with
  | nil => intro r l; simp [room_walk]
  | cons a rest ih =>
    intro r l
    simp only [room_walk, List.map_cons, List.sum_cons]
    refine Nat.le_trans (Nat.add_le_add_left (ih _ _) _) ?_
    omega

/-- If nothing goes out of an answer that is there, and that the client can take, those before it use up all there is to send. -/
theorem room_walk_goes (answers : List round_answer) : ∀ r l : Nat, ∀ i (hi : i < answers.length), 0 < answers[i].unsent.toNat →
    0 < answers[i].window.toNat → ∃ o, (room_walk r l answers)[i]? = some o ∧
      (0 < o.out ∨ l ≤ ((room_walk r l answers).map (·.out)).sum) := by
  induction answers with
  | nil => intro r l i hi; simp at hi
  | cons a rest ih =>
    intro r l i hi h1 h2
    have hs : 0 < sendStep := by decide
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero] at h1 h2
      refine ⟨_, rfl, ?_⟩
      have e1 : (Answer.ofC a).unsent = a.unsent.toNat := rfl
      have e2 : (Answer.ofC a).window = a.window.toNat := rfl
      simp only [room_walk, List.map_cons, List.sum_cons, e1, e2]
      omega
    | succ i =>
      simp only [List.getElem_cons_succ] at h1 h2
      simp only [room_walk, List.getElem?_cons_succ, List.map_cons, List.sum_cons]
      obtain ⟨o, h3, h4⟩ := ih _ _ i (by simpa using hi) h1 h2
      refine ⟨o, h3, h4.imp id fun h => ?_⟩
      omega

theorem room_outcome_good (h : send_round) (i : UInt64) (hi : i.toNat < h.answers.size) :
    (∀ offer bytes, (outcome h i).made = some (offer, bytes) → (bytes ≤ offer → (outcome h i).out = bytes) ∧
      (h.answers[i.toNat]'hi).unsent.toNat = 0 ∧ 0 < offer ∧ offer ≤ (h.answers[i.toNat]'hi).window.toNat ∧ bytes < 2 ^ 64) ∧
      (outcome h i).out ≤ (h.answers[i.toNat]'hi).window.toNat := by
  have hi' : i.toNat < h.answers.toList.length := by simpa using hi
  obtain ⟨o, h1, -, h2, h3⟩ := room_walk_good h.answers.toList (Round.begin h.connection.toNat (h.answers.toList.map .ofC)).left
    h.connection.toNat (by rw [room_begin]; omega) i.toNat hi'
  have : outcome h i = o := by rw [outcome, room_outcomes, List.getElem!_eq_getElem?_getD, h1]; rfl
  rw [this]
  exact ⟨by simpa using h2, by simpa using h3⟩

#property prop_what_is_not_copied_goes_out_at_once by
  intro h i
  simp only [prop_what_is_not_copied_goes_out_at_once]
  by_cases h1 : is_answer h i = true
  · obtain ⟨g, -⟩ := room_outcome_good h i (by simpa [is_answer] using h1)
    cases hm : (outcome h i).made with
    | none => simp [is_asked, hm, CStyle.CCond.isTrue]
    | some m =>
      obtain ⟨offer, bytes⟩ := m
      obtain ⟨g, -⟩ := g offer bytes hm
      by_cases hc : bytes ≤ offer
      · simp [goes_out, made, Outcome.new, hm, g hc, CStyle.CCond.isTrue]
      · simp [is_copied, hm, isCopied, Nat.not_le.mp hc, CStyle.CCond.isTrue]
  · simp [h1, CStyle.CCond.isTrue]

theorem room_get (h : send_round) (i : UInt64) (hi : i.toNat < h.answers.size) :
    h.answers[CStyle.CIndex.toNat i]! = h.answers[i.toNat]'hi := getElem!_pos h.answers i.toNat hi

#property prop_a_client_is_sent_no_more_than_it_can_take by
  intro h i
  simp only [prop_a_client_is_sent_no_more_than_it_can_take]
  by_cases h1 : is_answer h i = true
  · have hi : i.toNat < h.answers.size := by simpa [is_answer] using h1
    obtain ⟨-, g⟩ := room_outcome_good h i hi
    have hw := (h.answers[i.toNat]'hi).window.toNat_lt
    have k1 : goes_out h i ≤ (h.answers[i.toNat]'hi).window := by
      rw [UInt64.le_iff_toNat_le, goes_out, Nat.toUInt64, UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt g hw)]; exact g
    have k2 : is_exceeded h = false := by
      simp only [is_exceeded, room_outcomes, decide_eq_false_iff_not, Nat.not_lt]; exact room_walk_out _ _ _
    rw [room_get h i hi]
    simp [k1, k2, CStyle.CCond.isTrue]
  · simp [h1, CStyle.CCond.isTrue]

#property prop_an_answer_goes_out_if_its_client_can_take_some by
  intro h i
  simp only [prop_an_answer_goes_out_if_its_client_can_take_some]
  by_cases h1 : is_answer h i = true
  · have hi : i.toNat < h.answers.size := by simpa [is_answer] using h1
    have hi' : i.toNat < h.answers.toList.length := by simpa using hi
    rw [room_get h i hi]
    by_cases k1 : (h.answers[i.toNat]'hi).unsent = 0
    · simp [k1]
    · by_cases k2 : (h.answers[i.toNat]'hi).window = 0
      · simp [k2]
      · have pos : ∀ x : UInt64, x ≠ 0 → 0 < x.toNat := fun x hx =>
          Nat.pos_of_ne_zero fun h => hx (by rw [← UInt64.toNat_inj]; simpa using h)
        obtain ⟨o, h3, h4⟩ := room_walk_goes h.answers.toList (Round.begin h.connection.toNat (h.answers.toList.map .ofC)).left
          h.connection.toNat i.toNat hi' (by simpa using pos _ k1) (by simpa using pos _ k2)
        have e : outcome h i = o := by rw [outcome, room_outcomes, List.getElem!_eq_getElem?_getD, h3]; rfl
        rcases h4 with h4 | h4
        · have g := (room_outcome_good h i hi).2
          have hw := (h.answers[i.toNat]'hi).window.toNat_lt
          have : goes_out h i > 0 := by
            rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, goes_out, Nat.toUInt64, UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt g hw), e]
            simpa using h4
          simp [this]
        · have : is_connection_used h = true := by simpa only [is_connection_used, room_outcomes, decide_eq_true_eq] using h4
          simp [this, CStyle.CCond.isTrue]
  · simp [h1, CStyle.CCond.isTrue]

#property prop_an_answer_is_offered_what_its_client_can_take by
  intro h i
  simp only [prop_an_answer_is_offered_what_its_client_can_take]
  by_cases h1 : is_answer h i = true
  · have hi : i.toNat < h.answers.size := by simpa [is_answer] using h1
    obtain ⟨g, -⟩ := room_outcome_good h i hi
    cases hm : (outcome h i).made with
    | none => simp [is_asked, hm, CStyle.CCond.isTrue]
    | some m =>
      obtain ⟨offer, bytes⟩ := m
      obtain ⟨-, g1, g2, g3, -⟩ := g offer bytes hm
      have hw := (h.answers[i.toNat]'hi).window.toNat_lt
      have e : (offered h i).toNat = offer := by
        simp only [offered, Outcome.offer, hm, Option.map_some, Option.getD_some, Nat.toUInt64]
        exact UInt64.toNat_ofNat_of_lt' (Nat.lt_of_le_of_lt g3 hw)
      have k1 : (h.answers[i.toNat]'hi).unsent = 0 := by rw [← UInt64.toNat_inj]; simpa using g1
      have k2 : offered h i > 0 := by rw [gt_iff_lt, UInt64.lt_iff_toNat_lt, e]; simpa using g2
      have k3 : offered h i ≤ (h.answers[i.toNat]'hi).window := by rw [UInt64.le_iff_toNat_le, e]; exact g3
      rw [room_get h i hi]
      simp [k1, k2, k3]
  · simp [h1, CStyle.CCond.isTrue]

#property prop_an_answer_goes_on_if_its_client_can_take_more by
  intro h i
  simp only [prop_an_answer_goes_on_if_its_client_can_take_more]
  by_cases h1 : is_answer h i = true
  · have hi : i.toNat < h.answers.size := by simpa [is_answer] using h1
    have hi' : i.toNat < h.answers.toList.length := by simpa using hi
    rw [room_get h i hi]
    by_cases k1 : (h.answers[i.toNat]'hi).is_made = true
    · by_cases k2 : (h.answers[i.toNat]'hi).unsent = 0
      · by_cases k3 : (h.answers[i.toNat]'hi).window = 0
        · simp [k3]
        · by_cases k4 : is_asked h i = true
          · simp [k4, CStyle.CCond.isTrue]
          · have g := room_walk_used h.answers.toList (Round.begin h.connection.toNat (h.answers.toList.map .ofC)).left
              h.connection.toNat i.toNat hi' (by simpa using k1) (by simp [k2])
              (by have : (h.answers[i.toNat]'hi).window.toNat ≠ 0 := fun h => k3 (by rw [← UInt64.toNat_inj]; simpa using h)
                  simp only [Array.getElem_toList]; omega)
              (by intro o ho
                  have : outcome h i = o := by rw [outcome, room_outcomes, List.getElem!_eq_getElem?_getD, ho]; rfl
                  simpa [is_asked, this] using k4)
            have : is_used_up h = true := by
              rw [room_begin] at g
              simp only [is_used_up, room_outcomes, room_begin, decide_eq_true_eq]
              omega
            simp [this, CStyle.CCond.isTrue]
      · have : (h.answers[i.toNat]'hi).unsent > 0 := by
          rw [gt_iff_lt, UInt64.lt_iff_toNat_lt]
          have : (h.answers[i.toNat]'hi).unsent.toNat ≠ 0 := fun h => k2 (by rw [← UInt64.toNat_inj]; simpa using h)
          simpa using Nat.pos_of_ne_zero this
        simp [this]
    · simp [k1, CStyle.CCond.isTrue]
  · simp [h1, CStyle.CCond.isTrue]

/-! ### How much room a call asks for -/

theorem room_needed_eq (bytes : UInt64) : (room_needed bytes).toNat = needs bytes.toNat := by
  rw [room_needed, room_toNat_ofNat]; have := bytes.toNat_lt; simp only [needs]; split <;> omega

#property prop_a_small_call_needs_no_room by
  intro bytes
  have : room_needed bytes = if bytes ≤ 65535 then 0 else bytes := by
    rw [← UInt64.toNat_inj, room_needed_eq, needs]
    have : (bytes ≤ 65535) = (bytes.toNat ≤ firstWindow) := propext UInt64.le_iff_toNat_le
    simp only [this]; split <;> rfl
  simp [prop_a_small_call_needs_no_room, this]

#property prop_a_call_with_one_message_has_room_for_its_answer by
  intro message answer
  simp only [prop_a_call_with_one_message_has_room_for_its_answer]
  by_cases h1 : message > 4194304
  · simp [h1, CStyle.CCond.isTrue]
  by_cases h2 : answer > message
  · simp [h2, CStyle.CCond.isTrue]
  have h1' : message.toNat ≤ 4194304 := by simpa [UInt64.lt_iff_toNat_lt] using h1
  have h2' : answer.toNat ≤ message.toNat := by simpa [UInt64.lt_iff_toNat_lt] using h2
  have : message + answer ≤ room_for_unary message := by
    rw [UInt64.le_iff_toNat_le, room_for_unary, room_toNat_ofNat (by simp only [forUnary]; omega), UInt64.toNat_add]
    simp only [forUnary]; omega
  simp [h1, h2, this, CStyle.CCond.isTrue]

theorem room_largest {most : Nat} (trees : List Nat) : ∀ first, first ≤ most → (trees.filter (· ≤ most)).foldl max first ≤ most := by
  induction trees with
  | nil => intro first h; simpa using h
  | cons t ts ih =>
    intro first h
    by_cases ht : t ≤ most
    · simpa [ht] using ih (max first t) (by omega)
    · simpa [ht] using ih first h

theorem room_needs_max (a b : Nat) : needs (max a b) = max (needs a) (needs b) := by
  simp only [needs]
  by_cases h1 : a ≤ firstWindow <;> by_cases h2 : b ≤ firstWindow <;> by_cases h3 : max a b ≤ firstWindow <;>
    simp only [h1, h2, h3, if_true, if_false] <;> omega

#property prop_a_result_without_trees_needs_room_for_itself by
  intro most size
  have : room_for_result most size default = room_needed size := by
    show (forResult most.toNat size.toNat []).toUInt64 = _
    simp [forResult, room_needed]
  simp [prop_a_result_without_trees_needs_room_for_itself, this]

theorem room_result_eq {most size : UInt64} (trees : tree_sizes) (h1 : most.toNat ≤ 4294967296) (h2 : size.toNat ≤ 4294967296) :
    (room_for_result most size trees).toNat = forResult most.toNat size.toNat (trees.sizes.toList.map (·.toNat)) := by
  have := room_largest (most := most.toNat) (trees.sizes.toList.map (·.toNat)) 0 (Nat.zero_le _)
  rw [room_for_result, room_toNat_ofNat]
  simp only [forResult, needs]; split <;> omega

#property prop_a_result_needs_room_for_each_of_its_trees by
  intro most size trees tree
  simp only [prop_a_result_needs_room_for_each_of_its_trees]
  by_cases h1 : most > 4294967296
  · simp [h1, CStyle.CCond.isTrue]
  by_cases h2 : size > 4294967296
  · simp [h2, CStyle.CCond.isTrue]
  have h1' : most.toNat ≤ 4294967296 := by simpa [UInt64.lt_iff_toNat_lt] using h1
  have h2' : size.toNat ≤ 4294967296 := by simpa [UInt64.lt_iff_toNat_lt] using h2
  have ha := room_result_eq (with_tree trees tree) h1' h2'
  have hb := room_result_eq trees h1' h2'
  by_cases h3 : tree > most
  · have h3' : ¬ (tree.toNat ≤ most.toNat) := by simpa [UInt64.lt_iff_toNat_lt] using h3
    have : room_for_result most size (with_tree trees tree) = room_for_result most size trees := by
      rw [← UInt64.toNat_inj, ha, hb]; simp [with_tree, forResult, h3']
    simp [h1, h2, h3, this, CStyle.CCond.isTrue]
  · have h3' : tree.toNat ≤ most.toNat := by simpa [UInt64.lt_iff_toNat_lt] using h3
    have hs : (size + tree).toNat = size.toNat + tree.toNat := by rw [UInt64.toNat_add]; omega
    have hx : (room_for_result most size (with_tree trees tree)).toNat =
        max (room_for_result most size trees).toNat (room_needed (size + tree)).toNat := by
      rw [ha, hb, room_needed_eq, hs]
      simp only [with_tree, forResult, Array.toList_push, List.map_append, List.filter_append, List.foldl_append, ← room_needs_max]
      simp only [List.map_cons, List.map_nil, h3', decide_true, List.filter_cons_of_pos, List.filter_nil, List.foldl_cons, List.foldl_nil]
      congr 1; omega
    have : room_for_result most size (with_tree trees tree) =
        if room_needed (size + tree) > room_for_result most size trees then room_needed (size + tree)
        else room_for_result most size trees := by
      rw [← UInt64.toNat_inj, hx]
      simp only [GT.gt, UInt64.lt_iff_toNat_lt]; split <;> omega
    simp [h1, h2, h3, this, CStyle.CCond.isTrue]

/-! ### The name of an upload -/

#property prop_a_message_without_a_name_is_not_awaited by
  intro size tag one two
  simp only [prop_a_message_without_a_name_is_not_awaited]
  by_cases h1 : size = 0
  · simp [h1]
  by_cases h2 : tag = 10
  · simp [h2]
  have h1' : size.toNat ≠ 0 := fun h => h1 (UInt64.toNat_inj.mp h)
  simp [has_no_name, nameAt, h1', h2]

#property prop_the_name_of_an_upload_is_found by
  intro size length any
  simp only [prop_the_name_of_an_upload_is_found]
  by_cases hl : length ≥ 16384
  · simp [hl, CStyle.CCond.isTrue]
  have hl' : length.toNat < 16384 := by simpa [UInt64.le_iff_toNat_le] using hl
  have b1 : ∀ n : UInt64, (CStyle.CCast.cast n : UInt8).toNat = n.toNat % 256 := fun n => by simp [CStyle.CCast.cast]
  have b2 : ∀ n : UInt8, (n < 128) = (n.toNat < 128) := fun n => propext UInt8.lt_iff_toNat_lt
  have b3 : ∀ n : UInt8, (n ≥ 128) = (128 ≤ n.toNat) := fun n => propext UInt8.le_iff_toNat_le
  have c2 : (length % 128 + 128).toNat = length.toNat % 128 + 128 := by rw [UInt64.toNat_add, UInt64.toNat_mod]; simp; omega
  have c3 : (length / 128).toNat = length.toNat / 128 := by simp
  have a3 : (size ≤ 1) = (size.toNat ≤ 1) := propext UInt64.le_iff_toNat_le
  have a4 : (size ≤ 2) = (size.toNat ≤ 2) := propext UInt64.le_iff_toNat_le
  have a5 : (size > 0) = (0 < size.toNat) := propext UInt64.lt_iff_toNat_lt
  have hs := size.toNat_lt
  by_cases h1 : length < 128
  · have h1' : length.toNat < 128 := by simpa [UInt64.lt_iff_toNat_lt] using h1
    have a6 : (size < 2 + length) = (size.toNat < 2 + length.toNat) := propext <| by
      rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add]; simp; omega
    have a7 : (2 + length).toNat = 2 + length.toNat := by rw [UInt64.toNat_add]; simp; omega
    have m : length.toNat % 256 = length.toNat := by omega
    by_cases d0 : size.toNat = 0
    · have : 0 < 2 + length.toNat := by omega
      simp [hl, h1, CStyle.CCond.isTrue, a6, d0, this, is_name_awaited, nameAt]
    by_cases d1 : size.toNat = 1
    · have : 1 < 2 + length.toNat := by omega
      simp [this, hl, h1, CStyle.CCond.isTrue, a3, a4, a5, a6, d1, is_name_awaited, nameAt]
    have e1 : ¬ size.toNat ≤ 1 := by omega
    have e0 : 0 < size.toNat := by omega
    by_cases hf : size.toNat < 2 + length.toNat
    · simp only [hl, h1, CStyle.CCond.isTrue, a3, a4, a5, a6, d0, d1, e0, e1, hf, is_name_awaited, nameAt, b1, b2, m, h1', if_true,
        if_false, decide_true, decide_false, Bool.false_eq_true]
      simp [Nat.not_le.mpr hf]
    · simp only [hl, h1, CStyle.CCond.isTrue, a3, a4, a5, a6, a7, d0, d1, e0, e1, hf, is_name_at, nameAt, b1, b2, m, h1', if_true,
        if_false, decide_true, decide_false, Bool.false_eq_true]
      simp [Nat.not_lt.mp hf]
  · have h1' : ¬ length.toNat < 128 := by simpa [UInt64.lt_iff_toNat_lt] using h1
    have a6 : (size < 3 + length) = (size.toNat < 3 + length.toNat) := propext <| by
      rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add]; simp; omega
    have a7 : (3 + length).toNat = 3 + length.toNat := by rw [UInt64.toNat_add]; simp; omega
    have m1 : (length.toNat % 128 + 128) % 256 = length.toNat % 128 + 128 := by omega
    have m2 : (length.toNat / 128) % 256 = length.toNat / 128 := by omega
    by_cases d0 : size.toNat = 0
    · have : 0 < 3 + length.toNat := by omega
      simp [hl, h1, CStyle.CCond.isTrue, a6, d0, this, is_name_awaited, nameAt]
    by_cases d1 : size.toNat = 1
    · have : 1 < 3 + length.toNat := by omega
      simp [hl, h1, CStyle.CCond.isTrue, a3, a4, a5, a6, d1, this, is_name_awaited, nameAt]
    have e1 : ¬ size.toNat ≤ 1 := by omega
    have e0 : 0 < size.toNat := by omega
    have n1 : ¬ length.toNat % 128 + 128 < 128 := by omega
    have n2 : ¬ 128 ≤ length.toNat / 128 := by omega
    have n3 : length.toNat % 128 + 128 - 128 + 128 * (length.toNat / 128) = length.toNat := by omega
    by_cases d2 : size.toNat = 2
    · have : 2 < 3 + length.toNat := by omega
      have n4 : ¬ (CStyle.CCast.cast (length % 128 + 128) : UInt8).toNat < 128 := by rw [b1, c2, m1]; exact n1
      simp only [hl, h1, CStyle.CCond.isTrue, a3, a4, a5, a6, d2, this, is_name_awaited, nameAt, b2, n4, if_true,
        if_false, decide_true, decide_false, Bool.false_eq_true]
      simp [n4]
    have e2 : ¬ size.toNat ≤ 2 := by omega
    by_cases hf : size.toNat < 3 + length.toNat
    · simp only [hl, h1, CStyle.CCond.isTrue, a3, a4, a5, a6, d0, d1, d2, e0, e1, e2, hf, is_name_awaited, nameAt, b1, b2, b3, c2, c3,
        m1, m2, n1, n2, n3, if_true, if_false, decide_true, decide_false, Bool.false_eq_true, Bool.or_false]
      simp [Nat.not_le.mpr hf]
    · simp only [hl, h1, CStyle.CCond.isTrue, a3, a4, a5, a6, a7, d0, d1, d2, e0, e1, e2, hf, is_name_at, nameAt, b1, b2, b3, c2, c3,
        m1, m2, n1, n2, n3, if_true, if_false, decide_true, decide_false, Bool.false_eq_true, Bool.or_false]
      simp [Nat.not_lt.mp hf]

#witness witness_a_call_waits_for_the_room_of_another

end
