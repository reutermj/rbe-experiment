module

public import spec.claims.Strikes
import all spec.claims.Strikes
import all impl.Strikes

/-! Proves the properties of `spec.claims.Strikes`. The build checks these proofs: review the properties. -/

open CStyle.Ext.Api Strikes

public section

/-- What is known of an action. -/
def entryOf (s : strikes_state) (key : action_key) : Option Strikes.Entry := s.entries.find? (·.key == key)

theorem find_none_of {l : List Strikes.Entry} {key : action_key} (h : key ∉ l.map (·.key)) (p : Strikes.Entry → Bool) :
    l.find? (fun e => e.key == key && p e) = none :=
  List.find?_eq_none.mpr fun e he hp => by
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    exact h (List.mem_map.mpr ⟨e, he, hp.1⟩)

/-- Where no action is there twice, what is found of one with something more is what is found of it, if that is so of it. -/
theorem find_with {l : List Strikes.Entry} (hd : (l.map (·.key)).Nodup) (key : action_key) (p : Strikes.Entry → Bool) :
    l.find? (fun e => e.key == key && p e) = (l.find? (·.key == key)).filter p := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons, List.nodup_cons] at hd
    by_cases hk : x.key = key
    · subst hk
      by_cases hp : p x = true
      · simp [List.find?_cons, hp, Option.filter]
      · have := find_none_of hd.1 p
        simp [List.find?_cons, hp, this, Option.filter]
    · simp [List.find?_cons, hk, ih hd.2]

theorem once_iff (s : strikes_state) : each_once s = true ↔ (s.entries.map (·.key)).Nodup := by simp [each_once]

theorem has_iff (s : strikes_state) (hd : each_once s = true) (key : action_key) (now n : UInt64) :
    has_strikes s key now n = true ↔ ((((entryOf s key).filter (·.fresh now.toNat)).map (·.count)).getD 0) = n.toNat := by
  simp only [has_strikes, beq_iff_eq, find_with ((once_iff s).mp hd) key (·.fresh now.toNat), entryOf]

theorem out_iff (s : strikes_state) (hd : each_once s = true) (key : action_key) (now : UInt64) :
    not_to_run s key now = true ↔ ∃ e, entryOf s key = some e ∧ e.fresh now.toNat = true ∧ most ≤ e.count := by
  simp only [not_to_run, Strikes.out, List.any_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, entryOf]
  constructor
  · rintro ⟨e, he, ⟨hk, hf⟩, hc⟩
    have := find_with ((once_iff s).mp hd) key fun x => x.fresh now.toNat && decide (most ≤ x.count)
    have hfound : (s.entries.find? fun x => x.key == key && (x.fresh now.toNat && decide (most ≤ x.count))).isSome :=
      List.find?_isSome.mpr ⟨e, he, by simp [hk, hf, hc]⟩
    rw [this] at hfound
    cases hx : s.entries.find? (·.key == key) with
    | none => simp [hx] at hfound
    | some x =>
      simp [hx, Option.filter] at hfound
      exact ⟨x, rfl, hfound.1, hfound.2⟩
  · rintro ⟨e, he, hf, hc⟩
    exact ⟨e, List.mem_of_find?_eq_some he, ⟨by simpa using List.find?_some he, hf⟩, hc⟩

#property prop_nothing_is_struck_at_first by
  intro key now
  simp [prop_nothing_is_struck_at_first, CStyle.CCond.isTrue, each_once, nothing_struck, has_strikes, not_to_run, Strikes.out]

#property prop_not_run_once_struck_out by
  intro s key now strikes
  simp only [prop_not_run_once_struck_out]
  split
  · rfl
  · next hc =>
    have hc : each_once s = true ∧ has_strikes s key now strikes = true := by simpa [CStyle.CCond.isTrue] using hc
    have hs := (has_iff s hc.1 key now strikes).mp hc.2
    have key' : not_to_run s key now = decide (strikes ≥ strikes_allowed) := by
      rw [Bool.eq_iff_iff, out_iff s hc.1, decide_eq_true_eq]
      have hm : strikes ≥ strikes_allowed ↔ most ≤ strikes.toNat := by
        simp [strikes_allowed, UInt64.le_iff_toNat_le, most]
      rw [hm, ← hs]
      cases he : entryOf s key with
      | none => simp [most]
      | some e =>
        by_cases hf : e.fresh now.toNat = true
        · simp [Option.filter, hf]
        · simp [Option.filter, hf, most]
    simp [CStyle.CCond.isTrue, key']

/-! ## Adding -/

theorem find_of_mem {l : List Strikes.Entry} (hd : (l.map (·.key)).Nodup) {e : Strikes.Entry} (he : e ∈ l) :
    l.find? (·.key == e.key) = some e := by
  induction l with
  | nil => cases he
  | cons x l ih =>
    rw [List.map_cons, List.nodup_cons] at hd
    rcases List.mem_cons.mp he with rfl | he
    · simp [List.find?_cons]
    · have hne : x.key ≠ e.key := fun h => hd.1 (List.mem_map.mpr ⟨e, he, h.symm⟩)
      simp [List.find?_cons, hne, ih hd.2 he]

/-- The parts of what is known after machines went away under an action. -/
theorem add_eq (s : strikes_state) (key : action_key) (count now : Nat) :
    (s.add key count now).entries =
      { key, count := (((s.entries.filter (·.fresh now)).find? (·.key == key)).map (·.count)).getD 0 + count, last := now } ::
        (((s.entries.filter (·.fresh now)).filter (·.key != key)).take (maxKept - 1)) := by
  simp [Strikes.add, maxKept]

theorem kept_find (s : strikes_state) (hd : each_once s = true) (key : action_key) (now : Nat) :
    (s.entries.filter (·.fresh now)).find? (·.key == key) = (entryOf s key).filter (·.fresh now) := by
  rw [List.find?_filter, entryOf, ← find_with ((once_iff s).mp hd) key (·.fresh now)]
  congr 1
  funext e
  cases e.fresh now <;> cases e.key == key <;> rfl

theorem window_pos (now : Nat) : ({ key := default, count := 0, last := now } : Strikes.Entry).fresh now = true := by
  simp [Strikes.Entry.fresh, window]

theorem rest_sub (s : strikes_state) (key : action_key) (now : Nat) :
    (((s.entries.filter (·.fresh now)).filter (·.key != key)).take (maxKept - 1)).Sublist s.entries :=
  (List.take_sublist _ _).trans ((List.filter_sublist).trans List.filter_sublist)

theorem add_once (s : strikes_state) (hd : each_once s = true) (key : action_key) (count now : Nat) :
    each_once (s.add key count now) = true := by
  rw [once_iff, add_eq, List.map_cons, List.nodup_cons]
  refine ⟨fun hm => ?_, ((rest_sub s key now).map _).nodup ((once_iff s).mp hd)⟩
  obtain ⟨e, he, hk⟩ := List.mem_map.mp hm
  have := (List.mem_filter.mp (List.mem_of_mem_take he)).2
  simp at this
  exact this hk

theorem add_entry (s : strikes_state) (key : action_key) (count now : Nat) :
    entryOf (s.add key count now) key = some
      { key, count := (((s.entries.filter (·.fresh now)).find? (·.key == key)).map (·.count)).getD 0 + count, last := now } := by
  simp [entryOf, add_eq, List.find?_cons]

#property prop_strikes_add_up by
  intro s key count now strikes
  simp only [prop_strikes_add_up]
  split
  · rfl
  · next hc =>
    have hc : (each_once s = true ∧ has_strikes s key now strikes = true) ∧ adds_up strikes count = true := by
      simpa [CStyle.CCond.isTrue] using hc
    obtain ⟨⟨hd, hs⟩, ha⟩ := hc
    have hs := (has_iff s hd key now strikes).mp hs
    have ha : strikes.toNat + count.toNat < UInt64.size := by simpa [adds_up] using ha
    have hadd : (strikes + count).toNat = strikes.toNat + count.toNat := by
      rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt ha
    have hd' := add_once s hd key count.toNat now.toNat
    have he := add_entry s key count.toNat now.toNat
    rw [kept_find s hd, hs] at he
    have h1 : has_strikes (after_strikes s key count now) key now (strikes + count) = true := by
      rw [after_strikes, has_iff _ hd', he, hadd]
      simp [Option.filter, Strikes.Entry.fresh, window]
    have h2 : last_was (after_strikes s key count now) key now = true := by
      have he' : (s.add key count.toNat now.toNat).entries.find? (·.key == key) = _ := he
      simp [last_was, after_strikes, he']
    have h3 : each_once (after_strikes s key count now) = true := hd'
    simp [CStyle.CCond.isTrue, h1, h2, h3]

#property prop_strikes_are_for_one_action by
  intro s key other count now strikes
  simp only [prop_strikes_are_for_one_action]
  split
  · rfl
  · next hc =>
    have hc : (each_once s = true ∧ key ≠ other) ∧ strikes ≠ 0 := by simpa [CStyle.CCond.isTrue] using hc
    obtain ⟨⟨hd, hne⟩, h0⟩ := hc
    split
    · rfl
    · next ha =>
      have ha : has_strikes (after_strikes s key count now) other now strikes = true := by
        simpa [CStyle.CCond.isTrue] using ha
      have hd' := add_once s hd key count.toNat now.toNat
      rw [after_strikes, has_iff _ hd'] at ha
      have hn0 : strikes.toNat ≠ 0 := fun e => h0 (UInt64.toNat_inj.mp e)
      -- It is known of the other action after, and so it was before.
      cases he : entryOf (s.add key count.toNat now.toNat) other with
      | none => simp [he] at ha; exact absurd ha.symm hn0
      | some e =>
        by_cases hf : e.fresh now.toNat = true
        · have hc : e.count = strikes.toNat := by simpa [he, Option.filter, hf] using ha
          have hmem := List.mem_of_find?_eq_some he
          have hk : e.key = other := by simpa using List.find?_some he
          rw [add_eq] at hmem
          rcases List.mem_cons.mp hmem with rfl | hmem
          · exact absurd hk hne
          · have hin : e ∈ s.entries := (rest_sub s key now.toNat).subset hmem
            have hfound := find_of_mem ((once_iff s).mp hd) hin
            rw [hk] at hfound
            have : has_strikes s other now strikes = true := by
              rw [has_iff s hd, entryOf, hfound]; simp [Option.filter, hf, hc]
            simp [CStyle.CCond.isTrue, this]
        · simp [he, Option.filter, hf] at ha; exact absurd ha.symm hn0

#property prop_strikes_are_forgotten by
  intro s key last now later strikes
  simp only [prop_strikes_are_forgotten]
  split
  · rfl
  · next hc =>
    have hc : (each_once s = true ∧ last_was s key last = true) ∧ has_strikes s key now strikes = true := by
      simpa [CStyle.CCond.isTrue] using hc
    obtain ⟨⟨hd, hl⟩, hs⟩ := hc
    split
    · rfl
    · next hc2 =>
      have hc2 : adds_up last strikes_window = true ∧ now ≤ later := by simpa [CStyle.CCond.isTrue] using hc2
      have hw : strikes_window.toNat = window := by decide
      have hsum : (last + strikes_window).toNat = last.toNat + window := by
        have := hc2.1
        simp only [adds_up, decide_eq_true_eq, hw] at this
        rw [UInt64.toNat_add, hw]; exact Nat.mod_eq_of_lt this
      have hs := (has_iff s hd key now strikes).mp hs
      cases he : entryOf s key with
      | none =>
        have he' : s.entries.find? (·.key == key) = none := he
        simp [last_was, he'] at hl
      | some e =>
        have hlast : e.last = last.toNat := by
          have he' : s.entries.find? (·.key == key) = some e := he
          simpa [last_was, he'] using hl
        have hle := UInt64.le_iff_toNat_le.mp hc2.2
        by_cases hlt : later < last + strikes_window
        · have hlt' := UInt64.lt_iff_toNat_lt.mp hlt
          rw [hsum] at hlt'
          have f1 : e.fresh later.toNat = true := by simp [Strikes.Entry.fresh, hlast]; omega
          have f2 : e.fresh now.toNat = true := by simp [Strikes.Entry.fresh, hlast]; omega
          have : has_strikes s key later strikes = true := by
            rw [has_iff s hd, he]; rw [he] at hs
            simpa [Option.filter, f1, f2] using hs
          simp [CStyle.CCond.isTrue, hlt, this]
        · have hge : last.toNat + window ≤ later.toNat := by
            have := UInt64.not_lt.mp hlt
            have := UInt64.le_iff_toNat_le.mp this
            rw [hsum] at this; exact this
          have f1 : e.fresh later.toNat = false := by simp [Strikes.Entry.fresh, hlast]; omega
          have h1 : has_strikes s key later 0 = true := by
            rw [has_iff s hd, he]; simp [Option.filter, f1]
          have h2 : not_to_run s key later = false := by
            refine Bool.eq_false_iff.mpr fun hx => ?_
            obtain ⟨e', he', hf', -⟩ := (out_iff s hd key later).mp hx
            rw [he] at he'; obtain rfl := Option.some.inj he'
            rw [f1] at hf'; cases hf'
          simp [CStyle.CCond.isTrue, hlt, h1, h2]

/-! ## The numbers, others, runs and histories -/

#property prop_three_strikes_in_ten_minutes by
  simp [prop_three_strikes_in_ten_minutes, CStyle.CCond.isTrue, strikes_allowed, strikes_window, strikes_kept, most, window, maxKept]

theorem take_filter (l : List Strikes.Entry) (p : Strikes.Entry → Bool) (n : Nat) :
    ((l.filter p).take n).filter p = (l.filter p).take n :=
  List.filter_eq_self.mpr fun _ ha => (List.mem_filter.mp (List.mem_of_mem_take ha)).2

#property prop_the_oldest_are_forgotten_when_full by
  intro s key count now
  have hw : strikes_window.toNat = window := by decide
  have hk : (strikes_kept - 1).toNat = maxKept - 1 := by decide
  have e1 : known_of_others (after_strikes s key count now) key =
      ((s.entries.filter (·.fresh now.toNat)).filter (·.key != key)).take (maxKept - 1) := by
    simp only [known_of_others, after_strikes, add_eq]
    rw [List.filter_cons]
    simp only [bne_self_eq_false, Bool.false_eq_true, if_false]
    exact take_filter _ _ _
  have e2 : newest_of_others s key now (strikes_kept - 1) =
      ((s.entries.filter (·.fresh now.toNat)).filter (·.key != key)).take (maxKept - 1) := by
    simp only [newest_of_others, known_of_others, hw, hk, List.filter_filter]
    congr 1
    apply List.filter_congr
    intro e _
    simp only [Entry.fresh]
    exact Bool.and_comm _ _
  have e3 : is_newest (after_strikes s key count now) key = true := by simp [is_newest, after_strikes, add_eq]
  simp [prop_the_oldest_are_forgotten_when_full, CStyle.CCond.isTrue, same_list, e1, e2, e3]

#property prop_a_run_ended_as_its_answer_says by
  intro p
  cases h : p.workersWent <;>
    simp [prop_a_run_ended_as_its_answer_says, CStyle.CCond.isTrue, run_end_of, Pool.Steps.endedWith, says_that_workers_went,
      answer_that_workers_went, Pool.Steps.tooManyLost, worker_went_too_often, machine_went_after_it_began, h]

#property prop_strikes_of_others_are_kept by
  intro s key other count now strikes last
  simp only [prop_strikes_of_others_are_kept]
  split
  · rfl
  · next hc =>
    have hc : ((each_once s = true ∧ key ≠ other) ∧ strikes ≠ 0) ∧ has_room s = true := by simpa [CStyle.CCond.isTrue] using hc
    obtain ⟨⟨⟨hd, hne⟩, h0⟩, hroom⟩ := hc
    split
    · rfl
    · next hc2 =>
      have hc2 : has_strikes s other now strikes = true ∧ last_was s other last = true := by
        simpa [CStyle.CCond.isTrue] using hc2
      have hn0 : strikes.toNat ≠ 0 := fun e => h0 (UInt64.toNat_inj.mp e)
      have hs := (has_iff s hd other now strikes).mp hc2.1
      cases he : entryOf s other with
      | none => simp [he] at hs; exact absurd hs.symm hn0
      | some e =>
        by_cases hf : e.fresh now.toNat = true
        · have hcount : e.count = strikes.toNat := by simpa [he, Option.filter, hf] using hs
          have he' : s.entries.find? (·.key == other) = some e := he
          have hlast : e.last = last.toNat := by simpa [last_was, he'] using hc2.2
          have hk : e.key = other := by simpa using List.find?_some he'
          have hmem : e ∈ s.entries := List.mem_of_find?_eq_some he'
          have hlen : ((s.entries.filter (·.fresh now.toNat)).filter (·.key != key)).length ≤ maxKept - 1 := by
            have h1 := (List.filter_sublist (p := (·.key != key)) (l := s.entries.filter (·.fresh now.toNat))).length_le
            have h2 := (List.filter_sublist (p := (·.fresh now.toNat)) (l := s.entries)).length_le
            have h3 : s.entries.length < maxKept := by simpa [has_room, strikes_kept, maxKept] using hroom
            omega
          have hin : e ∈ (s.add key count.toNat now.toNat).entries := by
            rw [add_eq, List.take_of_length_le hlen]
            refine List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hmem, hf⟩, ?_⟩)
            simp only [bne_iff_ne, ne_eq, hk]
            exact fun h => hne h.symm
          have hd' := add_once s hd key count.toNat now.toNat
          have hfound := find_of_mem ((once_iff _).mp hd') hin
          rw [hk] at hfound
          have h1 : has_strikes (after_strikes s key count now) other now strikes = true := by
            rw [after_strikes, has_iff _ hd', entryOf, hfound]; simp [Option.filter, hf, hcount]
          have h2 : last_was (after_strikes s key count now) other last = true := by
            simp [last_was, after_strikes, hfound, hlast]
          simp [CStyle.CCond.isTrue, h1, h2]
        · simp [he, Option.filter, hf] at hs; exact absurd hs.symm hn0

#property prop_who_is_not_run_is_told_internal by
  decide

#property prop_what_a_run_counts by
  intro e
  cases e with
  | workerWentTooOften =>
    simp [prop_what_a_run_counts, CStyle.CCond.isTrue, worker_went_too_often, strikes_counted, counted, strikes_allowed]
  | machineWent begun =>
    cases begun <;>
      simp [prop_what_a_run_counts, CStyle.CCond.isTrue, worker_went_too_often, machine_went_after_it_began, strikes_counted, counted]
  | otherwise =>
    simp [prop_what_a_run_counts, CStyle.CCond.isTrue, worker_went_too_often, machine_went_after_it_began, strikes_counted, counted]

theorem counted_small (e : run_end) : counted e < UInt64.size := by
  cases e with
  | workerWentTooOften => simp [counted, most, UInt64.size]
  | machineWent begun => cases begun <;> simp [counted, UInt64.size]
  | otherwise => simp [counted, UInt64.size]

#property prop_a_run_that_counts_for_none_changes_nothing by
  intro s key e now
  have hsmall := counted_small e
  have hto : (strikes_counted e).toNat = counted e := by simp [strikes_counted, Nat.toUInt64, Nat.mod_eq_of_lt hsmall]
  have hz : (strikes_counted e == 0) = decide (counted e = 0) := by
    rw [Bool.eq_iff_iff]
    simp only [beq_iff_eq, decide_eq_true_eq]
    constructor
    · intro h; rw [← hto, h]; rfl
    · intro h; exact UInt64.toNat_inj.mp (by rw [hto, h]; rfl)
  simp only [prop_a_run_that_counts_for_none_changes_nothing]
  by_cases h0 : counted e = 0
  · simp [CStyle.CCond.isTrue, hz, h0, after_run, Strikes.ended, same_strikes]
  · simp [CStyle.CCond.isTrue, hz, h0, after_run, Strikes.ended, same_strikes, after_strikes, hto]

theorem add_within (s : strikes_state) (key : action_key) (count now : Nat) : (s.add key count now).entries.length ≤ maxKept := by
  rw [add_eq, List.length_cons, List.length_take]
  have : 0 < maxKept := by decide
  omega

#property prop_each_action_once_after_any_history by
  intro h
  have key : ∀ s : strikes_state, each_once s = true → s.entries.length ≤ maxKept →
      each_once (h.foldl (fun s e => s.add e.1 e.2.1.toNat e.2.2.toNat) s) = true ∧
        (h.foldl (fun s e => s.add e.1 e.2.1.toNat e.2.2.toNat) s).entries.length ≤ maxKept := by
    induction h with
    | nil => exact fun s h1 h2 => ⟨h1, h2⟩
    | cons e h ih => exact fun s h1 _ => ih _ (add_once s h1 _ _ _) (add_within s _ _ _)
  have := key {} (by simp [each_once]) (by simp)
  have h2 := this.2
  simp only [maxKept] at h2
  simp [prop_each_action_once_after_any_history, CStyle.CCond.isTrue, after_all_strikes, this.1, within_kept, strikes_kept,
    maxKept, h2]

#witness witness_three_strikes_and_out
#witness witness_another_action_keeps_its_strikes
