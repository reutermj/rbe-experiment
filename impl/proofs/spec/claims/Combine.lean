module

public import spec.claims.Combine
public import impl.proofs.Combine
import all spec.claims.Combine
import all spec.claims.Combine.Rules

/-! Proves the properties of `spec.claims.Combine`. The build checks these proofs: review the properties. -/

open CStyle.Ext.Api Combine

public section

theorem valid_size {m : machines} (h : machines_valid m = true) : m.ended.size = m.n.toNat := by
  simpa [machines_valid] using (beq_iff_eq.mp h).symm

theorem rules_length {m : machines} (h : machines_valid m = true) : (rules m).length = m.n.toNat := by
  simp [rules, valid_size h]

theorem rules_at {m : machines} (hv : machines_valid m = true) {i : Nat} (hi : i < m.n.toNat) :
    (rules m)[i]? = some (ofC m.ended[i]!) := by
  simp [rules, valid_size hv, hi]

theorem toNat_small {m : machines} {k : Nat} (h : k < m.n.toNat) : k.toUInt32.toNat = k ∧ k.toUInt32 < m.n := by
  have := UInt32.toNat_lt m.n
  have e : k.toUInt32.toNat = k := by simp [Nat.toUInt32]; omega
  exact ⟨e, UInt32.lt_iff_toNat_lt.mpr (by rw [e]; exact h)⟩

#property prop_a_machine_ended_in_one_way by
  intro e
  simp only [prop_a_machine_ended_in_one_way]
  by_cases h1 : e.status = RPC_OK <;> by_cases h2 : e.status = RPC_ABORTED <;> by_cases h3 : e.exit = 0 <;>
    simp_all [CStyle.CCond.isTrue, succeeded, failed, stopped, broke, ofC, Ended.succeeded, Ended.failed, Ended.stopped,
      Ended.broke, RPC_OK, RPC_ABORTED]

/-- What `first_machine` is, with what finds it. -/
theorem first_cases {m : machines} (hv : machines_valid m = true) (which : Ended → Bool) :
    ((rules m).findIdx? which = none ∧ first_machine m which = m.n) ∨
      ∃ k : Nat, (rules m).findIdx? which = some k ∧ first_machine m which = k.toUInt32 ∧ k < m.n.toNat ∧
        which (ofC m.ended[k]!) = true ∧ ∀ j < k, which (ofC m.ended[j]!) = false := by
  cases h : (rules m).findIdx? which with
  | none => exact .inl ⟨rfl, by simp [first_machine, h]⟩
  | some k =>
    obtain ⟨hlt, hp, hb⟩ := List.findIdx?_eq_some_iff_getElem.mp h
    have hlt' := hlt
    rw [rules_length hv] at hlt'
    have at' (j : Nat) (hj : j < m.n.toNat) : (rules m)[j]'(by rw [rules_length hv]; exact hj) = ofC m.ended[j]! :=
      Option.some.inj ((List.getElem?_eq_getElem _).symm.trans (rules_at hv hj))
    refine .inr ⟨k, rfl, by simp [first_machine, h], hlt', by rw [← at' k hlt']; exact hp, fun j hj => ?_⟩
    have := hb j hj
    rw [at' j (by omega)] at this
    simpa using this

#property prop_the_first_machine_is_the_first by
  intro m which machine
  simp only [prop_the_first_machine_is_the_first]
  split
  · rfl
  · next h1 =>
    simp [CStyle.CCond.isTrue] at h1
    obtain ⟨hv, hm⟩ := h1
    have hm' := UInt32.lt_iff_toNat_lt.mp hm
    rcases first_cases hv which with ⟨hn, e⟩ | ⟨k, -, e, hk, hp, hb⟩
    · have hnone : which (ofC m.ended[machine.toNat]!) = false := by
        have := (List.findIdx?_eq_none_iff.mp hn) _ (List.mem_of_getElem? (rules_at hv hm'))
        simpa using this
      simp [CStyle.CCond.isTrue, CStyle.CIndex.toNat, e, is_so, hnone, hm]
    · obtain ⟨e1, e2⟩ := toNat_small hk
      by_cases hlt : machine.toNat < k
      · simp [CStyle.CCond.isTrue, CStyle.CIndex.toNat, e, e1, e2, is_so, hp, hb _ hlt, UInt32.not_lt.mpr (UInt32.le_of_lt e2)]
      · have : k.toUInt32 ≤ machine := UInt32.le_iff_toNat_le.mpr (by rw [e1]; omega)
        simp [CStyle.CCond.isTrue, CStyle.CIndex.toNat, e, e1, e2, is_so, hp, this, UInt32.not_lt.mpr (UInt32.le_of_lt e2)]

/-- The first that is found is at the place that is found. -/
theorem find?_of_findIdx? {α : Type} {p : α → Bool} : ∀ {l : List α} {k : Nat}, l.findIdx? p = some k → l.find? p = l[k]?
  | [], _, h => by simp at h
  | a :: t, k, h => by
    rw [List.findIdx?_cons] at h
    by_cases ha : p a = true
    · simp only [ha, ite_true, Option.some.injEq] at h
      subst h
      simp [ha]
    · simp only [ha, Bool.false_eq_true, ite_false, Option.map_eq_some_iff] at h
      obtain ⟨j, hj, rfl⟩ := h
      simp [ha, find?_of_findIdx? hj]

theorem find?_none_of_findIdx? {α : Type} {p : α → Bool} {l : List α} (h : l.findIdx? p = none) : l.find? p = none :=
  List.find?_eq_none.mpr fun e he => by simpa using (List.findIdx?_eq_none_iff.mp h) e he

#property prop_an_action_ends_as_the_first_machine_that_broke_or_failed_or_as_one_that_was_stopped by
  intro m
  simp only [prop_an_action_ends_as_the_first_machine_that_broke_or_failed_or_as_one_that_was_stopped]
  split
  · rfl
  · next hv =>
    have hv : machines_valid m = true := by simpa [CStyle.CCond.isTrue] using hv
    rcases first_cases hv (·.broke) with ⟨hb, eb⟩ | ⟨k, hb, eb, hk, -, -⟩
    · rcases first_cases hv (·.failed) with ⟨hf, ef⟩ | ⟨k, hf, ef, hk, -, -⟩
      · rcases first_cases hv (·.stopped) with ⟨hs, es⟩ | ⟨k, hs, es, hk, hp, -⟩
        · simp [first_that_broke, first_that_failed, first_that_was_stopped, eb, ef, es, ended_with_exit, verdict, hb,
            find?_none_of_findIdx? hf, hs]
        · obtain ⟨e1, e2⟩ := toNat_small hk
          have hc : verdict (rules m) = .status k := by simp [verdict, hb, find?_none_of_findIdx? hf, hs]
          have hm : machine_whose_status_it_has m = k.toUInt32 := by simp [machine_whose_status_it_has, hc]
          simp [CStyle.CCond.isTrue, CStyle.CIndex.toNat, first_that_broke, first_that_failed, first_that_was_stopped, eb, ef, es,
            hm, e1, e2, ended_with_status_of, hc, stopped, hp]
      · obtain ⟨e1, e2⟩ := toNat_small hk
        have hc : verdict (rules m) = .exited (ofC m.ended[k]!).exit := by
          simp [verdict, hb, find?_of_findIdx? hf, rules_at hv hk]
        simp [CStyle.CIndex.toNat, first_that_broke, first_that_failed, eb, ef, e1, e2, ended_with_exit, hc, ofC]
    · obtain ⟨e1, e2⟩ := toNat_small hk
      simp [first_that_broke, eb, e1, e2, ended_with_status_of, verdict, hb]

#property prop_an_action_ends_with_the_status_of_a_machine_or_an_exit_code by
  intro m
  simp only [prop_an_action_ends_with_the_status_of_a_machine_or_an_exit_code]
  split
  · rfl
  · next hv =>
    have hv : machines_valid m = true := by simpa [CStyle.CCond.isTrue] using hv
    cases hc : verdict (rules m) with
    | status k =>
      obtain ⟨e, he, -⟩ := status_right _ _ hc
      have hlt : k < m.n.toNat := by
        have := (List.getElem?_eq_some_iff.mp he).1
        rwa [rules_length hv] at this
      obtain ⟨e1, e2⟩ := toNat_small hlt
      have hm : machine_whose_status_it_has m = k.toUInt32 := by simp [machine_whose_status_it_has, hc]
      simp [CStyle.CCond.isTrue, hm, e2, ended_with_status_of, hc, e1]
    | exited c =>
      have hm : machine_whose_status_it_has m = m.n := by simp [machine_whose_status_it_has, hc]
      simp [CStyle.CCond.isTrue, hm, ended_with_exit, exit_code_it_has, hc]

#property prop_it_names_the_machine_of_its_status_or_the_first by
  intro m
  simp only [prop_it_names_the_machine_of_its_status_or_the_first]
  split
  · rfl
  · next hv =>
    have hv : machines_valid m = true := by simpa [CStyle.CCond.isTrue] using hv
    cases hc : verdict (rules m) with
    | status k =>
      obtain ⟨e, he, -⟩ := status_right _ _ hc
      have hlt : k < m.n.toNat := by
        have := (List.getElem?_eq_some_iff.mp he).1
        rwa [rules_length hv] at this
      obtain ⟨-, e2⟩ := toNat_small hlt
      have hm : machine_whose_status_it_has m = k.toUInt32 := by simp [machine_whose_status_it_has, hc]
      simp [hm, e2, machine_it_names, hc, Verdict.names]
    | exited c =>
      have hm : machine_whose_status_it_has m = m.n := by simp [machine_whose_status_it_has, hc]
      simp [hm, machine_it_names, hc, Verdict.names]

#property prop_it_tells_what_the_machine_that_it_names_tells by
  intro m each
  simp only [prop_it_tells_what_the_machine_that_it_names_tells]
  split
  · rfl
  · next hv =>
    have hv : machines_valid m = true := by simpa [CStyle.CCond.isTrue] using hv
    cases hc : verdict (rules m) with
    | status k =>
      obtain ⟨e, he, -⟩ := status_right _ _ hc
      have hlt : k < m.n.toNat := by
        have := (List.getElem?_eq_some_iff.mp he).1
        rwa [rules_length hv] at this
      obtain ⟨e1, -⟩ := toNat_small hlt
      simp [same_run, what_the_result_tells, what_a_machine_tells, machine_it_names, told, hc, Verdict.names, e1]
    | exited c => simp [same_run, what_the_result_tells, what_a_machine_tells, machine_it_names, told, hc, Verdict.names]

#witness witness_a_timeout_tells_of_its_machine
#witness witness_a_failure_is_not_hidden
#witness witness_a_timeout_is_what_it_ended_with
#witness witness_both_the_same
