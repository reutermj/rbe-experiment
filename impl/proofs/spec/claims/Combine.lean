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

theorem mem_rules {m : machines} (hv : machines_valid m = true) {i : UInt32} (hi : i < m.n) :
    ofC m.ended[i.toNat]! ∈ rules m := List.mem_of_getElem? (rules_at hv (UInt32.lt_iff_toNat_lt.mp hi))

theorem exit_iff (m : machines) (code : UInt32) : ended_with_exit m code = true ↔ verdict (rules m) = .exited code := by
  simp [ended_with_exit]

theorem status_iff (m : machines) (machine : UInt32) :
    ended_with_status_of m machine = true ↔ verdict (rules m) = .status machine.toNat := by
  simp [ended_with_status_of]

/-- What `first_machine` gives: the first of which it is so, if there is one. -/
theorem first_right {m : machines} (hv : machines_valid m = true) (which : Ended → Bool) :
    (∀ e ∈ rules m, which e = false) ∨
      ∃ k : Nat, first_machine m which = k.toUInt32 ∧ k < m.n.toNat ∧ which (ofC m.ended[k]!) = true ∧
        ∀ j < k, which (ofC m.ended[j]!) = false := by
  cases h : (rules m).findIdx? which with
  | none => exact .inl fun e he => by simpa using (List.findIdx?_eq_none_iff.mp h) e he
  | some k =>
    obtain ⟨hlt, hp, hb⟩ := List.findIdx?_eq_some_iff_getElem.mp h
    rw [rules_length hv] at hlt
    have at' (j : Nat) (hj : j < m.n.toNat) : (rules m)[j]'(by rw [rules_length hv]; exact hj) = ofC m.ended[j]! :=
      Option.some.inj ((List.getElem?_eq_getElem _).symm.trans (rules_at hv hj))
    refine .inr ⟨k, by simp [first_machine, h], hlt, by rw [← at' k hlt]; exact hp, fun j hj => ?_⟩
    have := hb j hj
    rw [at' j (by omega)] at this
    simpa using this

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

#property prop_succeeds_only_on_all_machines by
  intro m machine
  simp only [prop_succeeds_only_on_all_machines]
  split
  · rfl
  · next h1 =>
    split
    · rfl
    · next h2 =>
      simp [CStyle.CCond.isTrue, CStyle.CIndex.toNat] at h1 h2 ⊢
      exact (succeeded_iff _).mp ((exit_iff m 0).mp h2) _ (mem_rules h1.1 h1.2)

#property prop_succeeds_if_it_did_on_all_machines by
  intro m
  simp only [prop_succeeds_if_it_did_on_all_machines]
  split
  · rfl
  · next h1 =>
    simp [CStyle.CCond.isTrue, CStyle.CIndex.toNat] at h1 ⊢
    rcases first_right h1.1 (!·.succeeded) with h | ⟨k, hk, hlt, hp, -⟩
    · exact absurd ((exit_iff m 0).mpr ((succeeded_iff _).mpr fun e he => by simpa using h e he)) (by simp [h1.2])
    · obtain ⟨e1, e2⟩ := toNat_small hlt
      simp only [first_that_did_not_succeed, hk, e1]
      exact ⟨e2, by simpa [succeeded] using hp⟩

#property prop_a_status_is_no_success by
  intro m machine
  simp only [prop_a_status_is_no_success]
  split
  · rfl
  · next h1 =>
    simp [CStyle.CCond.isTrue, CStyle.CIndex.toNat] at h1 ⊢
    obtain ⟨e, he, hs, -⟩ := status_right _ _ ((status_iff m machine).mp h1.2)
    have hlt : machine.toNat < m.n.toNat := by
      have := (List.getElem?_eq_some_iff.mp he).1
      rwa [rules_length h1.1] at this
    rw [rules_at h1.1 hlt] at he
    obtain rfl := Option.some.inj he
    exact ⟨UInt32.lt_iff_toNat_lt.mpr hlt, hs⟩

#property prop_stopped_only_if_nothing_else by
  intro m machine other
  simp only [prop_stopped_only_if_nothing_else]
  split
  · rfl
  · next h1 =>
    split
    · rfl
    · next h2 =>
      simp [CStyle.CCond.isTrue, CStyle.CIndex.toNat] at h1 h2 ⊢
      obtain ⟨e, he, -, hs, -⟩ := status_right _ _ ((status_iff m machine).mp h2.1)
      rw [rules_at h1.1.1 (UInt32.lt_iff_toNat_lt.mp h1.1.2)] at he
      obtain rfl := Option.some.inj he
      exact hs h2.2 _ (mem_rules h1.1.1 h1.2)

#property prop_an_error_is_the_first by
  intro m machine earlier
  simp only [prop_an_error_is_the_first]
  split
  · rfl
  · next h1 =>
    split
    · rfl
    · next h2 =>
      simp [CStyle.CCond.isTrue, CStyle.CIndex.toNat] at h1 h2 ⊢
      obtain ⟨e, he, -, -, hb⟩ := status_right _ _ ((status_iff m machine).mp h2.1)
      have hm := UInt32.lt_iff_toNat_lt.mp h1.1.2
      have hlt := UInt32.lt_iff_toNat_lt.mp h1.2
      rw [rules_at h1.1.1 hm] at he
      obtain rfl := Option.some.inj he
      exact hb h2.2 _ _ hlt (rules_at h1.1.1 (by omega))

#property prop_an_exit_code_means_no_error by
  intro m code machine
  simp only [prop_an_exit_code_means_no_error]
  split
  · rfl
  · next h1 =>
    simp [CStyle.CCond.isTrue, CStyle.CIndex.toNat] at h1 ⊢
    exact (exited_right _ _ ((exit_iff m code).mp h1.2)).1 _ (mem_rules h1.1.1 h1.1.2)

#property prop_an_exit_code_is_the_first_failure by
  intro m code earlier
  simp only [prop_an_exit_code_is_the_first_failure]
  split
  · rfl
  · next h1 =>
    simp [CStyle.CCond.isTrue, CStyle.CIndex.toNat] at h1
    obtain ⟨i, e, he, hf, hx, hb⟩ := (exited_right _ _ ((exit_iff m code).mp h1.2)).2 h1.1.2
    have hi : i < m.n.toNat := by
      have := (List.getElem?_eq_some_iff.mp he).1
      rwa [rules_length h1.1.1] at this
    rw [rules_at h1.1.1 hi] at he
    obtain rfl := Option.some.inj he
    rcases first_right h1.1.1 (·.failed) with h | ⟨k, hk, hlt, hp, hbefore⟩
    · have := h _ (mem_rules h1.1.1 (toNat_small hi).2)
      rw [(toNat_small hi).1] at this
      rw [this] at hf; cases hf
    · -- Both are the first on which it failed.
      have hki : k = i := by
        rcases Nat.lt_trichotomy k i with h | h | h
        · have := hb k _ h (rules_at h1.1.1 hlt); rw [this] at hp; cases hp
        · exact h
        · have := hbefore i h; rw [this] at hf; cases hf
      subst hki
      obtain ⟨e1, e2⟩ := toNat_small hlt
      simp only [first_that_failed, hk]
      split
      · next hc =>
        simp [CStyle.CCond.isTrue, CStyle.CIndex.toNat, e1, failed] at hc
        rcases hc with (hc | hc) | hc
        · exact absurd e2 (by simpa using hc)
        · rw [hf] at hc; cases hc
        · exact absurd hx hc
      · simp only [CStyle.CCond.isTrue, CStyle.CIndex.toNat, e1]
        by_cases hlt' : earlier.toNat < k
        · simp [failed, hbefore _ hlt']
        · have : k.toUInt32 ≤ earlier := UInt32.le_iff_toNat_le.mpr (by rw [e1]; omega)
          simp [this]

#property prop_it_ends_in_one_way by
  intro m
  simp only [prop_it_ends_in_one_way]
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
