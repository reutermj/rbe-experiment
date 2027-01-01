module

public import spec.claims.Combine.Rules
import all spec.claims.Combine.Rules

/-! What `impl.proofs.spec.claims.Combine` proves the properties of `spec.claims.Combine` from: what an action on several machines ended
with. -/

public section

namespace Combine

theorem kinds (e : Ended) : (e.succeeded = true ∨ e.failed = true ∨ e.stopped = true ∨ e.broke = true) ∧
    (e.succeeded = true → e.failed = false ∧ e.stopped = false ∧ e.broke = false) := by
  simp only [Ended.succeeded, Ended.failed, Ended.stopped, Ended.broke]
  by_cases h1 : e.status = RPC_OK <;> by_cases h2 : e.status = RPC_ABORTED <;> by_cases h3 : e.exit = 0 <;>
    simp_all [RPC_OK, RPC_ABORTED]

/-- It succeeded just if it did on every machine. -/
theorem succeeded_iff (all : List Ended) : verdict all = .exited 0 ↔ ∀ e ∈ all, e.succeeded = true := by
  simp only [verdict]
  constructor
  · intro h e he
    split at h
    · cases h
    · next hb =>
      split at h
      · next f hf =>
        have := List.find?_some hf
        simp only [Ended.failed, Bool.and_eq_true, bne_iff_ne, ne_eq] at this
        exact absurd (Verdict.exited.inj h) this.2
      · next hf =>
        split at h
        · cases h
        · next hs =>
          have h1 : e.broke = false := by simpa using (List.findIdx?_eq_none_iff.mp hb) e he
          have h2 : e.failed = false := by simpa using (List.find?_eq_none.mp hf) e he
          have h3 : e.stopped = false := by simpa using (List.findIdx?_eq_none_iff.mp hs) e he
          rcases (kinds e).1 with h | h | h | h <;> simp_all
  · intro h
    have hb : all.findIdx? (·.broke) = none := List.findIdx?_eq_none_iff.mpr fun e he => by
      simp [((kinds e).2 (h e he)).2.2]
    have hf : all.find? (·.failed) = none := List.find?_eq_none.mpr fun e he => by
      simp [((kinds e).2 (h e he)).1]
    have hs : all.findIdx? (·.stopped) = none := List.findIdx?_eq_none_iff.mpr fun e he => by
      simp [((kinds e).2 (h e he)).2.1]
    simp [hb, hf, hs]

/-- If it has the status of a machine, then that machine did not get to an exit code. That it was stopped there is the status only if all
others succeeded or were stopped. If it is anything else, then of the first such machine. -/
theorem status_right (all : List Ended) (machine : Nat) (h : verdict all = .status machine) :
    ∃ e, all[machine]? = some e ∧ e.status ≠ RPC_OK ∧
      (e.stopped = true → ∀ x ∈ all, x.succeeded = true ∨ x.stopped = true) ∧
      (e.stopped = false → ∀ (i : Nat) (x : Ended), i < machine → all[i]? = some x → x.broke = false) := by
  simp only [verdict] at h
  split at h
  · next m hb =>
    obtain rfl := Verdict.status.inj h
    obtain ⟨hlt, hp, hbefore⟩ := List.findIdx?_eq_some_iff_getElem.mp hb
    refine ⟨all[m], List.getElem?_eq_getElem hlt, ?_, ?_, ?_⟩
    · simp only [Ended.broke, Bool.and_eq_true, bne_iff_ne, ne_eq] at hp; exact hp.1
    · intro hs
      simp only [Ended.broke, Ended.stopped, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hp hs
      exact absurd hs hp.2
    · intro _ i x hi hx
      have hlt' : i < all.length := Nat.lt_trans hi hlt
      obtain rfl : all[i] = x := Option.some.inj ((List.getElem?_eq_getElem hlt').symm.trans hx)
      simpa using hbefore i hi
  · next hb =>
    split at h
    · cases h
    · next hf =>
      split at h
      · next m hs =>
        obtain rfl := Verdict.status.inj h
        obtain ⟨hlt, hp, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hs
        refine ⟨all[m], List.getElem?_eq_getElem hlt, ?_, ?_, ?_⟩
        · simp only [Ended.stopped, beq_iff_eq] at hp
          rw [hp]; decide
        · intro _ x hx
          have h1 : x.broke = false := by simpa using (List.findIdx?_eq_none_iff.mp hb) x hx
          have h2 : x.failed = false := by simpa using (List.find?_eq_none.mp hf) x hx
          rcases (kinds x).1 with h | h | h | h <;> simp_all
        · intro hn; rw [hp] at hn; cases hn
      · cases h

/-- If it has an exit code, then nothing kept it from one on any machine, and one that is not 0 is that of a machine, the first on which it
failed. -/
theorem exited_right (all : List Ended) (code : UInt32) (h : verdict all = .exited code) :
    (∀ e ∈ all, e.broke = false) ∧
      (code ≠ 0 → ∃ (machine : Nat) (e : Ended), all[machine]? = some e ∧ e.failed = true ∧ e.exit = code ∧
        ∀ (i : Nat) (x : Ended), i < machine → all[i]? = some x → x.failed = false) := by
  simp only [verdict] at h
  split at h
  · cases h
  · next hb =>
    refine ⟨fun e he => by simpa using (List.findIdx?_eq_none_iff.mp hb) e he, fun hc => ?_⟩
    split at h
    · next f hf =>
      obtain rfl := Verdict.exited.inj h
      obtain ⟨hp, as, bs, rfl, hbefore⟩ := List.find?_eq_some_iff_append.mp hf
      refine ⟨as.length, f, by simp, by simpa using hp, rfl, fun i x hi hx => ?_⟩
      have : x ∈ as := by
        rw [List.getElem?_append_left hi] at hx
        exact List.mem_of_getElem? hx
      simpa using hbefore x this
    · split at h
      · cases h
      · exact absurd (Verdict.exited.inj h).symm hc

end Combine
