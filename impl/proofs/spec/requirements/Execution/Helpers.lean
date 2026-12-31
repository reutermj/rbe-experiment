module

public import CStyle
public import spec.requirements.Execution.Helpers
import impl.proofs.spec.model.service.ActionCache
import impl.proofs.spec.model.service.Cas
public import impl.proofs.spec.model.service.Execution
import Std.Tactic.Do

/-! Proves the properties of `spec.requirements.Execution.Helpers`, and that they say enough. The build checks
these proofs: review the properties. -/

open CStyle.Ext.Api Std.Do
-- `mvcgen` is being renamed `vcgen`, which is still experimental.
set_option linter.deprecated.syntax false

public section

#property prop_cas_has_says_if_it_can_be_read by
  intro cas d
  simp [prop_cas_has_says_if_it_can_be_read, read_whole_ok]

/-- An answer: how it ends, what is missing, and the count. -/
abbrev Answer := inputs_status × Digest × uint32_t

/-- What goes for `inputs_check`: from a directory, and what was in `missing` and `count`. -/
abbrev Check := Digest → Digest → uint32_t → Answer

/-- Two walks one after the other: if the first is complete, what is left is the other. -/
theorem Run.rest {cas : blob_map} {as : List Digest} {o : Outcome} {n : Nat} (h : Run cas as o n)
    (ho : o.1 = INPUTS_COMPLETE) {bs : List Digest} {o' : Outcome} {m : Nat} (h' : Run cas (as ++ bs) o' m) :
    ∃ k, m = n + k ∧ Run cas bs o' k := by
  have n1 : INPUTS_MISSING ≠ INPUTS_COMPLETE := by decide
  have n2 : INPUTS_INVALID ≠ INPUTS_COMPLETE := by decide
  induction h generalizing m with
  | done => exact ⟨m, by simp, h'⟩
  | unreadable => exact absurd ho n1
  | malformed => exact absurd ho n2
  | file => exact absurd ho n1
  | step h1 h2 h3 _ ih =>
    obtain ⟨m, rfl, h4⟩ := (Run.through h1 h2 h3).mp h'
    obtain ⟨k, rfl, h5⟩ := ih ho (by simpa using h4)
    exact ⟨k, by omega, h5⟩

/-- One more directory, `c`, in the loop of `prop_inputs_check_goes_through_a_directory`. -/
@[expose] def goOn (g : Check) (s : inputs_status × Digest × Nat) (c : Digest) : inputs_status × Digest × Nat :=
  if s.1 = INPUTS_COMPLETE then ((g c s.2.1 0).1, (g c s.2.1 0).2.1, s.2.2 + (g c s.2.1 0).2.2.toNat)
  else (s.1, s.2.1, s.2.2 + 1)

/-- That loop, over all of them. -/
@[expose] def goesThrough (g : Check) (before : Digest) (cs : List Digest) : inputs_status × Digest × Nat :=
  cs.foldl (goOn g) (INPUTS_COMPLETE, before, 1)

/-- That property, in Lean's terms. -/
structure Goes (g : Check) (cas : blob_map) (root before : Digest) (r : Answer) : Prop where
  unreadable : cas_has cas root = false → r = (INPUTS_MISSING, root, 1)
  malformed : cas_has cas root = true → (directoryAt cas root).valid = false → r = (INPUTS_INVALID, before, 1)
  file : cas_has cas root = true → (directoryAt cas root).valid = true → ∀ j, j < (directoryAt cas root).n_files.toNat →
    FilesThere cas root j → cas_has cas (directoryAt cas root).files[j]! = false →
    r = (INPUTS_MISSING, (directoryAt cas root).files[j]!, 1)
  through : cas_has cas root = true → (directoryAt cas root).valid = true →
    FilesThere cas root (directoryAt cas root).n_files.toNat →
    if 100000 < (goesThrough g before (childrenAt cas root)).2.2 then r = (INPUTS_INVALID, before, 100001)
    else (r.1, r.2.1, r.2.2.toNat) = goesThrough g before (childrenAt cas root)

/-- What a check says is what comes of `Run`, if that finds at most `n`. If not, it finds more too. -/
def UpTo (g : Check) (cas : blob_map) (n : Nat) : Prop := ∀ d before old,
  (∃ o m, Run cas [d] o m ∧ m ≤ n ∧ ((g d before old).1, (g d before old).2.1, (g d before old).2.2.toNat) =
    (o.1, o.2.getD before, m)) ∨
  ((∀ o m, Run cas [d] o m → n < m) ∧ n < (g d before old).2.2.toNat)

theorem goesThrough_run {g : Check} {cas : blob_map} {n : Nat} (h : UpTo g cas n) (before : Digest) (cs : List Digest) :
    (∃ o m, Run cas cs o m ∧ m ≤ n ∧ goesThrough g before cs = (o.1, o.2.getD before, 1 + m)) ∨
    ((∀ o m, Run cas cs o m → n < m) ∧ n + 1 < (goesThrough g before cs).2.2) := by
  generalize hl : cs.length = l
  induction l generalizing cs with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp hl
    exact .inl ⟨_, _, .done, Nat.zero_le _, rfl⟩
  | succ l ih =>
    obtain ⟨as, c, rfl⟩ : ∃ as c, cs = as ++ [c] :=
      ⟨cs.dropLast, cs.getLast (by intro h; simp [h] at hl), (List.dropLast_concat_getLast _).symm⟩
    have ih := ih as (by simpa using hl)
    have e : goesThrough g before (as ++ [c]) = goOn g (goesThrough g before as) c := by simp [goesThrough]
    rw [e]
    rcases ih with ⟨o, m, hr, hm, e⟩ | ⟨hr, hm⟩
    · rw [e]
      by_cases ho : o.1 = INPUTS_COMPLETE
      · obtain ⟨rfl, ha⟩ := (hr.append [c]).2 ho
        simp only [goOn, Option.getD_none, ite_true]
        rcases h c before 0 with ⟨o', k, hr', hk, e⟩ | ⟨hr', hk⟩
        · have ha := ha _ _ hr'
          have e1 := congrArg (·.1) e
          have e2 := congrArg (·.2.1) e
          have e3 := congrArg (·.2.2) e
          simp only at e1 e2 e3
          rw [e1, e2, e3]
          by_cases hn : m + k ≤ n
          · exact .inl ⟨_, _, ha, hn, by simp [Nat.add_assoc]⟩
          · exact .inr ⟨fun _ _ h => by have := (ha.unique h).2; omega, by omega⟩
        · refine .inr ⟨fun _ _ h => ?_, by omega⟩
          obtain ⟨k, rfl, h1⟩ := hr.rest rfl h
          have := hr' _ _ h1
          omega
      · have ha := (hr.append [c]).1 ho
        simp only [goOn, ho, ite_false]
        by_cases hn : m + 1 ≤ n
        · exact .inl ⟨_, _, ha, hn, by simp [Nat.add_assoc]⟩
        · exact .inr ⟨fun _ _ h => by have := (ha.unique h).2; simp at this; omega, by omega⟩
    · refine .inr ⟨fun _ _ h => ?_, ?_⟩
      · obtain ⟨_, _, h, _⟩ := h.first as [c] rfl
        have := hr _ _ h
        omega
      · simp only [goOn]
        split <;> simp only <;> omega

/-- Whether some file is missing, and the first one. -/
theorem files_there (cas : blob_map) (d : Digest) (n : Nat) :
    FilesThere cas d n ∨ ∃ j, j < n ∧ FilesThere cas d j ∧ cas_has cas (directoryAt cas d).files[j]! = false := by
  induction n with
  | zero => exact .inl fun _ h => absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    rcases ih with h | ⟨j, hj, h⟩
    · cases hc : cas_has cas (directoryAt cas d).files[n]! with
      | false => exact .inr ⟨n, Nat.lt_succ_self n, h, hc⟩
      | true =>
        refine .inl fun j hj => ?_
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h1 | rfl
        · exact h j h1
        · exact hc
    · exact .inr ⟨j, Nat.lt_succ_of_lt hj, h⟩

/-- A directory of the walk: it ends there, having found just that one, or goes on with those in it. -/
theorem Run.root (cas : blob_map) (d : Digest) :
    (∃ o, Run cas [d] o 1 ∧ ∀ g before r, Goes g cas d before r → r = (o.1, o.2.getD before, 1)) ∨
    (cas_has cas d = true ∧ (directoryAt cas d).valid = true ∧
      FilesThere cas d (directoryAt cas d).n_files.toNat) := by
  cases h1 : cas_has cas d with
  | false => exact .inl ⟨_, .unreadable h1, fun _ _ _ h => h.unreadable h1⟩
  | true =>
    cases h2 : (directoryAt cas d).valid with
    | false => exact .inl ⟨_, .malformed h1 h2, fun _ _ _ h => h.malformed h1 h2⟩
    | true =>
      rcases files_there cas d (directoryAt cas d).n_files.toNat with h3 | ⟨j, hj, h3, h4⟩
      · exact .inr ⟨rfl, rfl, h3⟩
      · exact .inl ⟨_, .file j h1 h2 hj h3 h4, fun _ _ _ h => h.file h1 h2 j hj h3 h4⟩

theorem Limited.of_run {cas : blob_map} {root before : Digest} {r : Answer} (h : Limited cas root before r)
    {o : Outcome} {n : Nat} (hr : Run cas [root] o n) (hn : n ≤ 100000) :
    (r.1, r.2.1, r.2.2.toNat) = (o.1, o.2.getD before, n) := by
  rcases h with ⟨o', h, -, e1, e2⟩ | ⟨-, h⟩
  · obtain ⟨rfl, rfl⟩ := h.unique hr
    rw [e1, e2]
  · have := h _ _ hr; omega

theorem Limited.of_more {cas : blob_map} {root before : Digest} {r : Answer} (h : Limited cas root before r)
    (hn : ∀ o n, Run cas [root] o n → 100000 < n) : r = (INPUTS_INVALID, before, 100001) := by
  rcases h with ⟨o', h, h1, -⟩ | ⟨h, -⟩
  · have := hn _ _ h; omega
  · exact h

theorem Answer.ext' {r : Answer} {a : inputs_status} {b : Digest} {n : uint32_t}
    (h : (r.1, r.2.1, r.2.2.toNat) = (a, b, n.toNat)) : r = (a, b, n) := by
  obtain ⟨r1, r2, r3⟩ := r
  simp only [Prod.mk.injEq] at h ⊢
  exact ⟨h.1, h.2.1, UInt32.toNat_inj.mp h.2.2⟩

/-- All that a check may answer if it goes through every directory. -/
theorem Limited.of_goes {g : Check} {cas : blob_map} (hg : ∀ d before old, Goes g cas d before (g d before old))
    (d before : Digest) (old : uint32_t) : Limited cas d before (g d before old) := by
  have up (n : Nat) (hn : n ≤ 100000) : UpTo g cas n := by
    induction n with
    | zero =>
      intro d before old
      refine .inr ⟨fun _ _ h => h.length, ?_⟩
      rcases Run.root cas d with ⟨o, -, h⟩ | ⟨h1, h2, h3⟩
      · rw [h g before _ (hg d before old)]; exact Nat.one_pos
      · have h := (hg d before old).through h1 h2 h3
        split at h
        · rw [h]; exact (by decide : 0 < (100001 : UInt32).toNat)
        · have hp (s : inputs_status × Digest × Nat) (cs : List Digest) : s.2.2 ≤ (cs.foldl (goOn g) s).2.2 := by
            induction cs generalizing s with
            | nil => exact Nat.le_refl _
            | cons c cs ih =>
              refine Nat.le_trans ?_ (ih _)
              simp only [goOn]; split <;> simp
          rw [show (g d before old).2.2.toNat = _ from congrArg (·.2.2) h]
          exact hp (INPUTS_COMPLETE, before, 1) _
    | succ n ih =>
      have ih := ih (by omega)
      intro d before old
      rcases Run.root cas d with ⟨o, hr, h⟩ | ⟨h1, h2, h3⟩
      · exact .inl ⟨o, 1, hr, by omega, by rw [h g before _ (hg d before old)]; rfl⟩
      · have h := (hg d before old).through h1 h2 h3
        have ht (o : Outcome) (n : Nat) := Run.through (ds := []) (o := o) (n := n) h1 h2 h3
        simp only [List.append_nil] at ht
        rcases goesThrough_run ih before (childrenAt cas d) with ⟨o, m, hr, hm, e⟩ | ⟨hr, hm⟩
        · rw [e, ite_eq_right (by simp only; omega)] at h
          exact .inl ⟨o, 1 + m, (ht _ _).mpr ⟨m, by omega, hr⟩, by omega, h⟩
        · refine .inr ⟨fun o m h => ?_, ?_⟩
          · obtain ⟨m, rfl, h4⟩ := (ht _ _).mp h
            have := hr _ _ h4
            omega
          · split at h
            · rw [h]; simp only; exact Nat.lt_of_le_of_lt hn (by decide)
            · rw [show (g d before old).2.2.toNat = _ from congrArg (·.2.2) h]; omega
  rcases up 100000 (Nat.le_refl _) d before old with ⟨o, m, hr, hm, e⟩ | ⟨hr, hm⟩
  · simp only [Prod.mk.injEq] at e
    exact .inl ⟨o, e.2.2 ▸ hr, e.2.2 ▸ hm, e.1, e.2.1⟩
  · refine .inr ⟨?_, hr⟩
    rcases Run.root cas d with ⟨o, h, -⟩ | ⟨h1, h2, h3⟩
    · have := hr _ _ h; omega
    · have h := (hg d before old).through h1 h2 h3
      split at h
      · exact h
      · rw [show (g d before old).2.2.toNat = _ from congrArg (·.2.2) h] at hm; omega

theorem Limited.unique {cas : blob_map} {root before : Digest} {r r' : Answer} (h : Limited cas root before r)
    (h' : Limited cas root before r') : r = r' := by
  rcases h' with ⟨o, h1, h2, e1, e2⟩ | ⟨e, h1⟩
  · rw [Answer.ext' (h.of_run h1 h2), ← e1, ← e2]
  · rw [e, h.of_more h1]

/-- What `inputs_check` answers goes through every directory. -/
theorem inputs_check_goes (cas : blob_map) (d before : Digest) (old : uint32_t) :
    Goes (inputs_check cas) cas d before (inputs_check cas d before old) := by
  have hl := inputs_check_limited cas d before old
  have one {o : Outcome} (hr : Run cas [d] o 1) : inputs_check cas d before old = (o.1, o.2.getD before, 1) :=
    Answer.ext' (n := 1) (hl.of_run hr (by decide))
  refine ⟨fun h1 => one (.unreadable h1), fun h1 h2 => one (.malformed h1 h2),
    fun h1 h2 j hj h3 h4 => one (.file j h1 h2 hj h3 h4), fun h1 h2 h3 => ?_⟩
  have up : UpTo (inputs_check cas) cas 100000 := by
    intro d before old
    rcases inputs_check_limited cas d before old with ⟨o, h, hn, e1, e2⟩ | ⟨e, h⟩
    · exact .inl ⟨o, _, h, hn, by rw [e1, e2]⟩
    · exact .inr ⟨h, by rw [e]; exact (by decide : 100000 < (100001 : UInt32).toNat)⟩
  have ht (o : Outcome) (n : Nat) := Run.through (ds := []) (o := o) (n := n) h1 h2 h3
  simp only [List.append_nil] at ht
  have more (h : ∀ o m, Run cas (childrenAt cas d) o m → 100000 < 1 + m) :
      inputs_check cas d before old = (INPUTS_INVALID, before, 100001) :=
    hl.of_more fun o m hr => by obtain ⟨m, rfl, h4⟩ := (ht _ _).mp hr; have := h _ _ h4; omega
  rcases goesThrough_run up before (childrenAt cas d) with ⟨o, m, hr, hm, e⟩ | ⟨hr, hm⟩
  · rw [e]
    split
    · exact more fun _ _ h => by obtain ⟨-, rfl⟩ := hr.unique h; assumption
    · exact hl.of_run ((ht _ _).mpr ⟨m, by omega, hr⟩) (by simp only at *; omega)
  · rw [ite_eq_left (by omega)]
    exact more fun _ _ h => by have := hr _ _ h; omega

/-! `Goes` for each kind of directory. -/

theorem goes_unreadable {g : Check} {cas : blob_map} {d before : Digest} {r : Answer} (h : cas_has cas d = false) :
    Goes g cas d before r ↔ r = (INPUTS_MISSING, d, 1) :=
  ⟨fun hg => hg.unreadable h, fun e => ⟨fun _ => e, by simp [h], by simp [h], by simp [h]⟩⟩

theorem goes_malformed {g : Check} {cas : blob_map} {d before : Digest} {r : Answer} (h : cas_has cas d = true)
    (hv : (directoryAt cas d).valid = false) : Goes g cas d before r ↔ r = (INPUTS_INVALID, before, 1) :=
  ⟨fun hg => hg.malformed h hv, fun e => ⟨by simp [h], fun _ _ => e, by simp [hv], by simp [hv]⟩⟩

theorem goes_file {g : Check} {cas : blob_map} {d before : Digest} {r : Answer} (h : cas_has cas d = true)
    (hv : (directoryAt cas d).valid = true) {j : Nat} (hj : j < (directoryAt cas d).n_files.toNat)
    (hf : FilesThere cas d j) (hm : cas_has cas (directoryAt cas d).files[j]! = false) :
    Goes g cas d before r ↔ r = (INPUTS_MISSING, (directoryAt cas d).files[j]!, 1) := by
  refine ⟨fun hg => hg.file h hv j hj hf hm, fun e => ⟨by simp [h], by simp [hv], fun _ _ k hk hf' hm' => ?_, ?_⟩⟩
  · obtain rfl : j = k := by
      rcases Nat.lt_trichotomy j k with h | h | h
      · have := hf' j h; simp_all
      · exact h
      · have := hf k h; simp_all
    exact e
  · intro _ _ hf'
    have := hf' j hj
    simp_all

theorem goes_through {g : Check} {cas : blob_map} {d before : Digest} {r : Answer} (h : cas_has cas d = true)
    (hv : (directoryAt cas d).valid = true) (hf : FilesThere cas d (directoryAt cas d).n_files.toNat) :
    Goes g cas d before r ↔ if 100000 < (goesThrough g before (childrenAt cas d)).2.2 then
      r = (INPUTS_INVALID, before, 100001)
    else (r.1, r.2.1, r.2.2.toNat) = goesThrough g before (childrenAt cas d) := by
  refine ⟨fun hg => hg.through h hv hf, fun e => ⟨by simp [h], by simp [hv], fun _ _ j hj _ hm => ?_, fun _ _ _ => e⟩⟩
  have := hf j hj
  simp_all

/-- The first `n` directories in one. -/
@[expose] def firstOf (cas : blob_map) (d : Digest) (n : Nat) : List Digest :=
  (List.range n).map fun j => (directoryAt cas d).directories[j]!

theorem goesThrough_next (g : Check) (cas : blob_map) (d before : Digest) (n : Nat) :
    goesThrough g before (firstOf cas d (n + 1)) =
      goOn g (goesThrough g before (firstOf cas d n)) (directoryAt cas d).directories[n]! := by
  simp [goesThrough, firstOf, List.range_succ]

/-- The state of the loop over the directories in one, after `i` of them. -/
structure Going (g : Check) (cas : blob_map) (d before : Digest) (s : inputs_status × Digest × uint64_t) (i : Nat) :
    Prop where
  is : (s.1, s.2.1, s.2.2.toNat) = goesThrough g before (firstOf cas d i)
  small : s.2.2.toNat ≤ 1 + i * 4294967295

theorem Going.stopped {g : Check} {cas : blob_map} {d before : Digest} {w : inputs_status} {m : Digest} {t : uint64_t}
    {i : Nat} (h : Going g cas d before (w, m, t) i) (hi : i < 4294967296) (hw : w ≠ INPUTS_COMPLETE) :
    Going g cas d before (w, m, t + 1) (i + 1) := by
  have h2 := h.small
  have e : (t + 1).toNat = t.toNat + 1 := by simp only [UInt64.toNat_add]; simp at h2 ⊢; omega
  exact ⟨by rw [goesThrough_next, ← h.is]; simp [goOn, hw, e], by simp only [e] at h2 ⊢; omega⟩

theorem Going.next {g : Check} {cas : blob_map} {d before : Digest} {w : inputs_status} {m : Digest} {t : uint64_t}
    {i : Nat} (h : Going g cas d before (w, m, t) i) (hi : i < 4294967296) (hw : w = INPUTS_COMPLETE) {r : Answer}
    (hr : g (directoryAt cas d).directories[i]! m 0 = r) :
    Going g cas d before (r.1, r.2.1, t + r.2.2.toUInt64) (i + 1) := by
  have h2 := h.small
  have hb := UInt32.toNat_lt r.2.2
  have e : (t + r.2.2.toUInt64).toNat = t.toNat + r.2.2.toNat := by
    simp only [UInt64.toNat_add, UInt32.toNat_toUInt64]; simp only at h2; exact Nat.mod_eq_of_lt (by omega)
  exact ⟨by rw [goesThrough_next, ← h.is]; simp [goOn, hw, e, hr], by simp only [e] at h2 ⊢; omega⟩

theorem answer_iff {r : Answer} {a : inputs_status} {b : Digest} {n : uint32_t} :
    ((r.1 = a ∧ r.2.1 = b) ∧ r.2.2 = n) ↔ r = (a, b, n) := by
  obtain ⟨r1, r2, r3⟩ := r
  simp [and_assoc]

theorem FilesThere.next {cas : blob_map} {d : Digest} {n : Nat} (h : FilesThere cas d n)
    (hn : cas_has cas (directoryAt cas d).files[n]! = true) : FilesThere cas d (n + 1) := fun j hj => by
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h1 | rfl
  · exact h j h1
  · exact hn

set_option hygiene false in
/-- Shows what `prop_inputs_check_goes_through_a_directory` says of a check `g`: `Goes`. -/
local macro "read_the_property" g:term : tactic => `(tactic| (
  apply Id.of_wp_run_eq hr
  mvcgen -trivial
  case inv1 => exact fun s => ULift.up (2 ^ 32 - s.2.2.toNat)
  case inv2 => exact ⇓ r => match r with
    | .inl s => ⌜s.1 = none ∧ s.2.1 = cas ∧ FilesThere cas root s.2.2.toNat⌝
    | .inr s => ⌜s.2.1 = cas ∧ (∀ x, s.1 = some x → (x = true ↔ Goes $g cas root before ($g root before old))) ∧
        (s.1 = none → FilesThere cas root (directoryAt cas root).n_files.toNat)⌝
  case inv3 => exact fun s => ULift.up (2 ^ 32 - s.2.2.2.2.toNat)
  case inv4 => exact ⇓ r => match r with
    | .inl s => ⌜s.1 = cas ∧ s.2.2.2.2.toNat ≤ (directoryAt cas root).n_directories.toNat ∧
        Going $g cas root before (s.2.1, s.2.2.1, s.2.2.2.1) s.2.2.2.2.toNat⌝
    | .inr s => ⌜Going $g cas root before (s.2.1, s.2.2.1, s.2.2.2.1) (directoryAt cas root).n_directories.toNat⌝
  all_goals
    have dir : directory_of (read_whole cas root default).2 = directoryAt cas root := rfl
    simp +zetaDelta [WhileVariant.eval, MAX_INPUT_DIRECTORIES, UInt32.lt_iff_toNat_lt, UInt32.le_iff_toNat_le,
      UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le, read_whole_ok_iff, digest_equal_eq, dir] at *
  case vc1 => rw [answer_iff, goes_unreadable ‹_›]
  case vc2 => rename_i h1 h2; rw [answer_iff, goes_malformed h1 h2]
  case vc3 =>
    rename_i h1 h2 hi _ _ hm hs
    obtain ⟨-, -, e, hf⟩ := hs
    rw [e] at hm ⊢
    exact ⟨rfl, by rw [answer_iff, goes_file h1 h2 hi hf hm]⟩
  case vc4 =>
    rename_i hi _ _ hm hs
    obtain ⟨rfl, -, e, hf⟩ := hs
    rw [e] at hm
    have := UInt32.toNat_lt (directoryAt cas root).n_files
    rw [Nat.mod_eq_of_lt (by omega)]
    exact ⟨by omega, e, hf.next hm⟩
  case vc6 | vc13 =>
    rename_i h1 h2 _
    exact absurd h1 (Nat.not_lt.mpr h2)
  case vc7 =>
    rename_i hi hs
    exact ⟨hs.2.2.1, fun j hj => hs.2.2.2 j (by omega)⟩
  case vc8 => exact fun _ h => absurd h (Nat.not_lt_zero _)
  case vc9 =>
    rename_i x hx _ _ hs
    cases x
    · simpa using hs.2.1.1 hx
    · simpa using hs.2.1.2 hx
  case vc10 =>
    rename_i hi _ _ hw hs
    obtain ⟨rfl, e, -, hg⟩ := hs
    have := UInt32.toNat_lt (directoryAt cas root).n_directories
    rw [Nat.mod_eq_of_lt (by omega)]
    exact ⟨by omega, e, hi, hg.stopped (by omega) hw⟩
  case vc11 =>
    rename_i hi _ _ hw hs
    obtain ⟨rfl, e, -, hg⟩ := hs
    have := UInt32.toNat_lt (directoryAt cas root).n_directories
    rw [Nat.mod_eq_of_lt (by omega), e]
    exact ⟨by omega, rfl, hi, hg.next (by omega) hw rfl⟩
  case vc14 =>
    rename_i hi hs
    rw [Nat.le_antisymm hi hs.2.2.1]
    exact hs.2.2.2
  case vc15 =>
    rename_i hs
    exact ⟨hs.1, rfl, by simp⟩
  case vc16 =>
    rename_i hg h1 h2 hs ht
    have ht : 100000 < _ := ht
    rw [answer_iff, goes_through h1 h2 (hs.2.2 ‹_ = none›), show childrenAt cas root = firstOf cas root _ from rfl,
      ← hg.is, ite_eq_left ht]
  case vc17 =>
    rename_i hg h1 h2 hs ht
    have ht : _ ≤ 100000 := ht
    rw [goes_through h1 h2 (hs.2.2 ‹_ = none›), show childrenAt cas root = firstOf cas root _ from rfl,
      ← hg.is, ite_eq_right (Nat.not_lt.mpr ht)]
    simp only [Prod.mk.injEq, and_assoc, ← UInt64.toNat_inj]
    exact Iff.rfl))

#property prop_inputs_check_goes_through_a_directory by
  intro cas root before old
  have hg := inputs_check_goes cas root before old
  generalize hr : prop_inputs_check_goes_through_a_directory cas root before old = r
  suffices h : r = true ↔ Goes (inputs_check cas) cas root before (inputs_check cas root before old) from h.mpr hg
  clear hg
  read_the_property (inputs_check cas)

theorem of_run_true {x : Id Bool} {P : Prop} (h : x.run = true) (hp : ∀ r, x.run = r → (r = true ↔ P)) : P :=
  (hp _ rfl).mp h

#pins inputs_check from prop_inputs_check_goes_through_a_directory by
  intro g h cas root before old
  have hg (root before : Digest) (old : uint32_t) : Goes (g cas) cas root before (g cas root before old) := by
    refine of_run_true (h cas root before old) fun r hr => ?_
    read_the_property (g cas)
  exact (Limited.of_goes hg root before old).unique (inputs_check_limited cas root before old)
