module

public import impl.Inputs.Model
public import impl.Store.Proofs
public import model.service.Execution.Proofs
import all impl.ExecutionMessages

/-! Proof that the walk over an action's inputs answers as the model's `inputs_check`, and finds all inputs. -/

@[expose] public section

namespace Execution

/-! ### What a walk keeps -/

namespace Found
variable (f : Found) (d : Digest)

theorem miss_missing (h : f.missing = #[]) : (f.miss d).missing = #[d] := by
  simp [miss, h, maxMissing]

theorem miss_first {x : Digest} (h : f.missing[0]? = some x) : (f.miss d).missing[0]? = some x := by
  unfold miss
  split
  · exact h
  · rw [Array.getElem?_push]
    have : 0 < f.missing.size := (Array.getElem?_eq_some_iff.mp h).1
    simpa [show ¬0 = f.missing.size by omega] using h

theorem miss_mem {x : Digest} (h : x ∈ (f.miss d).missing) : x ∈ f.missing ∨ x = d := by
  unfold miss at h
  split at h
  · exact .inl h
  · simpa using h

@[simp] theorem miss_refused : (f.miss d).refused = f.refused := by unfold miss; split <;> rfl
@[simp] theorem miss_inputs : (f.miss d).inputs = f.inputs := by unfold miss; split <;> rfl
@[simp] theorem miss_size : (f.miss d).size = f.size := by unfold miss; split <;> rfl

@[simp] theorem addAll_missing (fits : Size → Bool) (g : α → Input) (l : List α) :
    (f.addAll fits g l).missing = f.missing := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih => unfold addAll; split; rfl; rw [ih]; rfl

theorem addAll_inputs (fits : Size → Bool) (g : α → Input) (l : List α) (h : (f.addAll fits g l).refused = none) :
    (f.addAll fits g l).inputs.toList = f.inputs.toList ++ l.map g := by
  induction l generalizing f with
  | nil => simp [addAll]
  | cons a l ih =>
    unfold addAll at h ⊢
    split
    · rename_i hr; rw [ite_eq_left hr] at h; simp [h] at hr
    · rename_i hr; rw [ite_eq_right hr] at h; rw [ih _ h]; simp [add]

theorem addAll_refused (fits : Size → Bool) (g : α → Input) (l : List α) (h : f.refused = none) :
    (f.addAll fits g l).refused = none ∨ (f.addAll fits g l).refused = some .tooLarge := by
  induction l generalizing f with
  | nil => exact .inl h
  | cons a l ih =>
    unfold addAll
    rw [ite_eq_right (by simp [h])]
    by_cases hf : fits (f.size.add (g a)) = true
    · exact ih _ (by simp [add, hf, h])
    · cases l with
      | nil => simp [addAll, add, hf]
      | cons => simp [addAll, add, hf]

end Found

section
variable (blob? : Digest → Option ByteArray) (fits : Size → Bool)

/-- `readFiles`, when reading a blob is looking it up. -/
def files (path : String) (l : List (String × Digest × Bool)) (f : Found) : Found :=
  readFiles (m := Id) blob? fits path l f

theorem files_nil (path : String) (f : Found) : files blob? fits path [] f = f := rfl

theorem files_cons (path name : String) (digest : Digest) (executable : Bool) (l : List (String × Digest × Bool))
    (f : Found) : files blob? fits path ((name, digest, executable) :: l) f =
      if f.refused.isSome then f else match blob? digest with
      | none => files blob? fits path l (f.miss digest)
      | some data => files blob? fits path l (f.add fits (.file (below path name) digest data executable)) := by
  show readFiles (m := Id) blob? fits path _ f = _
  rw [readFiles]
  split
  · rfl
  · show (match blob? digest with | none => _ | some data => _ : Found) = _
    cases blob? digest <;> rfl

/-- The same for `walk`. -/
def walked (left : Nat) (stack : List (String × Digest)) (f : Found) : Found := walk (m := Id) blob? fits left stack f

/-- What a walk has after the files of a directory, with the rest of what is in it. -/
def others (path : String) (directory : Messages.Directory) (f : Found) : Found :=
  (f.addAll fits (fun (name, target) => .symlink (below path name) target) directory.symlinks.toList).addAll fits
    (fun (name, _) => .directory (below path name)) directory.directories.toList

/-- The directories in one, with their paths. -/
def inside (path : String) (directory : Messages.Directory) : List (String × Digest) :=
  directory.directories.toList.map fun (name, digest) => (below path name, digest)

theorem walked_nil (left : Nat) (f : Found) : walked blob? fits left [] f = f := by
  simp [walked, walk]; rfl

theorem walked_cons (left : Nat) (path : String) (digest : Digest) (stack : List (String × Digest)) (f : Found) :
    walked blob? fits left ((path, digest) :: stack) f = match blob? digest with
      | none => walked blob? fits left stack (f.miss digest)
      | some data => match Messages.decodeDirectory data with
        | none => f.refuse .malformed
        | some directory =>
          let g := files blob? fits path directory.files.toList f
          if g.refused.isSome then g
          else if directory.directories.size > left then g.refuse .tooMany
          else if (others fits path directory g).refused.isSome then others fits path directory g
          else walked blob? fits (left - directory.directories.size) (inside path directory ++ stack)
            (others fits path directory g) := by
  show walk (m := Id) blob? fits left _ f = _
  rw [walk]
  show (match blob? digest with | none => _ | some data => _ : Found) = _
  cases blob? digest with
  | none => rfl
  | some data =>
    simp only
    cases Messages.decodeDirectory data with
    | none => rfl
    | some directory =>
      simp only
      show (if (files blob? fits path directory.files.toList f).refused.isSome = true then _ else _ : Found) = _
      split
      · rfl
      · split
        · rfl
        · show (if (others fits path directory (files blob? fits path directory.files.toList f)).refused.isSome = true
            then _ else _ : Found) = _
          split <;> rfl

/-! ### The files of a directory -/

section
variable {P : Found → Prop} (hadd : ∀ f i, P f → P (f.add fits i))
  (hmiss : ∀ f d, blob? d = none → P f → P (f.miss d))
include hadd

theorem addAll_keeps (g : α → Input) (l : List α) {f : Found} (h : P f) : P (f.addAll fits g l) := by
  induction l generalizing f with
  | nil => exact h
  | cons a l ih => unfold Found.addAll; split; exact h; exact ih (hadd _ _ h)

theorem others_keeps (path : String) (directory : Messages.Directory) {f : Found} (h : P f) :
    P (others fits path directory f) :=
  addAll_keeps fits hadd _ _ (addAll_keeps fits hadd _ _ h)

include hmiss

theorem files_keeps (path : String) (l : List (String × Digest × Bool)) {f : Found} (h : P f) :
    P (files blob? fits path l f) := by
  induction l generalizing f with
  | nil => exact h
  | cons a l ih =>
    obtain ⟨name, digest, executable⟩ := a
    rw [files_cons]
    split
    · exact h
    · split
      · rename_i hb; exact ih (hmiss _ _ hb h)
      · exact ih (hadd _ _ h)

/-- What holds of a walk at its start, if no step changes it, holds in the end. -/
theorem walked_keeps (hrefuse : ∀ f why, why ≠ .tooLarge → P f → P (f.refuse why)) {left : Nat} {stack : List (String × Digest)}
    {f : Found} (h : P f) : P (walked blob? fits left stack f) := by
  generalize hk : left + stack.length = k
  induction k using Nat.strongRecOn generalizing left stack f with
  | _ k ih =>
    cases stack with
    | nil => rwa [walked_nil]
    | cons a stack =>
      obtain ⟨path, digest⟩ := a
      rw [walked_cons]
      simp only [List.length_cons] at hk
      split
      · rename_i hb; exact ih _ (by omega) (hmiss _ _ hb h) rfl
      · split
        · exact hrefuse _ _ (by simp) h
        · rename_i directory _
          have h1 := files_keeps blob? fits hadd hmiss path directory.files.toList h
          simp only
          split
          · exact h1
          · split
            · exact hrefuse _ _ (by simp) h1
            · have h2 := others_keeps fits hadd path directory h1
              split
              · exact h2
              · exact ih _ (by simp [inside]; omega) h2 rfl

end

theorem files_first {path : String} {l : List (String × Digest × Bool)} {f : Found} {x : Digest}
    (h : f.missing[0]? = some x) : (files blob? fits path l f).missing[0]? = some x :=
  files_keeps blob? fits (P := fun f => f.missing[0]? = some x) (fun _ _ h => h) (fun f d _ h => f.miss_first d h) path l h

theorem walked_first {left : Nat} {stack : List (String × Digest)} {f : Found} {x : Digest}
    (h : f.missing[0]? = some x) : (walked blob? fits left stack f).missing[0]? = some x :=
  walked_keeps blob? fits (P := fun f => f.missing[0]? = some x) (fun _ _ h => h) (fun f d _ h => f.miss_first d h)
    (fun _ _ _ h => h) h

/-- What comes of the files of a directory, if nothing was missing before: they are all there and found, or the first
one that is not is named, or they are too large. -/
theorem files_cases (path : String) (l : List (String × Digest × Bool)) (f : Found) (h : f.refused = none)
    (hm : f.missing = #[]) :
    let r := files blob? fits path l f
    (r.refused = none ∧ r.missing = #[] ∧ (∀ a ∈ l, (blob? a.2.1).isSome) ∧
      ∀ i, i ∈ r.inputs ↔ i ∈ f.inputs ∨ ∃ name digest executable data, (name, digest, executable) ∈ l ∧
        blob? digest = some data ∧ i = .file (below path name) digest data executable) ∨
    (∃ j, ∃ hj : j < l.length, r.missing[0]? = some l[j].2.1 ∧ blob? l[j].2.1 = none ∧
      ∀ k, ∀ hk : k < j, (blob? l[k].2.1).isSome) ∨
    (r.refused = some .tooLarge ∧ r.missing = #[]) := by
  induction l generalizing f with
  | nil => exact .inl ⟨h, hm, by simp, by simp [files_nil]⟩
  | cons a l ih =>
    obtain ⟨name, digest, executable⟩ := a
    simp only
    rw [files_cons, ite_eq_right (by simp [h])]
    cases hb : blob? digest with
    | none =>
      exact .inr (.inl ⟨0, by simp, files_first _ _ (by simp [f.miss_missing digest hm]), hb, by simp⟩)
    | some data =>
      simp only
      by_cases hf : fits (f.size.add (.file (below path name) digest data executable)) = true
      · rcases ih (f.add fits (.file (below path name) digest data executable)) (by simp [Found.add, hf, h]) hm with
          ⟨h1, h2, h3, h4⟩ | ⟨j, hj, h1, h2, h3⟩ | h1
        · refine .inl ⟨h1, h2, ?_, fun i => ?_⟩
          · intro a ha
            rcases List.mem_cons.mp ha with rfl | ha
            · simp [hb]
            · exact h3 a ha
          · rw [h4]
            simp only [Found.add, Array.mem_push, List.mem_cons, Prod.mk.injEq]
            constructor
            · rintro ((h | rfl) | ⟨n, d, e, b, h, h', rfl⟩)
              · exact .inl h
              · exact .inr ⟨_, _, _, _, .inl ⟨rfl, rfl, rfl⟩, hb, rfl⟩
              · exact .inr ⟨_, _, _, _, .inr h, h', rfl⟩
            · rintro (h | ⟨n, d, e, b, ⟨rfl, rfl, rfl⟩ | h, h', rfl⟩)
              · exact .inl (.inl h)
              · rw [hb] at h'; cases h'; exact .inl (.inr rfl)
              · exact .inr ⟨_, _, _, _, h, h', rfl⟩
        · refine .inr (.inl ⟨j + 1, by simpa using hj, by simpa using h1, by simpa using h2, fun k hk => ?_⟩)
          cases k with
          | zero => simp [hb]
          | succ k => simpa using h3 k (by omega)
        · exact .inr (.inr h1)
      · right; right
        cases l with
        | nil => simp [files_nil, Found.add, hf, hm]
        | cons b l => rw [files_cons]; simp [Found.add, hf, hm]

/-! ### The answer is the model's -/

theorem others_cases (path : String) (directory : Messages.Directory) (f : Found) (h : f.refused = none) :
    (others fits path directory f).refused = none ∨ (others fits path directory f).refused = some .tooLarge := by
  rcases f.addAll_refused fits (fun (name, target) => .symlink (below path name) target) directory.symlinks.toList h with
    h | h
  · exact Found.addAll_refused _ _ _ _ h
  · right
    unfold others
    generalize Found.addAll fits _ _ f = g at h
    cases directory.directories.toList <;> simp [Found.addAll, h]

end

section
variable {cas : blob_map} {blob? : Digest → Option ByteArray} (h : Ties cas blob?)
include h

theorem Ties.has (d : Digest) : cas_has cas d = (blob? d).isSome := by
  rw [cas_has_eq, stored, h.same, Option.isSome_map]

theorem Ties.directoryAt {d : Digest} {data : ByteArray} (hd : blob? d = some data) :
    directoryAt cas d = toDirectory data := by
  have hs := h.size d data hd
  rw [_root_.directoryAt, read_whole_eq, stored, h.same, hd, ← h.directory d data hd]
  show directory_of (blob_drop (toBlob data) 0) = _
  rw [blob_drop_toBlob data 0 (by omega) (by simp)]
  simp

theorem Ties.childrenAt {d : Digest} {data : ByteArray} {directory : Messages.Directory} (hd : blob? d = some data)
    (hx : Messages.decodeDirectory data = some directory) (path : String) :
    childrenAt cas d = (inside path directory).map (·.2) := by
  have hs := (h.entries d data directory hd hx).2
  rw [_root_.childrenAt, h.directoryAt hd, toDirectory, hx]
  apply List.ext_getElem
  · simp [inside]; omega
  · intro i h1 h2
    have : i < directory.directories.size := by simpa [inside] using h2
    simp [inside, this]

theorem Ties.file {d : Digest} {data : ByteArray} {directory : Messages.Directory} (hd : blob? d = some data)
    (hx : Messages.decodeDirectory data = some directory) :
    (_root_.directoryAt cas d).valid = true ∧
      (_root_.directoryAt cas d).n_files.toNat = directory.files.toList.length ∧
      ∀ j, ∀ hj : j < directory.files.toList.length,
        (_root_.directoryAt cas d).files[j]! = directory.files.toList[j].2.1 := by
  have hs := (h.entries d data directory hd hx).1
  rw [h.directoryAt hd, toDirectory, hx]
  refine ⟨rfl, by simp; omega, fun j hj => ?_⟩
  have : j < directory.files.size := by simpa using hj
  simp [this]

/-- How the model ends if the walk gives `r`, for the directories in `stack`, if there may be `bound` in all. -/
def Answers (cas : blob_map) (stack : List (String × Digest)) (bound : Nat) (r : Found) : Prop :=
  (∃ d, r.missing[0]? = some d ∧ ∃ n ≤ bound, Run cas (stack.map (·.2)) (INPUTS_MISSING, some d) n) ∨
  (r.missing = #[] ∧ match r.refused with
    | none => ∃ n ≤ bound, Run cas (stack.map (·.2)) (INPUTS_COMPLETE, none) n
    | some .malformed => ∃ n ≤ bound, Run cas (stack.map (·.2)) (INPUTS_INVALID, none) n
    | some .tooMany => ∀ o n, Run cas (stack.map (·.2)) o n → bound < n
    | some .tooLarge => True)

theorem walked_answers (fits : Size → Bool) (left : Nat) (stack : List (String × Digest)) (f : Found)
    (hr : f.refused = none) (hm : f.missing = #[]) :
    Answers cas stack (left + stack.length) (walked blob? fits left stack f) := by
  generalize hk : left + stack.length = k
  induction k using Nat.strongRecOn generalizing left stack f with
  | _ k ih =>
    cases stack with
    | nil => rw [walked_nil]; exact .inr ⟨hm, by rw [hr]; exact ⟨0, by omega, .done⟩⟩
    | cons a stack =>
      obtain ⟨path, digest⟩ := a
      rw [walked_cons]
      simp only [List.length_cons] at hk
      cases hb : blob? digest with
      | none =>
        refine .inl ⟨digest, walked_first _ _ (by simp [f.miss_missing digest hm]), stack.length + 1, by omega, ?_⟩
        have := Run.unreadable (cas := cas) (d := digest) (ds := stack.map (·.2)) (by simp [h.has, hb])
        simpa using this
      | some data =>
        have hc : cas_has cas digest = true := by simp [h.has, hb]
        cases hx : Messages.decodeDirectory data with
        | none =>
          simp only [hx]
          refine .inr ⟨hm, stack.length + 1, by omega, ?_⟩
          have := Run.malformed (cas := cas) (d := digest) (ds := stack.map (·.2)) hc
            (by rw [h.directoryAt hb, toDirectory, hx])
          simpa using this
        | some directory =>
          obtain ⟨hv, hn, hf⟩ := h.file hb hx
          simp only [hx]
          rcases files_cases blob? fits path directory.files.toList f hr hm with
            ⟨h1, h2, h3, -⟩ | ⟨j, hj, h1, h2, h3⟩ | ⟨h1, h2⟩
          · have hall : FilesThere cas digest (_root_.directoryAt cas digest).n_files.toNat := fun j hj => by
              rw [hn] at hj
              rw [hf j hj, h.has]; exact h3 _ (List.getElem_mem hj)
            rw [ite_eq_right (by simp [h1])]
            split
            · refine .inr ⟨h2, fun o n hrun => ?_⟩
              obtain ⟨m, rfl, hrest⟩ := (Run.through hc hv hall).mp hrun
              have := hrest.length
              rw [h.childrenAt hb hx path] at this
              simp [inside] at this
              omega
            · rename_i hleft
              rcases others_cases fits path directory _ h1 with h4 | h4
              · rw [ite_eq_right (by simp [h4])]
                have := ih _ (by simp [inside]; omega) (left - directory.directories.size) (inside path directory ++ stack)
                  (others fits path directory (files blob? fits path directory.files.toList f)) h4 (by simpa [others] using h2) rfl
                have hlen : left - directory.directories.size + (inside path directory ++ stack).length + 1 = k := by
                  simp [inside]; omega
                have through (o : Outcome) (n : Nat) : Run cas (((path, digest) :: stack).map (·.2)) o n ↔
                    ∃ m, n = m + 1 ∧ Run cas ((inside path directory ++ stack).map (·.2)) o m := by
                  rw [List.map_append, ← h.childrenAt hb hx path]; exact Run.through hc hv hall
                generalize walked blob? fits _ _ _ = r at this
                generalize inside path directory ++ stack = next at *
                have some_run (o : Outcome) : (∃ n ≤ left - directory.directories.size + next.length,
                    Run cas (next.map (·.2)) o n) → ∃ n ≤ k, Run cas (((path, digest) :: stack).map (·.2)) o n :=
                  fun ⟨n, hn, hrun⟩ => ⟨n + 1, by omega, (through _ _).mpr ⟨n, rfl, hrun⟩⟩
                rcases this with ⟨d, h5, h6⟩ | ⟨h5, h6⟩
                · exact .inl ⟨d, h5, some_run _ h6⟩
                · refine .inr ⟨h5, ?_⟩
                  split at h6
                  · exact some_run _ h6
                  · exact some_run _ h6
                  · intro o n hrun
                    obtain ⟨m, rfl, hrest⟩ := (through _ _).mp hrun
                    have := h6 _ _ hrest
                    omega
                  · trivial
              · rw [ite_eq_left (by simp [h4])]
                exact .inr ⟨by simpa [others] using h2, by rw [h4]; trivial⟩
          · have hmissing : Answers cas ((path, digest) :: stack) k (files blob? fits path directory.files.toList f) := by
              refine .inl ⟨_, h1, stack.length + 1, by omega, ?_⟩
              have := Run.file (cas := cas) (d := digest) (ds := stack.map (·.2)) j hc hv (by omega)
                (fun k hk => by rw [hf k (by omega), h.has]; exact h3 k hk) (by rw [hf j hj, h.has, h2]; rfl)
              rw [hf j hj] at this
              simpa using this
            obtain ⟨d, h4, h5⟩ : ∃ d, (files blob? fits path directory.files.toList f).missing[0]? = some d ∧ ∃ n ≤ k,
                Run cas (((path, digest) :: stack).map (·.2)) (INPUTS_MISSING, some d) n := by
              rcases hmissing with h | h
              · exact h
              · simp [h.1] at h1
            split
            · exact .inl ⟨d, h4, h5⟩
            · split
              · exact .inl ⟨d, h4, h5⟩
              · split
                · exact .inl ⟨d, by simpa [others] using h4, h5⟩
                · exact .inl ⟨d, walked_first _ _ (by simpa [others] using h4), h5⟩
          · rw [ite_eq_left (by simp [h1])]
            exact .inr ⟨h2, by rw [h1]; trivial⟩

end

/-! ### All inputs are found -/

section
variable (blob? : Digest → Option ByteArray) (fits : Size → Bool)

theorem files_append (path : String) (l : List (String × Digest × Bool)) (f : Found) :
    ∃ own, (files blob? fits path l f).inputs.toList = f.inputs.toList ++ own ∧
      ∀ i ∈ own, ∃ a ∈ l, i.path = below path a.1 := by
  induction l generalizing f with
  | nil => exact ⟨[], by simp [files_nil]⟩
  | cons a l ih =>
    obtain ⟨name, digest, executable⟩ := a
    rw [files_cons]
    split
    · exact ⟨[], by simp⟩
    · split
      · obtain ⟨own, h, h'⟩ := ih (f.miss digest)
        exact ⟨own, by simpa using h, fun i hi => (h' i hi).imp fun a h => ⟨List.mem_cons_of_mem _ h.1, h.2⟩⟩
      · rename_i data _
        obtain ⟨own, h, h'⟩ := ih (f.add fits (.file (below path name) digest data executable))
        refine ⟨.file (below path name) digest data executable :: own, by rw [h]; simp [Found.add], fun i hi => ?_⟩
        rcases List.mem_cons.mp hi with rfl | hi
        · exact ⟨_, List.mem_cons_self, rfl⟩
        · exact (h' i hi).imp fun a h => ⟨List.mem_cons_of_mem _ h.1, h.2⟩

/-- Whether a path is that of something in a directory: names it has there, and no more. -/
def Names (path : String) (directory : Messages.Directory) (p : String) : Prop :=
  ∃ name, p = below path name ∧ ((∃ a ∈ directory.files, a.1 = name) ∨ (∃ a ∈ directory.symlinks, a.1 = name) ∨
    ∃ a ∈ directory.directories, a.1 = name)

/-- What is in a directory itself. -/
def Direct (path : String) (directory : Messages.Directory) (i : Input) : Prop :=
  (∃ name digest executable data, (name, digest, executable) ∈ directory.files.toList ∧ blob? digest = some data ∧
    i = .file (below path name) digest data executable) ∨
  (∃ name target, (name, target) ∈ directory.symlinks ∧ i = .symlink (below path name) target) ∨
  ∃ name digest, (name, digest) ∈ directory.directories ∧ i = .directory (below path name)

theorem isBelow_iff {path : String} {root : Digest} {data : ByteArray} {directory : Messages.Directory}
    (hb : blob? root = some data) (hx : Messages.decodeDirectory data = some directory) (i : Input) :
    IsBelow blob? path root i ↔ Direct blob? path directory i ∨
      ∃ a ∈ inside path directory, IsBelow blob? a.1 a.2 i := by
  have hd : directory? blob? root = some directory := by simp [directory?, hb, hx]
  constructor
  · intro h
    cases h with
    | file h1 h2 h3 => rw [hd] at h1; cases h1; exact .inl (.inl ⟨_, _, _, _, by simpa using h2, h3, rfl⟩)
    | symlink h1 h2 => rw [hd] at h1; cases h1; exact .inl (.inr (.inl ⟨_, _, h2, rfl⟩))
    | directory h1 h2 => rw [hd] at h1; cases h1; exact .inl (.inr (.inr ⟨_, _, h2, rfl⟩))
    | @deeper _ _ _ name digest _ h1 h2 h3 =>
      rw [hd] at h1; cases h1
      exact .inr ⟨(below path name, digest), List.mem_map.mpr ⟨(name, digest), by simpa using h2, rfl⟩, h3⟩
  · rintro ((⟨n, d, e, b, h1, h2, rfl⟩ | ⟨n, t, h1, rfl⟩ | ⟨n, d, h1, rfl⟩) | ⟨a, ha, h1⟩)
    · exact .file hd (by simpa using h1) h2
    · exact .symlink hd h1
    · exact .directory hd h1
    · obtain ⟨⟨n, d⟩, hn, rfl⟩ := List.mem_map.mp ha
      exact .deeper hd (by simpa using hn) h1

theorem others_inputs (path : String) (directory : Messages.Directory) (f : Found)
    (h : (others fits path directory f).refused = none) :
    (others fits path directory f).inputs.toList = f.inputs.toList ++
      (directory.symlinks.toList.map fun (name, target) => .symlink (below path name) target) ++
      directory.directories.toList.map fun (name, _) => .directory (below path name) := by
  unfold others at h ⊢
  rw [Found.addAll_inputs _ _ _ _ h, Found.addAll_inputs]
  revert h
  generalize Found.addAll fits _ _ f = g
  cases directory.directories.toList with
  | nil => exact id
  | cons a l => unfold Found.addAll; split <;> simp_all

/-- What a walk that ends with all inputs did with the first directory. -/
theorem walked_complete {left : Nat} {path : String} {digest : Digest} {stack : List (String × Digest)} {f : Found}
    (hr : f.refused = none) (hm : f.missing = #[])
    (h1 : (walked blob? fits left ((path, digest) :: stack) f).refused = none)
    (h2 : (walked blob? fits left ((path, digest) :: stack) f).missing = #[]) :
    ∃ data directory left' g, blob? digest = some data ∧ Messages.decodeDirectory data = some directory ∧
      g.refused = none ∧ g.missing = #[] ∧ left' + directory.directories.size = left ∧
      walked blob? fits left ((path, digest) :: stack) f = walked blob? fits left' (inside path directory ++ stack) g ∧
      (∀ i, i ∈ g.inputs ↔ i ∈ f.inputs ∨ Direct blob? path directory i) ∧
      ∃ own, g.inputs.toList = f.inputs.toList ++ own ∧ ∀ i ∈ own, Names path directory i.path := by
  rw [walked_cons] at h1 h2 ⊢
  cases hb : blob? digest with
  | none =>
    rw [hb] at h2
    have := walked_first blob? fits (left := left) (stack := stack) (f := f.miss digest) (x := digest)
      (by simp [f.miss_missing digest hm])
    simp only at h2
    simp [h2] at this
  | some data =>
    rw [hb] at h1 h2
    cases hx : Messages.decodeDirectory data with
    | none => simp [hx, Found.refuse] at h1
    | some directory =>
      simp only [hx] at h1 h2 ⊢
      split at h1
      · rename_i h; simp [h1] at h
      · rename_i h3
        rw [ite_eq_right h3] at h2 ⊢
        split at h1
        · simp [Found.refuse] at h1
        · rename_i h4
          rw [ite_eq_right h4] at h2 ⊢
          split at h1
          · rename_i h; simp [h1] at h
          · rename_i h5
            rw [ite_eq_right h5] at h2 ⊢
            have h5 : (others fits path directory (files blob? fits path directory.files.toList f)).refused = none := by
              simpa using h5
            have h6 : (files blob? fits path directory.files.toList f).missing = #[] := by
              refine Classical.byContradiction fun hn => ?_
              obtain ⟨x, hx⟩ : ∃ x, (files blob? fits path directory.files.toList f).missing[0]? = some x :=
                ⟨_, Array.getElem?_eq_getElem (Array.size_pos_iff.mpr hn)⟩
              have := walked_first blob? fits (left := left - directory.directories.size)
                (stack := inside path directory ++ stack)
                (f := others fits path directory (files blob? fits path directory.files.toList f)) (x := x)
                (by simpa [others] using hx)
              simp [h2] at this
            have hi := others_inputs fits path directory _ h5
            refine ⟨data, directory, left - directory.directories.size, _, rfl, hx, h5, by simpa [others] using h6,
              by omega, rfl, fun i => ?_, ?_⟩
            · rcases files_cases blob? fits path directory.files.toList f hr hm with
                ⟨-, -, -, h7⟩ | ⟨j, hj, h7, -⟩ | ⟨h7, -⟩
              · rw [← Array.mem_toList_iff, hi]
                simp only [List.mem_append, Array.mem_toList_iff, h7, Direct, List.mem_map, Prod.exists, or_assoc]
                simp only [eq_comm (a := i)]
              · simp [h6] at h7
              · simp [h7] at h3
            · obtain ⟨own, ho, hown⟩ := files_append blob? fits path directory.files.toList f
              refine ⟨_, by rw [hi, ho, List.append_assoc, List.append_assoc], fun i hi => ?_⟩
              simp only [List.mem_append, List.mem_map] at hi
              rcases hi with hi | ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
              · obtain ⟨a, ha, h⟩ := hown i hi
                exact ⟨a.1, h, .inl ⟨a, by simpa using ha, rfl⟩⟩
              · exact ⟨a.1, rfl, .inr (.inl ⟨a, by simpa using ha, rfl⟩)⟩
              · exact ⟨a.1, rfl, .inr (.inr ⟨a, by simpa using ha, rfl⟩)⟩

/-- If a walk ends with all inputs, it added all that is below the directories it was given. -/
theorem walked_all {left : Nat} {stack : List (String × Digest)} {f : Found}
    (hr : f.refused = none) (hm : f.missing = #[]) (h1 : (walked blob? fits left stack f).refused = none)
    (h2 : (walked blob? fits left stack f).missing = #[]) (i : Input) :
    i ∈ (walked blob? fits left stack f).inputs ↔ i ∈ f.inputs ∨ ∃ a ∈ stack, IsBelow blob? a.1 a.2 i := by
  generalize hk : left + stack.length = k
  induction k using Nat.strongRecOn generalizing left stack f with
  | _ k ih =>
    cases stack with
    | nil => simp [walked_nil]
    | cons a stack =>
      obtain ⟨path, digest⟩ := a
      obtain ⟨data, directory, left', g, hb, hx, h3, h4, h5, h6, h7, -⟩ := walked_complete blob? fits hr hm h1 h2
      simp only [List.length_cons] at hk
      rw [h6] at h1 h2 ⊢
      rw [ih _ (by simp [inside]; omega) h3 h4 h1 h2 rfl, h7]
      simp only [List.mem_append, List.mem_cons, or_and_right, exists_or, exists_eq_left]
      rw [isBelow_iff blob? hb hx]
      simp only [or_assoc]

/-! ### Each comes after its directory -/

theorem mapM_all {f : α → Option β} {p : β → Prop} (hf : ∀ a b, f a = some b → p b) {l : Array α} {r : Array β}
    (h : l.mapM f = some r) : ∀ b ∈ r, p b := by
  have list (l : List α) : ∀ r, l.mapM f = some r → ∀ b ∈ r, p b := by
    induction l with
    | nil => intro r h; cases h; simp
    | cons a l ih =>
      intro r h
      rw [List.mapM_cons] at h
      obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨bs, hbs, h⟩ := Option.bind_eq_some_iff.mp h
      cases h
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hf a _ hb
      · exact ih bs hbs x hx
  obtain ⟨l⟩ := l
  rw [List.mapM_toArray] at h
  cases hl : l.mapM f with
  | none => rw [hl] at h; cases h
  | some r' => rw [hl] at h; cases h; simpa using list l r' hl

private theorem nameOf_isName {fs : Messages.Fields} {name : String} (h : Messages.nameOf fs = some name) :
    Messages.isName name = true := by
  unfold Messages.nameOf at h
  obtain ⟨n, -, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  · rename_i hn; cases h; exact hn
  · cases h

/-- Nothing that decodes has a name that leaves its directory. -/
theorem decoded_names {data : ByteArray} {directory : Messages.Directory}
    (h : Messages.decodeDirectory data = some directory) :
    (∀ a ∈ directory.files, Messages.isName a.1 = true) ∧ (∀ a ∈ directory.directories, Messages.isName a.1 = true) ∧
      ∀ a ∈ directory.symlinks, Messages.isName a.1 = true := by
  unfold Messages.decodeDirectory at h
  obtain ⟨fs, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨files, h1, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨directories, h2, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨symlinks, h3, h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  refine ⟨mapM_all (fun a b h => ?_) h1, mapM_all (fun a b h => ?_) h2, mapM_all (fun a b h => ?_) h3⟩ <;>
    obtain ⟨f, -, h⟩ := Option.bind_eq_some_iff.mp h <;>
    obtain ⟨name, hn, h⟩ := Option.bind_eq_some_iff.mp h <;>
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
  · obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
    cases h; exact nameOf_isName hn
  · obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
    cases h; exact nameOf_isName hn
  · cases h; exact nameOf_isName hn

theorem Names.isName {path p : String} {directory : Messages.Directory} {data : ByteArray}
    (hx : Messages.decodeDirectory data = some directory) (h : Names path directory p) :
    ∃ name, Messages.isName name = true ∧ p = below path name := by
  obtain ⟨h1, h2, h3⟩ := decoded_names hx
  obtain ⟨name, rfl, ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩⟩ := h
  · exact ⟨_, h1 a ha, rfl⟩
  · exact ⟨_, h3 a ha, rfl⟩
  · exact ⟨_, h2 a ha, rfl⟩

theorem InOrder.append {l own : List Input} (h : InOrder l) (path : String)
    (hp : path = "" ∨ .directory path ∈ l)
    (hown : ∀ i ∈ own, ∃ name, Messages.isName name = true ∧ i.path = below path name) : InOrder (l ++ own) := by
  intro n hn
  by_cases hl : n < l.length
  · obtain ⟨d, name, h1, h2, h3⟩ := h n hl
    exact ⟨d, name, h1, by rw [List.getElem_append_left hl]; exact h2,
      h3.imp id fun h => by rw [List.take_append_of_le_length (by omega)]; exact h⟩
  · obtain ⟨name, h1, h2⟩ := hown (own[n - l.length]'(by simp at hn; omega)) (List.getElem_mem _)
    refine ⟨path, name, h1, by rw [List.getElem_append_right (by omega)]; exact h2, hp.imp id fun h => ?_⟩
    rw [List.take_append]
    exact List.mem_append_left _ (by rwa [List.take_of_length_le (by omega)])

theorem walked_inOrder {left : Nat} {stack : List (String × Digest)} {f : Found}
    (hr : f.refused = none) (hm : f.missing = #[]) (h1 : (walked blob? fits left stack f).refused = none)
    (h2 : (walked blob? fits left stack f).missing = #[]) (ho : InOrder f.inputs.toList)
    (hs : ∀ a ∈ stack, a.1 = "" ∨ .directory a.1 ∈ f.inputs.toList) :
    InOrder (walked blob? fits left stack f).inputs.toList := by
  generalize hk : left + stack.length = k
  induction k using Nat.strongRecOn generalizing left stack f with
  | _ k ih =>
    cases stack with
    | nil => rwa [walked_nil]
    | cons a stack =>
      obtain ⟨path, digest⟩ := a
      obtain ⟨data, directory, left', g, hb, hx, h3, h4, h5, h6, h7, own, h8, h9⟩ :=
        walked_complete blob? fits hr hm h1 h2
      simp only [List.length_cons] at hk
      rw [h6] at h1 h2 ⊢
      refine ih _ (by simp [inside]; omega) h3 h4 h1 h2 ?_ (fun a ha => ?_) rfl
      · rw [h8]
        exact ho.append path (hs _ List.mem_cons_self) fun i hi => (h9 i hi).isName hx
      · rcases List.mem_append.mp ha with ha | ha
        · obtain ⟨⟨n, d⟩, hn, rfl⟩ := List.mem_map.mp ha
          exact .inr (Array.mem_toList_iff.mpr ((h7 _).mpr (.inr (.inr (.inr ⟨n, d, by simpa using hn, rfl⟩)))))
        · exact (hs a (List.mem_cons_of_mem _ ha)).imp id fun h => by rw [h8]; exact List.mem_append_left _ h

/-! ### Limits -/

theorem Size.le_refl (s : Size) : s ≤ s := ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩

theorem Size.le_add {s t : Size} (h : s ≤ t) (i : Input) : s ≤ t.add i := by
  obtain ⟨h1, h2, h3⟩ := h
  cases i <;> exact ⟨by simp [Size.add]; omega, by simp [Size.add]; omega, by simp [Size.add]; omega⟩

/-- A walk with a limit, `r`, and one without, `u`: they give the same, unless something was too large. -/
def Same (r u : Found) : Prop :=
  r = u ∨ (r.refused = some .tooLarge ∧ ∃ s, s ≤ u.size ∧ fits s = false)

theorem addAll_same (g : α → Input) (l : List α) (f : Found) (h : f.refused = none) :
    Same fits (f.addAll fits g l) (f.addAll (fun _ => true) g l) := by
  induction l generalizing f with
  | nil => exact .inl rfl
  | cons a l ih =>
    unfold Found.addAll
    rw [ite_eq_right (by simp [h]), ite_eq_right (by simp [h])]
    by_cases hf : fits (f.size.add (g a)) = true
    · have : f.add fits (g a) = f.add (fun _ => true) (g a) := by simp [Found.add, hf]
      rw [this]
      exact ih _ (by simp [Found.add, h])
    · refine .inr ⟨?_, f.size.add (g a), ?_, by simpa using hf⟩
      · cases l <;> simp [Found.addAll, Found.add, hf]
      · exact addAll_keeps _ (P := fun x => f.size.add (g a) ≤ x.size) (fun _ i h => Size.le_add h i) g l (Size.le_refl _)

theorem unlimited_addAll (g : α → Input) (l : List α) (f : Found) :
    (f.addAll (fun _ => true) g l).refused = f.refused :=
  addAll_keeps _ (P := fun x => x.refused = f.refused) (fun _ _ h => by simpa [Found.add] using h) g l rfl

theorem unlimited_files (path : String) (l : List (String × Digest × Bool)) (f : Found) :
    (files blob? (fun _ => true) path l f).refused = f.refused :=
  files_keeps blob? _ (P := fun x => x.refused = f.refused) (fun _ _ h => by simpa [Found.add] using h)
    (fun _ _ _ h => by simpa using h) path l rfl

theorem files_same (path : String) (l : List (String × Digest × Bool)) (f : Found) (h : f.refused = none) :
    Same fits (files blob? fits path l f) (files blob? (fun _ => true) path l f) := by
  induction l generalizing f with
  | nil => exact .inl rfl
  | cons a l ih =>
    obtain ⟨name, digest, executable⟩ := a
    rw [files_cons, files_cons, ite_eq_right (by simp [h]), ite_eq_right (by simp [h])]
    cases blob? digest with
    | none => exact ih _ (by simpa using h)
    | some data =>
      simp only
      generalize Input.file (below path name) digest data executable = i
      by_cases hf : fits (f.size.add i) = true
      · have : f.add fits i = f.add (fun _ => true) i := by simp [Found.add, hf]
        rw [this]
        exact ih _ (by simp [Found.add, h])
      · refine .inr ⟨?_, f.size.add i, ?_, by simpa using hf⟩
        · cases l with
          | nil => simp [files_nil, Found.add, hf]
          | cons => rw [files_cons]; simp [Found.add, hf]
        · exact files_keeps _ _ (P := fun x => f.size.add i ≤ x.size) (fun _ i h => Size.le_add h i)
            (fun _ _ _ h => by simpa using h) path l (Size.le_refl _)

theorem others_same (path : String) (directory : Messages.Directory) (f : Found) (h : f.refused = none) :
    Same fits (others fits path directory f) (others (fun _ => true) path directory f) := by
  unfold others
  rcases addAll_same fits (fun (name, target) => .symlink (below path name) target) directory.symlinks.toList f h with
    h1 | ⟨h1, s, h2, h3⟩
  · rw [h1]
    exact addAll_same fits _ _ _ (by rw [unlimited_addAll]; exact h)
  · refine .inr ⟨?_, s, ?_, h3⟩
    · generalize Found.addAll fits _ _ f = g at h1
      cases directory.directories.toList <;> simp [Found.addAll, h1]
    · exact addAll_keeps _ (P := fun x => s ≤ x.size) (fun _ i h => Size.le_add h i) _ _ h2

theorem walked_grows {left : Nat} {stack : List (String × Digest)} {f : Found} {s : Size} (h : s ≤ f.size) :
    s ≤ (walked blob? fits left stack f).size :=
  walked_keeps blob? fits (P := fun x => s ≤ x.size) (fun _ i h => Size.le_add h i) (fun _ _ _ h => by simpa using h)
    (fun _ _ _ h => h) h

theorem walked_same {left : Nat} {stack : List (String × Digest)} {f : Found} (h : f.refused = none) :
    Same fits (walked blob? fits left stack f) (walked blob? (fun _ => true) left stack f) := by
  generalize hk : left + stack.length = k
  induction k using Nat.strongRecOn generalizing left stack f with
  | _ k ih =>
    cases stack with
    | nil => rw [walked_nil, walked_nil]; exact .inl rfl
    | cons a stack =>
      obtain ⟨path, digest⟩ := a
      simp only [List.length_cons] at hk
      rw [walked_cons, walked_cons]
      cases blob? digest with
      | none => exact ih _ (by omega) (by simpa using h) rfl
      | some data =>
        simp only
        cases Messages.decodeDirectory data with
        | none => exact .inl rfl
        | some directory =>
          simp only
          have hu := (unlimited_files blob? path directory.files.toList f).trans h
          have hg := files_same blob? fits path directory.files.toList f h
          generalize files blob? (fun _ => true) path directory.files.toList f = u at hu hg
          generalize files blob? fits path directory.files.toList f = g at hg
          have ho : (others (fun _ => true) path directory u).refused = none := by
            unfold others; rw [unlimited_addAll, unlimited_addAll]; exact hu
          rw [ite_eq_right (c := u.refused.isSome = true) (by simp [hu]),
            ite_eq_right (c := (others (fun _ => true) path directory u).refused.isSome = true) (by simp [ho])]
          rcases hg with rfl | ⟨h1, s, h2, h3⟩
          · rw [ite_eq_right (by simp [hu])]
            split
            · exact .inl rfl
            · rename_i hleft
              rcases others_same fits path directory g hu with h4 | ⟨h1, s, h2, h3⟩
              · rw [h4, ite_eq_right (by simp [ho])]
                exact ih _ (by simp [inside]; omega) ho rfl
              · rw [ite_eq_left (by simp [h1])]
                exact .inr ⟨h1, s, walked_grows _ _ h2, h3⟩
          · rw [ite_eq_left (by simp [h1])]
            refine .inr ⟨h1, s, ?_, h3⟩
            split
            · exact h2
            · exact walked_grows _ _ (addAll_keeps _ (P := fun x => s ≤ x.size) (fun _ i h => Size.le_add h i) _ _
                (addAll_keeps _ (P := fun x => s ≤ x.size) (fun _ i h => Size.le_add h i) _ _ h2))

theorem walked_size {left : Nat} {stack : List (String × Digest)} {f : Found}
    (h : f.size = f.inputs.foldl Size.add {}) :
    (walked blob? fits left stack f).size = (walked blob? fits left stack f).inputs.foldl Size.add {} :=
  walked_keeps blob? fits (P := fun f => f.size = f.inputs.foldl Size.add {})
    (fun f i h => by simp [Found.add, h]) (fun _ _ _ h => by simpa using h) (fun _ _ _ h => h) h

theorem walked_missing {left : Nat} {stack : List (String × Digest)} {f : Found}
    (h : ∀ d ∈ f.missing, blob? d = none) : ∀ d ∈ (walked blob? fits left stack f).missing, blob? d = none :=
  walked_keeps blob? fits (P := fun f => ∀ d ∈ f.missing, blob? d = none) (fun _ _ h => h)
    (fun f d hd h x hx => (f.miss_mem d hx).elim (h x) fun h => h ▸ hd) (fun _ _ _ h => h) h

end

theorem not_fits_of_le {s t : Size} (h : s ≤ t) (hs : s.fits = false) : t.fits = false := by
  obtain ⟨h1, h2, h3⟩ := h
  refine Classical.byContradiction fun ht => ?_
  simp only [Size.fits, Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at ht
  have : s.fits = true := by
    simp only [Size.fits, Bool.and_eq_true, decide_eq_true_eq]
    omega
  simp [this] at hs

/-! ### What `impl.Claims` says -/

section
variable (blob? : Digest → Option ByteArray) (fits : Size → Bool) (root : Digest)

theorem inputs_answer {cas : blob_map} (h : Ties cas blob?) (before : Digest) (old : uint32_t) :
    let r := inputs (m := Id) blob? fits root
    let m := inputs_check cas root before old
    match r.missing[0]? with
    | some d => m.1 = INPUTS_MISSING ∧ m.2.1 = d
    | none => match r.refused with
      | none => m.1 = INPUTS_COMPLETE
      | some .malformed | some .tooMany => m.1 = INPUTS_INVALID
      | some .tooLarge => True := by
  have ha := walked_answers h fits 99999 [("", root)] {} rfl rfl
  have hl := inputs_check_limited cas root before old
  rw [show inputs (m := Id) blob? fits root = walked blob? fits 99999 [("", root)] {} from rfl]
  generalize walked blob? fits 99999 [("", root)] {} = r at ha
  generalize inputs_check cas root before old = m at hl
  have use {o : Outcome} (hr : ∃ n ≤ 99999 + 1, Run cas [root] o n) : m.1 = o.1 ∧ m.2.1 = o.2.getD before := by
    obtain ⟨n, hn, hr⟩ := hr
    rcases hl with ⟨o', h1, -, h2, h3⟩ | ⟨-, h1⟩
    · obtain ⟨rfl, -⟩ := hr.unique h1
      exact ⟨h2, h3⟩
    · have := h1 _ _ hr; omega
  dsimp only
  rcases ha with ⟨d, h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1]; exact use h2
  · rw [h1]
    simp only [List.size_toArray, List.length_nil, Nat.lt_irrefl, not_false_eq_true, getElem?_neg]
    split at h2
    · exact (use h2).1
    · exact (use h2).1
    · rcases hl with ⟨o', h3, h4, -⟩ | ⟨h3, -⟩
      · have := h2 _ _ h3; simp at this; omega
      · rw [h3]
    · trivial

theorem inputs_too_large (h : (inputs (m := Id) blob? Size.fits root).refused = some .tooLarge) :
    (inputs (m := Id) blob? (fun _ => true) root).size.fits = false := by
  rcases walked_same blob? Size.fits (left := 99999) (stack := [("", root)]) (f := {}) rfl with h1 | ⟨-, s, h2, h3⟩
  · have : (walked blob? (fun _ => true) 99999 [("", root)] {}).refused = some .tooLarge := h1 ▸ h
    exact absurd this (walked_keeps blob? _ (P := fun f => f.refused ≠ some .tooLarge)
      (fun _ _ h => by simpa [Found.add] using h) (fun _ _ _ h => by simpa using h)
      (fun _ why h _ => by simpa [Found.refuse] using h) (by simp))
  · exact not_fits_of_le h2 h3

theorem inputs_all (h1 : (inputs (m := Id) blob? fits root).refused = none)
    (h2 : (inputs (m := Id) blob? fits root).missing = #[]) :
    (∀ i, i ∈ (inputs (m := Id) blob? fits root).inputs ↔ IsBelow blob? "" root i) ∧
      InOrder (inputs (m := Id) blob? fits root).inputs.toList := by
  refine ⟨fun i => (walked_all blob? fits (left := 99999) (stack := [("", root)]) (f := {}) rfl rfl h1 h2 i).trans (by simp),
    walked_inOrder blob? fits (left := 99999) (stack := [("", root)]) (f := {}) rfl rfl h1 h2 (fun n h => ?_) (by simp)⟩
  simp at h

theorem inputs_size : (inputs (m := Id) blob? fits root).size =
    (inputs (m := Id) blob? fits root).inputs.foldl Size.add {} :=
  walked_size blob? fits (left := 99999) rfl

theorem inputs_missing : ∀ d ∈ (inputs (m := Id) blob? fits root).missing, blob? d = none :=
  walked_missing blob? fits (left := 99999) (f := {}) (by simp)

end

end Execution
