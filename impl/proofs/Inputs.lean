module

public import spec.claims.Inputs
public import impl.proofs.Store
public import impl.proofs.spec.model.service.Execution
import all impl.ExecutionMessages
import all spec.claims.Inputs
import all spec.claims.Requested

/-! Proof that the walk over an action's inputs answers as the model's `Inputs.check`, and finds all inputs. -/

@[expose] public section

namespace Execution

/-- What ties the blobs that the server finds, by `blob?`, to a store of the model's. -/
structure Ties (cas : blob_map) (blob? : Digest → Option ByteArray) : Prop where
  /-- It finds what `cas` has, and the empty blob. -/
  same : ∀ d, (if d = Digest.of Blob.empty then some Blob.empty else cas.find d) = (blob? d).map toBlob
  directory : ∀ d data, blob? d = some data → directory_of (toBlob data) = Inputs.decoded data
  size : ∀ d data, blob? d = some data → data.size < 2 ^ 63
  entries : ∀ d data directory, blob? d = some data → Messages.decodeDirectory data = some directory →
    directory.files.size < 2 ^ 32 ∧ directory.directories.size < 2 ^ 32

/-- What is in a directory itself, as inputs. -/
def contents (blob? : Digest → Option ByteArray) (path : String) (directory : Messages.Directory) : List Input :=
  (directory.files.toList.map fun (name, digest, executable) =>
      .file (below path name) digest ((blob? digest).getD .empty) executable) ++
    (directory.symlinks.toList.map fun (name, target) => .symlink (below path name) target) ++
    directory.directories.toList.map fun (name, _) => .directory (below path name)

/-! ### What a walk keeps -/

instance : LE Size := ⟨fun a b => a.files ≤ b.files ∧ a.bytes ≤ b.bytes ∧ a.names ≤ b.names⟩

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

@[simp] theorem missFile_missing (fits : Size → Bool) : (f.missFile fits d).missing = (f.miss d).missing := rfl
@[simp] theorem missFile_named (fits : Size → Bool) : (f.missFile fits d).named = (f.miss d).named := rfl
@[simp] theorem missFile_inputs (fits : Size → Bool) : (f.missFile fits d).inputs = f.inputs := by simp [missFile]

theorem miss_some : (f.miss d).missing ≠ #[] := by
  intro h
  unfold miss at h
  split at h
  · rename_i hc; simp [h, maxMissing] at hc
  · simp at h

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
      | none => files blob? fits path l (f.missFile fits digest)
      | some data => files blob? fits path l (f.add fits (.file (below path name) digest data executable)) := by
  show readFiles (m := Id) blob? fits path _ f = _
  rw [readFiles]
  split
  · rfl
  · show (match blob? digest with | none => _ | some data => _ : Found) = _
    cases blob? digest <;> rfl

/-- The same for `walk`. -/
def walked (left : Nat) (stack : List (String × Digest)) (f : Found) : Found := walk (m := Id) blob? blob? fits left stack f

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
    walked blob? fits left ((path, digest) :: stack) f = if !isWithin maxDirectory digest then f.refuse .largeDirectory else
      match blob? digest with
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
  show walk (m := Id) blob? blob? fits left _ f = _
  rw [walk]
  split
  · rfl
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
variable {P : Found → Prop} (hadd : ∀ f i, f.refused = none → P f → P (f.add fits i))
  (hfile : ∀ f d, blob? d = none → f.refused = none → P f → P (f.missFile fits d))
  (hmiss : ∀ f d, blob? d = none → P f → P (f.miss d))
include hadd

theorem addAll_keeps (g : α → Input) (l : List α) {f : Found} (h : P f) : P (f.addAll fits g l) := by
  induction l generalizing f with
  | nil => exact h
  | cons a l ih =>
    unfold Found.addAll
    split
    · exact h
    · rename_i hr; exact ih (hadd _ _ (by simpa using hr) h)

theorem others_keeps (path : String) (directory : Messages.Directory) {f : Found} (h : P f) :
    P (others fits path directory f) :=
  addAll_keeps fits hadd _ _ (addAll_keeps fits hadd _ _ h)

include hfile

theorem files_keeps (path : String) (l : List (String × Digest × Bool)) {f : Found} (h : P f) :
    P (files blob? fits path l f) := by
  induction l generalizing f with
  | nil => exact h
  | cons a l ih =>
    obtain ⟨name, digest, executable⟩ := a
    rw [files_cons]
    split
    · exact h
    · rename_i hr
      split
      · rename_i hb; exact ih (hfile _ _ hb (by simpa using hr) h)
      · exact ih (hadd _ _ (by simpa using hr) h)

include hmiss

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
      · exact hrefuse _ _ (by simp) h
      split
      · rename_i hb; exact ih _ (by omega) (hmiss _ _ hb h) rfl
      · split
        · exact hrefuse _ _ (by simp) h
        · rename_i directory _
          have h1 := files_keeps blob? fits hadd hfile path directory.files.toList h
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
  files_keeps blob? fits (P := fun f => f.missing[0]? = some x) (fun _ _ _ h => h)
    (fun f d _ _ h => f.miss_first d h) path l h

theorem walked_first {left : Nat} {stack : List (String × Digest)} {f : Found} {x : Digest}
    (h : f.missing[0]? = some x) : (walked blob? fits left stack f).missing[0]? = some x :=
  walked_keeps blob? fits (P := fun f => f.missing[0]? = some x) (fun _ _ _ h => h)
    (fun f d _ _ h => f.miss_first d h) (fun f d _ h => f.miss_first d h) (fun _ _ _ h => h) h

/-- What comes of the files of a directory, if nothing was missing before: they are all there and found, or the first one that is not is
named, or they are too large. -/
theorem files_cases (path : String) (l : List (String × Digest × Bool)) (f : Found) (h : f.refused = none)
    (hm : f.missing = #[]) :
    let r := files blob? fits path l f
    (r.refused = none ∧ r.missing = #[] ∧ (∀ a ∈ l, (blob? a.2.1).isSome) ∧
      r.inputs.toList = f.inputs.toList ++ l.map fun (name, digest, executable) =>
        .file (below path name) digest ((blob? digest).getD .empty) executable) ∨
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
        · refine .inl ⟨h1, h2, ?_, by rw [h4]; simp [Found.add, hb]⟩
          · intro a ha
            rcases List.mem_cons.mp ha with rfl | ha
            · simp [hb]
            · exact h3 a ha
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

theorem Ties.has (d : Digest) : Cas.can_be_read cas d = (blob? d).isSome := by
  rw [can_be_read_eq, stored, h.same, Option.isSome_map]

theorem Ties.directoryAt {d : Digest} {data : ByteArray} (hd : blob? d = some data) :
    directoryAt cas d = Inputs.decoded data := by
  have hs := h.size d data hd
  rw [_root_.directoryAt, read_whole_eq, stored, h.same, hd, ← h.directory d data hd]
  show directory_of (Blob.rest (toBlob data) 0) = _
  rw [rest_of_blob_toBlob data 0 (by omega) (by simp)]
  simp

theorem Ties.childrenAt {d : Digest} {data : ByteArray} {directory : Messages.Directory} (hd : blob? d = some data)
    (hx : Messages.decodeDirectory data = some directory) (path : String) :
    childrenAt cas d = (inside path directory).map (·.2) := by
  have hs := (h.entries d data directory hd hx).2
  rw [_root_.childrenAt, h.directoryAt hd, Inputs.decoded, hx]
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
  rw [h.directoryAt hd, Inputs.decoded, hx]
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
    | some .largeDirectory | some .tooLarge => True)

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
      split
      · exact .inr ⟨hm, trivial⟩
      cases hb : blob? digest with
      | none =>
        refine .inl ⟨digest, walked_first _ _ (by simp [f.miss_missing digest hm]), stack.length + 1, by omega, ?_⟩
        have := Run.unreadable (cas := cas) (d := digest) (ds := stack.map (·.2)) (by simp [h.has, hb])
        simpa using this
      | some data =>
        have hc : Cas.can_be_read cas digest = true := by simp [h.has, hb]
        cases hx : Messages.decodeDirectory data with
        | none =>
          simp only [hx]
          refine .inr ⟨hm, stack.length + 1, by omega, ?_⟩
          have := Run.malformed (cas := cas) (d := digest) (ds := stack.map (·.2)) hc
            (by rw [h.directoryAt hb, Inputs.decoded, hx])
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
    isWithin maxDirectory digest = true ∧ ∃ data directory left' g, blob? digest = some data ∧
      Messages.decodeDirectory data = some directory ∧
      g.refused = none ∧ g.missing = #[] ∧ left' + directory.directories.size = left ∧
      walked blob? fits left ((path, digest) :: stack) f = walked blob? fits left' (inside path directory ++ stack) g ∧
      (∀ file ∈ directory.files.toList, (blob? file.2.1).isSome) ∧
      g.inputs.toList = f.inputs.toList ++ contents blob? path directory := by
  rw [walked_cons] at h1 h2 ⊢
  split at h1
  · simp [Found.refuse] at h1
  rename_i hsmall
  rw [ite_eq_right hsmall] at h2 ⊢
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
            rcases files_cases blob? fits path directory.files.toList f hr hm with
              ⟨-, -, h8, h7⟩ | ⟨j, hj, h7, -⟩ | ⟨h7, -⟩
            · exact ⟨by simpa using hsmall, data, directory, left - directory.directories.size, _, rfl, hx, h5, by simpa [others] using h6,
                by omega, rfl, h8, by rw [hi, h7]; simp [contents]⟩
            · simp [h6] at h7
            · simp [h7] at h3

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

/-! ### Limits -/

theorem Size.le_refl (s : Size) : s ≤ s := ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩

theorem Size.le_add {s t : Size} (h : s ≤ t) (i : Input) : s ≤ t.add i := by
  obtain ⟨h1, h2, h3⟩ := h
  cases i <;> exact ⟨by simp [Size.add]; omega, by simp [Size.add]; omega, by simp [Size.add]; omega⟩

theorem Size.le_file {s t : Size} (h : s ≤ t) : s ≤ { t with files := t.files + 1 } :=
  ⟨Nat.le_succ_of_le h.1, h.2.1, h.2.2⟩

end

theorem not_fits_of_le {s t : Size} (h : s ≤ t) (hs : s.fits = false) : t.fits = false := by
  obtain ⟨h1, h2, h3⟩ := h
  refine Classical.byContradiction fun ht => ?_
  simp only [Size.fits, Bool.not_eq_false, Bool.and_eq_true, decide_eq_true_eq] at ht
  have : s.fits = true := by
    simp only [Size.fits, Bool.and_eq_true, decide_eq_true_eq]
    omega
  simp [this] at hs

/-! ### How a walk from the input root ends -/

section
variable (blob? : Digest → Option ByteArray) (fits : Size → Bool) (root : Digest)

theorem inputs_answer {cas : blob_map} (h : Ties cas blob?) (before : Digest) (old : uint32_t) :
    let r := inputs (m := Id) blob? blob? fits root
    let m := Inputs.check cas root before old
    match r.missing[0]? with
    | some d => m.1 = INPUTS_MISSING ∧ m.2.1 = d
    | none => match r.refused with
      | none => m.1 = INPUTS_COMPLETE
      | some .malformed | some .tooMany => m.1 = INPUTS_INVALID
      | some .largeDirectory | some .tooLarge => True := by
  have ha := walked_answers h fits 99999 [("", root)] {} rfl rfl
  have hl := inputs_check_limited cas root before old
  rw [show inputs (m := Id) blob? blob? fits root = walked blob? fits 99999 [("", root)] {} from rfl]
  generalize walked blob? fits 99999 [("", root)] {} = r at ha
  generalize Inputs.check cas root before old = m at hl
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
    · trivial

/-! ### How much there may be -/

/-- How large some inputs are. -/
def sizeOf (inputs : List Input) : Size := inputs.foldl Size.add {}

theorem sizeOf_push (a : Array Input) (i : Input) : sizeOf (a.push i).toList = (sizeOf a.toList).add i := by
  simp [sizeOf]

theorem Size.add_le {s t : Size} (h : s ≤ t) (i : Input) : s.add i ≤ t.add i := by
  obtain ⟨h1, h2, h3⟩ := h
  cases i <;> exact ⟨by simp [Size.add]; omega, by simp [Size.add]; omega, by simp [Size.add]; omega⟩

theorem fits_of_le {s t : Size} (h : s ≤ t) (ht : t.fits = true) : s.fits = true := by
  cases hs : s.fits with
  | true => rfl
  | false => rw [not_fits_of_le h hs] at ht; cases ht

/-- What a walk has at any time: it stopped as soon as something was too large. -/
structure Limits (f : Found) : Prop where
  counted : sizeOf f.inputs.toList ≤ f.size
  exact : f.missing = #[] → sizeOf f.inputs.toList = f.size
  fits : f.refused = none → f.size.fits = true
  last : (sizeOf f.inputs.pop.toList).fits = true

theorem inputs_limits : Limits (inputs (m := Id) blob? blob? Size.fits root) := by
  refine walked_keeps blob? Size.fits (P := Limits) (fun f i hr h => ?_) (fun f d _ hr h => ?_) (fun f d _ h => ?_)
    (fun f why _ h => ⟨h.counted, h.exact, fun hn => by simp [Found.refuse] at hn, h.last⟩)
      (left := 99999) (stack := [("", root)]) (f := {})
    ⟨Size.le_refl _, fun _ => rfl, fun _ => by decide, by decide⟩
  · have hf := h.fits hr
    refine ⟨?_, fun hm => ?_, fun hn => ?_, ?_⟩
    · simp only [Found.add, sizeOf_push]; exact Size.add_le h.counted i
    · simp only [Found.add, sizeOf_push]; rw [h.exact hm]
    · refine Classical.byContradiction fun hc => ?_
      simp only [Found.add] at hc hn
      simp [hc] at hn
    · simp only [Found.add, Array.pop_push]; exact fits_of_le h.counted hf
  · refine ⟨by rw [Found.missFile_inputs]; exact Size.le_file h.counted, fun hm => absurd hm (f.miss_some d),
      fun hn => ?_, by simpa using h.last⟩
    refine Classical.byContradiction fun hc => ?_
    simp only [Found.missFile] at hc hn
    simp [hc] at hn
  · exact ⟨by simpa using h.counted, fun hm => absurd hm (f.miss_some d), by simpa using h.fits, by simpa using h.last⟩

end

/-! ### All that is missing is named -/

/-- What `Found.named` is for. -/
structure Named (f : Found) : Prop where
  same : ∀ d, f.named.contains d = true ↔ d ∈ f.missing
  once : f.missing.toList.Nodup
  few : f.missing.size ≤ maxMissing

theorem Named.start : Named {} := ⟨by simp, by simp, by simp [maxMissing]⟩

theorem Named.miss {f : Found} (h : Named f) (d : Digest) : Named (f.miss d) := by
  unfold Found.miss
  split
  · exact h
  · rename_i hc
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, not_or, not_and] at hc
    have hd : d ∉ f.missing := fun hm => hc.2 (Array.size_pos_of_mem hm) ((h.same d).mpr hm)
    refine ⟨fun x => ?_, ?_, ?_⟩
    · simp only [Std.HashSet.contains_insert, Array.mem_push, Bool.or_eq_true, beq_iff_eq, h.same]
      exact ⟨fun h => h.elim (fun h => .inr h.symm) .inl, fun h => h.elim .inr fun h => .inl h.symm⟩
    · simp only [Array.toList_push]
      exact List.nodup_append.mpr ⟨h.once, by simp, fun a ha b hb => by
        simp only [List.mem_singleton] at hb
        rintro rfl
        exact hd (hb ▸ Array.mem_toList_iff.mp ha)⟩
    · simp only [Array.size_push]; omega

theorem Named.miss_has {f : Found} (h : Named f) (d : Digest) (hs : (f.miss d).missing.size < maxMissing) :
    d ∈ (f.miss d).missing := by
  unfold Found.miss at hs ⊢
  split
  · rename_i hc
    rw [ite_eq_left hc] at hs
    simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true] at hc
    exact (h.same d).mp (hc.resolve_left (by omega)).2
  · simp

theorem miss_keeps (f : Found) (d : Digest) : f.missing.size ≤ (f.miss d).missing.size ∧
    ∀ x ∈ f.missing, x ∈ (f.miss d).missing := by
  unfold Found.miss
  split
  · exact ⟨Nat.le_refl _, fun _ h => h⟩
  · exact ⟨by simp, fun x hx => by simp [hx]⟩

/-- What a walk does not take back. -/
def Kept (f g : Found) : Prop := f.missing.size ≤ g.missing.size ∧ ∀ x ∈ f.missing, x ∈ g.missing

theorem Kept.miss {f g : Found} (h : Kept f g) (d : Digest) : Kept f (g.miss d) :=
  ⟨Nat.le_trans h.1 (miss_keeps g d).1, fun x hx => (miss_keeps g d).2 x (h.2 x hx)⟩

section
variable (blob? : Digest → Option ByteArray) (fits : Size → Bool)

theorem files_kept (path : String) (l : List (String × Digest × Bool)) (f : Found) :
    Kept f (files blob? fits path l f) :=
  files_keeps blob? fits (P := Kept f) (fun _ _ _ h => h) (fun _ d _ _ h => h.miss d) path l
    ⟨Nat.le_refl _, fun _ h => h⟩

theorem walked_kept (left : Nat) (stack : List (String × Digest)) (f : Found) :
    Kept f (walked blob? fits left stack f) :=
  walked_keeps blob? fits (P := Kept f) (fun _ _ _ h => h) (fun _ d _ _ h => h.miss d) (fun _ d _ h => h.miss d)
    (fun _ _ _ h => h) ⟨Nat.le_refl _, fun _ h => h⟩

theorem files_named (path : String) (l : List (String × Digest × Bool)) {f : Found} (h : Named f) :
    Named (files blob? fits path l f) :=
  files_keeps blob? fits (P := Named) (fun _ _ _ h => ⟨h.same, h.once, h.few⟩)
    (fun _ d _ _ h => ⟨(h.miss d).same, (h.miss d).once, (h.miss d).few⟩) path l h

theorem walked_named {left : Nat} {stack : List (String × Digest)} {f : Found} (h : Named f) :
    Named (walked blob? fits left stack f) :=
  walked_keeps blob? fits (P := Named) (fun _ _ _ h => ⟨h.same, h.once, h.few⟩)
    (fun _ d _ _ h => ⟨(h.miss d).same, (h.miss d).once, (h.miss d).few⟩) (fun _ d _ h => h.miss d)
    (fun _ _ _ h => ⟨h.same, h.once, h.few⟩) h

theorem files_needed (path : String) (l : List (String × Digest × Bool)) (f : Found) :
    ∀ x ∈ (files blob? fits path l f).missing, x ∈ f.missing ∨ ∃ a ∈ l, a.2.1 = x := by
  induction l generalizing f with
  | nil => exact fun x hx => .inl hx
  | cons a l ih =>
    obtain ⟨name, digest, executable⟩ := a
    intro x hx
    rw [files_cons] at hx
    split at hx
    · exact .inl hx
    · split at hx
      · rcases ih _ x hx with h | ⟨a, ha, h⟩
        · rcases f.miss_mem digest h with h | rfl
          · exact .inl h
          · exact .inr ⟨_, List.mem_cons_self, rfl⟩
        · exact .inr ⟨a, List.mem_cons_of_mem _ ha, h⟩
      · rcases ih _ x hx with h | ⟨a, ha, h⟩
        · exact .inl h
        · exact .inr ⟨a, List.mem_cons_of_mem _ ha, h⟩

theorem files_all_named (path : String) (l : List (String × Digest × Bool)) {f : Found} (h : Named f)
    (hr : (files blob? fits path l f).refused = none) (hs : (files blob? fits path l f).missing.size < maxMissing) :
    ∀ a ∈ l, blob? a.2.1 = none → a.2.1 ∈ (files blob? fits path l f).missing := by
  induction l generalizing f with
  | nil => simp
  | cons a l ih =>
    obtain ⟨name, digest, executable⟩ := a
    rw [files_cons] at hr hs ⊢
    split at hr
    · rename_i hc; simp [hr] at hc
    · rename_i hc
      rw [ite_eq_right hc] at hs ⊢
      intro a ha hb
      cases hd : blob? digest with
      | none =>
        rw [hd] at hr hs
        have hm := h.miss digest
        have hn : Named (f.missFile fits digest) := ⟨hm.same, hm.once, hm.few⟩
        rcases List.mem_cons.mp ha with rfl | ha
        · have hk := files_kept blob? fits path l (f.missFile fits digest)
          exact hk.2 _ (h.miss_has digest (Nat.lt_of_le_of_lt hk.1 hs))
        · exact ih hn hr hs a ha hb
      | some data =>
        rw [hd] at hr hs
        rcases List.mem_cons.mp ha with rfl | ha
        · simp [hd] at hb
        · exact ih (f := f.add fits _) ⟨h.same, h.once, h.few⟩ hr hs a ha hb

/-- What is missing in the end is. -/
theorem inputs_missing (root : Digest) :
    let r := inputs (m := Id) blob? blob? fits root
    (∀ d ∈ r.missing, blob? d = none) ∧ r.missing.toList.Nodup ∧ r.missing.size ≤ maxMissing := by
  have h1 := walked_named blob? fits (left := 99999) (stack := [("", root)]) Named.start
  refine ⟨fun d hd => ?_, h1.once, h1.few⟩
  exact walked_keeps blob? fits (P := fun f => ∀ d ∈ f.missing, blob? d = none) (fun _ _ _ h => h)
    (fun f d hd _ h x hx => (f.miss_mem d hx).elim (h x) fun h => h ▸ hd)
    (fun f d hd h x hx => (f.miss_mem d hx).elim (h x) fun h => h ▸ hd) (fun _ _ _ h => h)
    (left := 99999) (stack := [("", root)]) (f := {}) (by simp) d hd

end

/-! ### A walk and all directories that there are

A walk has directories to read, and the spec lists those below each up to some depth. So here each has a depth of its own, `F`. That is more
than there may be directories yet, as each step down takes at least one of those. -/

section
variable (s : stored_blobs) (fits : Size → Bool)

/-- All directories below some, and these. -/
def under (F : List (Nat × String × Digest)) : List (String × Digest) := F.flatMap fun x => Inputs.directories_from s x.1 x.2

/-- The directories in one, one step down. -/
def deeper (n : Nat) (path : String) (directory : Messages.Directory) (F : List (Nat × String × Digest)) : List (Nat × String × Digest) :=
  (inside path directory).map (n, ·) ++ F

theorem deeper_stack (n : Nat) (path : String) (directory : Messages.Directory) (F : List (Nat × String × Digest)) :
    (deeper n path directory F).map (·.2) = inside path directory ++ F.map (·.2) := by
  simp [deeper, Function.comp_def]

theorem deeper_enough {n left : Nat} {path : String} {directory : Messages.Directory} {F : List (Nat × String × Digest)}
    (hn : left < n + 1) (hF : ∀ x ∈ F, left < x.1) (hk : ¬directory.directories.size > left) :
    ∀ x ∈ deeper n path directory F, left - directory.directories.size < x.1 := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    have := List.length_pos_of_mem hb
    simp only [Array.length_toList] at this ⊢
    omega
  · have := hF x hx; omega

theorem under_cons (n : Nat) (path : String) (digest : Digest) (F : List (Nat × String × Digest)) :
    under s ((n + 1, path, digest) :: F) = (path, digest) :: match Inputs.directory? s digest with
      | none => under s F
      | some directory => under s (deeper n path directory F) := by
  simp only [under, List.flatMap_cons, Inputs.directories_from]
  cases Inputs.directory? s digest with
  | none => simp
  | some directory => simp [deeper, inside, List.flatMap_map, List.flatMap_append]

theorem inputs_in_some {path : String} {digest : Digest} {directory : Messages.Directory}
    (h : Inputs.directory? s digest = some directory) :
    Inputs.inputs_in s (path, digest) = contents (Inputs.blob? s) path directory := by
  simp only [Inputs.inputs_in, h]; rfl

theorem inputs_in_none {path : String} {digest : Digest} (h : Inputs.directory? s digest = none) :
    Inputs.inputs_in s (path, digest) = [] := by
  simp only [Inputs.inputs_in, h]

/-- A walk that is complete has added all inputs below the directories that it was given, and has read each of those. -/
theorem walked_has_all {left : Nat} {F : List (Nat × String × Digest)} (hF : ∀ x ∈ F, left < x.1) {f : Found}
    (hr : f.refused = none) (hm : f.missing = #[]) (h1 : (walked (Inputs.blob? s) fits left (F.map (·.2)) f).refused = none)
    (h2 : (walked (Inputs.blob? s) fits left (F.map (·.2)) f).missing = #[]) :
    (walked (Inputs.blob? s) fits left (F.map (·.2)) f).inputs.toList = f.inputs.toList ++ (under s F).flatMap (Inputs.inputs_in s) ∧
      ∀ a ∈ under s F, (Inputs.directory? s a.2).isSome ∧ isWithin maxDirectory a.2 = true := by
  generalize hk : left + F.length = k
  induction k using Nat.strongRecOn generalizing left F f with
  | _ k ih =>
    cases F with
    | nil => simp [walked_nil, under]
    | cons a F =>
      obtain ⟨n, path, digest⟩ := a
      have hn := hF _ List.mem_cons_self
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp only at hn; omega⟩
      simp only [List.map_cons] at h1 h2 ⊢
      obtain ⟨hsmall, data, directory, left', g, hb, hx, h3, h4, h5, h6, -, h8⟩ := walked_complete _ fits hr hm h1 h2
      have hd : Inputs.directory? s digest = some directory := by simp [Inputs.directory?, hb, hx]
      simp only [List.length_cons] at hk
      rw [h6, ← deeper_stack n] at h1 h2 ⊢
      have enough := deeper_enough (path := path) (directory := directory) hn (fun x hx => hF x (List.mem_cons_of_mem _ hx)) (by omega)
      rw [show left - directory.directories.size = left' by omega] at enough
      obtain ⟨h9, h10⟩ := ih _ (by simp [deeper, inside]; omega) enough h3 h4 h1 h2 rfl
      rw [under_cons, hd]
      refine ⟨by rw [h9, h8, List.flatMap_cons, inputs_in_some s hd, List.append_assoc], fun a ha => ?_⟩
      rcases List.mem_cons.mp ha with rfl | ha
      · simp [hd, hsmall]
      · exact h10 a ha

/-- Whether each of some inputs is in a directory of `all` that is the input root, or comes before it. -/
def InOrder (all : List (String × Digest)) (l : List Input) : Prop :=
  ∀ n, ∀ h : n < l.length, ∃ a ∈ all, (a.1 = "" ∨ .directory a.1 ∈ l.take n) ∧ l[n] ∈ Inputs.inputs_in s a

theorem InOrder.append {all : List (String × Digest)} {l : List Input} (h : InOrder s all l) {a : String × Digest} (ha : a ∈ all)
    (hp : a.1 = "" ∨ .directory a.1 ∈ l) : InOrder s all (l ++ Inputs.inputs_in s a) := by
  intro n hn
  by_cases hl : n < l.length
  · obtain ⟨d, h1, h2, h3⟩ := h n hl
    exact ⟨d, h1, h2.imp id fun h => by rw [List.take_append_of_le_length (by omega)]; exact h,
      by rw [List.getElem_append_left hl]; exact h3⟩
  · refine ⟨a, ha, hp.imp id fun h => ?_, by rw [List.getElem_append_right (by omega)]; exact List.getElem_mem _⟩
    rw [List.take_append]
    exact List.mem_append_left _ (by rwa [List.take_of_length_le (by omega)])

theorem walked_inOrder {left : Nat} {F : List (Nat × String × Digest)} (hF : ∀ x ∈ F, left < x.1) {f : Found}
    (hr : f.refused = none) (hm : f.missing = #[]) (h1 : (walked (Inputs.blob? s) fits left (F.map (·.2)) f).refused = none)
    (h2 : (walked (Inputs.blob? s) fits left (F.map (·.2)) f).missing = #[]) {all : List (String × Digest)}
    (hall : ∀ a ∈ under s F, a ∈ all) (ho : InOrder s all f.inputs.toList)
    (hs : ∀ x ∈ F, x.2.1 = "" ∨ .directory x.2.1 ∈ f.inputs.toList) :
    InOrder s all (walked (Inputs.blob? s) fits left (F.map (·.2)) f).inputs.toList := by
  generalize hk : left + F.length = k
  induction k using Nat.strongRecOn generalizing left F f with
  | _ k ih =>
    cases F with
    | nil => simpa [walked_nil] using ho
    | cons a F =>
      obtain ⟨n, path, digest⟩ := a
      have hn := hF _ List.mem_cons_self
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp only at hn; omega⟩
      simp only [List.map_cons] at h1 h2 ⊢
      obtain ⟨-, data, directory, left', g, hb, hx, h3, h4, h5, h6, -, h8⟩ := walked_complete _ fits hr hm h1 h2
      have hd : Inputs.directory? s digest = some directory := by simp [Inputs.directory?, hb, hx]
      simp only [List.length_cons] at hk
      rw [h6, ← deeper_stack n] at h1 h2 ⊢
      have enough := deeper_enough (path := path) (directory := directory) hn (fun x hx => hF x (List.mem_cons_of_mem _ hx)) (by omega)
      rw [show left - directory.directories.size = left' by omega] at enough
      rw [under_cons, hd] at hall
      rw [← inputs_in_some s (path := path) hd] at h8
      refine ih _ (by simp [deeper, inside]; omega) enough h3 h4 h1 h2 (fun a ha => hall a (List.mem_cons_of_mem _ ha)) ?_
        (fun x hx => ?_) rfl
      · rw [h8]
        exact ho.append s (hall _ List.mem_cons_self) (hs _ List.mem_cons_self)
      · rcases List.mem_append.mp hx with hx | hx
        · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
          obtain ⟨⟨name, d⟩, hn, rfl⟩ := List.mem_map.mp ha
          refine .inr ?_
          rw [h8, inputs_in_some s hd]
          exact List.mem_append_right _ (List.mem_append_right _ (List.mem_map.mpr ⟨(name, d), hn, rfl⟩))
        · exact (hs x (List.mem_cons_of_mem _ hx)).imp id fun h => by rw [h8]; exact List.mem_append_left _ h

/-! ### How large a walk finds the inputs -/

theorem le_foldl {a b : Size} (h : a ≤ b) (l : List Input) : a ≤ l.foldl Size.add b := by
  induction l generalizing b with
  | nil => exact h
  | cons i l ih => exact ih (Size.le_add h i)

theorem foldl_le {a b : Size} (h : a ≤ b) (l : List Input) : l.foldl Size.add a ≤ l.foldl Size.add b := by
  induction l generalizing a b with
  | nil => exact h
  | cons i l ih => exact ih (Size.add_le h i)

theorem Size.le_trans {a b c : Size} (h : a ≤ b) (h' : b ≤ c) : a ≤ c :=
  ⟨Nat.le_trans h.1 h'.1, Nat.le_trans h.2.1 h'.2.1, Nat.le_trans h.2.2 h'.2.2⟩

theorem addAll_size (g : α → Input) (l : List α) (f : Found) : (f.addAll fits g l).size ≤ (l.map g).foldl Size.add f.size := by
  induction l generalizing f with
  | nil => exact Size.le_refl _
  | cons a l ih =>
    unfold Found.addAll
    split
    · exact le_foldl (Size.le_refl _) _
    · exact ih _

theorem files_size (blob? : Digest → Option ByteArray) (path : String) (l : List (String × Digest × Bool)) (f : Found) :
    (files blob? fits path l f).size ≤ (l.map fun (name, digest, executable) =>
      Input.file (below path name) digest ((blob? digest).getD .empty) executable).foldl Size.add f.size := by
  induction l generalizing f with
  | nil => exact Size.le_refl _
  | cons a l ih =>
    obtain ⟨name, digest, executable⟩ := a
    rw [files_cons]
    split
    · exact le_foldl (Size.le_refl _) _
    · cases hb : blob? digest with
      | none =>
        refine Size.le_trans (ih _) ?_
        simp only [List.map_cons, List.foldl_cons, hb]
        exact foldl_le (by refine ⟨?_, ?_, ?_⟩ <;> simp [Found.missFile, Size.add]) _
      | some data =>
        refine Size.le_trans (ih _) ?_
        simp only [List.map_cons, List.foldl_cons, hb]
        exact Size.le_refl _

/-- A walk never counts more than there is. -/
theorem walked_size {left : Nat} {F : List (Nat × String × Digest)} (hF : ∀ x ∈ F, left < x.1) (f : Found) :
    (walked (Inputs.blob? s) fits left (F.map (·.2)) f).size ≤ ((under s F).flatMap (Inputs.inputs_in s)).foldl Size.add f.size := by
  generalize hk : left + F.length = k
  induction k using Nat.strongRecOn generalizing left F f with
  | _ k ih =>
    cases F with
    | nil => simp only [List.map_nil, walked_nil]; exact Size.le_refl _
    | cons a F =>
      obtain ⟨n, path, digest⟩ := a
      have hn := hF _ List.mem_cons_self
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp only at hn; omega⟩
      have hF' : ∀ x ∈ F, left < x.1 := fun x hx => hF x (List.mem_cons_of_mem _ hx)
      simp only [List.length_cons] at hk
      rw [List.map_cons, walked_cons, under_cons]
      split
      · exact le_foldl (Size.le_refl _) _
      cases hb : Inputs.blob? s digest with
      | none =>
        have hd : Inputs.directory? s digest = none := by simp [Inputs.directory?, hb]
        simp only [hd, List.flatMap_cons, inputs_in_none s hd, List.nil_append]
        have := ih _ (by omega) hF' (f.miss digest) rfl
        rwa [Found.miss_size] at this
      | some data =>
        cases hx : Messages.decodeDirectory data with
        | none => simp only [hx]; exact le_foldl (Size.le_refl _) _
        | some directory =>
          have hd : Inputs.directory? s digest = some directory := by simp [Inputs.directory?, hb, hx]
          simp only [hx, hd, List.flatMap_cons, inputs_in_some s hd, List.foldl_append, contents]
          have h1 := files_size fits (Inputs.blob? s) path directory.files.toList f
          generalize files (Inputs.blob? s) fits path directory.files.toList f = g at h1 ⊢
          have h2 : (others fits path directory g).size ≤ _ := Size.le_trans (addAll_size fits _ _ _)
            (foldl_le (Size.le_trans (addAll_size fits _ _ g) (foldl_le h1 _)) _)
          split
          · exact le_foldl (le_foldl (le_foldl h1 _) _) _
          · split
            · exact le_foldl (le_foldl (le_foldl h1 _) _) _
            · rename_i hk'
              split
              · exact le_foldl h2 _
              · rw [← deeper_stack n]
                exact Size.le_trans (ih _ (by simp [deeper, inside]; omega) (deeper_enough hn hF' hk') _ rfl) (foldl_le h2 _)

theorem walked_too_large (blob? : Digest → Option ByteArray) {left : Nat} {stack : List (String × Digest)}
    (h : (walked blob? fits left stack {}).refused = some .tooLarge) : fits (walked blob? fits left stack {}).size = false :=
  walked_keeps blob? fits (P := fun f => f.refused = some .tooLarge → fits f.size = false)
    (fun f i hr _ h => by
      simp only [Found.add] at h ⊢
      split at h
      · simp [hr] at h
      · rename_i hf; simpa [Found.missFile, Found.add] using hf)
    (fun f d _ hr _ h => by
      simp only [Found.missFile] at h ⊢
      split at h
      · simp [hr] at h
      · rename_i hf; simpa [Found.missFile, Found.add] using hf)
    (fun f d _ h => by simpa using h) (fun f why hw _ h => by simp [Found.refuse] at h; exact absurd h hw) (by simp) h

/-- The files of a directory, and the rest in it, are refused only as too large. -/
theorem not_refused {f g : Found} (h : f.refused = none)
    (keeps : ∀ Q : Found → Prop, (∀ f i, f.refused = none → Q f → Q (f.add fits i)) →
      (∀ f d, f.refused = none → Q f → Q (f.missFile fits d)) → Q f → Q g) (hg : g.refused ≠ none) : g.refused = some .tooLarge := by
  refine (keeps (fun f => f.refused = none ∨ f.refused = some .tooLarge) (fun f i hr _ => ?_) (fun f d hr _ => ?_) (.inl h)).resolve_left hg
  · simp only [Found.add]; split <;> simp [hr]
  · simp only [Found.missFile]; split <;> simp [hr]

theorem under_length : ∀ {F : List (Nat × String × Digest)}, (∀ x ∈ F, 0 < x.1) → F.length ≤ (under s F).length
  | [], _ => Nat.le_refl _
  | (0, _) :: _, h => absurd (h _ List.mem_cons_self) (Nat.lt_irrefl 0)
  | (n + 1, path, digest) :: F, h => by
    have := under_length (F := F) fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp only [under, List.flatMap_cons, List.length_append, Inputs.directories_from, List.length_cons] at this ⊢
    omega

/-- A walk that is refused, and not as too large, has come to a directory that is too large to be read, or to one that does not decode, or
there are more than it may read. -/
theorem walked_refused {left : Nat} {F : List (Nat × String × Digest)} (hF : ∀ x ∈ F, left + 1 < x.1) {f : Found} (hf : f.refused = none)
    {why : Refusal} (hr : (walked (Inputs.blob? s) fits left (F.map (·.2)) f).refused = some why) (hw : why ≠ .tooLarge) :
    (why = .largeDirectory ∧ ∃ a ∈ under s F, isWithin maxDirectory a.2 = false) ∨ (why ≠ .largeDirectory ∧
      ((∃ a ∈ under s F, (Inputs.blob? s a.2).isSome ∧ Inputs.directory? s a.2 = none) ∨ left + F.length < (under s F).length)) := by
  generalize hk : left + F.length = k
  induction k using Nat.strongRecOn generalizing left F f with
  | _ k ih =>
    cases F with
    | nil => simp [walked_nil, hf] at hr
    | cons a F =>
      obtain ⟨n, path, digest⟩ := a
      have hn := hF _ List.mem_cons_self
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp only at hn; omega⟩
      have hF' : ∀ x ∈ F, left + 1 < x.1 := fun x hx => hF x (List.mem_cons_of_mem _ hx)
      simp only [List.length_cons] at hk
      simp only at hn
      rw [List.map_cons, walked_cons] at hr
      rw [under_cons]
      split at hr
      · rename_i hl
        exact .inl ⟨(Option.some.inj hr).symm, _, List.mem_cons_self, by simpa using hl⟩
      cases hb : Inputs.blob? s digest with
      | none =>
        have hd : Inputs.directory? s digest = none := by simp [Inputs.directory?, hb]
        simp only [hb] at hr
        simp only [hd]
        rcases ih _ (by omega) hF' (by simpa using hf) hr rfl with ⟨hl, a, ha, h⟩ | ⟨hl, ⟨a, ha, h⟩ | h⟩
        · exact .inl ⟨hl, a, List.mem_cons_of_mem _ ha, h⟩
        · exact .inr ⟨hl, .inl ⟨a, List.mem_cons_of_mem _ ha, h⟩⟩
        · exact .inr ⟨hl, .inr (by simp only [List.length_cons]; omega)⟩
      | some data =>
        cases hx : Messages.decodeDirectory data with
        | none =>
          simp only [hb, hx] at hr
          exact .inr ⟨by rw [← Option.some.inj hr]; simp, .inl ⟨_, List.mem_cons_self, by simp [hb], by simp [Inputs.directory?, hb, hx]⟩⟩
        | some directory =>
          have hd : Inputs.directory? s digest = some directory := by simp [Inputs.directory?, hb, hx]
          simp only [hb, hx] at hr
          simp only [hd]
          have h1 := not_refused fits (g := files (Inputs.blob? s) fits path directory.files.toList f) hf
            fun Q ha hm h => files_keeps _ fits (P := Q) ha (fun f d _ => hm f d) path _ h
          split at hr
          · rename_i hc
            rw [h1 (by simpa [Option.isSome_iff_ne_none] using hc)] at hr
            exact absurd (Option.some.inj hr).symm hw
          · rename_i hc
            have hg : (files (Inputs.blob? s) fits path directory.files.toList f).refused = none := by simpa using hc
            split at hr
            · rename_i hs
              have := under_length s (F := deeper n path directory F) fun x hx => by
                rcases List.mem_append.mp hx with hx | hx
                · obtain ⟨a, -, rfl⟩ := List.mem_map.mp hx
                  show 0 < n; omega
                · exact Nat.lt_of_le_of_lt (Nat.zero_le _) (hF' x hx)
              refine .inr ⟨by rw [← Option.some.inj hr]; simp, .inr ?_⟩
              simp only [deeper, inside, List.length_cons, List.length_append, List.length_map, Array.length_toList] at this ⊢
              omega
            · rename_i hs
              split at hr
              · rename_i hc
                rw [(others_cases fits path directory _ hg).resolve_left (by simpa [Option.isSome_iff_ne_none] using hc)] at hr
                exact absurd (Option.some.inj hr).symm hw
              · rename_i hc
                rw [← deeper_stack n] at hr
                have enough : ∀ x ∈ deeper n path directory F, left - directory.directories.size + 1 < x.1 := by
                  intro x hx
                  rcases List.mem_append.mp hx with hx | hx
                  · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
                    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
                    have := List.length_pos_of_mem hb
                    simp only [Array.length_toList] at this ⊢
                    omega
                  · have := hF' x hx; omega
                have size : (deeper n path directory F).length = directory.directories.size + F.length := by simp [deeper, inside]
                rcases ih _ (by omega) enough (by simpa using hc) hr rfl with ⟨hl, a, ha, h⟩ | ⟨hl, ⟨a, ha, h⟩ | h⟩
                · exact .inl ⟨hl, a, List.mem_cons_of_mem _ ha, h⟩
                · exact .inr ⟨hl, .inl ⟨a, List.mem_cons_of_mem _ ha, h⟩⟩
                · exact .inr ⟨hl, .inr (by simp only [List.length_cons]; omega)⟩

/-! ### What a walk names as missing -/

/-- Whether a blob is one of some directories, or a file in one. -/
def Needed (all : List (String × Digest)) (x : Digest) : Prop :=
  ∃ a ∈ all, a.2 = x ∨ ∃ directory, Inputs.directory? s a.2 = some directory ∧ ∃ file ∈ directory.files, file.2.1 = x

theorem Needed.cons {a : String × Digest} {all : List (String × Digest)} {x : Digest} :
    Needed s (a :: all) x ↔ Needed s [a] x ∨ Needed s all x := by
  simp [Needed]

/-- The same, where a directory is not too large to be read. -/
def Met (all : List (String × Digest)) (x : Digest) : Prop :=
  ∃ a ∈ all, (a.2 = x ∧ isWithin maxDirectory a.2 = true) ∨
    ∃ directory, Inputs.directory? s a.2 = some directory ∧ ∃ file ∈ directory.files, file.2.1 = x

theorem Met.cons {a : String × Digest} {all : List (String × Digest)} {x : Digest} : Met s (a :: all) x ↔ Met s [a] x ∨ Met s all x := by
  simp [Met]

theorem Met.needed {all : List (String × Digest)} {x : Digest} (h : Met s all x) : Needed s all x :=
  let ⟨a, ha, h⟩ := h; ⟨a, ha, h.imp And.left id⟩

/-- What a walk names as missing is a directory that may be read, or a file. -/
theorem walked_met {left : Nat} {F : List (Nat × String × Digest)} (hF : ∀ x ∈ F, left < x.1) (f : Found) :
    ∀ x ∈ (walked (Inputs.blob? s) fits left (F.map (·.2)) f).missing, x ∈ f.missing ∨ Met s (under s F) x := by
  generalize hk : left + F.length = k
  induction k using Nat.strongRecOn generalizing left F f with
  | _ k ih =>
    cases F with
    | nil => intro x hx; exact .inl (by simpa [walked_nil] using hx)
    | cons a F =>
      obtain ⟨n, path, digest⟩ := a
      have hn := hF _ List.mem_cons_self
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp only at hn; omega⟩
      have hF' : ∀ x ∈ F, left < x.1 := fun x hx => hF x (List.mem_cons_of_mem _ hx)
      simp only [List.length_cons] at hk
      intro x
      rw [List.map_cons, walked_cons, under_cons, Met.cons]
      split
      · exact .inl
      rename_i hl
      cases hb : Inputs.blob? s digest with
      | none =>
        have hd : Inputs.directory? s digest = none := by simp [Inputs.directory?, hb]
        simp only [hd]
        intro hx
        rcases ih _ (by omega) hF' (f.miss digest) rfl x hx with h | h
        · exact (f.miss_mem digest h).imp id fun h => .inl ⟨_, List.mem_cons_self, .inl ⟨h.symm, by simpa using hl⟩⟩
        · exact .inr (.inr h)
      | some data =>
        cases hx : Messages.decodeDirectory data with
        | none => simp only [hx]; exact .inl
        | some directory =>
          have hd : Inputs.directory? s digest = some directory := by simp [Inputs.directory?, hb, hx]
          simp only [hx, hd]
          have h1 : x ∈ (files (Inputs.blob? s) fits path directory.files.toList f).missing →
              x ∈ f.missing ∨ Met s [(path, digest)] x := fun h =>
            (files_needed _ fits path _ f x h).imp id fun ⟨a, ha, h⟩ =>
              ⟨_, List.mem_cons_self, .inr ⟨directory, hd, a, by simpa using ha, h⟩⟩
          have h1 := fun h => (h1 h).imp id (Or.inl (b := Met s (under s (deeper n path directory F)) x))
          split
          · exact h1
          · split
            · exact h1
            · rename_i hk'
              split
              · simpa [others] using h1
              · rw [← deeper_stack n]
                intro hx
                rcases ih _ (by simp [deeper, inside]; omega) (deeper_enough hn hF' hk') _ rfl x hx with h | h
                · exact h1 (by simpa [others] using h)
                · exact .inr (.inr h)

theorem walked_all_named {left : Nat} {F : List (Nat × String × Digest)} (hF : ∀ x ∈ F, left < x.1) {f : Found} (h : Named f)
    (hr : (walked (Inputs.blob? s) fits left (F.map (·.2)) f).refused = none)
    (hs : (walked (Inputs.blob? s) fits left (F.map (·.2)) f).missing.size < maxMissing) :
    ∀ x, Needed s (under s F) x → Inputs.blob? s x = none → x ∈ (walked (Inputs.blob? s) fits left (F.map (·.2)) f).missing := by
  generalize hk : left + F.length = k
  induction k using Nat.strongRecOn generalizing left F f with
  | _ k ih =>
    cases F with
    | nil => intro x hx; simp [Needed, under] at hx
    | cons a F =>
      obtain ⟨n, path, digest⟩ := a
      have hn := hF _ List.mem_cons_self
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp only at hn; omega⟩
      have hF' : ∀ x ∈ F, left < x.1 := fun x hx => hF x (List.mem_cons_of_mem _ hx)
      simp only [List.length_cons] at hk
      intro x
      rw [List.map_cons, walked_cons] at hr hs ⊢
      split at hr
      · simp [Found.refuse] at hr
      rename_i hl
      rw [ite_eq_right hl] at hs ⊢
      rw [under_cons, Needed.cons]
      intro hn' hx
      cases hb : Inputs.blob? s digest with
      | none =>
        have hd : Inputs.directory? s digest = none := by simp [Inputs.directory?, hb]
        simp only [hb] at hr hs ⊢
        simp only [hd] at hn'
        rcases hn' with hn' | hn'
        · obtain ⟨a, ha, h'⟩ := hn'
          cases List.mem_singleton.mp ha
          rcases h' with rfl | ⟨_, h', -⟩
          · have hkept := walked_kept (Inputs.blob? s) fits left (F.map (·.2)) (f.miss digest)
            exact hkept.2 _ (h.miss_has _ (Nat.lt_of_le_of_lt hkept.1 hs))
          · simp [hd] at h'
        · exact ih _ (by omega) hF' (h.miss digest) hr hs rfl x hn' hx
      | some data =>
        cases hdec : Messages.decodeDirectory data with
        | none => simp [hb, hdec, Found.refuse] at hr
        | some directory =>
          have hd : Inputs.directory? s digest = some directory := by simp [Inputs.directory?, hb, hdec]
          simp only [hb, hdec] at hr hs ⊢
          simp only [hd] at hn'
          split at hr
          · rename_i hc; simp [hr] at hc
          · rename_i h1
            rw [ite_eq_right h1] at hs ⊢
            split at hr
            · simp [Found.refuse] at hr
            · rename_i h2
              rw [ite_eq_right h2] at hs ⊢
              split at hr
              · rename_i hc; simp [hr] at hc
              · rename_i h3
                rw [ite_eq_right h3] at hs ⊢
                have hg := files_named (Inputs.blob? s) fits path directory.files.toList h
                have ho : Named (others fits path directory (files (Inputs.blob? s) fits path directory.files.toList f)) :=
                  others_keeps fits (P := Named) (fun _ _ _ h => ⟨h.same, h.once, h.few⟩) path directory hg
                rcases hn' with ⟨a, ha, h'⟩ | hn'
                · cases List.mem_singleton.mp ha
                  rcases h' with rfl | ⟨d', hd', a, ha, rfl⟩
                  · simp [hb] at hx
                  · simp only [hd, Option.some.injEq] at hd'; subst hd'
                    have hkept := walked_kept (Inputs.blob? s) fits (left - directory.directories.size)
                      (inside path directory ++ F.map (·.2))
                      (others fits path directory (files (Inputs.blob? s) fits path directory.files.toList f))
                    have hsize := Nat.lt_of_le_of_lt hkept.1 hs
                    refine hkept.2 _ ?_
                    simp only [others, Found.addAll_missing] at hsize ⊢
                    exact files_all_named (Inputs.blob? s) fits path _ h (by simpa using h1) hsize a (by simpa using ha) hx
                · rw [← deeper_stack n] at hr hs ⊢
                  exact ih _ (by simp [deeper, inside]; omega) (deeper_enough hn hF' h2) ho hr hs rfl x hn' hx

/-! ### What a walk looks up as a directory, and what it names, if that is too large for one -/

/-- Whether a blob is a file in one of some directories. -/
def FileIn (all : List (String × Digest)) (x : Digest) : Prop :=
  ∃ a ∈ all, ∃ directory, Inputs.directory? s a.2 = some directory ∧ ∃ file ∈ directory.files, file.2.1 = x

/-- `walk`, when each digest that is looked up as a directory is written down. -/
def walkNoting (left : Nat) (stack : List (String × Digest)) (f : Found) (noted : List Digest) : Found × List Digest :=
  walk (m := StateM (List Digest)) (Requested.look (Inputs.blob? s)) (fun d => pure (Inputs.blob? s d)) fits left stack f noted

/-- Reading files writes nothing down. -/
theorem files_noted (path : String) (l : List (String × Digest × Bool)) (f : Found) (noted : List Digest) :
    readFiles (m := StateM (List Digest)) (fun d => pure (Inputs.blob? s d)) fits path l f noted =
      (files (Inputs.blob? s) fits path l f, noted) := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih =>
    obtain ⟨name, digest, executable⟩ := a
    rw [readFiles, files_cons]
    split
    · rfl
    · show (match Inputs.blob? s digest with | none => _ | some data => _ : StateM (List Digest) Found) noted = _
      cases Inputs.blob? s digest <;> exact ih _

theorem walkNoting_cons (left : Nat) (path : String) (digest : Digest) (stack : List (String × Digest)) (f : Found) (noted : List Digest) :
    walkNoting s fits left ((path, digest) :: stack) f noted =
      if !isWithin maxDirectory digest then (f.refuse .largeDirectory, noted) else match Inputs.blob? s digest with
      | none => walkNoting s fits left stack (f.miss digest) (noted ++ [digest])
      | some data => match Messages.decodeDirectory data with
        | none => (f.refuse .malformed, noted ++ [digest])
        | some directory =>
          let noted := noted ++ [digest]
          let g := files (Inputs.blob? s) fits path directory.files.toList f
          if g.refused.isSome then (g, noted)
          else if directory.directories.size > left then (g.refuse .tooMany, noted)
          else if (others fits path directory g).refused.isSome then (others fits path directory g, noted)
          else walkNoting s fits (left - directory.directories.size) (inside path directory ++ stack)
            (others fits path directory g) noted := by
  unfold walkNoting
  rw [walk]
  split
  · rfl
  show (match Inputs.blob? s digest with | none => _ | some data => _ : StateM (List Digest) Found) (noted ++ [digest]) = _
  cases Inputs.blob? s digest with
  | none => rfl
  | some data =>
    simp only
    cases Messages.decodeDirectory data with
    | none => rfl
    | some directory =>
      show (fun r : Found × List Digest => (if r.1.refused.isSome = true then _ else _ : StateM (List Digest) Found) r.2)
        (readFiles (m := StateM (List Digest)) (fun d => pure (Inputs.blob? s d)) fits path directory.files.toList f
          (noted ++ [digest])) = _
      rw [files_noted]
      let r := (files (Inputs.blob? s) fits path directory.files.toList f, noted ++ [digest])
      show (if r.1.refused.isSome = true then _ else _ : StateM (List Digest) Found) r.2 = if r.1.refused.isSome = true then r
        else if directory.directories.size > left then (r.1.refuse .tooMany, r.2)
        else if (others fits path directory r.1).refused.isSome = true then (others fits path directory r.1, r.2) else _
      by_cases h1 : r.1.refused.isSome = true
      · rw [ite_eq_left h1, ite_eq_left h1]; rfl
      rw [ite_eq_right h1, ite_eq_right h1]
      by_cases h2 : directory.directories.size > left
      · rw [dite_eq_left h2, ite_eq_left h2]; rfl
      rw [dite_eq_right h2, ite_eq_right h2]
      show (if (others fits path directory r.1).refused.isSome = true then _ else _ : StateM (List Digest) Found) r.2 = _
      by_cases h3 : (others fits path directory r.1).refused.isSome = true
      · rw [ite_eq_left h3, ite_eq_left h3]; rfl
      · rw [ite_eq_right h3, ite_eq_right h3]; rfl

/-- A walk looks up nothing as a directory that is too large for one. -/
theorem walkNoting_noted {left : Nat} {F : List (Nat × String × Digest)} (hF : ∀ x ∈ F, left < x.1) (f : Found) (noted : List Digest) :
    ∀ x ∈ (walkNoting s fits left (F.map (·.2)) f noted).2, x ∈ noted ∨ isWithin maxDirectory x = true := by
  generalize hk : left + F.length = k
  induction k using Nat.strongRecOn generalizing left F f noted with
  | _ k ih =>
    cases F with
    | nil =>
      have : walkNoting s fits left [] f noted = (f, noted) := by unfold walkNoting; rw [walk]; rfl
      intro x hx; rw [List.map_nil, this] at hx; exact .inl hx
    | cons a F =>
      obtain ⟨n, path, digest⟩ := a
      have hn := hF _ List.mem_cons_self
      obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by simp only at hn; omega⟩
      have hF' : ∀ x ∈ F, left < x.1 := fun x hx => hF x (List.mem_cons_of_mem _ hx)
      simp only [List.length_cons] at hk
      intro x
      rw [List.map_cons, walkNoting_cons]
      split
      · exact .inl
      rename_i hl
      have here (h : x ∈ noted ++ [digest]) : x ∈ noted ∨ isWithin maxDirectory x = true := by
        rcases List.mem_append.mp h with h | h
        · exact .inl h
        · rw [List.mem_singleton.mp h]; exact .inr (by simpa using hl)
      cases Inputs.blob? s digest with
      | none => exact fun hx => (ih _ (by omega) hF' _ _ rfl x hx).elim here .inr
      | some data =>
        simp only
        cases Messages.decodeDirectory data with
        | none => exact here
        | some directory =>
          dsimp only
          split
          · exact here
          · split
            · exact here
            · rename_i hk'
              split
              · exact here
              · rw [← deeper_stack n]
                exact fun hx => (ih _ (by simp [deeper, inside]; omega) (deeper_enough hn hF' hk') _ _ rfl x hx).elim here .inr

end

end Execution
