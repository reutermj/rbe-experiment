module

public import spec.claims.Outputs.Model
import all spec.claims.Statuses.Rules

/-! Proof that what is stored of an action's outputs shows what there was. -/

@[expose] public section

namespace Execution

/-! ### Entries by name -/

theorem byName_perm (entries : List (String × π)) : (byName entries).Perm entries := List.mergeSort_perm _ _

theorem byName_sorted (entries : List (String × π)) : (byName entries).Pairwise fun a b => a.1 ≤ b.1 := by
  refine (List.pairwise_mergeSort (le := fun a b : String × π => decide (a.1 ≤ b.1)) (fun a b c h1 h2 => ?_) (fun a b => ?_)
    entries).imp fun h => by simpa using h
  · exact decide_eq_true (Std.le_trans (of_decide_eq_true h1) (of_decide_eq_true h2))
  · simpa using Std.le_total (a := a.1) (b := b.1)

/-! ### Running -/

abbrev M := ExceptT Failure (StateM Stored)

theorem run_bind (x : M α) (f : α → M β) (s : Stored) : runOutputs (x >>= f) s = match runOutputs x s with
    | (.ok a, s) => runOutputs (f a) s
    | (.error e, s) => (.error e, s) := by
  simp only [runOutputs, ExceptT.run_bind, StateT.run_bind]
  show (match (StateT.run (ExceptT.run x) s : Except Failure α × Stored) with | (a, s) => _ : Except Failure β × Stored) = _
  rcases StateT.run (ExceptT.run x) s with ⟨_ | _, _⟩ <;> rfl

@[simp] theorem run_pure (a : α) (s : Stored) : runOutputs (pure a) s = (.ok a, s) := rfl
@[simp] theorem run_throw (e : Failure) (s : Stored) : runOutputs (throw e : M α) s = (.error e, s) := rfl

variable {room : ByteArray → Bool}

theorem run_look (n : Node) (f : Kind Node → M β) (s : Stored) :
    runOutputs (do f (← (Node.disk room).look n)) s = runOutputs (f n.kind) s := rfl

theorem run_entries (l : List (String × Node)) (f : List (String × Node) → M β) (s : Stored) :
    runOutputs (do f (← (Node.disk room).entries (.directory l))) s = runOutputs (f l) s := rfl

/-- Whether a blob is stored. -/
def Stores (room : ByteArray → Bool) (data : ByteArray) : Prop := IsSmall data ∧ room data = true

theorem run_store (path : String) (data : ByteArray) (s : Stored) :
    (Stores room data ∧ runOutputs (store (Node.disk room) path data) s = (.ok (digestOf data), (digestOf data, data) :: s)) ∨
    (¬Stores room data ∧
      ∃ why, runOutputs (store (Node.disk room) path data) s = (.error (refusalFor data, why), s)) := by
  unfold store
  by_cases hs : data.size > MAX_CAS_BLOB_SIZE_BYTES.toUInt64.toNat
  · rw [ite_eq_left hs]
    have large : refusalFor data = Statuses.notStored true := by
      rw [refusalFor, if_neg (fun h : IsSmall data => Nat.not_lt.mpr h hs)]; rfl
    exact .inr ⟨fun h => Nat.not_lt.mpr h.1 hs, _, by rw [large]; rfl⟩
  · rw [ite_eq_right hs]
    have hs : IsSmall data := Nat.not_lt.mp hs
    cases hr : room data with
    | true =>
      refine .inl ⟨⟨hs, hr⟩, ?_⟩
      show (match (if room data then (true, (digestOf data, data) :: s) else (false, s) : Bool × Stored) with
        | (a, s) => runOutputs (if a = true then pure (digestOf data) else throw _ : M Digest) s) = _
      rw [hr]; rfl
    | false =>
      have small : refusalFor data = Statuses.notStored false := by rw [refusalFor, if_pos hs]; rfl
      refine .inr ⟨fun h => by simp [h.2] at hr, s!"no memory for the output '{path}'", ?_⟩
      rw [small]
      show (match (if room data then (true, (digestOf data, data) :: s) else (false, s) : Bool × Stored) with
        | (a, s) => runOutputs (if a = true then pure (digestOf data) else throw _ : M Digest) s) = _
      rw [hr]; rfl

theorem store_small (path : String) (data : ByteArray) (s : Stored) :
    (runOutputs (store (Node.disk room) path data) s).2 = s ∨
      (runOutputs (store (Node.disk room) path data) s).2 = (digestOf data, data) :: s ∧ IsSmall data := by
  rcases run_store (room := room) path data s with ⟨h, h'⟩ | ⟨-, _, h'⟩ <;> rw [h']
  · exact .inr ⟨rfl, h.1⟩
  · exact .inl rfl

theorem run_storeFile (name : String) (data : ByteArray) (executable : Bool) (s : Stored) :
    (Stores room data ∧ runOutputs (storeFile (Node.disk room) name (.file data executable) data.size.toUInt64) s =
      (.ok (digestOf data), (digestOf data, data) :: s)) ∨
    (¬Stores room data ∧ ∃ why,
      runOutputs (storeFile (Node.disk room) name (.file data executable) data.size.toUInt64) s =
        (.error (refusalFor data, why), s)) := by
  unfold storeFile
  split
  · rename_i hs
    have large : ¬IsSmall data := fun h =>
      UInt64.not_lt.mpr (UInt64.le_iff_toNat_le.mpr (Nat.le_trans (by simpa using Nat.mod_le _ _) h)) hs
    have code : refusalFor data = Statuses.notStored true := by rw [refusalFor, if_neg large]; rfl
    exact .inr ⟨fun h => large h.1, _, by rw [code]; rfl⟩
  · exact run_store _ data s

/-! ### Directories -/

theorem Shows.mono {children children' : List ByteArray} {s s' : Stored} (hc : ∀ c ∈ children, c ∈ children')
    (hs : ∀ x ∈ s, x ∈ s') {d : Messages.Directory} {l : List (String × Node)} (h : Shows children s d l) :
    Shows children' s' d l := by
  induction h with
  | empty => exact .empty
  | file _ h h' ih => exact .file ih (hs _ h) h'
  | symlink _ ih => exact .symlink ih
  | directory _ h _ ih ih' => exact .directory ih (hc _ h) ih'

/-- What is known of the children found so far, in a directory with `top`: they are in the order in which they were found, so each after
those in it. -/
structure Children.Ok (top : List (String × Node)) (s : Stored) (c : Children) : Prop where
  seen : ∀ (d : Digest) (b : ByteArray), c.seen[d]? = some b → b ∈ c.all.toList
  shows : ∀ n, ∀ h : n < c.all.toList.length, ∃ child below, c.all.toList[n] = Messages.encodeDirectory child ∧
    IsIn top below ∧ Shows (c.all.toList.take n) s child (byName below)
  known : ∀ b ∈ c.all.toList, ∃ b' ∈ c.all.toList, c.seen[digestOf b]? = some b' ∧ digestOf b' = digestOf b
  once : (∀ a ∈ c.all.toList, ∀ b ∈ c.all.toList, digestOf a = digestOf b → a = b) → c.all.toList.Nodup

theorem Children.Ok.mono {top : List (String × Node)} {s s' : Stored} {c : Children} (h : c.Ok top s)
    (hs : ∀ x ∈ s, x ∈ s') : c.Ok top s' :=
  ⟨h.seen, fun n hn => by
    obtain ⟨child, below, h1, h2, h3⟩ := h.shows n hn
    exact ⟨child, below, h1, h2, h3.mono (fun _ h => h) hs⟩, h.known, h.once⟩

theorem Children.Ok.add {top below : List (String × Node)} {s : Stored} {c : Children} {child : Messages.Directory}
    (h : c.Ok top s) (hb : IsIn top below) (hs : Shows c.all.toList s child (byName below)) (d : Digest)
    (hd : d = digestOf (Messages.encodeDirectory child)) :
    (c.add d (Messages.encodeDirectory child)).Ok top s ∧
      (∀ b ∈ c.all.toList, b ∈ (c.add d (Messages.encodeDirectory child)).all.toList) ∧
      Messages.encodeDirectory child ∈ (c.add d (Messages.encodeDirectory child)).all.toList := by
  unfold Children.add
  split
  · rename_i hc
    exact ⟨h, fun _ h => h, h.seen d _ (by simpa using hc)⟩
  · rename_i hc
    refine ⟨⟨fun d' b hd => ?_, fun n hn => ?_, fun b hb => ?_, fun hsame => ?_⟩, fun b hb => by simp_all, by simp⟩
    · simp only [Std.HashMap.getElem?_insert] at hd
      split at hd
      · cases hd; simp
      · have := h.seen d' b hd; simp_all
    · simp only [Array.toList_push, List.length_append, List.length_singleton] at hn ⊢
      by_cases hl : n < c.all.toList.length
      · obtain ⟨child', below', h1, h2, h3⟩ := h.shows n hl
        exact ⟨child', below', by rw [List.getElem_append_left hl]; exact h1, h2,
          by rw [List.take_append_of_le_length (by omega)]; exact h3⟩
      · obtain rfl : n = c.all.toList.length := by omega
        exact ⟨child, below, by simp, hb, by simpa using hs⟩
    · simp only [Std.HashMap.getElem?_insert, Array.toList_push, List.mem_append, List.mem_singleton] at hb ⊢
      split
      · rename_i he
        exact ⟨_, .inr rfl, rfl, by rw [← hd]; simpa using he⟩
      · rename_i he
        rcases hb with hb | rfl
        · obtain ⟨b', h1, h2, h3⟩ := h.known b hb
          exact ⟨b', .inl h1, h2, h3⟩
        · simp [hd] at he
    · simp only [Array.toList_push] at hsame ⊢
      refine List.nodup_append.mpr ⟨h.once fun a ha b hb => hsame a (List.mem_append_left _ ha) b (List.mem_append_left _ hb),
        by simp, fun a ha b hb => ?_⟩
      simp only [List.mem_singleton] at hb
      rintro rfl
      obtain ⟨b', h1, h2, h3⟩ := h.known a ha
      have := hsame b' (List.mem_append_left _ h1) a (List.mem_append_left _ ha) h3
      rw [this, hb, ← hd] at h2
      simp [h2] at hc

/-- What storing a directory gives, if it does. -/
def Good (top : List (String × Node)) (l : List (String × Node)) (c : Children) (s : Stored)
    (r : Messages.Directory × Children) (s' : Stored) : Prop :=
  r.2.Ok top s' ∧ (∀ b ∈ c.all.toList, b ∈ r.2.all.toList) ∧ (∀ x ∈ s, x ∈ s') ∧ Shows r.2.all.toList s' r.1 l

theorem storeDirectory_good (top : List (String × Node)) (depth : Nat) : ∀ (path : String) (l : List (String × Node)) (c : Children)
    (s s' : Stored) (r : Messages.Directory × Children), IsIn top l → c.Ok top s →
    runOutputs (storeDirectory (Node.disk room) depth path (.directory l) c) s = (.ok r, s') → Good top (byName l) c s r s' := by
  induction depth with
  | zero => intro path l c s s' r _ _ h; simp [storeDirectory] at h
  | succ depth ih =>
    intro path l c s s' r hl hc h
    rw [storeDirectory, run_entries] at h
    have hall : ∀ e ∈ byName l, e ∈ l := fun e he => (byName_perm l).mem_iff.mp he
    suffices H : ∀ (todo done : List (String × Node)) (r₀ : Messages.Directory × Children) (s₀ : Stored),
        (∀ e ∈ todo, e ∈ l) → Good top done c s r₀ s₀ →
        runOutputs (todo.foldlM (addEntry (Node.disk room) path (storeDirectory (Node.disk room) depth)) r₀) s₀ = (.ok r, s') →
        Good top (done ++ todo) c s r s' by
      simpa using H (byName l) [] _ s hall ⟨hc, fun _ h => h, fun _ h => h, .empty⟩ h
    clear h hall
    intro todo
    induction todo with
    | nil => intro done r₀ s₀ _ hg h; cases h; simpa using hg
    | cons e todo ih' =>
      intro done r₀ s₀ hall hg h
      obtain ⟨name, node⟩ := e
      obtain ⟨out, c₀⟩ := r₀
      obtain ⟨g1, g2, g3, g4⟩ := hg
      rw [List.foldlM_cons, run_bind] at h
      rw [show done ++ (name, node) :: todo = done ++ [(name, node)] ++ todo by simp]
      have next (r₁ : Messages.Directory × Children) (s₁ : Stored) (hg : Good top (done ++ [(name, node)]) c s r₁ s₁) :=
        ih' (done ++ [(name, node)]) r₁ s₁ (fun e he => hall e (List.mem_cons_of_mem _ he)) hg
      simp only [addEntry, run_look] at h
      cases node with
      | nothing => simp [Node.kind] at h
      | other => simp [Node.kind] at h
      | symlink target =>
        exact next ({ out with symlinks := out.symlinks.push (name, target) }, c₀) _ ⟨g1, g2, g3, .symlink g4⟩ h
      | file data executable =>
        simp only [Node.kind, run_bind] at h
        rcases run_storeFile (room := room) (inOutput path name) data executable s₀ with ⟨hs, hf⟩ | ⟨-, _, hf⟩
        · rw [hf] at h
          have hsmall := hs.1
          have hs : ∀ x ∈ s₀, x ∈ (digestOf data, data) :: s₀ := fun _ h => List.mem_cons_of_mem _ h
          exact next ({ out with files := out.files.push (name, digestOf data, executable) }, c₀) _
            ⟨g1.mono hs, g2, fun x h => hs x (g3 x h),
            .file (g4.mono (fun _ h => h) hs) List.mem_cons_self hsmall⟩ h
        · rw [hf] at h; cases h
      | directory below =>
        simp only [Node.kind, run_bind] at h
        generalize hf : runOutputs (storeDirectory _ _ _ _ _) s₀ = x at h
        obtain ⟨_ | ⟨child, c₁⟩, s₁⟩ := x
        · cases h
        · have hb : IsIn top below := .deeper hl (hall _ List.mem_cons_self)
          obtain ⟨f1, f2, f3, f4⟩ := ih _ below c₀ s₀ s₁ _ hb g1 hf
          obtain ⟨a1, a2, a3⟩ := f1.add hb f4 (digestOf (Messages.encodeDirectory child)) rfl
          exact next _ _ ⟨a1, fun b h => a2 b (f2 b (g2 b h)), fun x h => f3 x (g3 x h),
            .directory (g4.mono (fun b h => a2 b (f2 b h)) f3) a3 (f4.mono a2 fun _ h => h)⟩ h

/-- What storing a directory gives is its `Tree`. -/
theorem storeDirectory_isTree {depth : Nat} {path : String} {l : List (String × Node)} {s s' : Stored}
    {r : Messages.Directory × Children}
    (h : runOutputs (storeDirectory (Node.disk room) depth path (.directory l) {}) s = (.ok r, s')) :
    (∀ x ∈ s, x ∈ s') ∧ IsTree s' r.1 r.2.all.reverse.toList l := by
  obtain ⟨h1, -, h3, h4⟩ := storeDirectory_good l depth path l {} s s' r .itself
    ⟨fun d b h => by simp at h, fun n h => by simp at h, by simp, by simp⟩ h
  refine ⟨h3, h4.mono (by simp) (fun _ h => h), fun n hn => ?_, fun h => ?_⟩
  rotate_left
  · simp only [Array.toList_reverse, List.mem_reverse] at h ⊢
    exact (List.reverse_perm _).nodup_iff.mpr (h1.once h)
  simp only [Array.toList_reverse, List.length_reverse] at hn
  obtain ⟨child, below, h5, h6, h7⟩ := h1.shows (r.2.all.toList.length - 1 - n) (by omega)
  refine ⟨child, below, by simpa using h5, h6, h7.mono (fun c hc => ?_) (fun _ h => h)⟩
  rw [Array.toList_reverse, List.drop_reverse, List.mem_reverse]
  rwa [show r.2.all.toList.length - (n + 1) = r.2.all.toList.length - 1 - n by omega]

/-! ### All outputs -/

theorem ShowsOutputs.mono {s s' : Stored} (hs : ∀ x ∈ s, x ∈ s') {before o : Messages.Outputs}
    {l : List (String × Node)} (h : ShowsOutputs s before o l) : ShowsOutputs s' before o l := by
  induction h with
  | start => exact .start
  | nothing _ ih => exact .nothing ih
  | file _ h h' ih => exact .file ih (hs _ h) h'
  | symlink _ ih => exact .symlink ih
  | directory _ h h' h'' h''' ih =>
    refine .directory ih ⟨h.1.mono (fun _ h => h) hs, fun n hn => ?_, h.2.2⟩ h' (hs _ h'') h'''
    obtain ⟨child, below, h1, h2, h3⟩ := h.2.1 n hn
    exact ⟨child, below, h1, h2, h3.mono (fun _ h => h) hs⟩

theorem storeOutputs_shows (outputs : List (String × Node)) (before o : Messages.Outputs) (s s' : Stored)
    (h : runOutputs (storeOutputs (Node.disk room) outputs before) s = (.ok o, s')) : ShowsOutputs s' before o outputs := by
  suffices H : ∀ (todo done : List (String × Node)) (o₀ : Messages.Outputs) (s₀ : Stored),
      ShowsOutputs s₀ before o₀ done → runOutputs (storeOutputs (Node.disk room) todo o₀) s₀ = (.ok o, s') →
      ShowsOutputs s' before o (done ++ todo) by
    simpa using H outputs [] before s .start h
  clear h
  intro todo
  induction todo with
  | nil => intro done o₀ s₀ hg h; cases h; simpa using hg
  | cons e todo ih =>
    intro done o₀ s₀ hg h
    obtain ⟨path, node⟩ := e
    rw [storeOutputs, List.foldlM_cons, run_bind] at h
    rw [show done ++ (path, node) :: todo = done ++ [(path, node)] ++ todo by simp]
    have next (o₁ : Messages.Outputs) (s₁ : Stored) (hg : ShowsOutputs s₁ before o₁ (done ++ [(path, node)])) :=
      ih (done ++ [(path, node)]) o₁ s₁ hg
    simp only [run_look] at h
    cases node with
    | nothing => exact next _ _ (.nothing hg) h
    | other => simp [Node.kind] at h
    | symlink target => exact next _ _ (.symlink hg) h
    | file data executable =>
      simp only [Node.kind, run_bind] at h
      rcases run_storeFile (room := room) path data executable s₀ with ⟨hs, hf⟩ | ⟨-, _, hf⟩
      · rw [hf] at h
        exact next _ _ (.file (hg.mono fun _ h => List.mem_cons_of_mem _ h) List.mem_cons_self hs.1) h
      · rw [hf] at h; cases h
    | directory entries =>
      simp only [Node.kind, run_bind] at h
      generalize hf : runOutputs (storeDirectory _ _ _ _ _) s₀ = x at h
      obtain ⟨_ | ⟨root, c⟩, s₁⟩ := x
      · cases h
      · obtain ⟨f1, f2⟩ := storeDirectory_isTree hf
        simp only [run_bind] at h
        rcases run_store (room := room) path (Messages.encodeTree (Messages.encodeDirectory root) c.all.reverse) s₁ with
          ⟨hsmall, hf⟩ | ⟨-, _, hf⟩
        · rw [hf] at h
          have hs : ∀ (t : Digest × ByteArray), ∀ x ∈ s₁, x ∈ t :: s₁ := fun _ _ h => List.mem_cons_of_mem _ h
          refine next _ _ (.directory (hg.mono fun x h => hs _ x (f1 x h))
            ⟨f2.1.mono (fun _ h => h) (hs _), fun n hn => ?_, f2.2.2⟩ rfl List.mem_cons_self hsmall.1) h
          obtain ⟨child, below, h1, h2, h3⟩ := f2.2.1 n hn
          exact ⟨child, below, h1, h2, h3.mono (fun _ h => h) (hs _)⟩
        · rw [hf] at h; cases h

/-! ### What can be stored is -/

/-- A fold that fails does so at some element. -/
theorem foldlM_error {f : β → α → M β} : ∀ (l : List α) (b : β) (s s' : Stored) (e : Failure),
    runOutputs (l.foldlM f b) s = (.error e, s') → ∃ a ∈ l, ∃ b s, ∃ s', runOutputs (f b a) s = (.error e, s')
  | [], b, s, s', e, h => by cases h
  | a :: l, b, s, s', e, h => by
    rw [List.foldlM_cons, run_bind] at h
    generalize hf : runOutputs (f b a) s = x at h
    obtain ⟨e' | b₁, s₁⟩ := x
    · cases h; exact ⟨a, List.mem_cons_self, b, s, _, hf⟩
    · obtain ⟨a, ha, h⟩ := foldlM_error l b₁ s₁ s' e h
      exact ⟨a, List.mem_cons_of_mem _ ha, h⟩

theorem not_ok : RPC_INVALID_ARGUMENT ≠ RPC_OK ∧ RPC_INTERNAL ≠ RPC_OK := by decide

theorem refusalFor_ne (data : ByteArray) : refusalFor data ≠ RPC_OK := by
  unfold refusalFor; split <;> decide

theorem storeDirectory_error (top : List (String × Node)) (depth : Nat) : ∀ (path : String) (l : List (String × Node))
    (c : Children) (s s' : Stored) (e : Failure), IsIn top l →
    runOutputs (storeDirectory (Node.disk room) depth path (.directory l) c) s = (.error e, s') → e.1 ≠ RPC_OK ∧
      (¬CanBeOutput depth (.directory l) ∨
        ∃ below name data executable, IsIn top below ∧ (name, .file data executable) ∈ below ∧ ¬Stores room data ∧
          e.1 = refusalFor data) := by
  induction depth with
  | zero => intro path l c s s' e _ h; cases h; exact ⟨not_ok.1, .inl fun h => by cases h⟩
  | succ depth ih =>
    intro path l c s s' e hl h
    rw [storeDirectory, run_entries] at h
    obtain ⟨⟨name, node⟩, ha, ⟨out, c₀⟩, s₀, s₁, h⟩ := foldlM_error _ _ _ _ _ h
    have ha : (name, node) ∈ l := (byName_perm l).mem_iff.mp ha
    have inside (hn : ¬CanBeOutput depth node) : ¬CanBeOutput (depth + 1) (.directory l) := fun h => by
      cases h with | directory h => exact hn (h _ ha)
    simp only [addEntry, run_look] at h
    cases node with
    | nothing => cases h; exact ⟨not_ok.2, .inl (inside fun h => by cases h)⟩
    | other => cases h; exact ⟨not_ok.1, .inl (inside fun h => by cases h)⟩
    | symlink target => cases h
    | file data executable =>
      simp only [Node.kind, run_bind] at h
      rcases run_storeFile (room := room) (inOutput path name) data executable s₀ with ⟨-, hf⟩ | ⟨hs, _, hf⟩
      · rw [hf] at h; cases h
      · rw [hf] at h; cases h; exact ⟨refusalFor_ne data, .inr ⟨l, name, data, executable, hl, ha, hs, rfl⟩⟩
    | directory below =>
      simp only [Node.kind, run_bind] at h
      generalize hf : runOutputs (storeDirectory _ _ _ _ _) s₀ = x at h
      obtain ⟨e' | r, s₂⟩ := x
      · cases h
        obtain ⟨h1, h2⟩ := ih _ below c₀ s₀ _ _ (.deeper hl ha) hf
        exact ⟨h1, h2.imp inside id⟩
      · cases h

theorem storeOutputs_error (outputs : List (String × Node)) (before : Messages.Outputs) (s s' : Stored) (e : Failure)
    (h : runOutputs (storeOutputs (Node.disk room) outputs before) s = (.error e, s')) : e.1 ≠ RPC_OK ∧
      ∃ output ∈ outputs, output.2 ≠ .nothing ∧ (¬CanBeOutput maxDepth output.2 ∨
        ∃ data, IsBlobOf data output.2 ∧ (IsSmall data → room data = false) ∧ e.1 = refusalFor data) := by
  have refused {data : ByteArray} (h : ¬Stores room data) (hs : IsSmall data) : room data = false := by
    cases hr : room data with
    | false => rfl
    | true => exact absurd ⟨hs, hr⟩ h
  obtain ⟨⟨path, node⟩, ha, out, s₀, s₁, h⟩ := foldlM_error _ _ _ _ _ h
  simp only [run_look] at h
  suffices H : e.1 ≠ RPC_OK ∧ node ≠ .nothing ∧ (¬CanBeOutput maxDepth node ∨
      ∃ data, IsBlobOf data node ∧ (IsSmall data → room data = false) ∧ e.1 = refusalFor data) from ⟨H.1, _, ha, H.2⟩
  cases node with
  | nothing => cases h
  | other => cases h; exact ⟨not_ok.1, by simp, .inl fun h => by cases h⟩
  | symlink target => cases h
  | file data executable =>
    simp only [Node.kind, run_bind] at h
    rcases run_storeFile (room := room) path data executable s₀ with ⟨-, hf⟩ | ⟨hs, _, hf⟩
    · rw [hf] at h; cases h
    · rw [hf] at h; cases h; exact ⟨refusalFor_ne data, by simp, .inr ⟨data, rfl, refused hs, rfl⟩⟩
  | directory entries =>
    simp only [Node.kind, run_bind] at h
    generalize hf : runOutputs (storeDirectory _ _ _ _ _) s₀ = x at h
    obtain ⟨e' | ⟨root, c⟩, s₂⟩ := x
    · cases h
      obtain ⟨h1, h2⟩ := storeDirectory_error entries maxDepth path entries {} s₀ _ _ .itself hf
      exact ⟨h1, by simp, h2.imp id fun ⟨below, name, data, executable, h3, h4, h5, h6⟩ =>
        ⟨data, .inl ⟨below, name, executable, h3, h4⟩, refused h5, h6⟩⟩
    · simp only [run_bind] at h
      rcases run_store (room := room) path (Messages.encodeTree (Messages.encodeDirectory root) c.all.reverse) s₂ with
        ⟨-, hs⟩ | ⟨hs, _, hs'⟩
      · rw [hs] at h; cases h
      · rw [hs'] at h; cases h
        exact ⟨refusalFor_ne _, by simp, .inr ⟨_, .inr ⟨_, root, c.all.reverse, (storeDirectory_isTree hf).2, rfl⟩, refused hs, rfl⟩⟩

end Execution
