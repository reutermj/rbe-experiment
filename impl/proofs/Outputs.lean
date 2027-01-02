module

public import spec.claims.Outputs
import all spec.claims.Outputs
import all spec.claims.Statuses.Rules

/-! Proof that what is stored of an action's outputs shows what there was. -/

@[expose] public section

open Outputs

namespace Execution

/-- The digest that the server stores a blob under is the one that the claims name. -/
@[simp] theorem digest_of_eq : digest_of = digestOf := by rfl

/-! ### Entries by name -/

theorem byName_perm (entries : List (String × π)) : (byName entries).Perm entries := List.mergeSort_perm _ _

/-! ### Running -/

abbrev M := ExceptT Failure (StateM Stored)

/-- `Outputs.run`, where something is stored already. -/
def runFrom (x : M α) (s : Stored) : Except Failure α × Stored := StateT.run (ExceptT.run x) s

theorem run_bind (x : M α) (f : α → M β) (s : Stored) : runFrom (x >>= f) s = match runFrom x s with
    | (.ok a, s) => runFrom (f a) s
    | (.error e, s) => (.error e, s) := by
  simp only [runFrom, ExceptT.run_bind, StateT.run_bind]
  show (match (StateT.run (ExceptT.run x) s : Except Failure α × Stored) with | (a, s) => _ : Except Failure β × Stored) = _
  rcases StateT.run (ExceptT.run x) s with ⟨_ | _, _⟩ <;> rfl

@[simp] theorem run_pure (a : α) (s : Stored) : runFrom (pure a) s = (.ok a, s) := rfl
@[simp] theorem run_throw (e : Failure) (s : Stored) : runFrom (throw e : M α) s = (.error e, s) := rfl

/-- What there is at a place, as the server looks at it. -/
def kind : Node → Kind Node
  | .nothing => .nothing
  | .file data executable => .file data.size.toUInt64 executable
  | .symlink target => .symlink target
  | .directory _ => .directory
  | .other => .other

variable {room : ByteArray → Bool}

theorem run_look (n : Node) (f : Kind Node → M β) (s : Stored) :
    runFrom (do f (← (disk room).look n)) s = runFrom (f (kind n)) s := by
  cases n <;> rfl

theorem run_entries (l : List (String × Node)) (f : List (String × Node) → M β) (s : Stored) :
    runFrom (do f (← (disk room).entries (.directory l))) s = runFrom (f l) s := by rfl

/-- Whether a blob is stored, and with which status it is refused if it is not. -/
def Stores (room : ByteArray → Bool) (data : ByteArray) : Prop := is_small data = true ∧ room data = true
def refusalFor (data : ByteArray) : rpc_code := if is_small data then RPC_RESOURCE_EXHAUSTED else RPC_INVALID_ARGUMENT

theorem refusalFor_ne (data : ByteArray) : refusalFor data ≠ RPC_OK := by
  unfold refusalFor; split <;> decide

theorem run_store (path : String) (data : ByteArray) (s : Stored) :
    (Stores room data ∧ runFrom (store (disk room) path data) s = (.ok (digestOf data), (digestOf data, data) :: s)) ∨
    (¬Stores room data ∧ ∃ why, runFrom (store (disk room) path data) s = (.error (refusalFor data, why), s)) := by
  unfold store
  by_cases hs : data.size > MAX_CAS_BLOB_SIZE_BYTES.toUInt64.toNat
  · rw [ite_eq_left hs]
    have small : is_small data = false := decide_eq_false (Nat.not_le.mpr hs)
    have large : refusalFor data = Statuses.notStored true := by rw [refusalFor, small]; rfl
    exact .inr ⟨fun h => by simp [h.1] at small, _, by rw [large]; rfl⟩
  · rw [ite_eq_right hs]
    have hs : is_small data = true := decide_eq_true (Nat.not_lt.mp hs)
    cases hr : room data with
    | true =>
      refine .inl ⟨⟨hs, hr⟩, ?_⟩
      show (match (if room data then (true, (digestOf data, data) :: s) else (false, s) : Bool × Stored) with
        | (a, s) => runFrom (if a = true then pure (digestOf data) else throw _ : M Digest) s) = _
      rw [hr]; rfl
    | false =>
      have small : refusalFor data = Statuses.notStored false := by rw [refusalFor, if_pos hs]; rfl
      refine .inr ⟨fun h => by simp [h.2] at hr, s!"no memory for the output '{path}'", ?_⟩
      rw [small]
      show (match (if room data then (true, (digestOf data, data) :: s) else (false, s) : Bool × Stored) with
        | (a, s) => runFrom (if a = true then pure (digestOf data) else throw _ : M Digest) s) = _
      rw [hr]; rfl

theorem run_storeFile (name : String) (data : ByteArray) (executable : Bool) (s : Stored) :
    (Stores room data ∧ runFrom (storeFile (disk room) name (.file data executable) data.size.toUInt64) s =
      (.ok (digestOf data), (digestOf data, data) :: s)) ∨
    (¬Stores room data ∧ ∃ why,
      runFrom (storeFile (disk room) name (.file data executable) data.size.toUInt64) s = (.error (refusalFor data, why), s)) := by
  unfold storeFile
  split
  · rename_i hs
    have large : is_small data = false := decide_eq_false fun h =>
      UInt64.not_lt.mpr (UInt64.le_iff_toNat_le.mpr (Nat.le_trans (by simpa using Nat.mod_le _ _) h)) hs
    have code : refusalFor data = Statuses.notStored true := by rw [refusalFor, large]; rfl
    exact .inr ⟨fun h => by simp [h.1] at large, _, by rw [code]; rfl⟩
  · exact run_store _ data s

/-- A fold that fails does so at some element, and one that does not does so at none. -/
theorem foldlM_error {f : β → α → M β} : ∀ (l : List α) (b : β) (s s' : Stored) (e : Failure),
    runFrom (l.foldlM f b) s = (.error e, s') → ∃ a ∈ l, ∃ b s, ∃ s', runFrom (f b a) s = (.error e, s')
  | [], b, s, s', e, h => by cases h
  | a :: l, b, s, s', e, h => by
    rw [List.foldlM_cons, run_bind] at h
    generalize hf : runFrom (f b a) s = x at h
    obtain ⟨e' | b₁, s₁⟩ := x
    · cases h; exact ⟨a, List.mem_cons_self, b, s, _, hf⟩
    · obtain ⟨a, ha, h⟩ := foldlM_error l b₁ s₁ s' e h
      exact ⟨a, List.mem_cons_of_mem _ ha, h⟩

/-- What holds at the start of a fold, and is kept by each step for one more element, holds of all of them in the end. -/
theorem foldlM_ok {f : β → α → M β} {P : List α → β → Stored → Prop} {all : List α}
    (step : ∀ done a b s b' s', a ∈ all → P done b s → runFrom (f b a) s = (.ok b', s') → P (done ++ [a]) b' s')
    {b b' : β} {s s' : Stored} (h0 : P [] b s) (h : runFrom (all.foldlM f b) s = (.ok b', s')) : P all b' s' := by
  suffices H : ∀ (todo done : List α) (b : β) (s : Stored), (∀ a ∈ todo, a ∈ all) → P done b s →
      runFrom (todo.foldlM f b) s = (.ok b', s') → P (done ++ todo) b' s' from H all [] b s (fun _ h => h) h0 h
  intro todo
  induction todo with
  | nil => intro done b s _ hp h; cases h; simpa using hp
  | cons a todo ih =>
    intro done b s hall hp h
    rw [List.foldlM_cons, run_bind] at h
    generalize hf : runFrom (f b a) s = x at h
    obtain ⟨e' | b₁, s₁⟩ := x
    · cases h
    · have := ih (done ++ [a]) b₁ s₁ (fun a h => hall a (List.mem_cons_of_mem _ h))
        (step done a b s b₁ s₁ (hall a List.mem_cons_self) hp hf) h
      simpa using this

/-! ### What is below a directory -/

theorem mem_below {l x : List (String × Node)} :
    x ∈ directories_below l ↔ ∃ name below, (name, .directory below) ∈ l ∧ (x = below ∨ x ∈ directories_below below) := by
  induction l using directories_below.induct with
  | case1 => simp [directories_below]
  | case2 name entries others _ ih =>
    rw [directories_below]
    simp only [List.cons_append, List.mem_cons, List.mem_append, ih, Prod.mk.injEq, Node.directory.injEq]
    constructor
    · rintro (h | h | ⟨n, b, h, h'⟩)
      · exact ⟨name, entries, .inl ⟨rfl, rfl⟩, .inl h⟩
      · exact ⟨name, entries, .inl ⟨rfl, rfl⟩, .inr h⟩
      · exact ⟨n, b, .inr h, h'⟩
    · rintro ⟨n, b, ⟨rfl, rfl⟩ | h, h'⟩
      · exact h'.elim .inl fun h => .inr (.inl h)
      · exact .inr (.inr ⟨n, b, h, h'⟩)
  | case3 e others hne ih =>
    rw [directories_below, ih]
    · constructor
      · rintro ⟨n, b, h, h'⟩; exact ⟨n, b, List.mem_cons_of_mem _ h, h'⟩
      · rintro ⟨n, b, h, h'⟩
        rcases List.mem_cons.mp h with h | h
        · exact absurd h.symm (hne n b)
        · exact ⟨n, b, h, h'⟩
    · exact hne

theorem below_trans {l x y : List (String × Node)} (h : x ∈ directories_below l) (h' : y ∈ directories_below x) :
    y ∈ directories_below l := by
  induction l using directories_below.induct with
  | case1 => simp [directories_below] at h
  | case2 name entries others ih1 ih2 =>
    rw [directories_below] at h ⊢
    simp only [List.cons_append, List.mem_cons, List.mem_append] at h ⊢
    rcases h with rfl | h | h
    · exact .inr (.inl h')
    · exact .inr (.inl (ih1 h))
    · exact .inr (.inr (ih2 h))
  | case3 e others hne ih =>
    rw [directories_below] at h ⊢
    · exact ih h
    · exact hne
    · exact hne

theorem nesting_le {l : List (String × Node)} {k : Nat} :
    nesting l ≤ k ↔ ∀ name below, (name, .directory below) ∈ l → nesting below + 1 ≤ k := by
  induction l using nesting.induct with
  | case1 => simp [nesting]
  | case2 name entries others _ ih =>
    rw [nesting, Nat.max_le, ih]
    simp only [List.mem_cons, Prod.mk.injEq, Node.directory.injEq]
    exact ⟨fun ⟨h1, h2⟩ n b h => h.elim (fun h => h.2 ▸ h1) (h2 n b), fun h => ⟨h _ _ (.inl ⟨rfl, rfl⟩), fun n b h' => h n b (.inr h')⟩⟩
  | case3 e others hne ih =>
    rw [nesting, ih]
    · refine ⟨fun h n b h' => ?_, fun h n b h' => h n b (List.mem_cons_of_mem _ h')⟩
      rcases List.mem_cons.mp h' with h' | h'
      · exact absurd h'.symm (hne n b)
      · exact h n b h'
    · exact hne

/-! ### Messages -/

/-- What a message names, in the order given. -/
def naming (l : List (String × Shown)) : Messages.Directory where
  files := (l.filterMap fun | (name, .file digest executable) => some (name, digest, executable) | _ => none).toArray
  symlinks := (l.filterMap fun | (name, .symlink target) => some (name, target) | _ => none).toArray
  directories := (l.filterMap fun | (name, .directory digest) => some (name, digest) | _ => none).toArray

def showing (l : List (String × Node)) : List (String × Shown) := l.map fun (name, node) => (name, shown node)

theorem all_shown_eq (l : List (String × Node)) : all_shown l = showing l := by
  induction l with
  | nil => rw [all_shown]; rfl
  | cons a l ih => obtain ⟨name, node⟩ := a; rw [all_shown, ih]; rfl

theorem shown_directory (entries : List (String × Node)) :
    shown (.directory entries) = .directory (digestOf (message_of entries)) := by
  rw [shown]; rfl

theorem message_of_eq (l : List (String × Node)) : message_of l = Messages.encodeDirectory (naming (showing (byName l))) := by
  have sorted : showing (byName l) = (showing l).mergeSort fun a b => a.1 ≤ b.1 :=
    List.map_mergeSort (fun _ _ _ _ => rfl)
  rw [sorted, message_of, all_shown_eq]
  rfl

theorem naming_file (l : List (String × Shown)) (name : String) (digest : Digest) (executable : Bool) :
    naming (l ++ [(name, .file digest executable)]) =
      { naming l with files := (naming l).files.push (name, digest, executable) } := by
  simp [naming]
theorem naming_symlink (l : List (String × Shown)) (name target : String) :
    naming (l ++ [(name, .symlink target)]) = { naming l with symlinks := (naming l).symlinks.push (name, target) } := by
  simp [naming]
theorem naming_directory (l : List (String × Shown)) (name : String) (digest : Digest) :
    naming (l ++ [(name, .directory digest)]) =
      { naming l with directories := (naming l).directories.push (name, digest) } := by
  simp [naming]

/-! ### Directories -/

/-- What is known of the children found so far, in a directory with `top`: they are in the order in which they were found, so each after
those in it. -/
structure Children.Ok (top : List (String × Node)) (c : Children) : Prop where
  seen : ∀ (d : Digest) (b : ByteArray), c.seen[d]? = some b → b ∈ c.all.toList
  shows : ∀ n, ∀ h : n < c.all.toList.length, ∃ below ∈ directories_below top, c.all.toList[n] = message_of below ∧
    ∀ inner ∈ directories_below below, message_of inner ∈ c.all.toList.take n
  known : ∀ b ∈ c.all.toList, ∃ b' ∈ c.all.toList, c.seen[digestOf b]? = some b' ∧ digestOf b' = digestOf b
  once : (∀ a ∈ c.all.toList, ∀ b ∈ c.all.toList, digestOf a = digestOf b → a = b) → c.all.toList.Nodup

theorem Children.Ok.add {top below : List (String × Node)} {c : Children} (h : c.Ok top) (hb : below ∈ directories_below top)
    (hs : ∀ inner ∈ directories_below below, message_of inner ∈ c.all.toList) :
    (c.add (digestOf (message_of below)) (message_of below)).Ok top ∧
      (∀ b ∈ c.all.toList, b ∈ (c.add (digestOf (message_of below)) (message_of below)).all.toList) ∧
      message_of below ∈ (c.add (digestOf (message_of below)) (message_of below)).all.toList := by
  unfold Children.add
  split
  · rename_i hc
    exact ⟨h, fun _ h => h, h.seen _ _ (by simpa using hc)⟩
  · rename_i hc
    refine ⟨⟨fun d' b hd => ?_, fun n hn => ?_, fun b hb => ?_, fun hsame => ?_⟩, fun b hb => by simp_all, by simp⟩
    · simp only [Std.HashMap.getElem?_insert] at hd
      split at hd
      · cases hd; simp
      · have := h.seen d' b hd; simp_all
    · simp only [Array.toList_push, List.length_append, List.length_singleton] at hn ⊢
      by_cases hl : n < c.all.toList.length
      · obtain ⟨below', h1, h2, h3⟩ := h.shows n hl
        exact ⟨below', h1, by rw [List.getElem_append_left hl]; exact h2,
          by rw [List.take_append_of_le_length (by omega)]; exact h3⟩
      · obtain rfl : n = c.all.toList.length := by omega
        exact ⟨below, hb, by simp, by simpa using hs⟩
    · simp only [Std.HashMap.getElem?_insert, Array.toList_push, List.mem_append, List.mem_singleton] at hb ⊢
      split
      · rename_i he
        exact ⟨_, .inr rfl, rfl, by simpa using he⟩
      · rename_i he
        rcases hb with hb | rfl
        · obtain ⟨b', h1, h2, h3⟩ := h.known b hb
          exact ⟨b', .inl h1, h2, h3⟩
        · simp at he
    · simp only [Array.toList_push] at hsame ⊢
      refine List.nodup_append.mpr ⟨h.once fun a ha b hb => hsame a (List.mem_append_left _ ha) b (List.mem_append_left _ hb),
        by simp, fun a ha b hb => ?_⟩
      simp only [List.mem_singleton] at hb
      rintro rfl
      obtain ⟨b', h1, h2, h3⟩ := h.known a ha
      have := hsame b' (List.mem_append_left _ h1) a (List.mem_append_left _ ha) h3
      rw [this, hb] at h2
      simp [h2] at hc

/-- That a directory can be an output with no more than `depth` in one another, that the files in it and below are stored, and that there is
a child for each directory below. -/
structure Whole (children : List ByteArray) (s : Stored) (depth : Nat) (l : List (String × Node)) : Prop where
  shallow : nesting l + 1 ≤ depth
  good : ∀ x ∈ l :: directories_below l, ∀ e ∈ x, e.2 ≠ .other ∧ e.2 ≠ .nothing
  files : ∀ x ∈ l :: directories_below l, ∀ name data executable, (name, .file data executable) ∈ x → (digestOf data, data) ∈ s
  below : ∀ x ∈ directories_below l, message_of x ∈ children

theorem Whole.mono {children children' : List ByteArray} {s s' : Stored} {depth : Nat} {l : List (String × Node)}
    (h : Whole children s depth l) (hc : ∀ b ∈ children, b ∈ children') (hs : ∀ x ∈ s, x ∈ s') : Whole children' s' depth l :=
  ⟨h.shallow, h.good, fun x hx n d e h' => hs _ (h.files x hx n d e h'), fun x hx => hc _ (h.below x hx)⟩

/-- The same for one thing in a directory. -/
def Entry (children : List ByteArray) (s : Stored) (depth : Nat) : Node → Prop
  | .file data _ => (digestOf data, data) ∈ s
  | .symlink _ => True
  | .directory below => Whole children s depth below ∧ message_of below ∈ children
  | .nothing | .other => False

theorem Entry.mono {children children' : List ByteArray} {s s' : Stored} {depth : Nat} {node : Node}
    (h : Entry children s depth node) (hc : ∀ b ∈ children, b ∈ children') (hs : ∀ x ∈ s, x ∈ s') : Entry children' s' depth node := by
  cases node with
  | file => exact hs _ h
  | symlink => trivial
  | directory => exact ⟨h.1.mono hc hs, hc _ h.2⟩
  | nothing => exact h
  | other => exact h

theorem whole_of_entries {children : List ByteArray} {s : Stored} {depth : Nat} {l : List (String × Node)}
    (h : ∀ e ∈ l, Entry children s depth e.2) : Whole children s (depth + 1) l := by
  refine ⟨Nat.succ_le_succ (nesting_le.mpr fun name below hb => (h _ hb).1.shallow), fun x hx e he => ?_, fun x hx n d e he => ?_,
    fun x hx => ?_⟩
  · rcases List.mem_cons.mp hx with rfl | hx
    · have := h e he
      refine ⟨fun h' => ?_, fun h' => ?_⟩ <;> rw [h'] at this <;> exact this
    · obtain ⟨name, below, hb, hx⟩ := mem_below.mp hx
      exact (h _ hb).1.good x (by simpa using hx) e he
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact h _ he
    · obtain ⟨name, below, hb, hx⟩ := mem_below.mp hx
      exact (h _ hb).1.files x (by simpa using hx) n d e he
  · obtain ⟨name, below, hb, rfl | hx⟩ := mem_below.mp hx
    · exact (h _ hb).2
    · exact (h _ hb).1.below x hx

/-- What storing a directory gives, if it does. -/
structure Good (top l : List (String × Node)) (depth : Nat) (c : Children) (s : Stored) (r : Messages.Directory × Children)
    (s' : Stored) : Prop where
  ok : r.2.Ok top
  children : ∀ b ∈ c.all.toList, b ∈ r.2.all.toList
  stored : ∀ x ∈ s, x ∈ s'
  message : Messages.encodeDirectory r.1 = message_of l
  whole : Whole r.2.all.toList s' depth l

theorem storeDirectory_good (top : List (String × Node)) (depth : Nat) : ∀ (path : String) (l : List (String × Node)) (c : Children)
    (s s' : Stored) (r : Messages.Directory × Children), (∀ x ∈ directories_below l, x ∈ directories_below top) → c.Ok top →
    runFrom (storeDirectory (disk room) depth path (.directory l) c) s = (.ok r, s') → Good top l depth c s r s' := by
  induction depth with
  | zero => intro path l c s s' r _ _ h; simp [storeDirectory] at h
  | succ depth ih =>
    intro path l c s s' r hl hc h
    rw [storeDirectory, run_entries] at h
    have hall : ∀ e ∈ byName l, e ∈ l := fun e he => (byName_perm l).mem_iff.mp he
    let P (done : List (String × Node)) (r : Messages.Directory × Children) (s' : Stored) : Prop :=
      r.2.Ok top ∧ (∀ b ∈ c.all.toList, b ∈ r.2.all.toList) ∧
        (∀ x ∈ s, x ∈ s') ∧ r.1 = naming (showing done) ∧ ∀ e ∈ done, Entry r.2.all.toList s' depth e.2
    suffices step : ∀ done a r s₀ r' s₁, a ∈ byName l → P done r s₀ →
        runFrom (addEntry (disk room) path (storeDirectory (disk room) depth) r a) s₀ = (.ok r', s₁) → P (done ++ [a]) r' s₁ by
      obtain ⟨g1, g2, g3, g4, g5⟩ := foldlM_ok step ⟨hc, fun _ h => h, fun _ h => h, rfl, by simp⟩ h
      exact ⟨g1, g2, g3, by rw [g4, message_of_eq], whole_of_entries fun e he => g5 e ((byName_perm l).mem_iff.mpr he)⟩
    rintro done ⟨name, node⟩ ⟨out, c₀⟩ s₀ ⟨out', c₁⟩ s₁ he ⟨g1, g2, g3, g4, g5⟩ h
    have he := hall _ he
    simp only at g1 g2 g4 g5
    have shows : showing (done ++ [(name, node)]) = showing done ++ [(name, shown node)] := by simp [showing]
    simp only [addEntry, run_look] at h
    simp only [P, shows]
    have each {c₁ : Children} {s₁ : Stored} (hc : ∀ b ∈ c₀.all.toList, b ∈ c₁.all.toList) (hs : ∀ x ∈ s₀, x ∈ s₁)
        (hn : Entry c₁.all.toList s₁ depth node) : ∀ e ∈ done ++ [(name, node)], Entry c₁.all.toList s₁ depth e.2 := by
      intro e he
      rcases List.mem_append.mp he with he | he
      · exact (g5 e he).mono hc hs
      · cases List.mem_singleton.mp he; exact hn
    cases node with
    | nothing => simp [kind] at h
    | other => simp [kind] at h
    | symlink target =>
      cases h
      exact ⟨g1, g2, g3, by rw [shown, naming_symlink, ← g4], each (fun _ h => h) (fun _ h => h) trivial⟩
    | file data executable =>
      simp only [kind, run_bind] at h
      rcases run_storeFile (room := room) (inOutput path name) data executable s₀ with ⟨-, hf⟩ | ⟨-, _, hf⟩
      · rw [hf] at h
        cases h
        have hs : ∀ x ∈ s₀, x ∈ (digestOf data, data) :: s₀ := fun _ h => List.mem_cons_of_mem _ h
        exact ⟨g1, g2, fun x h => hs x (g3 x h), by rw [shown, naming_file, ← g4, digest_of_eq], each (fun _ h => h) hs List.mem_cons_self⟩
      · rw [hf] at h; cases h
    | directory below =>
      simp only [kind, run_bind] at h
      generalize hf : runFrom (storeDirectory _ _ _ _ _) s₀ = x at h
      obtain ⟨_ | ⟨child, c₂⟩, s₂⟩ := x
      · cases h
      · have hb : below ∈ directories_below top := hl _ (mem_below.mpr ⟨name, below, he, .inl rfl⟩)
        have f := ih _ below c₀ s₀ s₂ _ (fun x hx => below_trans hb hx) g1 hf
        cases h
        obtain ⟨a1, a2, a3⟩ := f.ok.add hb f.whole.below
        have f4 : Messages.encodeDirectory child = message_of below := f.message
        simp only [f4]
        exact ⟨a1, fun b h => a2 b (f.children b (g2 b h)), fun x h => f.stored x (g3 x h),
          by rw [shown_directory, naming_directory, ← g4],
          each (fun b h => a2 b (f.children b h)) f.stored ⟨f.whole.mono a2 fun _ h => h, a3⟩⟩

theorem children_start (top : List (String × Node)) : ({} : Children).Ok top :=
  ⟨fun d b h => by simp at h, fun n h => by simp at h, by simp, by simp⟩

/-! ### The same with room for everything -/

/-- If `x` gives something, `y` gives the same, whatever is stored when it begins. -/
def Follows (x y : M α) : Prop := ∀ s a s', runFrom x s = (.ok a, s') → ∀ t, ∃ t', runFrom y t = (.ok a, t')

theorem Follows.pure (a : α) : Follows (pure a) (pure a) := fun s b s' h t => by cases h; exact ⟨t, rfl⟩
theorem Follows.throw (e : Failure) (y : M α) : Follows (throw e) y := fun s b s' h t => by cases h

theorem Follows.bind {x y : M α} {f g : α → M β} (h : Follows x y) (h' : ∀ a, Follows (f a) (g a)) : Follows (x >>= f) (y >>= g) := by
  intro s b s' hr t
  rw [run_bind] at hr
  generalize hx : runFrom x s = r at hr
  obtain ⟨_ | a, s₁⟩ := r
  · cases hr
  · obtain ⟨t₁, h1⟩ := h s a s₁ hx t
    obtain ⟨t₂, h2⟩ := h' a s₁ b s' hr t₁
    exact ⟨t₂, by rw [run_bind, h1]; exact h2⟩

theorem Follows.foldlM {f g : β → α → M β} (h : ∀ b a, Follows (f b a) (g b a)) :
    ∀ (l : List α) (b : β), Follows (l.foldlM f b) (l.foldlM g b)
  | [], b => .pure b
  | a :: l, b => by rw [List.foldlM_cons, List.foldlM_cons]; exact .bind (h b a) fun b => Follows.foldlM h l b

theorem storeFile_follows (path path' : String) (data : ByteArray) (executable : Bool) :
    Follows (storeFile (disk room) path (.file data executable) data.size.toUInt64)
      (storeFile (disk fun _ => true) path' (.file data executable) data.size.toUInt64) := by
  intro s a s' h t
  rcases run_storeFile (room := room) path data executable s with ⟨hs, hf⟩ | ⟨-, _, hf⟩ <;> rw [hf] at h <;> cases h
  rcases run_storeFile (room := fun _ => true) path' data executable t with ⟨-, hf⟩ | ⟨hn, -⟩
  · exact ⟨_, hf⟩
  · exact absurd ⟨hs.1, rfl⟩ hn

theorem storeDirectory_follows (depth : Nat) : ∀ (path path' : String) (l : List (String × Node)) (c : Children),
    Follows (storeDirectory (disk room) depth path (.directory l) c)
      (storeDirectory (disk fun _ => true) depth path' (.directory l) c) := by
  induction depth with
  | zero => intro path path' l c; exact .throw _ _
  | succ depth ih =>
    intro path path' l c
    have step : ∀ r e, Follows (addEntry (disk room) path (storeDirectory (disk room) depth) r e)
        (addEntry (disk fun _ => true) path' (storeDirectory (disk fun _ => true) depth) r e) := by
      rintro ⟨out, c⟩ ⟨name, node⟩ s a s' h t
      simp only [addEntry, run_look] at h ⊢
      cases node with
      | nothing => cases h
      | other => cases h
      | symlink target => cases h; exact ⟨t, rfl⟩
      | file data executable => exact Follows.bind (storeFile_follows _ _ data executable) (fun _ => .pure _) s a s' h t
      | directory below => exact Follows.bind (ih _ _ below c) (fun _ => .pure _) s a s' h t
    intro s a s' h t
    rw [storeDirectory, run_entries] at h ⊢
    exact Follows.foldlM step _ _ s a s' h t

/-- What storing a directory gives is its `Tree`. -/
theorem storeDirectory_tree {path : String} {l : List (String × Node)} {s s' : Stored} {root : Messages.Directory} {children : Children}
    (h : runFrom (storeDirectory (disk room) maxDepth path (.directory l) {}) s = (.ok (root, children), s')) :
    tree_made_of l = some (.of root children) := by
  obtain ⟨t, ht⟩ := storeDirectory_follows maxDepth path "" l {} s _ s' h []
  simp only [tree_made_of]
  rw [show Outputs.run _ = _ from ht]

/-- What the `Tree` of a directory is. -/
theorem tree_good {l : List (String × Node)} {tree : Tree} (h : tree_made_of l = some tree) :
    ∃ root children s, tree = .of root children ∧ Good l l maxDepth {} [] (root, children) s := by
  simp only [tree_made_of] at h
  generalize hr : Outputs.run _ = r at h
  obtain ⟨_ | ⟨root, children⟩, s⟩ := r
  · cases h
  · cases h
    exact ⟨root, children, s, rfl, storeDirectory_good l maxDepth "" l {} [] s _ (fun _ h => h) (children_start l) hr⟩

/-! ### All outputs -/

/-- What is known after the first paths. -/
structure NamesAll (c : storing_call) (o : Messages.Outputs) (s : Stored) : Prop where
  files : o.files.toList = c.before.files.toList ++ files_left c
  symlinks : o.symlinks.toList = c.before.symlinks.toList ++ symlinks_left c
  directories : o.directories.toList.map (fun (path, digest) => (path, some digest)) =
    c.before.directories.toList.map (fun (path, digest) => (path, some digest)) ++ directories_left c
  rest : o.exitCode = c.before.exitCode ∧ o.stdout = c.before.stdout ∧ o.stderr = c.before.stderr
  each : ∀ e ∈ c.left, match e.2 with
    | .nothing | .symlink _ => True
    | .file data _ => (digestOf data, data) ∈ s
    | .directory below => Whole ((tree_made_of below).elim [] (·.children.toList)) s maxDepth below ∧
      ∃ tree, tree_made_of below = some tree ∧ (digestOf tree.encode, tree.encode) ∈ s
    | .other => False

theorem storeOutputs_named (c : storing_call) {o : Messages.Outputs} {s' : Stored}
    (h : runFrom (storeOutputs (disk c.room) c.left c.before) [] = (.ok o, s')) : NamesAll c o s' := by
  obtain ⟨left, room, before⟩ := c
  rw [storeOutputs] at h
  refine foldlM_ok (P := fun done o s => NamesAll ⟨done, room, before⟩ o s) ?_
    ⟨by simp [files_left], by simp [symlinks_left], by simp [directories_left], ⟨rfl, rfl, rfl⟩, by simp⟩ h
  rintro done ⟨path, node⟩ o s o' s' - ⟨h1, h2, h3, h4, h5⟩ h
  simp only at h1 h2 h3 h4 h5
  simp only [run_look] at h
  have keep {s' : Stored} (hs : ∀ x ∈ s, x ∈ s') : ∀ e ∈ done, match e.2 with
      | .nothing | .symlink _ => True
      | .file data _ => (digestOf data, data) ∈ s'
      | .directory below => Whole ((tree_made_of below).elim [] (·.children.toList)) s' maxDepth below ∧
        ∃ tree, tree_made_of below = some tree ∧ (digestOf tree.encode, tree.encode) ∈ s'
      | .other => False := by
    rintro ⟨name, node⟩ he
    have := h5 _ he
    cases node with
    | nothing => trivial
    | symlink => trivial
    | file => exact hs _ this
    | directory => exact ⟨this.1.mono (fun _ h => h) hs, this.2.imp fun _ h => ⟨h.1, hs _ h.2⟩⟩
    | other => exact this
  cases node with
  | nothing =>
    cases h
    refine ⟨by simp [h1, files_left], by simp [h2, symlinks_left], by simp [h3, directories_left], h4, fun e he => ?_⟩
    rcases List.mem_append.mp he with he | he
    · exact h5 e he
    · cases List.mem_singleton.mp he; trivial
  | other => cases h
  | symlink target =>
    cases h
    refine ⟨by simp [h1, files_left], by simp [h2, symlinks_left], by simp [h3, directories_left], h4, fun e he => ?_⟩
    rcases List.mem_append.mp he with he | he
    · exact h5 e he
    · cases List.mem_singleton.mp he; trivial
  | file data executable =>
    simp only [kind, run_bind] at h
    rcases run_storeFile (room := room) path data executable s with ⟨-, hf⟩ | ⟨-, _, hf⟩ <;> rw [hf] at h <;> cases h
    refine ⟨by simp [h1, files_left], by simp [h2, symlinks_left], by simp [h3, directories_left], h4, fun e he => ?_⟩
    rcases List.mem_append.mp he with he | he
    · exact keep (fun _ h => List.mem_cons_of_mem _ h) e he
    · cases List.mem_singleton.mp he; exact List.mem_cons_self
  | directory below =>
    simp only [kind, run_bind] at h
    generalize hf : runFrom (storeDirectory _ _ _ _ _) s = x at h
    obtain ⟨_ | ⟨root, children⟩, s₁⟩ := x
    · cases h
    · have f := storeDirectory_good below maxDepth path below {} s s₁ _ (fun _ h => h) (children_start below) hf
      have ht := storeDirectory_tree hf
      simp only [run_bind] at h
      rcases run_store (room := room) path (Tree.of root children).encode s₁ with ⟨-, hf⟩ | ⟨-, _, hf⟩ <;> rw [hf] at h <;> cases h
      refine ⟨by simp [h1, files_left], by simp [h2, symlinks_left], by simp [h3, directories_left, tree_blob, Tree.encode, ht],
        h4, fun e he => ?_⟩
      rcases List.mem_append.mp he with he | he
      · exact keep (fun x h => List.mem_cons_of_mem _ (f.stored x h)) e he
      · cases List.mem_singleton.mp he
        exact ⟨f.whole.mono (by simp [ht, Tree.of]) fun _ h => List.mem_cons_of_mem _ h, _, ht, List.mem_cons_self⟩

/-! ### Why something is not stored -/

/-- What keeps a directory from being an output. -/
def Cannot (depth : Nat) (l : List (String × Node)) : Prop :=
  depth < nesting l + 1 ∨ ∃ x ∈ l :: directories_below l, ∃ e ∈ x, e.2 = .other ∨ e.2 = .nothing

theorem storeDirectory_error (depth : Nat) : ∀ (path : String) (l : List (String × Node)) (c : Children) (s s' : Stored) (e : Failure),
    runFrom (storeDirectory (disk room) depth path (.directory l) c) s = (.error e, s') → e.1 ≠ RPC_OK ∧
      (Cannot depth l ∨ ∃ x ∈ l :: directories_below l, ∃ name data executable, (name, .file data executable) ∈ x ∧ ¬Stores room data ∧
        e.1 = refusalFor data) := by
  have not_ok : RPC_INVALID_ARGUMENT ≠ RPC_OK ∧ RPC_INTERNAL ≠ RPC_OK := by decide
  induction depth with
  | zero => intro path l c s s' e h; cases h; exact ⟨not_ok.1, .inl (.inl (by omega))⟩
  | succ depth ih =>
    intro path l c s s' e h
    rw [storeDirectory, run_entries] at h
    obtain ⟨⟨name, node⟩, ha, ⟨out, c₀⟩, s₀, s₁, h⟩ := foldlM_error _ _ _ _ _ h
    have ha : (name, node) ∈ l := (byName_perm l).mem_iff.mp ha
    simp only [addEntry, run_look] at h
    cases node with
    | nothing => cases h; exact ⟨not_ok.2, .inl (.inr ⟨l, List.mem_cons_self, _, ha, .inr rfl⟩)⟩
    | other => cases h; exact ⟨not_ok.1, .inl (.inr ⟨l, List.mem_cons_self, _, ha, .inl rfl⟩)⟩
    | symlink target => cases h
    | file data executable =>
      simp only [kind, run_bind] at h
      rcases run_storeFile (room := room) (inOutput path name) data executable s₀ with ⟨-, hf⟩ | ⟨hs, _, hf⟩ <;> rw [hf] at h <;> cases h
      exact ⟨refusalFor_ne data, .inr ⟨l, List.mem_cons_self, name, data, executable, ha, hs, rfl⟩⟩
    | directory below =>
      simp only [kind, run_bind] at h
      generalize hf : runFrom (storeDirectory _ _ _ _ _) s₀ = x at h
      obtain ⟨e' | r, s₂⟩ := x
      · cases h
        have inside {x : List (String × Node)} (hx : x ∈ below :: directories_below below) : x ∈ l :: directories_below l :=
          List.mem_cons_of_mem _ (mem_below.mpr ⟨name, below, ha, by simpa using hx⟩)
        obtain ⟨h1, (h2 | ⟨x, hx, h2⟩) | ⟨x, hx, h2⟩⟩ := ih _ below c₀ s₀ _ _ hf
        · have := nesting_le.mp (Nat.le_refl (nesting l)) name below ha
          exact ⟨h1, .inl (.inl (by omega))⟩
        · exact ⟨h1, .inl (.inr ⟨x, inside hx, h2⟩)⟩
        · exact ⟨h1, .inr ⟨x, inside hx, h2⟩⟩
      · cases h

/-! ### No blob is stored that may not be -/

/-- Whether what is stored is under its digest, and small. -/
def Clean (s : Stored) : Prop := ∀ x ∈ s, x.1 = digestOf x.2 ∧ is_small x.2 = true

/-- That `x` keeps it so, whether it fails or not. -/
def Cleanly (x : M α) : Prop := ∀ s, Clean s → Clean (runFrom x s).2

theorem Cleanly.pure (a : α) : Cleanly (pure a) := fun _ h => h
theorem Cleanly.throw (e : Failure) : Cleanly (throw e : M α) := fun _ h => h

theorem Cleanly.bind {x : M α} {f : α → M β} (h : Cleanly x) (h' : ∀ a, Cleanly (f a)) : Cleanly (x >>= f) := by
  intro s hs
  have := h s hs
  rw [run_bind]
  generalize runFrom x s = r at this ⊢
  obtain ⟨_ | a, s₁⟩ := r
  · exact this
  · exact h' a s₁ this

theorem Cleanly.foldlM {f : β → α → M β} (h : ∀ b a, Cleanly (f b a)) : ∀ (l : List α) (b : β), Cleanly (l.foldlM f b)
  | [], b => .pure b
  | a :: l, b => by rw [List.foldlM_cons]; exact .bind (h b a) fun b => Cleanly.foldlM h l b

theorem clean_add {data : ByteArray} (h : Stores room data) {s : Stored} (hs : Clean s) : Clean ((digestOf data, data) :: s) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact ⟨rfl, h.1⟩
  · exact hs x hx

theorem store_clean (path : String) (data : ByteArray) : Cleanly (store (disk room) path data) := fun s hs => by
  rcases run_store (room := room) path data s with ⟨h, hf⟩ | ⟨-, _, hf⟩ <;> rw [hf]
  · exact clean_add h hs
  · exact hs

theorem storeFile_clean (path : String) (data : ByteArray) (executable : Bool) :
    Cleanly (storeFile (disk room) path (.file data executable) data.size.toUInt64) := fun s hs => by
  rcases run_storeFile (room := room) path data executable s with ⟨h, hf⟩ | ⟨-, _, hf⟩ <;> rw [hf]
  · exact clean_add h hs
  · exact hs

theorem storeDirectory_clean (depth : Nat) : ∀ (path : String) (l : List (String × Node)) (c : Children),
    Cleanly (storeDirectory (disk room) depth path (.directory l) c) := by
  induction depth with
  | zero => intro path l c; exact .throw _
  | succ depth ih =>
    intro path l c s hs
    rw [storeDirectory, run_entries]
    refine Cleanly.foldlM ?_ _ _ s hs
    rintro ⟨out, c⟩ ⟨name, node⟩ s hs
    simp only [addEntry, run_look]
    cases node with
    | nothing => exact hs
    | other => exact hs
    | symlink target => exact hs
    | file data executable => exact Cleanly.bind (storeFile_clean _ data executable) (fun _ => .pure _) s hs
    | directory below => exact Cleanly.bind (ih _ below c) (fun _ => .pure _) s hs

theorem storeOutputs_clean (l : List (String × Node)) (before : Messages.Outputs) : Cleanly (storeOutputs (disk room) l before) := by
  rw [storeOutputs]
  refine Cleanly.foldlM ?_ _ _
  rintro out ⟨path, node⟩ s hs
  simp only [run_look]
  cases node with
  | nothing => exact hs
  | other => exact hs
  | symlink target => exact hs
  | file data executable => exact Cleanly.bind (storeFile_clean _ data executable) (fun _ => .pure _) s hs
  | directory below =>
    exact Cleanly.bind (storeDirectory_clean _ _ below {}) (fun _ => .bind (store_clean _ _) fun _ => .pure _) s hs

end Execution
