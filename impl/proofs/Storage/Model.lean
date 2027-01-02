module

public import impl.proofs.Storage
public import impl.proofs.spec.model.storage.History

/-! That the storage does what `spec.model.storage.Index` does, for calls that come one after another. So the properties in
`spec.requirements.Eviction` hold for the server too. -/

@[expose] public section

namespace Storage

variable {n : Nat} {α β : Type}

theorem run_bind (p : Prog n α) (k : α → Prog n β) (w : World n) :
    (p.bind k).run w = (k (p.run w).1).run (p.run w).2 := by
  induction p generalizing w with
  | done a => rfl
  | ledger f next ih => exact ih _ _
  | part i f next ih => exact ih _ _

/-! ## What the parts have together -/

/-- Each entry is in the part of its digest. -/
def Home (place : Digest → Fin n) (w : World n) : Prop :=
  ∀ i, ∀ x ∈ (w.parts i).entries.toList, place x.1.digest = i

/-- The entries of one part, and those of the others. -/
theorem items_split (w : World n) (i : Fin n) : ∃ rest : List Item,
    (∀ s, World.items { w with parts := set w.parts i s } |>.Perm (s.entries.toList ++ rest)) ∧
      ∀ x ∈ rest, ∃ j, j ≠ i ∧ x ∈ (w.parts j).entries.toList := by
  suffices h : ∀ is : List (Fin n), is.Nodup → ∃ rest : List Item,
      (∀ s, (is.flatMap fun j => (set w.parts i s j).entries.toList).Perm
        ((if i ∈ is then s.entries.toList else []) ++ rest)) ∧
      ∀ x ∈ rest, ∃ j, j ≠ i ∧ x ∈ (w.parts j).entries.toList by
    obtain ⟨rest, h1, h2⟩ := h _ (List.nodup_finRange n)
    exact ⟨rest, fun s => by have := h1 s; rw [ite_eq_left (List.mem_finRange i)] at this; exact this, h2⟩
  intro is hn
  induction is with
  | nil => exact ⟨[], fun s => by simp, by simp⟩
  | cons j is ih =>
    rw [List.nodup_cons] at hn
    obtain ⟨rest, h1, h2⟩ := ih hn.2
    by_cases hj : j = i
    · subst hj
      refine ⟨rest, fun s => ?_, h2⟩
      have := h1 s
      rw [ite_eq_right hn.1] at this
      rw [List.flatMap_cons, ite_eq_left (by simp), show set w.parts j s j = s from ite_eq_left rfl]
      exact this.append_left _
    · refine ⟨(w.parts j).entries.toList ++ rest, fun s => ?_, ?_⟩
      · have h3 : (i ∈ j :: is) = (i ∈ is) := by simp [Ne.symm hj]
        rw [List.flatMap_cons, show set w.parts i s j = w.parts j from ite_eq_right hj]
        simp only [h3]
        refine ((h1 s).append_left _).trans ?_
        rw [← List.append_assoc, ← List.append_assoc]
        exact List.perm_append_comm.append_right _
      · intro x hx
        rcases List.mem_append.mp hx with hx | hx
        · exact ⟨j, hj, hx⟩
        · exact h2 x hx

theorem set_self (f : Fin n → Store) (i : Fin n) : set f i (f i) = f := by
  funext j; unfold set; split
  · next h => rw [h]
  · rfl

section
variable {place : Digest → Fin n}

/-- A step on the part of `key` that keeps the other keys, and leaves `new` for `key`. -/
theorem items_part {w : World n} (hh : Home place w) (key : index_key) (s : Store) (new : List Item)
    (hnew : ∀ x ∈ new, x.1 = key)
    (hs : s.entries.toList.Perm (new ++ (w.parts (place key.digest)).entries.toList.filter fun x => !(key == x.1))) :
    let w' : World n := { w with parts := set w.parts (place key.digest) s }
    w'.items.Perm (new ++ w.items.filter fun x => !(key == x.1)) ∧ Home place w' := by
  obtain ⟨rest, h1, h2⟩ := items_split w (place key.digest)
  constructor
  · have h3 := h1 (w.parts (place key.digest))
    rw [set_self] at h3
    have h4 : rest.filter (fun x => !(key == x.1)) = rest := by
      rw [List.filter_eq_self]
      intro x hx
      obtain ⟨j, hj, hx⟩ := h2 x hx
      have := hh j x hx
      have : key ≠ x.1 := fun h => hj (by rw [← this, h])
      simpa using this
    have h5 := h3.filter fun x => !(key == x.1)
    rw [List.filter_append, h4] at h5
    refine (h1 s).trans ((hs.append_right _).trans ?_)
    rw [List.append_assoc]
    exact h5.symm.append_left _
  · intro j x hx
    by_cases hj : j = place key.digest
    · subst hj
      have hx : x ∈ s.entries.toList := by simpa [set] using hx
      rcases List.mem_append.mp (hs.mem_iff.mp hx) with hx | hx
      · rw [hnew x hx]
      · exact hh _ x (List.mem_filter.mp hx).1
    · exact hh j x (by simpa [set, hj] using hx)

theorem find_iff {w : World n} (hh : Home place w) (key : index_key) (e : Entry) :
    w.find place key = some e ↔ (key, e) ∈ w.items := by
  simp only [World.find, World.items, List.mem_flatMap, List.mem_finRange, true_and]
  constructor
  · intro h
    exact ⟨_, (Store.mem_iff _ (key, e)).mpr h⟩
  · rintro ⟨i, hi⟩
    have := hh i _ hi
    subst this
    exact (Store.mem_iff _ (key, e)).mp hi

/-! ## Sweeping -/

/-- What `sw` has to be after a sweep of `group` over some entries. -/
structure SweptOf (group : UInt64) (sw : Swept) (xs : List Item) : Prop where
  bytes : sw.bytes = bytesOf (xs.filter fun x => x.2.group ≤ group)
  none : sw.oldest = none → ∀ x ∈ xs, x.2.group ≤ group
  some : ∀ g, sw.oldest = some g → group < g ∧ (∃ x ∈ xs, x.2.group = g) ∧
    ∀ x ∈ xs, ¬ x.2.group ≤ group → g ≤ x.2.group

theorem SweptOf.nil (group : UInt64) : SweptOf group {} [] := ⟨rfl, by simp, by simp⟩

theorem bytesOf_append (xs ys : List Item) : bytesOf (xs ++ ys) = bytesOf xs + bytesOf ys := by
  simp only [bytesOf, List.map_append, sum_append]

theorem SweptOf.append {group : UInt64} {a b : Swept} {xs ys : List Item} (ha : SweptOf group a xs)
    (hb : SweptOf group b ys) : SweptOf group (a.and b) (xs ++ ys) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [List.filter_append, bytesOf_append, ← ha.bytes, ← hb.bytes]; rfl
  · intro h x hx
    cases h1 : a.oldest <;> cases h2 : b.oldest <;> simp [Swept.and, h1, h2] at h
    rcases List.mem_append.mp hx with hx | hx
    · exact ha.none h1 x hx
    · exact hb.none h2 x hx
  · intro g h
    cases h1 : a.oldest with
    | none =>
      cases h2 : b.oldest with
      | none => simp [Swept.and, h1, h2] at h
      | some y =>
        simp [Swept.and, h1, h2] at h
        subst h
        obtain ⟨h3, ⟨x, h4, h5⟩, h6⟩ := hb.some _ h2
        refine ⟨h3, ⟨x, by simp [h4], h5⟩, fun x hx hn => ?_⟩
        rcases List.mem_append.mp hx with hx | hx
        · exact absurd (ha.none h1 x hx) hn
        · exact h6 x hx hn
    | some z =>
      cases h2 : b.oldest with
      | none =>
        simp [Swept.and, h1, h2] at h
        subst h
        obtain ⟨h3, ⟨x, h4, h5⟩, h6⟩ := ha.some _ h1
        refine ⟨h3, ⟨x, by simp [h4], h5⟩, fun x hx hn => ?_⟩
        rcases List.mem_append.mp hx with hx | hx
        · exact h6 x hx hn
        · exact absurd (hb.none h2 x hx) hn
      | some y =>
        simp [Swept.and, h1, h2] at h
        obtain ⟨h3, ⟨x1, m1, e1⟩, h4⟩ := ha.some _ h1
        obtain ⟨h5, ⟨x2, m2, e2⟩, h6⟩ := hb.some _ h2
        have h7 : g = z ∧ z ≤ y ∨ g = y ∧ y ≤ z := by
          have hm : (if z ≤ y then z else y) = g := h
          split at hm
          · next hz => exact .inl ⟨hm.symm, hz⟩
          · next hz => exact .inr ⟨hm.symm, UInt64.le_of_lt (UInt64.not_le.mp hz)⟩
        rcases h7 with ⟨rfl, h7⟩ | ⟨rfl, h7⟩
        · refine ⟨h3, ⟨x1, by simp [m1], e1⟩, fun x hx hn => ?_⟩
          rcases List.mem_append.mp hx with hx | hx
          · exact h4 x hx hn
          · exact UInt64.le_trans h7 (h6 x hx hn)
        · refine ⟨h5, ⟨x2, by simp [m2], e2⟩, fun x hx hn => ?_⟩
          rcases List.mem_append.mp hx with hx | hx
          · exact UInt64.le_trans h7 (h4 x hx hn)
          · exact h6 x hx hn

theorem sweptOf_one (group : UInt64) (x : Item) : SweptOf group (sweepOne group x.2) [x] := by
  unfold sweepOne
  by_cases h : x.2.group ≤ group
  · rw [ite_eq_left h]
    exact ⟨by simp [h, bytesOf], by simp [h], by simp⟩
  · rw [ite_eq_right h]
    refine ⟨by simp [h, bytesOf], by simp, ?_⟩
    intro g hg
    have hg : x.2.group = g := by simpa using hg
    subst hg
    exact ⟨UInt64.not_le.mp h, by simp⟩

theorem sweptOf_store (group : UInt64) (s : Store) : SweptOf group (Store.sweep group s).1 s.entries.toList := by
  rw [sweep_eq]
  suffices h : ∀ (xs done : List Item) (sw : Swept), SweptOf group sw done →
      SweptOf group (xs.foldl (fun swept x => swept.and (sweepOne group x.2)) sw) (done ++ xs) by
    simpa using h s.entries.toList [] {} (.nil group)
  intro xs
  induction xs with
  | nil => intro done sw h; simpa using h
  | cons x xs ih =>
    intro done sw h
    have := ih (done ++ [x]) _ (h.append (sweptOf_one group x))
    simpa using this

theorem sweep_items (group : UInt64) (s : Store) :
    (Store.sweep group s).2.entries.toList.Perm (s.entries.toList.filter fun x => !decide (x.2.group ≤ group)) := by
  by_cases h : (Store.sweep group s).1.bytes = 0
  · have hs : (Store.sweep group s).2 = s := by
      simp only [Store.sweep] at h ⊢
      split
      · rfl
      · next hn => rw [ite_eq_right hn] at h; exact absurd h hn
    rw [hs]
    refine .of_eq (Eq.symm (List.filter_eq_self.mpr fun x hx => ?_))
    -- Every entry takes some memory, so nothing was to be removed.
    have h1 := (sweptOf_store group s).bytes
    rw [h] at h1
    by_cases hg : x.2.group ≤ group
    · have hm : x ∈ s.entries.toList.filter fun x => x.2.group ≤ group := by simp [hx, hg]
      obtain ⟨as, bs, he⟩ := List.append_of_mem hm
      rw [he, bytesOf_append, bytesOf_cons] at h1
      simp only [memoryOf, overhead] at h1
      omega
    · simp [hg]
  · have hs : (Store.sweep group s).2 = { s with entries := s.entries.filter fun _ e => e.group > group } := by
      simp only [Store.sweep] at h ⊢
      split
      · next hn => rw [ite_eq_left hn] at h; exact absurd hn h
      · rfl
    rw [hs]
    refine Entries.toList_filter.trans (.of_eq ?_)
    congr 1
    funext x
    rw [Bool.eq_iff_iff]; simp

/-- A sweep over all parts. -/
theorem run_sweep (w : World n) (hh : Home place w) (group : UInt64) :
    let r := (Prog.each (Store.sweep group) Swept.and {} (List.finRange n)).run w
    SweptOf group r.1 w.items ∧ r.2.ledger = w.ledger ∧ Home place r.2 ∧
      r.2.items.Perm (w.items.filter fun x => !decide (x.2.group ≤ group)) := by
  have h : ∀ (is : List (Fin n)), is.Nodup → ∀ (all : Swept) (done : List Item) (w : World n), SweptOf group all done →
      let r := (Prog.each (Store.sweep group) Swept.and all is).run w
      SweptOf group r.1 (done ++ is.flatMap fun i => (w.parts i).entries.toList) ∧
        r.2 = { w with parts := fun i => if i ∈ is then (Store.sweep group (w.parts i)).2 else w.parts i } := by
    intro is
    induction is with
    | nil => intro _ all done w h; exact ⟨by simpa [Prog.each, Prog.run] using h, by simp [Prog.each, Prog.run]⟩
    | cons i is ih =>
      intro hn all done w h
      rw [List.nodup_cons] at hn
      obtain ⟨h1, h2⟩ := ih hn.2 _ _ { w with parts := set w.parts i (Store.sweep group (w.parts i)).2 }
        (h.append (sweptOf_store group (w.parts i)))
      refine ⟨?_, h2.trans ?_⟩
      · rw [List.flatMap_cons, ← List.append_assoc]
        have h3 : (is.flatMap fun j => (set w.parts i (Store.sweep group (w.parts i)).2 j).entries.toList) =
            is.flatMap fun j => (w.parts j).entries.toList := by
          rw [List.flatMap_def, List.flatMap_def]
          congr 1
          refine List.map_congr_left fun j hj => ?_
          rw [show set w.parts i (Store.sweep group (w.parts i)).2 j = w.parts j from
            ite_eq_right fun e : j = i => hn.1 (e ▸ hj)]
        rw [h3] at h1
        exact h1
      · congr 1
        funext j
        by_cases hj : j = i
        · subst hj; simp [hn.1, set]
        · simp [hj, set]
  obtain ⟨h1, h2⟩ := h _ (List.nodup_finRange n) {} [] w (.nil group)
  intro r
  have hr : r.2 = { w with parts := fun i => (Store.sweep group (w.parts i)).2 } := by simpa using h2
  refine ⟨h1, by rw [hr], ?_, ?_⟩
  · rw [hr]
    intro i x hx
    exact hh i x (List.mem_filter.mp ((sweep_items group _).mem_iff.mp hx)).1
  · rw [hr]
    simp only [World.items]
    generalize List.finRange n = is
    induction is with
    | nil => simp
    | cons i is ih =>
      rw [List.flatMap_cons, List.flatMap_cons, List.filter_append]
      exact (sweep_items group _).append ih

/-! ## Which groups go -/

/-- Every size fits 64 bits. -/
def Small (xs : List Item) : Prop := ∀ x ∈ xs, memoryOf x.2.data < 2 ^ 64

theorem total_entryOf {xs : List Item} (h : Small xs) : total (xs.map entryOf) = bytesOf xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have h1 := h x (by simp)
    rw [List.map_cons, total_cons, bytesOf_cons, ih fun y hy => h y (by simp [hy])]
    simp only [entryOf, UInt64.toNat_ofNat', Nat.toUInt64]
    rw [Nat.mod_eq_of_lt h1]

theorem total_perm {a b : List index_entry} (h : a.Perm b) : total a = total b := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [total_cons]; omega
  | trans _ _ h1 h2 => exact h1.trans h2

/-- The entries of group `g` and newer. -/
def from' (g : Nat) (xs : List Item) : List Item := xs.filter fun x => decide (g ≤ x.2.group.toNat)

/-- With any group more than those from `g` on, more than `room` bytes would be left. -/
def Fewest (xs : List Item) (room g : Nat) : Prop :=
  ∀ g', (∃ x ∈ xs, g' ≤ x.2.group.toNat ∧ x.2.group.toNat < g) → room < bytesOf (from' g' xs)

/-- There is only one way to evict no more than needed, oldest first. -/
theorem fewest_unique {xs : List Item} {room g1 g2 : Nat} (h1 : Fewest xs room g1) (h2 : Fewest xs room g2)
    (f1 : bytesOf (from' g1 xs) ≤ room) (f2 : bytesOf (from' g2 xs) ≤ room) : from' g1 xs = from' g2 xs := by
  apply List.filter_congr
  intro x hx
  rw [decide_eq_decide]
  constructor
  · intro h
    refine Nat.not_lt.mp fun hlt => ?_
    have := h2 g1 ⟨x, hx, h, hlt⟩
    omega
  · intro h
    refine Nat.not_lt.mp fun hlt => ?_
    have := h1 g2 ⟨x, hx, h, hlt⟩
    omega

/-- What the ledger says of the entries, between calls. -/
structure Says (l : Ledger) (xs : List Item) : Prop where
  bytes : l.bytes = bytesOf xs
  newest : ∀ x ∈ xs, x.2.group ≤ l.newest
  oldest : ∀ x ∈ xs, l.oldest ≤ x.2.group
  order : l.oldest ≤ l.newest

theorem Says.perm {l : Ledger} {xs ys : List Item} (h : Says l xs) (hp : ys.Perm xs) : Says l ys :=
  ⟨h.bytes.trans (bytesOf_perm hp).symm, fun x hx => h.newest x (hp.mem_iff.mp hx),
    fun x hx => h.oldest x (hp.mem_iff.mp hx), h.order⟩

/-- What making room for `size` bytes leaves of the entries `xs`. -/
structure MadeRoom (place : Digest → Fin n) (limit size : Nat) (xs : List Item) (l : Ledger)
    (r : Option UInt64 × World n) : Prop where
  group : r.1 = some l.newest
  home : Home place r.2
  newest : r.2.ledger.newest = l.newest
  filled : r.2.ledger.filled = l.filled
  bytes : r.2.ledger.bytes = bytesOf r.2.items + size
  fits : bytesOf r.2.items + size ≤ limit
  oldest : ∀ x ∈ r.2.items, r.2.ledger.oldest ≤ x.2.group
  order : r.2.ledger.oldest ≤ r.2.ledger.newest
  items : ∃ g, r.2.items.Perm (from' g xs) ∧ Fewest xs (limit - size) g

theorem tryReserve_run (limit size : Nat) (w : World n) :
    (letI := Prog.steps place; tryReserve limit size : Prog n _).run w =
      if w.ledger.bytes + size ≤ limit then
        (some w.ledger.newest, { w with ledger := { w.ledger with bytes := w.ledger.bytes + size } })
      else (none, w) := by
  show (_, _) = _
  dsimp only
  split <;> rfl

theorem fitting {limit size : Nat} {w : World n} (hh : Home place w) {xs : List Item} (hl : Says w.ledger w.items) {g : Nat}
    (hp : w.items.Perm (from' g xs)) (hf : Fewest xs (limit - size) g) (h : w.ledger.bytes + size ≤ limit) :
    MadeRoom place limit size xs w.ledger
      (some w.ledger.newest, { w with ledger := { w.ledger with bytes := w.ledger.bytes + size } }) where
  group := rfl
  home := hh
  newest := rfl
  filled := rfl
  bytes := congrArg (· + size) hl.bytes
  fits := (by have := hl.bytes; omega : bytesOf w.items + size ≤ limit)
  oldest := hl.oldest
  order := hl.order
  items := ⟨g, hp, hf⟩

theorem makeRoom_run (limit size : Nat) (hsize : size ≤ limit) (xs : List Item) (rounds : Nat) (w : World n)
    (hh : Home place w) (hl : Says w.ledger w.items) (g : Nat) (hp : w.items.Perm (from' g xs))
    (hf : Fewest xs (limit - size) g)
    (hr : (w.ledger.newest.toNat - w.ledger.oldest.toNat) + 2 ≤ rounds ∨ w.items = [] ∧ 1 ≤ rounds) :
    MadeRoom place limit size xs w.ledger
      ((letI := Prog.steps place; makeRoom limit size rounds : Prog n _).run w) := by
  let := Prog.steps place
  induction rounds generalizing w g with
  | zero => rcases hr with hr | hr <;> omega
  | succ rounds ih =>
    have hrun : (makeRoom limit size (rounds + 1) : Prog n _).run w =
        if w.ledger.bytes + size ≤ limit then
          (some w.ledger.newest, { w with ledger := { w.ledger with bytes := w.ledger.bytes + size } })
        else
          let r := (Prog.each (Store.sweep w.ledger.oldest) Swept.and {} (List.finRange n)).run w
          (makeRoom limit size rounds : Prog n _).run { r.2 with ledger :=
            { r.2.ledger with
              bytes := r.2.ledger.bytes - r.1.bytes
              oldest := max r.2.ledger.oldest (r.1.oldest.getD r.2.ledger.newest) } } := by
      show Prog.run (Prog.bind (tryReserve limit size) _) w = _
      rw [run_bind, tryReserve_run]
      by_cases h : w.ledger.bytes + size ≤ limit
      · rw [ite_eq_left h, ite_eq_left h]; rfl
      · rw [ite_eq_right h, ite_eq_right h]
        show Prog.run (Prog.bind (Prog.each _ _ _ _) _) w = _
        rw [run_bind]
        rfl
    rw [hrun]
    split
    · next h => exact fitting hh hl hp hf h
    next hfull =>
    obtain ⟨h1, h2, h3, h4⟩ := run_sweep w hh w.ledger.oldest
    revert h1 h2 h3 h4
    generalize (Prog.each (Store.sweep w.ledger.oldest) Swept.and {} (List.finRange n)).run w = r
    obtain ⟨sw, w1⟩ := r
    intro h1 h2 h3 h4
    dsimp only at h1 h2 h3 h4 ⊢
    -- Only the group `oldest` can have gone, since there are none before it.
    have hgone : ∀ x ∈ w.items, x.2.group ≤ w.ledger.oldest ↔ x.2.group = w.ledger.oldest := fun x hx =>
      ⟨fun h => UInt64.le_antisymm h (hl.oldest x hx), fun h => h ▸ UInt64.le_refl _⟩
    have hbytes : w.ledger.bytes - sw.bytes = bytesOf w1.items := by
      have : bytesOf (w.items.filter fun x => decide (x.2.group ≤ w.ledger.oldest)) +
          bytesOf (w.items.filter fun x => !decide (x.2.group ≤ w.ledger.oldest)) = bytesOf w.items :=
        bytesOf_filter w.items _
      rw [bytesOf_perm h4, hl.bytes, h1.bytes]
      exact Nat.sub_eq_of_eq_add ((Nat.add_comm _ _).trans this).symm
    have hmem : ∀ x, x ∈ w1.items ↔ x ∈ w.items ∧ w.ledger.oldest < x.2.group := by
      intro x
      rw [h4.mem_iff, List.mem_filter]
      simp
    have hold : ∀ x ∈ w1.items, max w.ledger.oldest (sw.oldest.getD w.ledger.newest) ≤ x.2.group := by
      intro x hx
      obtain ⟨hx, hlt⟩ := (hmem x).mp hx
      have : sw.oldest.getD w.ledger.newest ≤ x.2.group := by
        cases h : sw.oldest with
        | none => exact absurd (h1.none h x hx) (UInt64.not_le.mpr hlt)
        | some m => exact (h1.some m h).2.2 x hx (UInt64.not_le.mpr hlt)
      show (if _ then _ else _) ≤ _
      split
      · exact this
      · exact hl.oldest x hx
    have hup : max w.ledger.oldest (sw.oldest.getD w.ledger.newest) ≤ w.ledger.newest := by
      show (if _ then _ else _) ≤ _
      split
      · cases h : sw.oldest with
        | none => exact UInt64.le_refl _
        | some m =>
          obtain ⟨x, hx, rfl⟩ := (h1.some m h).2.1
          exact hl.newest x hx
      · exact hl.order
    obtain ⟨l1, parts1⟩ := w1
    have h2 : l1 = w.ledger := h2
    subst h2
    have hsays : Says { w.ledger with bytes := w.ledger.bytes - sw.bytes, oldest := max w.ledger.oldest (sw.oldest.getD w.ledger.newest) }
        (World.items { ledger := w.ledger, parts := parts1 }) :=
      ⟨hbytes, fun x hx => hl.newest x ((hmem x).mp hx).1, hold, hup⟩
    have hp' : (World.items { ledger := w.ledger, parts := parts1 }).Perm (from' (max g (w.ledger.oldest.toNat + 1)) xs) := by
      refine h4.trans ((hp.filter _).trans (.of_eq ?_))
      rw [from', from', List.filter_filter]
      apply List.filter_congr
      intro x _
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq, UInt64.not_le,
        UInt64.lt_iff_toNat_lt]
      omega
    have hfull' : limit - size < bytesOf (from' g xs) := by
      rw [← bytesOf_perm hp, ← hl.bytes]; omega
    have hf' : Fewest xs (limit - size) (max g (w.ledger.oldest.toNat + 1)) := by
      rintro g' ⟨x, hx, h5, h6⟩
      by_cases hin : ∃ y ∈ xs, g' ≤ y.2.group.toNat ∧ y.2.group.toNat < g
      · exact hf g' hin
      · have h7 : from' g' xs = from' g xs := by
          apply List.filter_congr
          intro y hy
          rw [decide_eq_decide]
          constructor
          · intro h
            exact Nat.not_lt.mp fun hlt => hin ⟨y, hy, h, hlt⟩
          · intro h
            have h8 : y ∈ w.items := hp.mem_iff.mpr (by simp [from', hy, h])
            have h9 := UInt64.le_iff_toNat_le.mp (hl.oldest y h8)
            have : ¬ x.2.group.toNat < g := fun h => hin ⟨x, hx, h5, h⟩
            omega
        rwa [h7]
    have hr' : w.ledger.newest.toNat - (max w.ledger.oldest (sw.oldest.getD w.ledger.newest)).toNat + 2 ≤ rounds ∨
        World.items { ledger := w.ledger, parts := parts1 } = [] ∧ 1 ≤ rounds := by
      rcases hr with hr | ⟨hr, -⟩
      · by_cases he : World.items { ledger := w.ledger, parts := parts1 } = []
        · exact .inr ⟨he, by omega⟩
        · obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ he
          obtain ⟨hx, hlt⟩ := (hmem x).mp hx
          left
          have hgt : w.ledger.oldest < max w.ledger.oldest (sw.oldest.getD w.ledger.newest) := by
            cases h : sw.oldest with
            | none => exact absurd (h1.none h x hx) (UInt64.not_le.mpr hlt)
            | some m =>
              have := (h1.some m h).1
              show _ < (if w.ledger.oldest ≤ m then m else w.ledger.oldest)
              rw [ite_eq_left (UInt64.le_of_lt this)]
              exact this
          have := UInt64.lt_iff_toNat_lt.mp hgt
          have := UInt64.le_iff_toNat_le.mp hup
          omega
      · rw [hl.bytes, hr] at hfull
        exact absurd hsize (by simpa [bytesOf] using hfull)
    have := ih { ledger := { w.ledger with bytes := w.ledger.bytes - sw.bytes,
                                           oldest := max w.ledger.oldest (sw.oldest.getD w.ledger.newest) }, parts := parts1 }
      h3 hsays _ hp' hf' hr'
    exact ⟨this.group, this.home, this.newest, this.filled, this.bytes, this.fits, this.oldest, this.order, this.items⟩

theorem reserve_run (limit size : Nat) (hsize : size ≤ limit) (w : World n) (hh : Home place w)
    (hl : Says w.ledger w.items) : MadeRoom place limit size w.items w.ledger
      ((letI := Prog.steps place; reserve limit size : Prog n _).run w) := by
  let _ := Prog.steps place
  have h0 : from' 0 w.items = w.items := List.filter_eq_self.mpr (by simp)
  have hp : w.items.Perm (from' 0 w.items) := .of_eq h0.symm
  have hf : Fewest w.items (limit - size) 0 := fun g' ⟨_, _, _, h⟩ => absurd h (Nat.not_lt_zero _)
  have hrun : (reserve limit size : Prog n _).run w =
      if w.ledger.bytes + size ≤ limit then
        (some w.ledger.newest, { w with ledger := { w.ledger with bytes := w.ledger.bytes + size } })
      else (makeRoom limit size ((w.ledger.newest - w.ledger.oldest).toNat + 100) : Prog n _).run w := by
    show Prog.run (Prog.bind (tryReserve limit size) _) w = _
    rw [run_bind, tryReserve_run]
    by_cases h : w.ledger.bytes + size ≤ limit
    · rw [ite_eq_left h, ite_eq_left h]; rfl
    · rw [ite_eq_right h, ite_eq_right h]; rfl
  rw [hrun]
  split
  · next h => exact fitting hh hl hp hf h
  · refine makeRoom_run limit size hsize _ _ w hh hl 0 hp hf (.inl ?_)
    rw [UInt64.toNat_sub_of_le _ _ hl.order]
    omega

/-! ## Calls -/

theorem fill_eq (limit size : Nat) (l : Ledger) :
    (Ledger.fill limit size l).1 = (Ledger.fill limit size l).2.newest ∧
      (Ledger.fill limit size l).2.oldest = l.oldest ∧
      ((Ledger.fill limit size l).2.newest = l.newest ∨ (Ledger.fill limit size l).2.newest = l.newest + 1) := by
  simp only [Ledger.fill]; split <;> simp

/-- That `size` more bytes went to the newest group, after which the next one may have started. -/
inductive Filled (limit size : Nat) (l l' : Ledger) : Prop
  | same (little : l.filled + size < limit / 16) (newest : l'.newest = l.newest) (filled : l'.filled = l.filled + size)
  | next (newest : l'.newest = l.newest + 1) (filled : l'.filled = 0)

theorem fill_filled (limit size : Nat) (l : Ledger) : Filled limit size l (Ledger.fill limit size l).2 := by
  simp only [Ledger.fill]
  split
  · next h => exact .same h rfl rfl
  · exact .next rfl rfl

/-- What `put` leaves, of something that can fit. -/
structure Stored (place : Digest → Fin n) (limit : Nat) (key : index_key) (data : ByteArray) (w : World n)
    (r : Bool × World n) : Prop where
  ok : r.1 = true
  home : Home place r.2
  newest : r.2.ledger.newest = w.ledger.newest ∨ r.2.ledger.newest = w.ledger.newest + 1
  bytes : r.2.ledger.bytes = bytesOf r.2.items
  within : bytesOf r.2.items ≤ limit
  oldest : ∀ x ∈ r.2.items, r.2.ledger.oldest ≤ x.2.group
  order : r.2.ledger.oldest ≤ w.ledger.newest
  filled : Filled limit (memoryOf data) w.ledger r.2.ledger
  items : ∃ g, r.2.items.Perm ((key, ⟨data, w.ledger.newest⟩) :: from' g (w.items.filter fun x => !(key == x.1))) ∧
    Fewest (w.items.filter fun x => !(key == x.1)) (limit - memoryOf data) g

/-- An entry comes first in one list, and somewhere in the other. -/
theorem items_with {w : World n} (hh : Home place w) {key : index_key} {e : Entry} (h : (key, e) ∈ w.items) :
    w.items.Perm ((key, e) :: w.items.filter fun x => !(key == x.1)) := by
  have he : (w.parts (place key.digest)).entries[key]? = some e := (find_iff hh key e).mpr h
  obtain ⟨hp, -⟩ := items_part hh key (w.parts (place key.digest)) [(key, e)] (by simp) (by
    have h1 := Store.insert_perm (w.parts (place key.digest)) key e
    refine List.Perm.trans ?_ h1
    rw [List.perm_ext_iff_of_nodup (Store.nodup _)
      (Store.nodup { (w.parts (place key.digest)) with entries := (w.parts (place key.digest)).entries.insert key e })]
    intro x
    rw [Store.mem_iff, Store.mem_iff
      { (w.parts (place key.digest)) with entries := (w.parts (place key.digest)).entries.insert key e }]
    rw [Entries.getElem?_insert]
    by_cases hk : key = x.1
    · simp [← hk, he]
    · simp [hk])
  rw [show set w.parts (place key.digest) (w.parts (place key.digest)) = w.parts from set_self _ _] at hp
  exact hp

theorem run_newest_part {α β : Type} (place : Digest → Fin n) (key : index_key) (f : UInt64 → Store → β × Store)
    (k : β → Prog n α) (w : World n) :
    (letI := Prog.steps place; newest >>= fun group => Steps.part key.digest (f group) >>= k : Prog n α).run w =
      (k (f w.ledger.newest (w.parts (place key.digest))).1).run
        { w with parts := set w.parts (place key.digest) (f w.ledger.newest (w.parts (place key.digest))).2 } := rfl

/-- The same if it takes the place of something as large. -/
theorem put_run_same (limit : Nat) (key : index_key) (data : ByteArray) (hsize : memoryOf data ≤ limit) (w : World n)
    (hh : Home place w) (hl : Says w.ledger w.items) (hw : bytesOf w.items ≤ limit) {old : Entry}
    (hold : (w.parts (place key.digest)).entries[key]? = some old) (hsame : memoryOf old.data = memoryOf data)
    (hren : Store.renew key { data, group := w.ledger.newest } (w.parts (place key.digest)) =
      (none, (Store.put key { data, group := w.ledger.newest } (w.parts (place key.digest))).2)) :
    Stored place limit key data w ((putP place limit key data).run w) := by
  let _ := Prog.steps place
  let i := place key.digest
  let q := (Store.put key { data, group := w.ledger.newest } (w.parts i)).2
  have hrun : (putP place limit key data).run w =
      (true, { ledger := (Ledger.fill limit (memoryOf data) w.ledger).2, parts := set w.parts i q }) := by
    show Prog.run (put limit key data : Prog n Bool) w = _
    simp only [put]
    rw [ite_eq_right (by omega)]
    refine (run_newest_part place key (fun group => Store.renew key { data, group }) _ w).trans ?_
    rw [hren]; rfl
  rw [hrun]
  obtain ⟨hp, hh'⟩ := items_part hh key q [(key, { data, group := w.ledger.newest })] (by simp) (Store.insert_perm _ _ _)
  rw [List.singleton_append] at hp
  have hb : bytesOf (World.items { w with parts := set w.parts i q }) = bytesOf w.items := by
    rw [bytesOf_perm hp, bytesOf_perm (items_with hh ((find_iff hh key old).mp hold)), bytesOf_cons, bytesOf_cons, hsame]
  obtain ⟨-, f2, f3⟩ := fill_eq limit (memoryOf data) w.ledger
  refine ⟨rfl, hh', f3, ?_, Nat.le_trans (Nat.le_of_eq hb) hw, ?_, ?_, fill_filled .., 0, ?_, ?_⟩
  · show (Ledger.fill _ _ _).2.bytes = _
    rw [fill_bytes]; exact hl.bytes.trans hb.symm
  · intro x hx
    show (Ledger.fill _ _ _).2.oldest ≤ _
    rw [f2]
    rcases List.mem_cons.mp (hp.mem_iff.mp hx) with rfl | hx
    · exact hl.order
    · exact hl.oldest x (List.mem_filter.mp hx).1
  · show (Ledger.fill _ _ _).2.oldest ≤ _
    rw [f2]; exact hl.order
  · refine hp.trans (.of_eq ?_)
    exact congrArg _ (List.filter_eq_self.mpr fun x _ => by simp).symm
  · intro g' ⟨x, _, _, h⟩
    exact absurd h (Nat.not_lt_zero _)

theorem put_run (limit : Nat) (key : index_key) (data : ByteArray) (hsize : memoryOf data ≤ limit) (w : World n)
    (hh : Home place w) (hl : Says w.ledger w.items) (hw : bytesOf w.items ≤ limit) :
    Stored place limit key data w ((putP place limit key data).run w) := by
  let _ := Prog.steps place
  let i := place key.digest
  let s := w.parts i
  rcases renew_eq key { data, group := w.ledger.newest } s with ⟨old, hold, hsame, hren⟩ | hren
  · exact put_run_same limit key data hsize w hh hl hw hold hsame hren
  let w1 : World n := { ledger := { w.ledger with bytes := w.ledger.bytes - (Store.remove key s).1 },
                        parts := set w.parts i (Store.remove key s).2 }
  let r := (reserve limit (memoryOf data) : Prog n _).run w1
  let rest : Prog n Bool := do
    let some group ← (reserve limit (memoryOf data) : Prog n _) | return false
    let old ← Steps.part key.digest (Store.put key { data, group })
    Steps.ledger fun l => ((), (Ledger.fill limit (memoryOf data) { l with bytes := l.bytes - old }).2)
    return true
  have hrun1 : (putP place limit key data).run w = rest.run w1 := by
    show Prog.run (put limit key data : Prog n Bool) w = _
    simp only [put]
    rw [ite_eq_right (by omega)]
    refine (run_newest_part place key (fun group => Store.renew key { data, group }) _ w).trans ?_
    rw [hren]
    change Prog.run (if (Store.remove key s).1 > 0 then _ else _) _ = _
    by_cases h : (Store.remove key s).1 > 0
    · rw [ite_eq_left h]; rfl
    · rw [ite_eq_right h]
      have h0 : (Store.remove key s).1 = 0 := by omega
      show Prog.run rest { ledger := w.ledger, parts := set w.parts i (Store.remove key s).2 } = _
      simp only [w1, h0, Nat.sub_zero]
  have hrun2 : rest.run w1 = match r with
      | (none, w2) => (false, w2)
      | (some group, w2) =>
        let q := Store.put key { data, group } (w2.parts i)
        (true, { ledger := (Ledger.fill limit (memoryOf data) { w2.ledger with bytes := w2.ledger.bytes - q.1 }).2,
                 parts := set w2.parts i q.2 }) := by
    show Prog.run (Prog.bind (reserve limit (memoryOf data)) _) w1 = _
    rw [run_bind, show (reserve limit (memoryOf data) : Prog n _).run w1 = r from rfl]
    generalize r = r
    obtain ⟨_ | _, _⟩ := r <;> rfl
  rw [hrun1, hrun2]
  -- Without the old entry.
  have hrem : (Store.remove key s).2.entries.toList.Perm ([] ++ s.entries.toList.filter fun x => !(key == x.1)) := by
    simp only [Store.remove]
    cases he : s.entries[key]? with
    | none =>
      refine .of_eq (List.filter_eq_self.mpr fun x hx => ?_).symm
      have hx := (Store.mem_iff _ _).mp hx
      by_cases hk : key = x.1
      · rw [← hk, he] at hx; simp at hx
      · simpa using hk
    | some e => exact s.erase_perm key
  obtain ⟨hp1, hh1⟩ := items_part hh key (Store.remove key s).2 [] (by simp) hrem
  rw [List.nil_append] at hp1
  have hi1 : w1.items.Perm (w.items.filter fun x => !(key == x.1)) := hp1
  have hl1 : Says w1.ledger w1.items := by
    refine Says.perm (xs := w.items.filter fun x => !(key == x.1))
      ⟨?_, fun x hx => hl.newest x (List.mem_filter.mp hx).1, fun x hx => hl.oldest x (List.mem_filter.mp hx).1,
        hl.order⟩ hi1
    -- The part's own sum changes by as much as the whole one.
    obtain ⟨others, h1, -⟩ := items_split w i
    have h2 := bytesOf_perm (h1 s)
    have h3 : bytesOf (World.items { w with parts := set w.parts i (Store.remove key s).2 }) = _ :=
      bytesOf_perm (h1 (Store.remove key s).2)
    rw [show set w.parts i s = w.parts from set_self _ _, bytesOf_append] at h2
    rw [bytesOf_append] at h3
    have h4 : (Store.remove key s).2.bytes + (Store.remove key s).1 = s.bytes := remove_bytes key s
    have h5 : bytesOf (World.items { w with parts := set w.parts i (Store.remove key s).2 }) = _ := bytesOf_perm hp1
    have h6 : w.ledger.bytes = bytesOf w.items := hl.bytes
    simp only [Store.bytes] at h4
    show w.ledger.bytes - (Store.remove key s).1 = _
    have h2 : bytesOf w.items = _ := h2
    omega
  have made : MadeRoom place limit (memoryOf data) w1.items w1.ledger r := reserve_run limit (memoryOf data) hsize w1 hh1 hl1
  generalize r = r at made
  obtain ⟨group, w2⟩ := r
  have hgroup : group = some w.ledger.newest := made.group
  subst hgroup
  dsimp only
  obtain ⟨g, hg, hf⟩ := made.items
  have hi2 : w2.items.Perm (from' g (w.items.filter fun x => !(key == x.1))) := hg.trans (hi1.filter _)
  have hno : ∀ x ∈ w2.items, key ≠ x.1 := by
    intro x hx
    have := (List.mem_filter.mp (List.mem_filter.mp (hi2.mem_iff.mp hx)).1).2
    simpa using this
  have hnone : (w2.parts i).entries[key]? = none := by
    cases he : (w2.parts i).entries[key]? with
    | none => rfl
    | some e => exact absurd rfl (hno _ ((find_iff made.home key e).mp he))
  have hq1 : (Store.put key { data, group := w.ledger.newest } (w2.parts i)).1 = 0 := by simp [Store.put, hnone]
  obtain ⟨hp3, hh3⟩ := items_part made.home key (Store.put key { data, group := w.ledger.newest } (w2.parts i)).2
    [(key, { data, group := w.ledger.newest })] (by simp) (Store.insert_perm _ _ _)
  have hself : (w2.items.filter fun x => !(key == x.1)) = w2.items :=
    List.filter_eq_self.mpr fun x hx => by simpa using hno x hx
  rw [hself, List.singleton_append] at hp3
  rw [hq1]
  obtain ⟨-, f2, f3⟩ := fill_eq limit (memoryOf data) { w2.ledger with bytes := w2.ledger.bytes - 0 }
  have hnew : w2.ledger.newest = w.ledger.newest := made.newest
  have hb : bytesOf (World.items { w2 with parts := set w2.parts i (Store.put key { data, group := w.ledger.newest } (w2.parts i)).2 }) =
      memoryOf data + bytesOf w2.items := by rw [bytesOf_perm hp3]; rfl
  have hfits : bytesOf w2.items + memoryOf data ≤ limit := made.fits
  refine ⟨rfl, hh3, ?_, ?_, ?_, ?_, ?_, ?_, g, ?_, ?_⟩
  · rw [← hnew]; exact f3
  · show (Ledger.fill _ _ _).2.bytes = _
    rw [fill_bytes]
    refine Eq.trans ?_ hb.symm
    have : w2.ledger.bytes = bytesOf w2.items + memoryOf data := made.bytes
    show w2.ledger.bytes - 0 = _
    omega
  · exact Nat.le_trans (Nat.le_of_eq hb) (by omega)
  · intro x hx
    show (Ledger.fill _ _ _).2.oldest ≤ _
    rw [f2]
    rcases List.mem_cons.mp (hp3.mem_iff.mp hx) with rfl | hx
    · show w2.ledger.oldest ≤ w.ledger.newest
      rw [← hnew]; exact made.order
    · exact made.oldest x hx
  · show (Ledger.fill _ _ _).2.oldest ≤ _
    rw [f2, ← hnew]; exact made.order
  · have h1 := fill_filled limit (memoryOf data) { w2.ledger with bytes := w2.ledger.bytes - 0 }
    have h2 : w2.ledger.filled = w.ledger.filled := made.filled
    cases h1 with
    | same h3 h4 h5 => exact .same (h2 ▸ h3) (h4.trans hnew) (h5.trans (congrArg (· + _) h2))
    | next h4 h5 => exact .next (h4.trans (congrArg (· + 1) hnew)) h5
  · exact hp3.trans (hi2.cons _)
  · intro g' ⟨x, hx, h⟩
    have := hf g' ⟨x, hi1.mem_iff.mpr hx, h⟩
    have h1 : (from' g' w1.items).Perm (from' g' (w.items.filter fun x => !(key == x.1))) := hi1.filter _
    rwa [bytesOf_perm h1] at this

/-- What a call that reads leaves, and gives. -/
structure Used (place : Digest → Fin n) (limit : Nat) (key : index_key) (w : World n)
    (r : (Option ByteArray × UInt64) × World n) : Prop where
  data : r.1.1 = (w.find place key).map (·.data)
  group : r.1.2 = r.2.ledger.newest
  home : Home place r.2
  newest : r.2.ledger.newest = w.ledger.newest ∨ r.2.ledger.newest = w.ledger.newest + 1
  bytes : r.2.ledger.bytes = w.ledger.bytes
  oldest : r.2.ledger.oldest = w.ledger.oldest
  items : r.2.items.Perm (w.items.map fun x =>
    if x.1 = key then (x.1, { x.2 with group := w.ledger.newest }) else x)
  /-- Nothing changed, or an entry moved to the newest group. -/
  moved : r.2 = w ∨ ∃ e, (key, e) ∈ w.items ∧ Filled limit (memoryOf e.data) w.ledger r.2.ledger ∧
    r.2.items.Perm ((key, { e with group := w.ledger.newest }) :: w.items.filter fun x => !(key == x.1))

theorem use_run (limit : Nat) (key : index_key) (w : World n) (hh : Home place w) (hl : Says w.ledger w.items) :
    Used place limit key w ((useP place limit w.ledger.newest key).run w) := by
  let _ := Prog.steps place
  let i := place key.digest
  have hrun : (useP place limit w.ledger.newest key).run w =
      let q := Store.use w.ledger.newest key (w.parts i)
      if q.1.2 = 0 then ((q.1.1, w.ledger.newest), { w with parts := set w.parts i q.2 })
      else
        let f := Ledger.fill limit q.1.2 w.ledger
        ((q.1.1, f.1), { ledger := f.2, parts := set w.parts i q.2 }) := by
    dsimp only
    by_cases h : (Store.use w.ledger.newest key (w.parts i)).1.2 = 0
    · rw [ite_eq_left h]
      show Prog.run (if (Store.use w.ledger.newest key (w.parts i)).1.2 = 0 then _ else _) _ = _
      rw [ite_eq_left h]; rfl
    · rw [ite_eq_right h]
      show Prog.run (if (Store.use w.ledger.newest key (w.parts i)).1.2 = 0 then _ else _) _ = _
      rw [ite_eq_right h]; rfl
  rw [hrun]
  -- If nothing moves, the map changes nothing.
  have same (h : ∀ e, w.find place key = some e → e.group = w.ledger.newest) :
      (w.items.map fun x => if x.1 = key then (x.1, { x.2 with group := w.ledger.newest }) else x) = w.items := by
    refine (List.map_congr_left fun x hx => ?_).trans (List.map_id _)
    split
    · next hk =>
      have := h x.2 ((find_iff hh key x.2).mpr (by rw [← hk]; exact hx))
      rw [← this]; rfl
    · rfl
  have hfind : w.find place key = (w.parts i).entries[key]? := rfl
  cases he : (w.parts i).entries[key]? with
  | none =>
    have hq : Store.use w.ledger.newest key (w.parts i) = ((none, 0), w.parts i) := by simp [Store.use, he]
    simp only [hq, ite_true]
    rw [show set w.parts i (w.parts i) = w.parts from set_self _ _]
    refine ⟨by rw [hfind, he]; rfl, rfl, hh, .inl rfl, rfl, rfl, ?_, .inl rfl⟩
    rw [same (by simp [hfind, he])]
  | some e =>
    have hin : (key, e) ∈ w.items := (find_iff hh key e).mp he
    by_cases hg : e.group ≥ w.ledger.newest
    · have hq : Store.use w.ledger.newest key (w.parts i) = ((some e.data, 0), w.parts i) := by simp [Store.use, he, hg]
      simp only [hq, ite_true]
      rw [show set w.parts i (w.parts i) = w.parts from set_self _ _]
      refine ⟨by rw [hfind, he]; rfl, rfl, hh, .inl rfl, rfl, rfl, ?_, .inl rfl⟩
      rw [same fun x hx => ?_]
      rw [hfind, he] at hx
      rw [← Option.some.inj hx]
      exact UInt64.le_antisymm (hl.newest _ hin) hg
    · have hq : Store.use w.ledger.newest key (w.parts i) = ((some e.data, memoryOf e.data),
          { (w.parts i) with entries := (w.parts i).entries.insert key { e with group := w.ledger.newest } }) := by
        simp only [Store.use, he, ite_eq_right hg]
      have hpos : ¬ memoryOf e.data = 0 := by simp [memoryOf, overhead]
      simp only [hq, ite_eq_right hpos]
      obtain ⟨f1, f2, f3⟩ := fill_eq limit (memoryOf e.data) w.ledger
      obtain ⟨hp, hh'⟩ := items_part hh key _ [(key, { e with group := w.ledger.newest })] (by simp)
        (Store.insert_perm (w.parts i) key { e with group := w.ledger.newest })
      refine ⟨by rw [hfind, he]; rfl, f1, hh', f3, fill_bytes _ _ _, f2, hp.trans ?_,
        .inr ⟨e, hin, fill_filled _ _ _, hp⟩⟩
      refine List.Perm.trans ?_ ((items_with hh hin).map _).symm
      rw [List.map_cons, ite_eq_left rfl, List.singleton_append]
      refine .of_eq (congrArg _ ?_)
      refine ((List.map_congr_left (g := id) fun x hx => ?_).trans (List.map_id _)).symm
      have := (List.mem_filter.mp hx).2
      exact ite_eq_right fun h => by simp [h] at this

/-! ## The model's index -/

/-- The storage has what an index says, between calls. -/
structure Same (place : Digest → Fin n) (limit : Nat) (w : World n) (ix : storage_index) : Prop where
  home : Home place w
  ledger : Says w.ledger w.items
  small : Small w.items
  within : bytesOf w.items ≤ limit
  limit : ix.limit.toNat = limit
  newest : w.ledger.newest = ix.newest
  items : (w.items.map entryOf).Perm ix.ents

theorem Same.find {limit : Nat} {w : World n} {ix : storage_index} (h : Same place limit w ix) (hw : ix.Wf)
    (key : index_key) : (w.find place key).isSome = index_has ix key := by
  rw [Bool.eq_iff_iff, index_has_iff _ _ hw]
  constructor
  · intro hs
    obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hs
    exact ⟨entryOf (key, e), h.items.mem_iff.mp (List.mem_map_of_mem ((find_iff h.home key e).mp he)), rfl⟩
  · rintro ⟨x, hx, hk⟩
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (h.items.mem_iff.mpr hx)
    have hk : y.1 = key := hk
    subst hk
    rw [(find_iff h.home y.1 y.2).mpr hy]; rfl

/-- The next group may start after a call. -/
theorem Same.start {limit : Nat} {w : World n} {ix : storage_index}
    (h : Same place limit { w with ledger := { w.ledger with newest := ix.newest } } ix)
    (hn : w.ledger.newest = ix.newest + 1) (hlt : ix.newest.toNat + 1 < 2 ^ 64) :
    Same place limit w (index_start_group ix).2 := by
  have h1 : ix.newest ≤ w.ledger.newest := by
    rw [hn, UInt64.le_iff_toNat_le, UInt64.toNat_add]; simp; omega
  exact ⟨h.home, ⟨h.ledger.bytes, fun x hx => UInt64.le_trans (h.ledger.newest x hx) h1, h.ledger.oldest,
    UInt64.le_trans h.ledger.order h1⟩, h.small, h.within, h.limit, hn, h.items⟩

/-- `ix'` is `ix`, or that after the next group starts. -/
def Next (ix ix' : storage_index) : Prop := ix' = ix ∨ ix' = (index_start_group ix).2

theorem Same.next {limit : Nat} {w : World n} {ix : storage_index}
    (h : Same place limit { w with ledger := { w.ledger with newest := ix.newest } } ix)
    (hn : w.ledger.newest = ix.newest ∨ w.ledger.newest = ix.newest + 1) (hlt : ix.newest.toNat + 1 < 2 ^ 64) :
    ∃ ix', Next ix ix' ∧ Same place limit w ix' := by
  rcases hn with hn | hn
  · refine ⟨ix, .inl rfl, ?_⟩
    obtain ⟨l, parts⟩ := w
    have : ({ l with newest := ix.newest } : Ledger) = l := by rw [← hn]
    simpa only [this] using h
  · exact ⟨_, .inr rfl, h.start hn hlt⟩

theorem use_same {limit k : Nat} {last : index_key → Nat} {starts : Nat → Prop} {w : World n} {ix : storage_index}
    (h : Same place limit w ix) (hd : Held ix.limit k last starts ix) (hk : k + 1 < 2 ^ 64) (key : index_key) :
    let r := (useP place limit w.ledger.newest key).run w
    r.1.1.isSome = (index_use ix key).1 ∧ ∃ ix', Next (index_use ix key).2 ix' ∧ Same place limit r.2 ix' := by
  intro r
  have u : Used place limit key w r := use_run limit key w h.home h.ledger
  obtain ⟨h1, h2, h3, h4, h5⟩ := index_use_spec ix key hd.wf hd.keys
  refine ⟨?_, ?_⟩
  · rw [u.data, Option.isSome_map, h.find hd.wf, h1]
  have hb : bytesOf r.2.items = bytesOf w.items := by
    rw [bytesOf_perm u.items]
    simp only [bytesOf, List.map_map]
    congr 1
    refine List.map_congr_left fun x _ => ?_
    simp only [Function.comp]
    split <;> rfl
  have hmem : ∀ x ∈ r.2.items, ∃ y ∈ w.items, x.2.data = y.2.data ∧
      (x.2.group = w.ledger.newest ∨ x.2.group = y.2.group) := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (u.items.mem_iff.mp hx)
    refine ⟨y, hy, ?_⟩
    split
    · exact ⟨rfl, .inl rfl⟩
    · exact ⟨rfl, .inr rfl⟩
  refine Same.next ⟨u.home, ⟨?_, ?_, ?_, ?_⟩, ?_, Nat.le_trans (Nat.le_of_eq hb) h.within, by rw [h5]; exact h.limit, rfl, ?_⟩ ?_ ?_
  · exact (u.bytes.trans h.ledger.bytes).trans hb.symm
  · intro x hx
    obtain ⟨y, hy, -, hg⟩ := hmem x hx
    show x.2.group ≤ (index_use ix key).2.newest
    rw [h4, ← h.newest]
    rcases hg with hg | hg
    · rw [hg]; exact UInt64.le_refl _
    · rw [hg]; exact h.ledger.newest y hy
  · intro x hx
    obtain ⟨y, hy, -, hg⟩ := hmem x hx
    show r.2.ledger.oldest ≤ _
    rw [u.oldest]
    rcases hg with hg | hg
    · rw [hg]; exact h.ledger.order
    · rw [hg]; exact h.ledger.oldest y hy
  · show r.2.ledger.oldest ≤ (index_use ix key).2.newest
    rw [u.oldest, h4, ← h.newest]; exact h.ledger.order
  · intro x hx
    obtain ⟨y, hy, hdat, -⟩ := hmem x hx
    rw [hdat]; exact h.small y hy
  · rw [h2]
    refine (u.items.map _).trans (List.Perm.trans (.of_eq ?_) (h.items.map _))
    rw [List.map_map, List.map_map]
    refine List.map_congr_left fun x _ => ?_
    simp only [Function.comp, used, entryOf, ← h.newest]
    by_cases hk : x.1 = key
    · rw [ite_eq_left hk, ite_eq_left hk]
    · rw [ite_eq_right hk, ite_eq_right hk]
  · rw [h4, ← h.newest]; exact u.newest
  · rw [h4]; have := hd.newest; omega

theorem Same.small_from {xs : List Item} (h : Small xs) (p : Item → Bool) : Small (xs.filter p) :=
  fun x hx => h x (List.mem_filter.mp hx).1

theorem put_same {limit k : Nat} {last : index_key → Nat} {starts : Nat → Prop} {w : World n} {ix : storage_index}
    (h : Same place limit w ix) (hd : Held ix.limit k last starts ix) (hk : k + 1 < 2 ^ 64) (key : index_key)
    (data : ByteArray) (hsmall : memoryOf data < 2 ^ 64) :
    let r := (putP place limit key data).run w
    let p := index_put ix key (memoryOf data).toUInt64
    r.1 = p.1 ∧ ∃ ix', Next p.2 ix' ∧ Same place limit r.2 ix' := by
  intro r p
  let _ := Prog.steps place
  have hsz : (memoryOf data).toUInt64.toNat = memoryOf data := by
    show (UInt64.ofNat _).toNat = _
    rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt hsmall
  have hle : (memoryOf data).toUInt64 ≤ ix.limit ↔ memoryOf data ≤ limit := by
    rw [UInt64.le_iff_toNat_le, hsz, h.limit]
  by_cases hfit : memoryOf data ≤ limit
  case neg =>
    have hr : r = (false, w) := by
      show Prog.run (put limit key data : Prog n Bool) w = _
      simp only [put]
      rw [ite_eq_left (by omega)]; rfl
    have hp : p = (false, ix) := index_put_refused _ _ _ (fun h => hfit (hle.mp h))
    rw [hr, hp]
    exact ⟨rfl, ix, .inl rfl, h⟩
  have s : Stored place limit key data w r := put_run limit key data hfit w h.home h.ledger h.within
  obtain ⟨g, q⟩ := hd.put_spec hk key _ (hle.mpr hfit)
  refine ⟨s.ok.trans q.ok.symm, ?_⟩
  obtain ⟨g', hi, hf⟩ := s.items
  -- The others, in the storage and in the index.
  let F := w.items.filter fun x => !(key == x.1)
  have hF : (F.map entryOf).Perm (ix.ents.filter fun e => e.key != key) := by
    refine List.Perm.trans (.of_eq ?_) (h.items.filter _)
    rw [List.filter_map]
    congr 1
    apply List.filter_congr
    intro x _
    show (!(key == x.1)) = !(x.1 == key)
    rw [Bool.beq_comm]
  have hsF : Small F := Same.small_from h.small _
  have hG (m : Nat) : ((from' m F).map entryOf).Perm
      ((ix.ents.filter fun e => e.key != key).filter fun e => decide (m ≤ e.group.toNat)) := by
    refine List.Perm.trans (.of_eq ?_) (hF.filter _)
    rw [List.filter_map]; rfl
  have hT (m : Nat) : total ((ix.ents.filter fun e => e.key != key).filter fun e => decide (m ≤ e.group.toNat)) =
      bytesOf (from' m F) := by
    exact (total_perm (hG m)).symm.trans (total_entryOf (Same.small_from hsF _))
  have hlim (m : Nat) : bytesOf (from' m F) ≤ limit := by
    rw [← hT, ← h.limit]
    exact Nat.le_trans (total_filter _ _) (Nat.le_trans (total_filter _ _) hd.bytes)
  have hf2 : Fewest F (limit - memoryOf data) g := by
    rintro m ⟨x, hx, h1, h2⟩
    have := q.least m ⟨entryOf x, hF.mem_iff.mp (List.mem_map_of_mem hx), h1, h2⟩
    rw [UInt64.le_iff_toNat_le, sizes_total (limit := ix.limit) (by rw [hT, h.limit]; exact hlim m), hT,
      UInt64.toNat_sub_of_le _ _ (hle.mpr hfit), hsz, h.limit] at this
    omega
  have hents : (index_put ix key (memoryOf data).toUInt64).2.ents =
      ((ix.ents.filter fun e => e.key != key).filter fun e => decide (g ≤ e.group.toNat)) ++
        [⟨key, (memoryOf data).toUInt64, ix.newest⟩] := by
    rw [q.ents, List.filter_filter]
    congr 1
    exact List.filter_congr fun e _ => Bool.and_comm _ _
  have hfit2 : bytesOf (from' g F) ≤ limit - memoryOf data := by
    have := q.bytes
    rw [hents, total_append, hT, h.limit] at this
    simp only [total_cons, total_nil, hsz] at this
    omega
  have hfit1 : bytesOf (from' g' F) ≤ limit - memoryOf data := by
    have := s.within
    rw [bytesOf_perm hi, bytesOf_cons] at this
    have this : memoryOf data + bytesOf (from' g' F) ≤ limit := this
    omega
  have hgg : from' g' F = from' g F := fewest_unique hf hf2 hfit1 hfit2
  have hmem : ∀ x ∈ r.2.items, x = (key, ⟨data, w.ledger.newest⟩) ∨ x ∈ w.items := by
    intro x hx
    rcases List.mem_cons.mp (hi.mem_iff.mp hx) with hx | hx
    · exact .inl hx
    · exact .inr (List.mem_filter.mp (List.mem_filter.mp hx).1).1
  refine Same.next ⟨s.home, ⟨s.bytes, ?_, s.oldest, ?_⟩, ?_, s.within, (congrArg UInt64.toNat q.limit).trans h.limit, rfl, ?_⟩ ?_ ?_
  · intro x hx
    show x.2.group ≤ (index_put ix key _).2.newest
    rw [q.newest, ← h.newest]
    rcases hmem x hx with rfl | hx
    · exact UInt64.le_refl _
    · exact h.ledger.newest x hx
  · show r.2.ledger.oldest ≤ (index_put ix key _).2.newest
    rw [q.newest, ← h.newest]; exact s.order
  · intro x hx
    rcases hmem x hx with rfl | hx
    · exact hsmall
    · exact h.small x hx
  · rw [hents]
    refine (hi.map _).trans ?_
    rw [List.map_cons, show from' g' (w.items.filter fun x => !(key == x.1)) = from' g F from hgg]
    refine List.Perm.trans ?_ List.perm_append_comm
    rw [List.singleton_append]
    refine List.Perm.trans (.of_eq ?_) ((hG g).cons _)
    rw [← h.newest]; rfl
  · rw [q.newest, ← h.newest]; exact s.newest
  · rw [q.newest]; have := hd.newest; omega

/-! ## Any number of calls -/

theorem index_after_append (ix : storage_index) (a b : Array index_event) (k : Nat) (hk : k ≤ a.size) :
    index_after ix (a ++ b) k = index_after ix a k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have : event_at (a ++ b) k = event_at a k := by
      show (a ++ b)[k]! = a[k]!
      rw [getElem!_pos _ k (by simp; omega), getElem!_pos _ k (by omega), Array.getElem_append_left]
    rw [index_after, index_after, ih (by omega), this]

theorem index_after_push (ix : storage_index) (a : Array index_event) (e : index_event) :
    index_after ix (a.push e) (a.push e).size = (index_apply (index_after ix a a.size) e).2 := by
  have h1 : event_at (a.push e) a.size = e := by
    show (a.push e)[a.size]! = e
    simp
  have h2 : index_after ix (a.push e) a.size = index_after ix a a.size := by
    rw [Array.push_eq_append]
    exact index_after_append ix a #[e] a.size (Nat.le_refl _)
  rw [Array.size_push, index_after, h1, h2]

/-- The events of one more call. -/
theorem eventsOf_snoc (place : Digest → Fin n) (limit : Nat) (ops : List Op) (op : Op) (w : World n) :
    eventsOf place limit w (ops ++ [op]) =
      eventsOf place limit w ops ++ eventsOf place limit (ops.foldl (Op.run place limit) w) [op] := by
  induction ops generalizing w with
  | nil => rfl
  | cons o ops ih =>
    simp only [List.cons_append, eventsOf, ih, List.foldl_cons, List.append_assoc]

/-- After one more call, the storage has what the index has after the events of that. -/
theorem one_more {place : Digest → Fin n} {limit : UInt64} {events : Array index_event} {w : World n} (op : Op)
    (hs : op.small) (hk : events.size + 1 < 2 ^ 64)
    (h : Same place limit.toNat w (index_after (index_new limit) events events.size)) :
    let more := (eventsOf place limit.toNat w [op]).toArray
    more.size ≤ 2 ∧ Same place limit.toNat (op.run place limit.toNat w)
      (index_after (index_new limit) (events ++ more) (events ++ more).size) := by
  have hd := inv_after limit events events.size (by omega)
  obtain ⟨last, starts, hd⟩ : ∃ last starts, Held (index_after (index_new limit) events events.size).limit
      events.size last starts (index_after (index_new limit) events events.size) := by
    rw [hd.limit]; exact ⟨_, _, hd⟩
  have step (ix1 : storage_index) (he : (index_apply (index_after (index_new limit) events events.size) op.event).2 = ix1)
      (hn1 : ix1.newest = w.ledger.newest)
      (hx : ∃ ix', Next ix1 ix' ∧ Same place limit.toNat (op.run place limit.toNat w) ix') :
      let more := (eventsOf place limit.toNat w [op]).toArray
      more.size ≤ 2 ∧ Same place limit.toNat (op.run place limit.toNat w)
        (index_after (index_new limit) (events ++ more) (events ++ more).size) := by
    have hp := (index_after_push (index_new limit) events op.event).trans he
    obtain ⟨ix', hn, hx⟩ := hx
    have hents : ix'.ents = ix1.ents := by rcases hn with hn | hn <;> rw [hn] <;> rfl
    -- Ours uses an entry in the group that was the newest before, so a group that starts does so after that.
    have hold : ∀ e, (op.run place limit.toNat w).find place op.key = some e → e.group.toNat ≤ w.ledger.newest.toNat := by
      intro e he
      have hm := hx.items.mem_iff.mp (List.mem_map_of_mem ((find_iff hx.home op.key e).mp he))
      have hg := (inv_after limit (events.push op.event) (events.push op.event).size (by simpa using hk)).groups
      rw [hp, ← hents, hn1] at hg
      exact UInt64.le_iff_toNat_le.mp (hg _ hm)
    have hev : eventsOf place limit.toNat w [op] =
        op.event :: startsOf ((op.run place limit.toNat w).ledger.newest.toNat - w.ledger.newest.toNat) := by
      simp only [eventsOf]
      have hu : groupOf w.ledger.newest.toNat (op.run place limit.toNat w).ledger.newest.toNat
          ((op.run place limit.toNat w).find place op.key) = w.ledger.newest.toNat := by
        cases he : (op.run place limit.toNat w).find place op.key with
        | none => rfl
        | some e => have := hold e he; simp only [groupOf]; omega
      rw [hu, Nat.sub_self]
      simp [startsOf]
    rcases hn with hn | hn
    · have same : (op.run place limit.toNat w).ledger.newest = w.ledger.newest := by rw [hx.newest, hn, hn1]
      have hm : (eventsOf place limit.toNat w [op]).toArray = #[op.event] := by rw [hev, same, Nat.sub_self]; rfl
      rw [hm]
      refine ⟨by simp, ?_⟩
      rw [← Array.push_eq_append, hp, ← hn]; exact hx
    · have other : (op.run place limit.toNat w).ledger.newest.toNat - w.ledger.newest.toNat = 1 := by
        rw [hx.newest, hn, ← hn1]
        show (ix1.newest + 1).toNat - ix1.newest.toNat = 1
        have := hd.newest
        rw [← h.newest, ← hn1] at this
        rw [UInt64.toNat_add]; simp; omega
      have hm : (eventsOf place limit.toNat w [op]).toArray =
          #[op.event, { kind := INDEX_START_GROUP, key := default, size := 0 }] := by rw [hev, other]; rfl
      rw [hm]
      refine ⟨by simp, ?_⟩
      have ha : events ++ #[op.event, { kind := INDEX_START_GROUP, key := default, size := 0 }] =
          (events.push op.event).push { kind := INDEX_START_GROUP, key := default, size := 0 } := by
        apply Array.toList_inj.mp; simp
      rw [ha, index_after_push, hp, index_apply_eq]
      rw [hn] at hx
      exact hx
  cases op with
  | use key =>
    exact step _ (by rw [index_apply_eq]; rfl) ((index_use_spec _ key hd.wf hd.keys).2.2.2.1.trans h.newest.symm)
      (use_same h hd hk key).2
  | put key data =>
    refine step _ (by rw [index_apply_eq]; rfl) (Eq.trans ?_ h.newest.symm) (put_same h hd hk key data (of_decide_eq_true hs)).2
    show (index_put _ key (memoryOf data).toUInt64).2.newest = _
    by_cases hfit : (memoryOf data).toUInt64 ≤ (index_after (index_new limit) events events.size).limit
    · obtain ⟨_, q⟩ := hd.put_spec hk key _ hfit
      exact q.newest
    · rw [index_put_refused _ _ _ hfit]

theorem snoc_induction {α : Type} {motive : List α → Prop} (nil : motive [])
    (append_singleton : ∀ (as : List α) (a : α), motive as → motive (as ++ [a])) (as : List α) : motive as := by
  rw [← List.reverse_reverse as]
  induction as.reverse with
  | nil => exact nil
  | cons a as ih => rw [List.reverse_cons]; exact append_singleton _ a ih

/-- Whatever calls come one after another, the storage has just what the model's index has after their events. -/
theorem runs_the_model (place : Digest → Fin n) (limit : UInt64) (ops : List Op) (hs : ∀ op ∈ ops, op.small)
    (hlen : 2 * ops.length + 2 < 2 ^ 64) :
    let events := (eventsOf place limit.toNat {} ops).toArray
    events.size ≤ 2 * ops.length ∧ Same place limit.toNat (ops.foldl (Op.run place limit.toNat) {})
      (index_after (index_new limit) events events.size) := by
  induction ops using snoc_induction with
  | nil =>
    have h0 : ({} : World n).items = [] := by
      simp only [World.items]
      induction List.finRange n with
      | nil => rfl
      | cons i is ih => rw [List.flatMap_cons, ih]; simp
    refine ⟨Nat.le_refl _, fun i x hx => by simp at hx, ⟨?_, ?_, ?_, UInt64.le_refl _⟩, ?_, ?_, rfl, rfl, ?_⟩ <;> rw [List.foldl_nil, h0]
    · rfl
    · simp
    · simp
    · intro x hx; simp at hx
    · exact Nat.zero_le _
    · exact .of_eq rfl
  | append_singleton ops op ih =>
    rw [List.length_append, List.length_singleton] at hlen
    obtain ⟨h1, h2⟩ := ih (fun o ho => hs o (by simp [ho])) (by omega)
    obtain ⟨m1, m2⟩ := one_more op (hs op (by simp)) (by omega) h2
    have ha : (eventsOf place limit.toNat {} (ops ++ [op])).toArray = (eventsOf place limit.toNat {} ops).toArray ++
        (eventsOf place limit.toNat (ops.foldl (Op.run place limit.toNat) {}) [op]).toArray := by
      rw [eventsOf_snoc]; simp
    rw [ha, List.foldl_append]
    exact ⟨by rw [Array.size_append, List.length_append, List.length_singleton]; omega, m2⟩

/-- After all events, as `index_run` counts them. -/
theorem run_all (ix : storage_index) (events : Array index_event) (hk : events.size < 2 ^ 64) :
    (index_run ix events events.size.toUInt64).2 = index_after ix events events.size := by
  have : events.size.toUInt64.toNat = events.size := by
    show (UInt64.ofNat _).toNat = _
    rw [UInt64.toNat_ofNat']; exact Nat.mod_eq_of_lt hk
  rw [index_run_eq, this]

/-! ## What is read -/

theorem data_iff {w : World n} (hh : Home place w) (key : index_key) (d : ByteArray) :
    w.data place key = some d ↔ ∃ e, (key, e) ∈ w.items ∧ e.data = d := by
  simp only [World.data, Option.map_eq_some_iff, find_iff hh]

/-- A call that reads gets the data, and changes that of no key. -/
theorem use_data (limit : Nat) (key other : index_key) (w : World n) (hh : Home place w) (hl : Says w.ledger w.items) :
    let r := (useP place limit w.ledger.newest key).run w
    r.1.1 = w.data place key ∧ r.2.data place other = w.data place other := by
  intro r
  have u : Used place limit key w r := use_run limit key w hh hl
  refine ⟨u.data, Option.ext fun d => ?_⟩
  rw [data_iff u.home, data_iff hh]
  constructor
  · rintro ⟨e, he, rfl⟩
    obtain ⟨y, hy, he⟩ := List.mem_map.mp (u.items.mem_iff.mp he)
    split at he
    · obtain ⟨h1, h2⟩ := Prod.mk.inj he
      subst h1 h2
      exact ⟨y.2, hy, rfl⟩
    · exact ⟨e, he ▸ hy, rfl⟩
  · rintro ⟨e, he, rfl⟩
    have := u.items.mem_iff.mpr (List.mem_map_of_mem he)
    split at this
    · exact ⟨_, this, rfl⟩
    · exact ⟨_, this, rfl⟩

/-- What is stored is read back, and the data of every other key is what it was, or gone. -/
theorem put_data (limit : Nat) (key other : index_key) (data : ByteArray) (hsize : memoryOf data ≤ limit) (w : World n)
    (hh : Home place w) (hl : Says w.ledger w.items) (hw : bytesOf w.items ≤ limit) :
    let r := (putP place limit key data).run w
    r.2.data place key = some data ∧
      (other ≠ key → r.2.data place other = w.data place other ∨ r.2.data place other = none) := by
  intro r
  have s : Stored place limit key data w r := put_run limit key data hsize w hh hl hw
  obtain ⟨g, hi, -⟩ := s.items
  refine ⟨(data_iff s.home key data).mpr ⟨_, hi.mem_iff.mpr List.mem_cons_self, rfl⟩, fun ho => ?_⟩
  cases h : r.2.data place other with
  | none => exact .inr rfl
  | some d =>
    left
    obtain ⟨e, he, rfl⟩ := (data_iff s.home other d).mp h
    rcases List.mem_cons.mp (hi.mem_iff.mp he) with he | he
    · exact absurd (congrArg Prod.fst he) ho
    · exact ((data_iff hh other e.data).mpr ⟨e, (List.mem_filter.mp (List.mem_filter.mp he).1).1, rfl⟩).symm

end

end Storage
