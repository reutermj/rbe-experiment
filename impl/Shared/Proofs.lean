module

public import impl.Shared
public import Std.Data.TreeMap.Lemmas

/-! What `impl.Shared` keeps stays within its limits, and what it does not keep any more it says to remove. -/

@[expose] public section

namespace Shared

/-- What can happen to the state. -/
inductive Op where
  | add (k : Kept)
  | use (digest : Digest) (executable : Bool)
  | forget (k : Kept)
  | shrink

/-- Gives the files to remove, too. -/
def Op.run (s : State) : Op → List Kept × State
  | add k => s.add k
  | use digest executable => let ((_, gone), s) := s.use digest executable; (gone, s)
  | forget k => s.forget k
  | shrink => s.shrink

/-- What came of some of them, one after the other. -/
def after (ops : List Op) : State := ops.foldl (fun s op => (op.run s).2) {}

/-- Whether a file is kept. -/
def State.Keeps (s : State) (k : Kept) : Prop := k ∈ s.young.all ∨ k ∈ s.old.all

def sizes (l : List (UInt64 × Kept)) : Nat := (l.map (·.2.size)).sum

/-- What the files of a generation take. -/
def Generation.total (g : Generation) : Nat := sizes g.files.toList

theorem sizes_perm {a b : List (UInt64 × Kept)} (h : a.Perm b) : sizes a = sizes b := (h.map _).sum_nat

theorem nodup (t : Std.TreeMap UInt64 Kept) : t.toList.Nodup :=
  t.distinct_keys_toList.imp fun h he => by simp [he] at h

theorem sizes_erase {t : Std.TreeMap UInt64 Kept} {key : UInt64} {k : Kept} (h : t[key]? = some k) :
    sizes t.toList = k.size + sizes (t.erase key).toList := by
  have hp : t.toList.Perm ((key, k) :: (t.erase key).toList) := by
    rw [List.perm_ext_iff_of_nodup (nodup t)]
    · intro ⟨a, b⟩
      simp only [List.mem_cons, Std.TreeMap.mem_toList_iff_getElem?_eq_some, Std.TreeMap.getElem?_erase, Prod.mk.injEq,
        Std.LawfulEqCmp.compare_eq_iff_eq]
      by_cases ha : key = a
      · subst ha; simp [h, eq_comm]
      · simp [ha, Ne.symm ha]
    · refine List.nodup_cons.mpr ⟨?_, nodup _⟩
      simp [Std.TreeMap.mem_toList_iff_getElem?_eq_some]
  rw [sizes_perm hp]; simp [sizes]

theorem sizes_insert {t : Std.TreeMap UInt64 Kept} {key : UInt64} (k : Kept) (h : t[key]? = none) :
    sizes (t.insert key k).toList = k.size + sizes t.toList := by
  rw [sizes_erase (t := t.insert key k) (key := key) (k := k) (by simp)]
  congr 1
  refine sizes_perm ((List.perm_ext_iff_of_nodup (nodup _) (nodup _)).mpr fun ⟨a, b⟩ => ?_)
  simp only [Std.TreeMap.mem_toList_iff_getElem?_eq_some, Std.TreeMap.getElem?_erase, Std.TreeMap.getElem?_insert,
    Std.LawfulEqCmp.compare_eq_iff_eq]
  by_cases ha : key = a
  · subst ha; simp [h]
  · simp [ha]

/-- A generation knows what it takes, and that is not too much. -/
structure Generation.Good (g : Generation) : Prop where
  total : g.total = g.bytes
  bytes : g.bytes ≤ maxBytes / 2
  files : g.files.size ≤ maxFiles / 2

theorem good_empty : ({} : Generation).Good := ⟨rfl, by simp, by simp⟩

theorem Generation.Good.insert {g : Generation} (h : g.Good) {key : UInt64} {k : Kept} (hk : g.files[key]? = none)
    (hr : g.hasRoom k.size = true) : (g.insert key k).Good := by
  simp only [hasRoom, Bool.and_eq_true, decide_eq_true_eq] at hr
  refine ⟨?_, hr.1, ?_⟩
  · have : sizes g.files.toList = g.bytes := h.total
    change sizes (g.files.insert key k).toList = g.bytes + k.size
    rw [sizes_insert k hk]; omega
  · have := Std.TreeMap.size_insert_le (t := g.files) (k := key) (v := k)
    simp only [Generation.insert]; omega

theorem Generation.Good.erase {g : Generation} (h : g.Good) (key : UInt64) : (g.erase key).Good := by
  unfold Generation.erase
  split
  · exact h
  · rename_i k hk
    have h1 : sizes g.files.toList = g.bytes := h.total; have h2 := h.bytes; have h3 := h.files
    have := Std.TreeMap.size_erase_le (t := g.files) (k := key)
    rw [sizes_erase hk] at h1
    refine ⟨?_, ?_, ?_⟩
    · change sizes (g.files.erase key).toList = g.bytes - k.size; omega
    · change g.bytes - k.size ≤ _; omega
    · change (g.files.erase key).size ≤ _; omega

def State.Good (s : State) : Prop := s.young.Good ∧ s.old.Good

theorem State.Good.insert {s : State} (h : s.Good) {key : UInt64} (k : Kept) (hk : s.young.files[key]? = none) :
    (s.insert key k).2.Good := by
  unfold State.insert
  split
  · rename_i hr; exact ⟨h.1.insert hk hr, h.2⟩
  · split
    · rename_i hr; exact ⟨good_empty.insert (by simp) hr, h.1⟩
    · exact h

theorem Generation.Good.without {g : Generation} (h : g.Good) (k : Kept) : (g.without k).2.Good := by
  simp only [Generation.without]
  split
  · exact h
  · split
    · exact h.erase _
    · exact h

theorem good_run {s : State} (h : s.Good) (op : Op) : (op.run s).2.Good := by
  cases op with
  | add k =>
    simp only [Op.run, State.add]
    split
    · exact h
    · rename_i hc
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, Std.TreeMap.contains_eq_isSome_getElem?,
        Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hc
      exact h.insert k hc.1
  | use d e =>
    simp only [Op.run, State.use]
    split
    · exact h
    · rename_i hy
      split
      · exact h
      · exact State.Good.insert (s := { s with old := s.old.erase _ }) ⟨h.1, h.2.erase _⟩ _ hy
  | forget k => exact ⟨h.1.without k, h.2.without k⟩
  | shrink => exact ⟨good_empty, h.1⟩

theorem good_after (ops : List Op) : (after ops).Good := by
  have : ∀ (ops : List Op) (s : State), s.Good → (ops.foldl (fun s op => (op.run s).2) s).Good := by
    intro ops
    induction ops with
    | nil => exact fun _ h => h
    | cons op ops ih => exact fun s h => ih _ (good_run h op)
  exact this ops {} ⟨good_empty, good_empty⟩

theorem within_the_limits (ops : List Op) :
    (after ops).young.total + (after ops).old.total ≤ maxBytes ∧
      (after ops).young.files.size + (after ops).old.files.size ≤ maxFiles := by
  obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ := good_after ops
  simp only [maxBytes, maxFiles] at *
  omega

/-! ## No file is left behind -/

theorem mem_all {g : Generation} {k : Kept} : k ∈ g.all ↔ ∃ key : UInt64, g.files[key]? = some k := by
  rw [Generation.all, List.mem_map]
  constructor
  · rintro ⟨⟨a, b⟩, h, rfl⟩; exact ⟨a, Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp h⟩
  · rintro ⟨a, h⟩; exact ⟨(a, k), Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr h, rfl⟩

theorem mem_insert {g : Generation} {key : UInt64} (new : Kept) (h : g.files[key]? = none) {k : Kept} :
    k ∈ (g.insert key new).all ↔ k = new ∨ k ∈ g.all := by
  simp only [mem_all, Generation.insert, Std.TreeMap.getElem?_insert, Std.LawfulEqCmp.compare_eq_iff_eq]
  constructor
  · rintro ⟨a, ha⟩
    split at ha
    · exact .inl (Option.some.inj ha).symm
    · exact .inr ⟨a, ha⟩
  · rintro (rfl | ⟨a, ha⟩)
    · exact ⟨key, by simp⟩
    · refine ⟨a, ?_⟩
      rw [ite_eq_right (by rintro rfl; simp [h] at ha)]; exact ha

theorem mem_erase {g : Generation} {key : UInt64} {there k : Kept} (h : g.files[key]? = some there)
    (hk : k ∈ g.all) : k = there ∨ k ∈ (g.erase key).all := by
  simp only [mem_all, Generation.erase, h, Std.TreeMap.getElem?_erase, Std.LawfulEqCmp.compare_eq_iff_eq] at hk ⊢
  obtain ⟨a, ha⟩ := hk
  by_cases he : key = a
  · subst he; exact .inl (Option.some.inj (ha.symm.trans h))
  · exact .inr ⟨a, by simp [he, ha]⟩

theorem insert_loses_none {s : State} {key : UInt64} (new : Kept) (h : s.young.files[key]? = none) {k : Kept}
    (hk : k = new ∨ s.Keeps k) : (s.insert key new).2.Keeps k ∨ k ∈ (s.insert key new).1 := by
  unfold State.insert
  split
  · simp only [State.Keeps, mem_insert new h, List.not_mem_nil, or_false] at hk ⊢
    rcases hk with hk | hk | hk
    · exact .inl (.inl hk)
    · exact .inl (.inr hk)
    · exact .inr hk
  · split
    · simp only [State.Keeps, mem_insert (g := {}) (key := key) new (by simp)] at hk ⊢
      rcases hk with hk | hk | hk
      · exact .inl (.inl (.inl hk))
      · exact .inl (.inr hk)
      · exact .inr hk
    · simp only [List.mem_singleton]
      exact hk.symm

theorem without_loses_none {g : Generation} (x : Kept) {k : Kept} (hk : k ∈ g.all) :
    k ∈ (g.without x).2.all ∨ k ∈ (g.without x).1 := by
  simp only [Generation.without]
  split
  · exact .inl hk
  · rename_i there h
    split
    · rcases mem_erase h hk with rfl | hk
      · exact .inr (by simp)
      · exact .inl hk
    · exact .inl hk

theorem loses_none (s : State) (op : Op) (k : Kept) (hk : op = .add k ∨ s.Keeps k) :
    (op.run s).2.Keeps k ∨ k ∈ (op.run s).1 := by
  cases op with
  | add new =>
    have hk : k = new ∨ s.Keeps k := hk.imp_left fun h => by cases h; rfl
    simp only [Op.run, State.add]
    split
    · simpa using hk.symm
    · rename_i hc
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true, Std.TreeMap.contains_eq_isSome_getElem?,
        Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hc
      exact insert_loses_none new hc.1 hk
  | use d e =>
    have hk : s.Keeps k := hk.resolve_left (by simp)
    simp only [Op.run, State.use]
    split
    · exact .inl hk
    · rename_i hy
      split
      · exact .inl hk
      · rename_i there ho
        refine insert_loses_none (s := { s with old := s.old.erase _ }) there hy ?_
        rcases hk with hk | hk
        · exact .inr (.inl hk)
        · exact (mem_erase ho hk).imp_right .inr
  | forget x =>
    have hk : s.Keeps k := hk.resolve_left (by simp)
    simp only [Op.run, State.forget, State.Keeps, List.mem_append]
    rcases hk with hk | hk
    · rcases without_loses_none x hk with h | h <;> simp [h]
    · rcases without_loses_none x hk with h | h <;> simp [h]
  | shrink =>
    have hk : s.Keeps k := hk.resolve_left (by simp)
    exact hk.symm.symm.imp .inr id

theorem use_gives {s : State} {digest : Digest} {executable : Bool} {k : Kept}
    (h : (s.use digest executable).1.1 = some k) : k.digest = digest ∧ k.executable = executable := by
  simp only [State.use] at h
  split at h
  · split at h
    · rename_i hs; cases h; simpa using hs
    · cases h
  · split at h
    · cases h
    · split at h
      · rename_i hs; cases h; simpa using hs
      · cases h

end Shared
