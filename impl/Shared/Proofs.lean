module

public import impl.Shared
public import Std.Data.TreeMap.Lemmas

/-! What `impl.Shared` keeps stays within its limits. -/

@[expose] public section

namespace Shared

/-- What can happen to the state. -/
inductive Op where
  | add (k : Kept)
  | use (digest : Digest) (executable : Bool)
  | forget (k : Kept)

def Op.run (s : State) : Op → State
  | add k => (s.add k).2
  | use digest executable => (s.use digest executable).2
  | forget k => s.forget k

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

theorem good_run {s : State} (h : s.Good) (op : Op) : (op.run s).Good := by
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
  | forget k =>
    simp only [Op.run, State.forget]
    constructor
    · simp only; split
      · exact h.1.erase _
      · exact h.1
    · simp only; split
      · exact h.2.erase _
      · exact h.2

theorem within_the_limits (ops : List Op) : let s := ops.foldl Op.run {}
    s.young.total + s.old.total ≤ maxBytes ∧ s.young.files.size + s.old.files.size ≤ maxFiles := by
  have : ∀ (ops : List Op) (s : State), s.Good → (ops.foldl Op.run s).Good := by
    intro ops
    induction ops with
    | nil => exact fun _ h => h
    | cons op ops ih => exact fun s h => ih _ (good_run h op)
  obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6⟩ := this ops {} ⟨good_empty, good_empty⟩
  simp only [maxBytes, maxFiles] at *
  omega

end Shared
