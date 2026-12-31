module

public import CStyle
public import spec.model.storage.History
public import impl.proofs.spec.model.service.Cas
public import impl.proofs.spec.Shared
import Std.Tactic.Do

/-! What the functions of `model.storage` do, on lists and without loops. -/

open Std.Do
-- `mvcgen` is being renamed `vcgen`, which is still experimental.
set_option linter.deprecated.syntax false

@[expose] public section

/-! ## The entries as a list -/

namespace storage_index

/-- The entries in use. -/
def ents (ix : storage_index) : List index_entry := ix.entries.toList.take ix.n.toNat

/-- The array has room for the entries that `n` says there are. -/
def Wf (ix : storage_index) : Prop := ix.n.toNat ≤ ix.entries.size

end storage_index

theorem take_next (a : Array index_entry) (i : Nat) (h : i < a.size) :
    a.toList.take (i + 1) = a.toList.take i ++ [a[i]!] := by
  rw [List.take_add_one]
  simp [h]

theorem size_modify (a : Array index_entry) (i : Nat) (f : index_entry → index_entry) :
    (a.modify i f).size = a.size := Array.size_modify

theorem get_modify (a : Array index_entry) (i j : Nat) (f : index_entry → index_entry)
    (h : j < a.size) : (a.modify i f)[j]! = if i = j then f a[j]! else a[j]! := by
  rw [getElem!_pos _ j (by rwa [size_modify]), Array.getElem_modify, getElem!_pos _ j h]

theorem take_modify (a : Array index_entry) (i n : Nat) (f : index_entry → index_entry)
    (h : n ≤ i) : (a.modify i f).toList.take n = a.toList.take n := by
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp only [List.length_take, Array.length_toList] at h1
  simp only [List.getElem_take, Array.getElem_toList, Array.getElem_modify]
  rw [ite_eq_right (by omega)]

/-- An entry that a loop over the entries looks at. -/
theorem storage_index.next (ix : storage_index) (hw : ix.Wf) {i : UInt64} (hi : i < ix.n) :
    ix.entries.toList.take (i.toNat + 1) = ix.entries.toList.take i.toNat ++ [ix.entries[i.toNat]!] :=
  take_next _ _ (Nat.lt_of_lt_of_le (UInt64.lt_iff_toNat_lt.mp hi) hw)

theorem index_key_equal_eq (a b : index_key) : index_key_equal a b = decide (a = b) := by
  cases a; cases b
  rename_i r d r' d'
  by_cases h : r = r' <;> simp [index_key_equal, digest_equal_eq, h]

/-- A loop that moves the entries passing `p` to the front, `i` entries into it. -/
structure Kept (ix : storage_index) (p : index_entry → Bool) (now : storage_index) (kept i : UInt64) :
    Prop where
  n : now.n = ix.n
  newest : now.newest = ix.newest
  limit : now.limit = ix.limit
  size : now.entries.size = ix.entries.size
  le : kept.toNat ≤ i.toNat
  i_le : i.toNat ≤ ix.n.toNat
  front : now.entries.toList.take kept.toNat = (ix.entries.toList.take i.toNat).filter p
  back : ∀ j, i.toNat ≤ j → now.entries[j]! = ix.entries[j]!

theorem Kept.start (ix : storage_index) (p) : Kept ix p ix 0 0 :=
  ⟨rfl, rfl, rfl, rfl, by simp, by simp, by simp, fun _ _ => rfl⟩

theorem Kept.skip {ix p now kept i} (h : Kept ix p now kept i) (hw : ix.Wf) (hi : i < ix.n)
    (hp : p ix.entries[i.toNat]! = false) : Kept ix p now kept (i + 1) := by
  obtain ⟨hs, hle⟩ := succ_u64 hi
  have := UInt64.lt_iff_toNat_lt.mp hi
  refine ⟨h.n, h.newest, h.limit, h.size, by have := h.le; omega, by omega, ?_,
    fun j hj => h.back j (by omega)⟩
  rw [hs, ix.next hw hi, h.front]
  simp [hp]

theorem Kept.keep {ix p now kept i} (h : Kept ix p now kept i) (hw : ix.Wf) (hi : i < ix.n)
    (hp : p ix.entries[i.toNat]! = true) :
    Kept ix p (now.modify_entries fun x => x.modify kept.toNat fun _ => now.entries[i.toNat]!)
      (kept + 1) (i + 1) := by
  obtain ⟨hs, hle⟩ := succ_u64 hi
  have hin := UInt64.lt_iff_toNat_lt.mp hi
  have hk := h.le
  have hsz := h.size
  have hw' : ix.n.toNat ≤ ix.entries.size := hw
  have hks : (kept + 1).toNat = kept.toNat + 1 := by
    have := UInt64.toNat_lt ix.n
    rw [UInt64.toNat_add]; simp; omega
  refine ⟨h.n, h.newest, h.limit, ?_, by omega, by omega, ?_, fun j hj => ?_⟩
  · exact Array.size_modify.trans hsz
  · rw [hs, ix.next hw hi, hks, List.filter_append, ← h.front]
    refine (take_next (now.entries.modify kept.toNat fun _ => now.entries[i.toNat]!) _
      (by rw [size_modify]; omega)).trans ?_
    congr 1
    · exact take_modify _ _ _ _ (Nat.le_refl _)
    · show [(now.entries.modify kept.toNat fun _ => now.entries[i.toNat]!)[kept.toNat]!] = _
      rw [get_modify _ _ _ _ (by omega)]
      simp [hp, h.back i.toNat (Nat.le_refl _)]
  · refine Eq.trans ?_ (h.back j (by omega))
    by_cases hj' : j < now.entries.size
    · exact (get_modify _ _ _ _ hj').trans (by simp; omega)
    · have hj2 : ¬ j < (now.entries.modify kept.toNat fun _ => now.entries[i.toNat]!).size := by
        rw [size_modify]; exact hj'
      exact (getElem!_neg _ j hj2).trans (getElem!_neg _ j hj').symm

theorem index_remove_ents (ix : storage_index) (key : index_key) (hw : ix.Wf) :
    let r := (index_remove ix key).2
    r.ents = ix.ents.filter (fun e => e.key != key) ∧ r.Wf ∧ r.newest = ix.newest ∧ r.limit = ix.limit := by
  generalize h : index_remove ix key = r
  apply Id.of_wp_run_eq h
  mvcgen
  invariants
  | inv1 => fun s => ULift.up (ix.n.toNat - s.2.2.toNat)
  | inv2 => ⇓ r => match r with
    | .inl s => ⌜Kept ix (fun e => e.key != key) s.1 s.2.1 s.2.2⌝
    | .inr s => ⌜Kept ix (fun e => e.key != key) s.1 s.2.1 ix.n⌝
  all_goals (try simp only [WhileVariant.eval] at *)
  case vc1 =>
    rename_i s _ now _ kept i hi _ _ _ _ hc hinv
    have hk := hinv.2
    have hi' : s.2.2 < ix.n := by simpa +zetaDelta [hk.n] using hi
    obtain ⟨hs, -⟩ := succ_u64 hi'
    have := UInt64.lt_iff_toNat_lt.mp hi'
    refine ⟨_, rfl, ?_, hk.keep hw hi' ?_⟩
    · have := hinv.1
      simp +zetaDelta [hs] at this ⊢
      omega
    · rw [← hk.back _ (Nat.le_refl _)]
      simpa +zetaDelta [index_key_equal_eq] using hc
  case vc2 =>
    rename_i s _ now _ kept i hi _ _ _ _ hc hinv
    have hk := hinv.2
    have hi' : s.2.2 < ix.n := by simpa +zetaDelta [hk.n] using hi
    obtain ⟨hs, -⟩ := succ_u64 hi'
    have := UInt64.lt_iff_toNat_lt.mp hi'
    refine ⟨_, rfl, ?_, hk.skip hw hi' ?_⟩
    · have := hinv.1
      simp +zetaDelta [hs] at this ⊢
      omega
    · rw [← hk.back _ (Nat.le_refl _)]
      simpa +zetaDelta [index_key_equal_eq] using hc
  case vc5 =>
    rename_i hi hinv
    simp +zetaDelta only [decide_eq_true_eq, UInt64.not_lt] at hi
    have hk := hinv.2
    rw [hk.n] at hi
    rwa [UInt64.le_antisymm (UInt64.le_iff_toNat_le.mpr hk.i_le) hi] at hk
  case vc6 => exact Kept.start ix _
  case vc7 =>
    rename_i s hk
    have h1 := hk.le
    have h2 := hk.size
    have h3 : ix.n.toNat ≤ ix.entries.size := hw
    refine ⟨hk.front, ?_, hk.newest, hk.limit⟩
    show s.2.1.toNat ≤ s.1.entries.size
    omega

theorem index_remove_group_ents (ix : storage_index) (group : uint64_t) (hw : ix.Wf) :
    let r := (index_remove_group ix group).2
    r.ents = ix.ents.filter (fun e => e.group != group) ∧ r.Wf ∧ r.newest = ix.newest ∧ r.limit = ix.limit := by
  generalize h : index_remove_group ix group = r
  apply Id.of_wp_run_eq h
  mvcgen
  invariants
  | inv1 => fun s => ULift.up (ix.n.toNat - s.2.2.toNat)
  | inv2 => ⇓ r => match r with
    | .inl s => ⌜Kept ix (fun e => e.group != group) s.1 s.2.1 s.2.2⌝
    | .inr s => ⌜Kept ix (fun e => e.group != group) s.1 s.2.1 ix.n⌝
  all_goals (try simp only [WhileVariant.eval] at *)
  case vc1 =>
    rename_i s _ now _ kept i hi _ _ _ hc hinv
    have hk := hinv.2
    have hi' : s.2.2 < ix.n := by simpa +zetaDelta [hk.n] using hi
    obtain ⟨hs, -⟩ := succ_u64 hi'
    have := UInt64.lt_iff_toNat_lt.mp hi'
    refine ⟨_, rfl, ?_, hk.keep hw hi' ?_⟩
    · have := hinv.1
      simp +zetaDelta [hs] at this ⊢
      omega
    · rw [← hk.back _ (Nat.le_refl _)]
      simpa +zetaDelta  using hc
  case vc2 =>
    rename_i s _ now _ kept i hi _ _ _ hc hinv
    have hk := hinv.2
    have hi' : s.2.2 < ix.n := by simpa +zetaDelta [hk.n] using hi
    obtain ⟨hs, -⟩ := succ_u64 hi'
    have := UInt64.lt_iff_toNat_lt.mp hi'
    refine ⟨_, rfl, ?_, hk.skip hw hi' ?_⟩
    · have := hinv.1
      simp +zetaDelta [hs] at this ⊢
      omega
    · rw [← hk.back _ (Nat.le_refl _)]
      simpa +zetaDelta  using hc
  case vc5 =>
    rename_i hi hinv
    simp +zetaDelta only [decide_eq_true_eq, UInt64.not_lt] at hi
    have hk := hinv.2
    rw [hk.n] at hi
    rwa [UInt64.le_antisymm (UInt64.le_iff_toNat_le.mpr hk.i_le) hi] at hk
  case vc6 => exact Kept.start ix _
  case vc7 =>
    rename_i s hk
    have h1 := hk.le
    have h2 := hk.size
    have h3 : ix.n.toNat ≤ ix.entries.size := hw
    refine ⟨hk.front, ?_, hk.newest, hk.limit⟩
    show s.2.1.toNat ≤ s.1.entries.size
    omega

/-! ## Looking entries up -/

theorem mem_next {ix : storage_index} (hw : ix.Wf) {i : UInt64} (hi : i < ix.n) {P : index_entry → Prop}
    (h : ∀ e ∈ ix.entries.toList.take i.toNat, P e) (hp : P ix.entries[i.toNat]!) :
    ∀ e ∈ ix.entries.toList.take (i.toNat + 1), P e := by
  rw [ix.next hw hi]
  intro e he
  rcases List.mem_append.mp he with he | he
  · exact h e he
  · rw [List.mem_singleton.mp he]; exact hp

theorem storage_index.at_mem (ix : storage_index) (hw : ix.Wf) {i : UInt64} (hi : i < ix.n) :
    ix.entries[i.toNat]! ∈ ix.ents := by
  have h1 := UInt64.lt_iff_toNat_lt.mp hi
  have h2 : ix.n.toNat ≤ ix.entries.size := hw
  rw [getElem!_pos _ _ (by omega), ents, List.mem_take_iff_getElem]
  exact ⟨i.toNat, by simp; omega, by simp⟩

theorem index_has_iff (ix : storage_index) (k : index_key) (hw : ix.Wf) :
    index_has ix k = true ↔ ∃ e ∈ ix.ents, e.key = k := by
  generalize h : index_has ix k = r
  apply Id.of_wp_run_eq h
  mvcgen
  invariants
  | inv1 => fun s => ULift.up (ix.n.toNat - s.2.2.toNat)
  | inv2 => ⇓ r => match r with
    | .inl s => ⌜s.1 = none ∧ s.2.1 = ix ∧ s.2.2 ≤ ix.n ∧
        ∀ e ∈ ix.entries.toList.take s.2.2.toNat, e.key ≠ k⌝
    | .inr s => ⌜(s.1 = some true ∧ ∃ e ∈ ix.ents, e.key = k) ∨
        (s.1 = none ∧ ∀ e ∈ ix.ents, e.key ≠ k)⌝
  all_goals (try simp only [WhileVariant.eval] at *)
  case vc1 =>
    rename_i s _ _ _ i hi _ _ _ hc hinv
    obtain ⟨-, -, h1, h2, h3⟩ := hinv
    have hi' : s.2.2 < ix.n := by simpa +zetaDelta [h1] using hi
    refine .inl ⟨trivial, _, ix.at_mem hw hi', ?_⟩
    simpa +zetaDelta [index_key_equal_eq, h1] using hc
  case vc2 =>
    rename_i s _ _ _ i hi _ _ _ hc hinv
    obtain ⟨hv, -, h1, h2, h3⟩ := hinv
    have hi' : s.2.2 < ix.n := by simpa +zetaDelta [h1] using hi
    obtain ⟨hs, hle⟩ := succ_u64 hi'
    have := UInt64.lt_iff_toNat_lt.mp hi'
    refine ⟨_, rfl, ?_, trivial, h1, hle, ?_⟩
    · simp +zetaDelta [hs] at hv ⊢
      omega
    · show ∀ e ∈ ix.entries.toList.take (s.2.2 + 1).toNat, _
      rw [hs]
      exact mem_next hw hi' h3 (by simpa +zetaDelta [index_key_equal_eq, h1] using hc)
  case vc5 =>
    rename_i s _ _ now i hi hinv
    obtain ⟨-, -, h1, h2, h3⟩ := hinv
    have hi' : ix.n ≤ s.2.2 := by simpa +zetaDelta [h1] using hi
    rw [UInt64.le_antisymm h2 hi'] at h3
    exact .inr ⟨trivial, h3⟩
  case vc6 => exact ⟨trivial, trivial, by simp [UInt64.le_iff_toNat_le], by simp⟩
  case vc7 =>
    rename_i hx hinv
    rcases hinv with ⟨h1, h2⟩ | ⟨h1, -⟩ <;> rw [h1] at hx <;> simp at hx
    simpa [← hx] using h2
  case vc8 =>
    rename_i hx hinv
    rcases hinv with ⟨h1, -⟩ | ⟨-, h2⟩
    · simp [h1] at hx
    · simpa using h2

/-- The size found is that of an entry for the key, or 0 if there is none. -/
theorem index_size_spec (ix : storage_index) (k : index_key) (hw : ix.Wf) :
    (∃ e ∈ ix.ents, e.key = k ∧ e.size = index_size ix k) ∨
      ((∀ e ∈ ix.ents, e.key ≠ k) ∧ index_size ix k = 0) := by
  generalize h : index_size ix k = r
  apply Id.of_wp_run_eq h
  mvcgen
  invariants
  | inv1 => fun s => ULift.up (ix.n.toNat - s.2.2.toNat)
  | inv2 => ⇓ r => match r with
    | .inl s => ⌜s.1 = none ∧ s.2.1 = ix ∧ s.2.2 ≤ ix.n ∧
        ∀ e ∈ ix.entries.toList.take s.2.2.toNat, e.key ≠ k⌝
    | .inr s => ⌜(∃ e ∈ ix.ents, e.key = k ∧ s.1 = some e.size) ∨
        (s.1 = none ∧ ∀ e ∈ ix.ents, e.key ≠ k)⌝
  all_goals (try simp only [WhileVariant.eval] at *)
  case vc1 =>
    rename_i s _ _ _ i hi _ _ _ hc hinv
    obtain ⟨-, -, h1, h2, h3⟩ := hinv
    have hi' : s.2.2 < ix.n := by simpa +zetaDelta [h1] using hi
    refine .inl ⟨_, ix.at_mem hw hi', ?_, ?_⟩
    · simpa +zetaDelta [index_key_equal_eq, h1] using hc
    · simp +zetaDelta [h1]
  case vc2 =>
    rename_i s _ _ _ i hi _ _ _ hc hinv
    obtain ⟨hv, -, h1, h2, h3⟩ := hinv
    have hi' : s.2.2 < ix.n := by simpa +zetaDelta [h1] using hi
    obtain ⟨hs, hle⟩ := succ_u64 hi'
    have := UInt64.lt_iff_toNat_lt.mp hi'
    refine ⟨_, rfl, ?_, trivial, h1, hle, ?_⟩
    · simp +zetaDelta [hs] at hv ⊢
      omega
    · show ∀ e ∈ ix.entries.toList.take (s.2.2 + 1).toNat, _
      rw [hs]
      exact mem_next hw hi' h3 (by simpa +zetaDelta [index_key_equal_eq, h1] using hc)
  case vc5 =>
    rename_i s _ _ now i hi hinv
    obtain ⟨-, -, h1, h2, h3⟩ := hinv
    have hi' : ix.n ≤ s.2.2 := by simpa +zetaDelta [h1] using hi
    rw [UInt64.le_antisymm h2 hi'] at h3
    exact .inr ⟨trivial, h3⟩
  case vc6 => exact ⟨trivial, trivial, by simp [UInt64.le_iff_toNat_le], by simp⟩
  case vc7 =>
    rename_i hx hinv
    rcases hinv with ⟨e, h1, h2, h3⟩ | ⟨h1, -⟩
    · rw [h3] at hx
      exact .inl ⟨e, h1, h2, Option.some.inj hx⟩
    · simp [h1] at hx
  case vc8 =>
    rename_i hx hinv
    rcases hinv with ⟨e, h1, h2, h3⟩ | ⟨-, h2⟩
    · simp [h3] at hx
    · exact .inr h2

/-- The sizes of entries, added up as the C does. -/
def sizes (es : List index_entry) : UInt64 := es.foldl (· + ·.size) 0

theorem sizes_append (es : List index_entry) (e : index_entry) : sizes (es ++ [e]) = sizes es + e.size := by
  simp [sizes]

theorem index_bytes_eq (ix : storage_index) (hw : ix.Wf) : index_bytes ix = sizes ix.ents := by
  generalize h : index_bytes ix = r
  apply Id.of_wp_run_eq h
  mvcgen
  invariants
  | inv1 => fun s => ULift.up (ix.n.toNat - s.2.toNat)
  | inv2 => ⇓ r => match r with
    | .inl s => ⌜s.2 ≤ ix.n ∧ s.1 = sizes (ix.entries.toList.take s.2.toNat)⌝
    | .inr s => ⌜s.1 = sizes ix.ents⌝
  all_goals (try simp only [WhileVariant.eval] at *)
  case vc1 =>
    rename_i s _ _ i hi _ _ hinv
    obtain ⟨hv, h2, h3⟩ := hinv
    have hi' : s.2 < ix.n := by simpa +zetaDelta using hi
    obtain ⟨hs, hle⟩ := succ_u64 hi'
    have := UInt64.lt_iff_toNat_lt.mp hi'
    refine ⟨_, rfl, ?_, hle, ?_⟩
    · simp +zetaDelta [hs] at hv ⊢
      omega
    · show s.1 + _ = sizes (ix.entries.toList.take (s.2 + 1).toNat)
      rw [hs, ix.next hw hi', sizes_append, h3]
      rfl
  case vc4 =>
    rename_i s _ _ i hi hinv
    obtain ⟨-, h2, h3⟩ := hinv
    have hi' : ix.n ≤ s.2 := by simpa +zetaDelta using hi
    rw [UInt64.le_antisymm h2 hi'] at h3
    exact h3
  case vc5 => exact ⟨by simp [UInt64.le_iff_toNat_le], by simp [sizes]⟩

/-- The group found is no newer than any entry's, and one's own unless it is the newest. -/
theorem index_oldest_spec (ix : storage_index) (hw : ix.Wf) :
    (∀ e ∈ ix.ents, index_oldest ix ≤ e.group) ∧ index_oldest ix ≤ ix.newest ∧
      (index_oldest ix = ix.newest ∨ ∃ e ∈ ix.ents, e.group = index_oldest ix) := by
  generalize h : index_oldest ix = r
  apply Id.of_wp_run_eq h
  mvcgen
  invariants
  | inv1 => fun s => ULift.up (ix.n.toNat - s.2.toNat)
  | inv2 => ⇓ r => match r with
    | .inl s => ⌜s.2 ≤ ix.n ∧ (∀ e ∈ ix.entries.toList.take s.2.toNat, s.1 ≤ e.group) ∧
        s.1 ≤ ix.newest ∧ (s.1 = ix.newest ∨ ∃ e ∈ ix.ents, e.group = s.1)⌝
    | .inr s => ⌜(∀ e ∈ ix.ents, s.1 ≤ e.group) ∧
        s.1 ≤ ix.newest ∧ (s.1 = ix.newest ∨ ∃ e ∈ ix.ents, e.group = s.1)⌝
  all_goals (try simp only [WhileVariant.eval] at *)
  case vc1 =>
    rename_i s _ _ i hi _ _ _ hc hinv
    obtain ⟨hv, h2, h3, h4, h5⟩ := hinv
    have hi' : s.2 < ix.n := by simpa +zetaDelta using hi
    have hc' : ix.entries[s.2.toNat]!.group < s.1 := by simpa +zetaDelta using hc
    obtain ⟨hs, hle⟩ := succ_u64 hi'
    have := UInt64.lt_iff_toNat_lt.mp hi'
    refine ⟨_, rfl, ?_, hle, ?_, UInt64.le_trans (UInt64.le_of_lt hc') h4, .inr ⟨_, ix.at_mem hw hi', rfl⟩⟩
    · simp +zetaDelta [hs] at hv ⊢
      omega
    · show ∀ e ∈ ix.entries.toList.take (s.2 + 1).toNat, ix.entries[s.2.toNat]!.group ≤ e.group
      rw [hs]
      exact mem_next hw hi' (fun e he => UInt64.le_trans (UInt64.le_of_lt hc') (h3 e he)) (UInt64.le_refl _)
  case vc2 =>
    rename_i s _ _ i hi _ _ _ hc hinv
    obtain ⟨hv, h2, h3, h4, h5⟩ := hinv
    have hi' : s.2 < ix.n := by simpa +zetaDelta using hi
    have hc' : s.1 ≤ ix.entries[s.2.toNat]!.group := by simpa +zetaDelta using hc
    obtain ⟨hs, hle⟩ := succ_u64 hi'
    have := UInt64.lt_iff_toNat_lt.mp hi'
    refine ⟨_, rfl, ?_, hle, ?_, h4, h5⟩
    · simp +zetaDelta [hs] at hv ⊢
      omega
    · show ∀ e ∈ ix.entries.toList.take (s.2 + 1).toNat, s.1 ≤ e.group
      rw [hs]
      exact mem_next hw hi' h3 hc'
  case vc5 =>
    rename_i s _ _ i hi hinv
    obtain ⟨-, h2, h3⟩ := hinv
    have hi' : ix.n ≤ s.2 := by simpa +zetaDelta using hi
    rw [UInt64.le_antisymm h2 hi'] at h3
    exact h3
  case vc6 => exact ⟨by simp [UInt64.le_iff_toNat_le], by simp, UInt64.le_refl _, .inl trivial⟩

/-! ## Uses -/

theorem storage_index.length_ents (ix : storage_index) (hw : ix.Wf) : ix.ents.length = ix.n.toNat := by
  have : ix.n.toNat ≤ ix.entries.size := hw
  simp [ents]; omega

theorem storage_index.at_ents (ix : storage_index) (hw : ix.Wf) {i : UInt64} (hi : i < ix.n) :
    ix.ents[i.toNat]? = some ix.entries[i.toNat]! := by
  have h1 := UInt64.lt_iff_toNat_lt.mp hi
  have h2 : ix.n.toNat ≤ ix.entries.size := hw
  rw [getElem!_pos _ _ (by omega)]
  simp [ents, h1]

/-- An entry that a use moved to the newest group. -/
def used (key : index_key) (newest : UInt64) (e : index_entry) : index_entry :=
  if e.key = key then { e with group := newest } else e

theorem use_at (ix : storage_index) (key : index_key) (hw : ix.Wf) (hd : (ix.ents.map (·.key)).Nodup)
    {i : UInt64} (hi : i < ix.n) (hk : ix.entries[i.toNat]!.key = key) (newest : UInt64) :
    (ix.entries.modify i.toNat fun e => { e with group := newest }).toList.take ix.n.toNat =
      ix.ents.map (used key newest) := by
  have hl := ix.length_ents hw
  have hin := UInt64.lt_iff_toNat_lt.mp hi
  have h2 : ix.n.toNat ≤ ix.entries.size := hw
  apply List.ext_getElem (by simp [hl]; omega)
  intro j h3 h4
  simp only [List.length_map, hl] at h4
  have hj : ix.ents[j]'(by omega) = ix.entries[j]'(by omega) := by simp [storage_index.ents]
  rw [getElem!_pos _ _ (by omega)] at hk
  simp only [List.getElem_take, Array.getElem_toList, Array.getElem_modify, List.getElem_map, hj, used]
  by_cases hij : i.toNat = j
  · subst hij; simp [hk]
  · rw [ite_eq_right hij, ite_eq_right]
    intro h
    have := (List.Nodup.getElem_inj (i := i.toNat) (j := j) (hi := by simp [hl]; omega) (hj := by simp [hl]; omega) hd).mp
      (by simp [storage_index.ents, hk, h])
    exact hij this

theorem index_use_spec (ix : storage_index) (key : index_key) (hw : ix.Wf)
    (hd : (ix.ents.map (·.key)).Nodup) :
    let r := index_use ix key
    r.1 = index_has ix key ∧ r.2.ents = ix.ents.map (used key ix.newest) ∧ r.2.Wf ∧
      r.2.newest = ix.newest ∧ r.2.limit = ix.limit := by
  have same : ¬ (∃ e ∈ ix.ents, e.key = key) → ix.ents = ix.ents.map (used key ix.newest) := by
    intro h
    refine ((List.map_congr_left (g := id) fun e he => ?_).trans (List.map_id _)).symm
    exact ite_eq_right fun hk => h ⟨e, he, hk⟩
  generalize h : index_use ix key = r
  apply Id.of_wp_run_eq h
  mvcgen
  invariants
  | inv1 => fun s => ULift.up (ix.n.toNat - s.2.2.toNat)
  | inv2 => ⇓ r => match r with
    | .inl s => ⌜s.1 = none ∧ s.2.1 = ix ∧ s.2.2 ≤ ix.n ∧
        ∀ e ∈ ix.entries.toList.take s.2.2.toNat, e.key ≠ key⌝
    | .inr s => ⌜(∃ r : Bool × storage_index, s.1 = some r ∧ r.1 = index_has ix key ∧
          r.2.ents = ix.ents.map (used key ix.newest) ∧ r.2.Wf ∧
          r.2.newest = ix.newest ∧ r.2.limit = ix.limit) ∨
        (s.1 = none ∧ s.2.1 = ix ∧ ∀ e ∈ ix.ents, e.key ≠ key)⌝
  all_goals (try simp only [WhileVariant.eval] at *)
  case vc1 =>
    rename_i s _ _ _ i hi _ _ _ hc _ hinv
    obtain ⟨-, -, h1, h2, h3⟩ := hinv
    have hi' : s.2.2 < ix.n := by simpa +zetaDelta [h1] using hi
    have hc' : ix.entries[s.2.2.toNat]!.key = key := by
      simpa +zetaDelta [index_key_equal_eq, h1] using hc
    refine .inl ⟨_, rfl, ((index_has_iff ix key hw).mpr ⟨_, ix.at_mem hw hi', hc'⟩).symm, ?_, ?_, ?_, ?_⟩
    · show List.take s.2.1.n.toNat (s.2.1.entries.modify s.2.2.toNat
        fun e => { e with group := s.2.1.newest }).toList = _
      rw [h1]
      exact use_at ix key hw hd hi' hc' _
    · show s.2.1.n.toNat ≤ (s.2.1.entries.modify _ _).size
      rw [size_modify, h1]; exact hw
    · show s.2.1.newest = _
      rw [h1]
    · show s.2.1.limit = _
      rw [h1]
  case vc2 =>
    rename_i s _ _ _ i hi _ _ _ hc hinv
    obtain ⟨hv, -, h1, h2, h3⟩ := hinv
    have hi' : s.2.2 < ix.n := by simpa +zetaDelta [h1] using hi
    obtain ⟨hs, hle⟩ := succ_u64 hi'
    have := UInt64.lt_iff_toNat_lt.mp hi'
    refine ⟨_, rfl, ?_, trivial, h1, hle, ?_⟩
    · simp +zetaDelta [hs] at hv ⊢
      omega
    · show ∀ e ∈ ix.entries.toList.take (s.2.2 + 1).toNat, _
      rw [hs]
      exact mem_next hw hi' h3 (by simpa +zetaDelta [index_key_equal_eq, h1] using hc)
  case vc5 =>
    rename_i s _ _ now i hi hinv
    obtain ⟨-, -, h1, h2, h3⟩ := hinv
    have hi' : ix.n ≤ s.2.2 := by simpa +zetaDelta [h1] using hi
    rw [UInt64.le_antisymm h2 hi'] at h3
    exact .inr ⟨trivial, h1, h3⟩
  case vc6 => exact ⟨trivial, trivial, by simp [UInt64.le_iff_toNat_le], by simp⟩
  case vc7 =>
    rename_i hx hinv
    rcases hinv with ⟨r, h1, h2⟩ | ⟨h1, -⟩
    · rw [h1] at hx
      exact Option.some.inj hx ▸ h2
    · simp [h1] at hx
  case vc8 =>
    rename_i hx hinv
    rcases hinv with ⟨r, h1, -⟩ | ⟨-, h1, h2⟩
    · simp [h1] at hx
    · have hno : ¬ ∃ e ∈ ix.ents, e.key = key := fun ⟨e, he, hk⟩ => h2 e he hk
      rw [h1]
      exact ⟨(Bool.eq_false_iff.mpr fun h => hno ((index_has_iff ix key hw).mp h)).symm, same hno, hw, rfl, rfl⟩

/-! ## Making room -/

theorem index_oldest_mem (ix : storage_index) (hw : ix.Wf) (hg : ∀ e ∈ ix.ents, e.group ≤ ix.newest)
    (hne : ix.ents ≠ []) : ∃ e ∈ ix.ents, e.group = index_oldest ix := by
  obtain ⟨h1, h2, h3 | h3⟩ := index_oldest_spec ix hw
  · obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ hne
    exact ⟨e, he, UInt64.le_antisymm (h3 ▸ hg e he) (h1 e he)⟩
  · exact h3

/-- What making room leaves: the entries of group `g` and newer. -/
structure Room (ix now : storage_index) (g : Nat) : Prop where
  ents : now.ents = ix.ents.filter fun e => decide (g ≤ e.group.toNat)
  wf : now.Wf
  newest : now.newest = ix.newest
  limit : now.limit = ix.limit

/-- No more groups went than had to: with any that went, more than `room` bytes would be left. -/
def Least (es : List index_entry) (room : UInt64) (g : Nat) : Prop :=
  ∀ g' : Nat, (∃ e ∈ es, g' ≤ e.group.toNat ∧ e.group.toNat < g) →
    ¬ sizes (es.filter fun e => decide (g' ≤ e.group.toNat)) ≤ room

theorem Room.start (ix : storage_index) (hw : ix.Wf) : Room ix ix 0 :=
  ⟨by simpa using (List.filter_eq_self.2 fun _ _ => rfl).symm, hw, rfl, rfl⟩

theorem Room.step {ix now g} (h : Room ix now g) (hg : ∀ e ∈ ix.ents, e.group ≤ ix.newest)
    (hne : now.ents ≠ []) {room : UInt64} (hl : Least ix.ents room g) (hc : ¬ sizes now.ents ≤ room) :
    ∃ g', Room ix (index_remove_group now (index_oldest now)).2 g' ∧ Least ix.ents room g' ∧
      (index_remove_group now (index_oldest now)).2.ents.length < now.ents.length := by
  obtain ⟨h1, h2, h3, h4⟩ := index_remove_group_ents now (index_oldest now) h.wf
  have hsub : ∀ e ∈ now.ents, e ∈ ix.ents ∧ g ≤ e.group.toNat := by
    intro e he
    rw [h.ents] at he
    simpa using he
  obtain ⟨m, hm, hmo⟩ := index_oldest_mem now h.wf
    (fun e he => h.newest ▸ hg e (hsub e he).1) hne
  have hold := (index_oldest_spec now h.wf).1
  refine ⟨(index_oldest now).toNat + 1, ⟨?_, h2, h3.trans h.newest, h4.trans h.limit⟩, ?_, ?_⟩
  · rw [h1, h.ents, List.filter_filter]
    apply List.filter_congr
    intro e he
    have hgm := (hsub m hm).2
    rw [hmo] at hgm
    rw [Bool.eq_iff_iff]
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, decide_eq_true_eq]
    constructor
    · rintro ⟨hne, hge⟩
      have := UInt64.le_iff_toNat_le.mp (hold e (by rw [h.ents]; simp [he, hge]))
      have : e.group.toNat ≠ (index_oldest now).toNat := fun h => hne (UInt64.toNat_inj.mp h)
      omega
    · intro hlt
      exact ⟨fun h => by rw [h] at hlt; omega, by omega⟩
  · rintro g' ⟨e, he, h5, h6⟩
    by_cases hin : ∃ e ∈ ix.ents, g' ≤ e.group.toNat ∧ e.group.toNat < g
    · exact hl g' hin
    · have : (ix.ents.filter fun e => decide (g' ≤ e.group.toNat)) = now.ents := by
        rw [h.ents]
        apply List.filter_congr
        intro x hx
        rw [decide_eq_decide]
        constructor
        · intro hgx
          exact Nat.not_lt.mp fun hlt => hin ⟨x, hx, hgx, hlt⟩
        · intro hgx
          have := UInt64.le_iff_toNat_le.mp (hold x (by rw [h.ents]; simp [hx, hgx]))
          omega
      rwa [this]
  · rw [h1]
    exact List.length_filter_lt_length_iff_exists.mpr ⟨m, hm, by simp [hmo]⟩

theorem index_make_room_spec (ix : storage_index) (size : uint64_t) (hw : ix.Wf)
    (hg : ∀ e ∈ ix.ents, e.group ≤ ix.newest) :
    let r := (index_make_room ix size).2
    (∃ g, Room ix r g ∧ Least ix.ents (ix.limit - size) g) ∧ sizes r.ents ≤ ix.limit - size ∧
      (sizes ix.ents ≤ ix.limit - size → r = ix) := by
  generalize h : index_make_room ix size = r
  apply Id.of_wp_run_eq h
  mvcgen
  invariants
  | inv1 => fun s => ULift.up (ix.n.toNat - s.2.2.toNat)
  | inv2 => ⇓ r => match r with
    | .inl s => ⌜s.1 = none ∧ s.2.2 ≤ ix.n ∧ (∃ g, Room ix s.2.1 g ∧ Least ix.ents (ix.limit - size) g) ∧
        s.2.1.ents.length + s.2.2.toNat ≤ ix.n.toNat ∧ (sizes ix.ents ≤ ix.limit - size → s.2.1 = ix)⌝
    | .inr s => ⌜(∀ r, s.1 = some r → r.2 = s.2.1) ∧ (∃ g, Room ix s.2.1 g ∧ Least ix.ents (ix.limit - size) g) ∧
        sizes s.2.1.ents ≤ ix.limit - size ∧ (sizes ix.ents ≤ ix.limit - size → s.2.1 = ix)⌝
  all_goals (try simp only [WhileVariant.eval] at *)
  case vc1 =>
    rename_i s _ _ _ i hi _ _ hc hinv
    obtain ⟨-, -, h2, ⟨g, hr, hl⟩, h4, h5⟩ := hinv
    refine ⟨fun r hr => by rw [← Option.some.inj hr], ⟨g, hr, hl⟩, ?_, h5⟩
    have hc' : index_bytes s.2.1 ≤ s.2.1.limit - size := by simpa +zetaDelta using hc
    rwa [index_bytes_eq _ hr.wf, hr.limit] at hc'
  case vc2 =>
    rename_i s _ _ _ i hi _ _ hc hinv
    obtain ⟨hv, -, h2, ⟨g, hr, hl⟩, h4, h5⟩ := hinv
    have hi' : s.2.2 < ix.n := by simpa +zetaDelta using hi
    have hc' : ¬ index_bytes s.2.1 ≤ s.2.1.limit - size := by simpa +zetaDelta using hc
    rw [index_bytes_eq _ hr.wf, hr.limit] at hc'
    have hne : s.2.1.ents ≠ [] := by
      intro h
      exact hc' (by simp [h, sizes, UInt64.le_iff_toNat_le])
    obtain ⟨g', hr', hl', hlt⟩ := hr.step hg hne hl hc'
    obtain ⟨hs, hle⟩ := succ_u64 hi'
    have := UInt64.lt_iff_toNat_lt.mp hi'
    refine ⟨_, rfl, ?_, trivial, hle, ⟨g', hr', hl'⟩, ?_, fun hf => ?_⟩
    · simp +zetaDelta [hs] at hv ⊢
      omega
    · show (index_remove_group s.2.1 (index_oldest s.2.1)).2.ents.length + (s.2.2 + 1).toNat ≤ _
      omega
    · rw [h5 hf] at hc'
      exact absurd hf hc'
  case vc5 =>
    rename_i s _ _ _ i hi hinv
    obtain ⟨-, h1, h2, h3, h4, h5⟩ := hinv
    have hi' : ix.n ≤ s.2.2 := by simpa +zetaDelta using hi
    have := UInt64.le_iff_toNat_le.mp hi'
    have he : s.2.1.ents = [] := List.eq_nil_of_length_eq_zero (by omega)
    refine ⟨fun r hr => by simp at hr, h3, ?_, h5⟩
    show sizes s.2.1.ents ≤ _
    simp [he, sizes, UInt64.le_iff_toNat_le]
  case vc6 =>
    exact ⟨trivial, by simp [UInt64.le_iff_toNat_le], ⟨0, .start ix hw, fun g' ⟨_, _, _, h⟩ => absurd h (Nat.not_lt_zero _)⟩, by simp [ix.length_ents hw], fun _ => trivial⟩
  case vc7 =>
    rename_i hx hinv
    rw [hinv.1 _ hx]
    exact hinv.2
  case vc8 =>
    rename_i hx hinv
    exact hinv.2

theorem fill_last (a : Array index_entry) (n : Nat) (h : n < a.size) (f g k : index_entry → index_entry) :
    (((a.modify n f).modify n g).modify n k).toList.take (n + 1) = a.toList.take n ++ [k (g (f a[n]!))] := by
  rw [take_next _ _ (by simpa only [size_modify] using h), take_modify _ _ _ _ (Nat.le_refl _),
    take_modify _ _ _ _ (Nat.le_refl _), take_modify _ _ _ _ (Nat.le_refl _),
    get_modify _ _ _ _ (by simpa only [size_modify] using h),
    get_modify _ _ _ _ (by simpa only [size_modify] using h), get_modify _ _ _ _ h]
  simp

theorem index_put_spec (ix : storage_index) (key : index_key) (size : uint64_t) (hs : size ≤ ix.limit)
    (m : storage_index) (hm : (index_make_room (index_remove ix key).2 size).2 = m) (hw : m.Wf)
    (hn : m.n.toNat + 1 < 2 ^ 64) :
    let r := index_put ix key size
    r.1 = true ∧ r.2.ents = m.ents ++ [⟨key, size, m.newest⟩] ∧ r.2.Wf ∧
      r.2.newest = m.newest ∧ r.2.limit = m.limit := by
  have hn1 : (m.n + 1).toNat = m.n.toNat + 1 := by
    rw [UInt64.toNat_add]; simp; omega
  subst hm
  generalize h : index_put ix key size = r
  apply Id.of_wp_run_eq h
  mvcgen
  invariants
  | inv1 => fun s => ULift.up ((index_make_room (index_remove ix key).2 size).2.n.toNat - s.2.toNat)
  | inv2 => ⇓ r => match r with
    | .inl s => ⌜s.2 ≤ (index_make_room (index_remove ix key).2 size).2.n ∧ s.1.size = (index_make_room (index_remove ix key).2 size).2.n.toNat + 1 ∧
        s.1.toList.take s.2.toNat = (index_make_room (index_remove ix key).2 size).2.entries.toList.take s.2.toNat⌝
    | .inr s => ⌜s.1.size = (index_make_room (index_remove ix key).2 size).2.n.toNat + 1 ∧ s.1.toList.take (index_make_room (index_remove ix key).2 size).2.n.toNat = (index_make_room (index_remove ix key).2 size).2.ents⌝
  all_goals (try simp only [WhileVariant.eval] at *)
  case vc1 =>
    rename_i hs'
    exact absurd hs (by simpa using hs')
  case vc2 =>
    rename_i s _ _ i hi _ _ hinv
    obtain ⟨hv, h1, h2, h3⟩ := hinv
    have hi' : s.2 < (index_make_room (index_remove ix key).2 size).2.n := by simpa +zetaDelta using hi
    obtain ⟨hs, hle⟩ := succ_u64 hi'
    have := UInt64.lt_iff_toNat_lt.mp hi'
    refine ⟨_, rfl, ?_, hle, ?_, ?_⟩
    · simp +zetaDelta [hs] at hv ⊢
      omega
    · exact (size_modify _ _ _).trans h2
    · show (s.1.modify s.2.toNat fun _ => (index_make_room (index_remove ix key).2 size).2.entries[s.2.toNat]!).toList.take (s.2 + 1).toNat =
        (index_make_room (index_remove ix key).2 size).2.entries.toList.take (s.2 + 1).toNat
      rw [hs, (index_make_room (index_remove ix key).2 size).2.next hw hi', take_next _ _ (by rw [size_modify]; omega), take_modify _ _ _ _ (Nat.le_refl _),
        h3, get_modify _ _ _ _ (by omega)]
      simp
  case vc5 =>
    rename_i s _ _ i hi hinv
    obtain ⟨-, h1, h2, h3⟩ := hinv
    have hi' : (index_make_room (index_remove ix key).2 size).2.n ≤ s.2 := by simpa +zetaDelta using hi
    rw [UInt64.le_antisymm h1 hi'] at h3
    exact ⟨h2, h3⟩
  case vc6 =>
    refine ⟨by simp [UInt64.le_iff_toNat_le], ?_, by simp⟩
    show (CHeapArray.zeros ((index_make_room (index_remove ix key).2 size).2.n + 1).toNat : Array index_entry).size = _
    rw [hn1]
    simp [CHeapArray.zeros]
  case vc7 =>
    rename_i s hinv
    obtain ⟨h1, h2⟩ := hinv
    have hsz : (index_make_room (index_remove ix key).2 size).2.n.toNat < s.1.size := by omega
    refine ⟨trivial, ?_, ?_, rfl, rfl⟩
    · refine Eq.trans ?_ (h2 ▸ fill_last s.1 _ hsz (fun x => { x with key := key })
        (fun x => { x with size := size })
        fun x => { x with group := (index_make_room (index_remove ix key).2 size).2.newest })
      rw [← hn1]
      rfl
    · show ((index_make_room (index_remove ix key).2 size).2.n + 1).toNat ≤
        (((s.1.modify _ _).modify _ _).modify _ _).size
      rw [size_modify, size_modify, size_modify]
      omega

/-! ## Entry by entry, whatever the index is -/

/-- Whether one of the first `k` entries has the key. -/
def hasTo (es : Array index_entry) (key : index_key) : Nat → Bool
  | 0 => false
  | k + 1 => hasTo es key k || decide (es[k]!.key = key)

/-- The size of the first of them that does, or 0. -/
def sizeTo (es : Array index_entry) (key : index_key) : Nat → UInt64
  | 0 => 0
  | k + 1 => if hasTo es key k then sizeTo es key k else if es[k]!.key = key then es[k]!.size else 0

/-- Their sizes added up. -/
def bytesTo (es : Array index_entry) : Nat → UInt64
  | 0 => 0
  | k + 1 => bytesTo es k + es[k]!.size

theorem to_mono (es : Array index_entry) (key : index_key) {j k : Nat} (h : j ≤ k) (hj : hasTo es key j = true) :
    hasTo es key k = true ∧ sizeTo es key k = sizeTo es key j := by
  induction h with
  | refl => exact ⟨hj, rfl⟩
  | step _ ih => simp [hasTo, sizeTo, ih]

theorem index_has_to (ix : storage_index) (key : index_key) : index_has ix key = hasTo ix.entries key ix.n.toNat := by
  generalize h : index_has ix key = r
  apply Id.of_wp_run_eq h
  mvcgen
  invariants
  | inv1 => fun s => ULift.up (ix.n.toNat - s.2.2.toNat)
  | inv2 => ⇓ r => match r with
    | .inl s => ⌜s.1 = none ∧ s.2.1 = ix ∧ s.2.2 ≤ ix.n ∧ hasTo ix.entries key s.2.2.toNat = false⌝
    | .inr s => ⌜s.1.getD false = hasTo ix.entries key ix.n.toNat⌝
  all_goals (try simp only [WhileVariant.eval] at *)
  case vc1 =>
    rename_i s _ _ _ i hi _ _ _ hc hinv
    obtain ⟨-, -, h1, h2, h3⟩ := hinv
    have hi' : s.2.2 < ix.n := by simpa +zetaDelta [h1] using hi
    have hc' : ix.entries[s.2.2.toNat]!.key = key := by simpa +zetaDelta [index_key_equal_eq, h1] using hc
    exact (to_mono _ _ (UInt64.lt_iff_toNat_lt.mp hi') (by simp [hasTo, hc'])).1.symm
  case vc2 =>
    rename_i s _ _ _ i hi _ _ _ hc hinv
    obtain ⟨hv, -, h1, h2, h3⟩ := hinv
    have hi' : s.2.2 < ix.n := by simpa +zetaDelta [h1] using hi
    have hc' : ix.entries[s.2.2.toNat]!.key ≠ key := by simpa +zetaDelta [index_key_equal_eq, h1] using hc
    obtain ⟨hs, hle⟩ := succ_u64 hi'
    have := UInt64.lt_iff_toNat_lt.mp hi'
    refine ⟨_, rfl, ?_, trivial, h1, hle, ?_⟩
    · simp +zetaDelta [hs] at hv ⊢
      omega
    · show hasTo ix.entries key (s.2.2 + 1).toNat = false
      rw [hs]
      simp [hasTo, h3, hc']
  case vc5 =>
    rename_i s _ _ now i hi hinv
    obtain ⟨-, -, h1, h2, h3⟩ := hinv
    have hi' : ix.n ≤ s.2.2 := by simpa +zetaDelta [h1] using hi
    rw [UInt64.le_antisymm h2 hi'] at h3
    exact h3.symm
  case vc6 => exact ⟨trivial, trivial, by simp [UInt64.le_iff_toNat_le], rfl⟩
  case vc7 =>
    rename_i hx hinv
    simpa [hx] using hinv
  case vc8 =>
    rename_i hx hinv
    simpa [hx] using hinv

theorem index_size_to (ix : storage_index) (key : index_key) : index_size ix key = sizeTo ix.entries key ix.n.toNat := by
  generalize h : index_size ix key = r
  apply Id.of_wp_run_eq h
  mvcgen
  invariants
  | inv1 => fun s => ULift.up (ix.n.toNat - s.2.2.toNat)
  | inv2 => ⇓ r => match r with
    | .inl s => ⌜s.1 = none ∧ s.2.1 = ix ∧ s.2.2 ≤ ix.n ∧ hasTo ix.entries key s.2.2.toNat = false ∧
        sizeTo ix.entries key s.2.2.toNat = 0⌝
    | .inr s => ⌜s.1.getD 0 = sizeTo ix.entries key ix.n.toNat⌝
  all_goals (try simp only [WhileVariant.eval] at *)
  case vc1 =>
    rename_i s _ _ _ i hi _ _ _ hc hinv
    obtain ⟨-, -, h1, h2, h3, h4⟩ := hinv
    have hi' : s.2.2 < ix.n := by simpa +zetaDelta [h1] using hi
    have hc' : ix.entries[s.2.2.toNat]!.key = key := by simpa +zetaDelta [index_key_equal_eq, h1] using hc
    rw [(to_mono ix.entries key (UInt64.lt_iff_toNat_lt.mp hi') (by simp [hasTo, hc'])).2]
    show s.2.1.entries[s.2.2.toNat]!.size = _
    simp [sizeTo, h3, hc', h1]
  case vc2 =>
    rename_i s _ _ _ i hi _ _ _ hc hinv
    obtain ⟨hv, -, h1, h2, h3, h4⟩ := hinv
    have hi' : s.2.2 < ix.n := by simpa +zetaDelta [h1] using hi
    have hc' : ix.entries[s.2.2.toNat]!.key ≠ key := by simpa +zetaDelta [index_key_equal_eq, h1] using hc
    obtain ⟨hs, hle⟩ := succ_u64 hi'
    have := UInt64.lt_iff_toNat_lt.mp hi'
    refine ⟨_, rfl, ?_, trivial, h1, hle, ?_⟩
    · simp +zetaDelta [hs] at hv ⊢
      omega
    · show hasTo ix.entries key (s.2.2 + 1).toNat = false ∧ sizeTo ix.entries key (s.2.2 + 1).toNat = 0
      rw [hs]
      simp [hasTo, sizeTo, h3, hc']
  case vc5 =>
    rename_i s _ _ now i hi hinv
    obtain ⟨-, -, h1, h2, h3, h4⟩ := hinv
    have hi' : ix.n ≤ s.2.2 := by simpa +zetaDelta [h1] using hi
    rw [UInt64.le_antisymm h2 hi'] at h4
    exact h4.symm
  case vc6 => exact ⟨trivial, trivial, by simp [UInt64.le_iff_toNat_le], rfl, rfl⟩
  case vc7 =>
    rename_i hx hinv
    simpa [hx] using hinv
  case vc8 =>
    rename_i hx hinv
    simpa [hx] using hinv

theorem index_bytes_to (ix : storage_index) : index_bytes ix = bytesTo ix.entries ix.n.toNat := by
  generalize h : index_bytes ix = r
  apply Id.of_wp_run_eq h
  mvcgen
  invariants
  | inv1 => fun s => ULift.up (ix.n.toNat - s.2.toNat)
  | inv2 => ⇓ r => match r with
    | .inl s => ⌜s.2 ≤ ix.n ∧ s.1 = bytesTo ix.entries s.2.toNat⌝
    | .inr s => ⌜s.1 = bytesTo ix.entries ix.n.toNat⌝
  all_goals (try simp only [WhileVariant.eval] at *)
  case vc1 =>
    rename_i s _ _ i hi _ _ hinv
    obtain ⟨hv, h2, h3⟩ := hinv
    have hi' : s.2 < ix.n := by simpa +zetaDelta using hi
    obtain ⟨hs, hle⟩ := succ_u64 hi'
    have := UInt64.lt_iff_toNat_lt.mp hi'
    refine ⟨_, rfl, ?_, hle, ?_⟩
    · simp +zetaDelta [hs] at hv ⊢
      omega
    · show s.1 + _ = bytesTo ix.entries (s.2 + 1).toNat
      rw [hs, bytesTo, h3]
      rfl
  case vc4 =>
    rename_i s _ _ i hi hinv
    obtain ⟨-, h2, h3⟩ := hinv
    have hi' : ix.n ≤ s.2 := by simpa +zetaDelta using hi
    rw [UInt64.le_antisymm h2 hi'] at h3
    exact h3
  case vc5 => exact ⟨by simp [UInt64.le_iff_toNat_le], rfl⟩

/-! ## Sizes without overflow -/

/-- The sizes of entries added up, as a number of any size. -/
def total (es : List index_entry) : Nat := es.foldr (·.size.toNat + ·) 0

@[simp] theorem total_nil : total [] = 0 := rfl
@[simp] theorem total_cons (e : index_entry) (es : List index_entry) : total (e :: es) = e.size.toNat + total es := rfl

theorem total_append (a b : List index_entry) : total (a ++ b) = total a + total b := by
  induction a with
  | nil => simp
  | cons e a ih => simp [ih, Nat.add_assoc]

theorem total_filter (es : List index_entry) (p : index_entry → Bool) : total (es.filter p) ≤ total es := by
  induction es with
  | nil => simp
  | cons e es ih => cases h : p e <;> simp [h] <;> omega

theorem total_filter_le {es : List index_entry} {p q : index_entry → Bool} (h : ∀ e ∈ es, p e = true → q e = true) :
    total (es.filter p) ≤ total (es.filter q) := by
  have : es.filter p = (es.filter q).filter p := by
    rw [List.filter_filter]
    refine List.filter_congr fun e he => ?_
    cases hp : p e
    · rfl
    · simp [h e he hp]
  rw [this]
  exact total_filter _ _

theorem sizes_toNat (es : List index_entry) : (sizes es).toNat = total es % 2 ^ 64 := by
  have : ∀ (es : List index_entry) (a : UInt64), (es.foldl (· + ·.size) a).toNat = (a.toNat + total es) % 2 ^ 64 := by
    intro es
    induction es with
    | nil => intro a; simp
    | cons e es ih =>
      intro a
      rw [List.foldl_cons, ih, UInt64.toNat_add, total_cons]
      omega
  simpa [sizes] using this es 0

theorem sizes_total {es : List index_entry} {limit : UInt64} (h : total es ≤ limit.toNat) :
    (sizes es).toNat = total es := by
  have := UInt64.toNat_lt limit
  rw [sizes_toNat]; exact Nat.mod_eq_of_lt (by omega)
