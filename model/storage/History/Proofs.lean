module

public import CStyle
public import model.storage.Index.Proofs
import Std.Tactic.Do

/-! Histories of the index, one event at a time, and what holds after each. -/

open Std.Do
-- `mvcgen` is being renamed `vcgen`, which is still experimental.
set_option linter.deprecated.syntax false

@[expose] public section

/-! ## One event at a time -/

theorem room {n : uint64_t} (hn : n ≠ 0xffffffffffffffff) : n.toNat + 1 < 2 ^ 64 := by
  have h1 := UInt64.toNat_lt n
  have h2 : n.toNat ≠ 18446744073709551615 := fun h => hn (UInt64.toNat_inj.mp h)
  omega

theorem next_toNat {n : uint64_t} (hn : n ≠ 0xffffffffffffffff) : (n + 1).toNat = n.toNat + 1 := by
  have h1 := UInt64.toNat_lt n
  have h2 : n.toNat ≠ 18446744073709551615 := fun h => hn (UInt64.toNat_inj.mp h)
  rw [UInt64.toNat_add]
  simp
  omega

/-- Whether event `s`, counted from 1, is one of the first `k` and started a group, if `p` says which do, counted
from 0. The first group starts at 0. -/
def started (p : Nat → Prop) (k s : Nat) : Prop := s = 0 ∨ ∃ i < k, s = i + 1 ∧ p i

theorem started_next {p : Nat → Prop} {k s : Nat} (h : started p (k + 1) s) : started p k s ∨ (s = k + 1 ∧ p k) := by
  rcases h with h | ⟨i, hi, rfl, hk⟩
  · exact .inl (.inl h)
  · by_cases he : i = k
    · subst he; exact .inr ⟨rfl, hk⟩
    · exact .inl (.inr ⟨i, by omega, rfl, hk⟩)

/-- As the properties check it. -/
theorem started_of {p : Nat → Prop} {n s : uint64_t} (h1 : ¬ s > n) (h2 : s > 0 → p (s - 1).toNat) :
    started p n.toNat s.toNat := by
  by_cases h0 : s = 0
  · exact .inl (by simp [h0])
  have hp : 0 < s.toNat := Nat.pos_of_ne_zero fun h => h0 (UInt64.toNat_inj.mp h)
  have h3 := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp h1)
  have h4 : (s - 1).toNat = s.toNat - 1 := by
    rw [UInt64.toNat_sub_of_le _ _ (show 1 ≤ s from UInt64.le_iff_toNat_le.mpr hp)]; rfl
  exact .inr ⟨s.toNat - 1, by omega, by omega, h4 ▸ h2 (UInt64.lt_iff_toNat_lt.mpr hp)⟩

section
variable {S : Type} [CArray S index_event]

/-- Event `k`, counted from 0. -/
def event_at (events : S) (k : Nat) : index_event := CArray.get events k

/-- The index after `k` events. -/
def index_after (ix : storage_index) (events : S) : Nat → storage_index
  | 0 => ix
  | k + 1 => (index_apply (index_after ix events k) (event_at events k)).2

/-- Which of the first `k` events used `key` last. -/
def used_after (limit : UInt64) (events : S) (key : index_key) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    if (index_apply (index_after (index_new limit) events k) (event_at events k)).1 = true ∧
        (event_at events k).key = key then k + 1
    else used_after limit events key k

theorem used_after_le (limit : UInt64) (events : S) (key : index_key) (k : Nat) :
    used_after limit events key k ≤ k := by
  induction k with
  | zero => simp [used_after]
  | succ k ih => rw [used_after]; split <;> omega

theorem event_at_toNat (events : S) (i : UInt64) :
    event_at events i.toNat = CArray.get events i.toNat := by
  rfl

theorem index_run_eq (ix : storage_index) (events : S) (n : uint64_t) :
    (index_run ix events n).2 = index_after ix events n.toNat := by
  generalize h : index_run ix events n = r
  apply Id.of_wp_run_eq h
  mvcgen
  invariants
  | inv1 => fun s => ULift.up (n.toNat - s.2.toNat)
  | inv2 => ⇓ r => match r with
    | .inl s => ⌜s.2 ≤ n ∧ s.1 = index_after ix events s.2.toNat⌝
    | .inr s => ⌜s.1 = index_after ix events n.toNat⌝
  all_goals (try simp only [WhileVariant.eval] at *)
  case vc1 =>
    rename_i s _ _ i hi _ _ hinv
    obtain ⟨hv, h1, h2⟩ := hinv
    have hi' : s.2 < n := by simpa +zetaDelta using hi
    obtain ⟨hs, hle⟩ := succ_u64 hi'
    have := UInt64.lt_iff_toNat_lt.mp hi'
    refine ⟨_, rfl, ?_, hle, ?_⟩
    · simp +zetaDelta [hs] at hv ⊢
      omega
    · show _ = index_after ix events (s.2 + 1).toNat
      rw [hs, index_after, ← h2, event_at_toNat]
      rfl
  case vc4 =>
    rename_i s _ _ i hi hinv
    obtain ⟨-, h1, h2⟩ := hinv
    have hi' : n ≤ s.2 := by simpa +zetaDelta using hi
    rw [UInt64.le_antisymm h1 hi'] at h2
    exact h2
  case vc5 => exact ⟨by simp [UInt64.le_iff_toNat_le], by simp [index_after]⟩

theorem index_last_use_eq (limit : uint64_t) (events : S) (n : uint64_t) (key : index_key) :
    (index_last_use limit events n key).toNat = used_after limit events key n.toNat := by
  generalize h : index_last_use limit events n key = r
  apply Id.of_wp_run_eq h
  mvcgen
  invariants
  | inv1 => fun s => ULift.up (n.toNat - s.2.2.2.toNat)
  | inv2 => ⇓ r => match r with
    | .inl s => ⌜s.1 = events ∧ s.2.2.2 ≤ n ∧ s.2.1 = index_after (index_new limit) events s.2.2.2.toNat ∧
        s.2.2.1.toNat = used_after limit events key s.2.2.2.toNat⌝
    | .inr s => ⌜s.2.2.1.toNat = used_after limit events key n.toNat⌝
  all_goals (try simp only [WhileVariant.eval] at *)
  case vc1 =>
    rename_i s _ _ _ _ _ _ i hi _ _ _ _ _ _ _ hu _ hk hinv
    obtain ⟨hv, h0, h1, h2, h3⟩ := hinv
    have hi' : s.2.2.2 < n := by simpa +zetaDelta using hi
    obtain ⟨hs, hle⟩ := succ_u64 hi'
    have := UInt64.lt_iff_toNat_lt.mp hi'
    have he : CArray.get s.1 s.2.2.2.toNat = event_at events s.2.2.2.toNat := by
      rw [event_at_toNat, h0]
    refine ⟨_, rfl, ?_, h0, hle, ?_, ?_⟩
    · simp +zetaDelta [hs] at hv ⊢
      omega
    · show (index_apply s.2.1 (CArray.get s.1 s.2.2.2.toNat)).2 = index_after _ events (s.2.2.2 + 1).toNat
      rw [hs, index_after, ← h2, he]
    · show (s.2.2.2 + 1).toNat = used_after _ events key (s.2.2.2 + 1).toNat
      rw [hs, used_after, ← h2, ← he]
      simp +zetaDelta [index_key_equal_eq] at hu hk
      rw [ite_eq_left ⟨hu, hk⟩]
  case vc2 =>
    rename_i s _ _ _ _ _ _ i hi _ _ _ _ _ _ _ hu _ hk hinv
    obtain ⟨hv, h0, h1, h2, h3⟩ := hinv
    have hi' : s.2.2.2 < n := by simpa +zetaDelta using hi
    obtain ⟨hs, hle⟩ := succ_u64 hi'
    have := UInt64.lt_iff_toNat_lt.mp hi'
    have he : CArray.get s.1 s.2.2.2.toNat = event_at events s.2.2.2.toNat := by
      rw [event_at_toNat, h0]
    refine ⟨_, rfl, ?_, h0, hle, ?_, ?_⟩
    · simp +zetaDelta [hs] at hv ⊢
      omega
    · show (index_apply s.2.1 (CArray.get s.1 s.2.2.2.toNat)).2 = index_after _ events (s.2.2.2 + 1).toNat
      rw [hs, index_after, ← h2, he]
    · show s.2.2.1.toNat = used_after _ events key (s.2.2.2 + 1).toNat
      rw [hs, used_after, ← h2, ← he]
      simp +zetaDelta [index_key_equal_eq] at hu hk
      rw [ite_eq_right fun h => hk h.2, h3]
  case vc4 =>
    rename_i s _ _ _ _ _ _ i hi _ _ _ _ _ _ _ hu _ _ hinv
    obtain ⟨hv, h0, h1, h2, h3⟩ := hinv
    have hi' : s.2.2.2 < n := by simpa +zetaDelta using hi
    obtain ⟨hs, hle⟩ := succ_u64 hi'
    have := UInt64.lt_iff_toNat_lt.mp hi'
    have he : CArray.get s.1 s.2.2.2.toNat = event_at events s.2.2.2.toNat := by
      rw [event_at_toNat, h0]
    refine ⟨_, rfl, ?_, h0, hle, ?_, ?_⟩
    · simp +zetaDelta [hs] at hv ⊢
      omega
    · show (index_apply s.2.1 (CArray.get s.1 s.2.2.2.toNat)).2 = index_after _ events (s.2.2.2 + 1).toNat
      rw [hs, index_after, ← h2, he]
    · show s.2.2.1.toNat = used_after _ events key (s.2.2.2 + 1).toNat
      rw [hs, used_after, ← h2, ← he]
      simp +zetaDelta at hu
      rw [ite_eq_right fun h => by simp [hu] at h, h3]
  case vc7 =>
    rename_i s _ _ _ _ _ _ i hi hinv
    obtain ⟨-, -, h1, h2, h3⟩ := hinv
    have hi' : n ≤ s.2.2.2 := by simpa +zetaDelta using hi
    rw [UInt64.le_antisymm h1 hi'] at h3
    exact h3
  case vc8 => exact ⟨trivial, by simp [UInt64.le_iff_toNat_le], by simp [index_after], by simp [used_after]⟩

end

theorem index_apply_eq (ix : storage_index) (event : index_event) :
    index_apply ix event =
      if event.kind = INDEX_PUT then index_put ix event.key event.size
      else if event.kind = INDEX_USE then index_use ix event.key
      else if event.kind = INDEX_START_GROUP then (false, (index_start_group ix).2)
      else (false, ix) := by
  simp only [index_apply, beq_iff_eq]
  split
  · rfl
  · split
    · rfl
    · split <;> rfl

/-! ## Entries by key -/

/-- The size of the entry for a key, or 0. -/
def look (es : List index_entry) (key : index_key) : UInt64 :=
  ((es.find? fun e => e.key == key).map (·.size)).getD 0

theorem look_none {es : List index_entry} {key : index_key} (h : ∀ e ∈ es, e.key ≠ key) : look es key = 0 := by
  have : es.find? (fun e => e.key == key) = none := by simpa using h
  simp [look, this]

theorem look_of_mem {es : List index_entry} (hd : (es.map (·.key)).Nodup) {e : index_entry} (he : e ∈ es) :
    look es e.key = e.size := by
  induction es with
  | nil => simp at he
  | cons a es ih =>
    rw [List.map_cons, List.nodup_cons] at hd
    rcases List.mem_cons.mp he with rfl | he
    · simp [look]
    · have : a.key ≠ e.key := fun h => hd.1 (h ▸ List.mem_map_of_mem he)
      have h2 := ih hd.2 he
      simpa [look, this] using h2

theorem index_size_eq (ix : storage_index) (key : index_key) (hw : ix.Wf)
    (hd : (ix.ents.map (·.key)).Nodup) : index_size ix key = look ix.ents key := by
  rcases index_size_spec ix key hw with ⟨e, he, rfl, h⟩ | ⟨h1, h2⟩
  · rw [← h, look_of_mem hd he]
  · rw [h2, look_none h1]

theorem sizes_cons (e : index_entry) (es : List index_entry) : sizes (e :: es) = e.size + sizes es := by
  have : ∀ (es : List index_entry) (a : UInt64), es.foldl (· + ·.size) a = a + sizes es := by
    intro es
    induction es with
    | nil => simp [sizes]
    | cons b es ih => intro a; simp only [sizes, List.foldl_cons] at *; rw [ih, ih (0 + b.size)]; simp [UInt64.add_assoc]
  simp only [sizes, List.foldl_cons]
  rw [this]; simp [sizes]

/-- Without the entry for a key, the sizes add up to that much less. -/
theorem sizes_without (es : List index_entry) (key : index_key) (hd : (es.map (·.key)).Nodup) :
    sizes (es.filter fun e => e.key != key) = sizes es - look es key := by
  induction es with
  | nil => simp [sizes, look]
  | cons a es ih =>
    rw [List.map_cons, List.nodup_cons] at hd
    by_cases h : a.key = key
    · have hno : ∀ e ∈ es, e.key ≠ key := fun e he hk => hd.1 (by rw [h, ← hk]; exact List.mem_map_of_mem he)
      have hf : es.filter (fun e => e.key != key) = es := List.filter_eq_self.mpr (by simpa using hno)
      simp [h, hf, look, sizes_cons, UInt64.add_comm a.size]
    · have := ih hd.2
      simp only [look] at this
      simp [h, look, sizes_cons, this, UInt64.sub_eq_add_neg, UInt64.add_assoc]

theorem keys_differ {ix : storage_index} (hw : ix.Wf) (hd : (ix.ents.map (·.key)).Nodup) {i j : uint64_t} (hi : i < j)
    (hj : j < ix.n) : ix.entries[i.toNat]!.key ≠ ix.entries[j.toNat]!.key := by
  have h1 := UInt64.lt_iff_toNat_lt.mp hi
  have h2 := UInt64.lt_iff_toNat_lt.mp hj
  have hlen := ix.length_ents hw
  have at' (k : Nat) (hk : k < ix.n.toNat) : (ix.ents.map (·.key))[k]'(by simp; omega) = ix.entries[k]!.key := by
    have hs : k < ix.entries.size := Nat.lt_of_lt_of_le hk hw
    simp [storage_index.ents, getElem!_pos ix.entries k hs]
  rw [← at' _ (by omega), ← at' _ h2]
  exact fun he => absurd ((List.Nodup.getElem_inj_iff hd).mp he) (by omega)

/-! ## What holds after every event -/

/-- What holds of an index after `k` events, if `last` says when each key was last used,
and `starts` when groups started. -/
structure Held (max : UInt64) (k : Nat) (last : index_key → Nat) (starts : Nat → Prop) (ix : storage_index) : Prop where
  wf : ix.Wf
  limit : ix.limit = max
  newest : ix.newest.toNat ≤ k
  length : ix.ents.length ≤ k
  keys : (ix.ents.map (·.key)).Nodup
  bytes : total ix.ents ≤ max.toNat
  groups : ∀ e ∈ ix.ents, e.group ≤ ix.newest
  last_le : ∀ key, last key ≤ k
  /-- An entry in an older group was used before. -/
  older : ∀ a ∈ ix.ents, ∀ b ∈ ix.ents, a.group < b.group → last a.key < last b.key
  /-- What is gone was used before all that is left. -/
  gone : ∀ a ∈ ix.ents, ∀ key, (∀ e ∈ ix.ents, e.key ≠ key) → last key < last a.key
  start_le : ∀ s, starts s → s ≤ k
  /-- What was used after a group started is in that group and those after it. -/
  since : ∀ s, starts s → ∃ g ≤ ix.newest.toNat, ∀ e ∈ ix.ents, s < last e.key ↔ g ≤ e.group.toNat

theorem Held.start (limit : UInt64) : Held limit 0 (fun _ => 0) (· = 0) (index_new limit) := by
  have h : (index_new limit).ents = [] := rfl
  refine ⟨Nat.zero_le _, rfl, Nat.le_refl _, ?_, ?_, ?_, ?_, fun _ => Nat.le_refl _, ?_, ?_, ?_,
    fun _ _ => ⟨0, Nat.zero_le _, ?_⟩⟩ <;> simp [h, UInt64.le_iff_toNat_le]

/-- Nothing changed. -/
theorem Held.same {limit k last starts ix} (h : Held limit k last starts ix) : Held limit (k + 1) last starts ix :=
  { h with
    newest := Nat.le_succ_of_le h.newest
    length := Nat.le_succ_of_le h.length
    last_le := fun key => Nat.le_succ_of_le (h.last_le key)
    start_le := fun s hs => Nat.le_succ_of_le (h.start_le s hs) }

theorem Held.of_starts {limit k last starts starts' ix} (h : Held limit k last starts ix) (hs : ∀ s, starts' s → starts s) :
    Held limit k last starts' ix :=
  { h with start_le := fun s h' => h.start_le s (hs s h'), since := fun s h' => h.since s (hs s h') }

/-- Only the entries matter, not the array that has them. -/
theorem Held.congr {limit k last starts ix ix'} (h : Held limit k last starts ix) (hw : ix'.Wf) (he : ix'.ents = ix.ents)
    (hn : ix'.newest = ix.newest) (hl : ix'.limit = ix.limit) : Held limit k last starts ix' := by
  refine ⟨hw, hl.trans h.limit, hn ▸ h.newest, he ▸ h.length, he ▸ h.keys, he ▸ h.bytes, ?_, h.last_le,
    he ▸ h.older, he ▸ h.gone, h.start_le, ?_⟩ <;> rw [he, hn]
  · exact h.groups
  · exact h.since

theorem index_put_refused (ix : storage_index) (key : index_key) (size : UInt64) (h : ¬ size ≤ ix.limit) :
    index_put ix key size = (false, ix) := by
  have h' : ix.limit < size := by simpa using h
  simp only [index_put]
  rw [dite_eq_left (by simpa using h')]
  rfl

theorem index_use_absent {ix : storage_index} {key : index_key} (hw : ix.Wf)
    (hd : (ix.ents.map (·.key)).Nodup) (h : ¬ ∃ e ∈ ix.ents, e.key = key) :
    (index_use ix key).1 = false ∧ (index_use ix key).2.ents = ix.ents := by
  obtain ⟨h1, h2, -⟩ := index_use_spec ix key hw hd
  refine ⟨h1.trans (Bool.eq_false_iff.mpr fun h' => h ((index_has_iff ix key hw).mp h')), h2.trans ?_⟩
  refine (List.map_congr_left (g := id) fun e he => ?_).trans (List.map_id _)
  exact ite_eq_right fun hk => h ⟨e, he, hk⟩

/-- When keys were last used, after event `k + 1` used `key`. -/
def use_now (last : index_key → Nat) (k : Nat) (key : index_key) (other : index_key) : Nat :=
  if key = other then k + 1 else last other

theorem Held.start_group {limit k last starts ix} (h : Held limit k last starts ix) (hk : k + 1 < 2 ^ 64) :
    Held limit (k + 1) last (fun s => starts s ∨ s = k + 1) (index_start_group ix).2 := by
  have hn : (ix.newest + 1).toNat = ix.newest.toNat + 1 := by
    have := h.newest
    rw [UInt64.toNat_add]; simp; omega
  refine ⟨h.wf, h.limit, ?_, Nat.le_succ_of_le h.length, h.keys, h.bytes, fun e he => ?_,
    fun key => Nat.le_succ_of_le (h.last_le key), h.older, h.gone, ?_, ?_⟩
  · show (ix.newest + 1).toNat ≤ _
    have := h.newest
    omega
  · show e.group ≤ ix.newest + 1
    have := UInt64.le_iff_toNat_le.mp (h.groups e he)
    exact UInt64.le_iff_toNat_le.mpr (by omega)
  · rintro s (hs | rfl)
    · exact Nat.le_succ_of_le (h.start_le s hs)
    · exact Nat.le_refl _
  · show ∀ s, _ → ∃ g ≤ (ix.newest + 1).toNat, ∀ e ∈ ix.ents, _
    rintro s (hs | rfl)
    · obtain ⟨g, hg, hi⟩ := h.since s hs
      exact ⟨g, by omega, hi⟩
    · refine ⟨ix.newest.toNat + 1, by omega, fun e he => ?_⟩
      have h1 := h.last_le e.key
      have h2 := UInt64.le_iff_toNat_le.mp (h.groups e he)
      omega

theorem used_key (key : index_key) (g : UInt64) (e : index_entry) : (used key g e).key = e.key := by
  unfold used; split <;> rfl

theorem used_size (key : index_key) (g : UInt64) (e : index_entry) : (used key g e).size = e.size := by
  unfold used; split <;> rfl

theorem sizes_used (key : index_key) (g : UInt64) (es : List index_entry) :
    sizes (es.map (used key g)) = sizes es := by
  induction es with
  | nil => rfl
  | cons a es ih => rw [List.map_cons, sizes_cons, sizes_cons, ih, used_size]

theorem total_used (key : index_key) (g : UInt64) (es : List index_entry) :
    total (es.map (used key g)) = total es := by
  induction es with
  | nil => rfl
  | cons a es ih => rw [List.map_cons, total_cons, total_cons, ih, used_size]

theorem look_used (key other : index_key) (g : UInt64) (es : List index_entry) :
    look (es.map (used key g)) other = look es other := by
  simp only [look, List.find?_map, Function.comp_def, used_key, Option.map_map, used_size]

theorem Held.use {limit k last starts ix} (h : Held limit k last starts ix) (key : index_key)
    (hp : ∃ e ∈ ix.ents, e.key = key) :
    Held limit (k + 1) (use_now last k key) starts (index_use ix key).2 := by
  obtain ⟨-, h1, h2, h3, h4⟩ := index_use_spec ix key h.wf h.keys
  have hle : ∀ o, use_now last k key o ≤ k + 1 := by
    intro o; have := h.last_le o; unfold use_now; split <;> omega
  refine ⟨h2, h4.trans h.limit, by rw [h3]; exact Nat.le_succ_of_le h.newest, ?_, ?_, ?_, ?_, hle, ?_, ?_,
    fun s hs => Nat.le_succ_of_le (h.start_le s hs), fun s hs => ?_⟩
  · rw [h1, List.length_map]; exact Nat.le_succ_of_le h.length
  · rw [h1, List.map_map]
    simpa only [Function.comp_def, used_key] using h.keys
  · rw [h1, total_used]; exact h.bytes
  · rw [h1, h3]
    simp only [List.mem_map]
    rintro _ ⟨e, he, rfl⟩
    unfold used; split
    · exact UInt64.le_refl _
    · exact h.groups e he
  · rw [h1]
    simp only [List.mem_map]
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hlt
    rw [used_key, used_key]
    by_cases hak : a.key = key
    · exfalso
      have hb' : (used key ix.newest b).group ≤ ix.newest := by
        unfold used; split
        · exact UInt64.le_refl _
        · exact h.groups b hb
      have ha' : (used key ix.newest a).group = ix.newest := by simp [used, hak]
      rw [ha'] at hlt
      exact UInt64.not_lt.mpr hb' hlt
    · have ha' : used key ix.newest a = a := ite_eq_right hak
      rw [use_now, ite_eq_right (Ne.symm hak)]
      by_cases hbk : b.key = key
      · rw [use_now, ite_eq_left hbk.symm]
        exact Nat.lt_succ_of_le (h.last_le _)
      · rw [use_now, ite_eq_right (Ne.symm hbk)]
        have hb' : used key ix.newest b = b := ite_eq_right hbk
        rw [ha', hb'] at hlt
        exact h.older a ha b hb hlt
  · rw [h1]
    simp only [List.mem_map]
    rintro _ ⟨a, ha, rfl⟩ o ho
    rw [used_key]
    have ho' : ∀ e ∈ ix.ents, e.key ≠ o := fun e he => used_key key ix.newest e ▸ ho _ ⟨e, he, rfl⟩
    have hko : key ≠ o := by
      obtain ⟨e, he, rfl⟩ := hp
      exact ho' e he
    rw [use_now, ite_eq_right hko, use_now]
    split
    · exact Nat.lt_succ_of_le (h.last_le _)
    · exact h.gone a ha o ho'
  · obtain ⟨g, hg, hi⟩ := h.since s hs
    rw [h1, h3]
    refine ⟨g, hg, ?_⟩
    simp only [List.mem_map]
    rintro _ ⟨e, he, rfl⟩
    rw [used_key]
    by_cases hek : e.key = key
    · have := h.start_le s hs
      simp only [use_now, hek, ite_true, used]
      omega
    · rw [use_now, ite_eq_right (Ne.symm hek), show used key ix.newest e = e from ite_eq_right hek]
      exact hi e he

/-- What storing something leaves: the others of some group and newer, and what is stored. -/
structure Put (ix : storage_index) (key : index_key) (size : UInt64) (r : Bool × storage_index) (g : Nat) :
    Prop where
  ok : r.1 = true
  wf : r.2.Wf
  newest : r.2.newest = ix.newest
  limit : r.2.limit = ix.limit
  ents : r.2.ents = (ix.ents.filter fun e => e.key != key && decide (g ≤ e.group.toNat)) ++ [⟨key, size, ix.newest⟩]
  bytes : total r.2.ents ≤ ix.limit.toNat
  all : sizes ix.ents - look ix.ents key ≤ ix.limit - size →
    r.2.ents = (ix.ents.filter fun e => e.key != key) ++ [⟨key, size, ix.newest⟩]
  least : Least (ix.ents.filter fun e => e.key != key) (ix.limit - size) g

/-- `index_put` does what `Put` says, for an index that fits its limit and has room for one more entry. -/
theorem index_put_puts {ix : storage_index} (hw : ix.Wf) (hd : (ix.ents.map (·.key)).Nodup)
    (hg : ∀ e ∈ ix.ents, e.group ≤ ix.newest) (hb : total ix.ents ≤ ix.limit.toNat)
    (hk : ix.ents.length + 1 < 2 ^ 64) (key : index_key) (size : UInt64) (hs : size ≤ ix.limit) :
    ∃ g, Put ix key size (index_put ix key size) g := by
  obtain ⟨a1, a2, a3, a4⟩ := index_remove_ents ix key hw
  have hg' : ∀ e ∈ (index_remove ix key).2.ents, e.group ≤ (index_remove ix key).2.newest := by
    intro e he
    rw [a1] at he
    rw [a3]
    exact hg e (List.mem_filter.mp he).1
  obtain ⟨⟨g, hr, hl⟩, m2, m3⟩ := index_make_room_spec (index_remove ix key).2 size a2 hg'
  have hlen : (index_make_room (index_remove ix key).2 size).2.n.toNat ≤ ix.ents.length := by
    rw [← storage_index.length_ents _ hr.wf, hr.ents, a1]
    exact Nat.le_trans (List.length_filter_le _ _) (List.length_filter_le _ _)
  obtain ⟨p1, p2, p3, p4, p5⟩ := index_put_spec ix key size hs _ rfl hr.wf (by omega)
  have hents := hr.ents
  rw [a1, List.filter_filter] at hents
  rw [hr.newest, a3] at p2 p4
  rw [hr.limit, a4] at p5
  rw [a4] at m2 m3 hl
  rw [a1] at hl
  refine ⟨g, p1, p3, p4, p5, ?_, ?_, fun hf => ?_, hl⟩
  · rw [p2, hents]
    congr 1
    exact List.filter_congr fun e _ => Bool.and_comm _ _
  · have h1 := UInt64.le_iff_toNat_le.mp m2
    have h2 := UInt64.le_iff_toNat_le.mp hs
    have h3 : total (index_make_room (index_remove ix key).2 size).2.ents ≤ ix.limit.toNat := by
      rw [hents]
      exact Nat.le_trans (total_filter _ _) hb
    rw [UInt64.toNat_sub_of_le _ _ hs, sizes_total h3] at h1
    rw [p2, total_append]
    simp only [total_cons, total_nil]
    omega
  · rw [p2, m3 (by rw [a1, sizes_without _ _ hd]; exact hf), a1]

theorem Held.put_spec {limit k last starts ix} (h : Held limit k last starts ix) (hk : k + 1 < 2 ^ 64) (key : index_key)
    (size : UInt64) (hs : size ≤ ix.limit) : ∃ g, Put ix key size (index_put ix key size) g :=
  index_put_puts h.wf h.keys h.groups (h.limit ▸ h.bytes) (by have := h.length; omega) key size hs

/-- Something was stored, and used by that. -/
theorem Held.puts {limit k last starts ix key size r g} (h : Held limit k last starts ix) (p : Put ix key size r g) :
    Held limit (k + 1) (use_now last k key) starts r.2 := by
  have hle : ∀ o, use_now last k key o ≤ k + 1 := by
    intro o; have := h.last_le o; unfold use_now; split <;> omega
  have old : ∀ e, e ∈ r.2.ents ↔
      (e ∈ ix.ents ∧ e.key ≠ key ∧ g ≤ e.group.toNat) ∨ e = ⟨key, size, ix.newest⟩ := by
    intro e; rw [p.ents]; simp
  have now : use_now last k key key = k + 1 := ite_eq_left rfl
  have others : ∀ o, o ≠ key → use_now last k key o = last o := fun o ho => ite_eq_right (Ne.symm ho)
  refine ⟨p.wf, p.limit.trans h.limit, by rw [p.newest]; exact Nat.le_succ_of_le h.newest, ?_, ?_,
    h.limit ▸ p.bytes, ?_, hle, ?_, ?_, fun s hs => Nat.le_succ_of_le (h.start_le s hs), fun s hs => ?_⟩
  · rw [p.ents, List.length_append]
    exact Nat.succ_le_succ (Nat.le_trans (List.length_filter_le _ _) h.length)
  · rw [p.ents, List.map_append, List.nodup_append]
    refine ⟨h.keys.sublist (List.filter_sublist.map _), by simp, ?_⟩
    simp only [List.mem_map, List.mem_filter]
    rintro _ ⟨e, ⟨-, he⟩, rfl⟩ b hb
    obtain ⟨a, ha, rfl⟩ := hb
    rw [List.mem_singleton.mp ha]
    simp at he
    exact he.1
  · intro e he
    rw [p.newest]
    rcases (old e).mp he with ⟨he, -⟩ | rfl
    · exact h.groups e he
    · exact UInt64.le_refl _
  · intro a ha b hb hlt
    rcases (old a).mp ha with ⟨ha, hak, -⟩ | rfl
    · rw [others _ hak]
      rcases (old b).mp hb with ⟨hb, hbk, -⟩ | rfl
      · rw [others _ hbk]
        exact h.older a ha b hb hlt
      · rw [now]
        exact Nat.lt_succ_of_le (h.last_le _)
    · exfalso
      have : b.group ≤ ix.newest := by
        rcases (old b).mp hb with ⟨hb, -⟩ | rfl
        · exact h.groups b hb
        · exact UInt64.le_refl _
      exact UInt64.not_lt.mpr this hlt
  · intro a ha o ho
    have hok : o ≠ key := fun h => ho _ ((old _).mpr (.inr rfl)) h.symm
    rw [others o hok]
    rcases (old a).mp ha with ⟨ha, hak, hag⟩ | rfl
    · rw [others _ hak]
      by_cases hin : ∃ e ∈ ix.ents, e.key = o
      · obtain ⟨e, he, rfl⟩ := hin
        have : ¬ g ≤ e.group.toNat := fun hge => ho e ((old e).mpr (.inl ⟨he, hok, hge⟩)) rfl
        exact h.older e he a ha (UInt64.lt_iff_toNat_lt.mpr (by omega))
      · exact h.gone a ha o fun e he hk => hin ⟨e, he, hk⟩
    · rw [now]
      exact Nat.lt_succ_of_le (h.last_le _)
  · obtain ⟨g', hg, hi⟩ := h.since s hs
    rw [p.newest]
    refine ⟨g', hg, fun e he => ?_⟩
    rcases (old e).mp he with ⟨he, hek, -⟩ | rfl
    · rw [others _ hek]
      exact hi e he
    · have := h.start_le s hs
      rw [now]
      show _ ↔ g' ≤ ix.newest.toNat
      omega

theorem Held.put {limit k last starts ix} (h : Held limit k last starts ix) (hk : k + 1 < 2 ^ 64) (key : index_key)
    (size : UInt64) (hs : size ≤ ix.limit) :
    Held limit (k + 1) (use_now last k key) starts (index_put ix key size).2 :=
  have ⟨_, p⟩ := h.put_spec hk key size hs
  h.puts p

/-- What was used since some group started stays, if all of it fits next to what is stored. -/
theorem Held.latest_stays {limit k last starts ix key size r g} (h : Held limit k last starts ix)
    (p : Put ix key size r g) {s : Nat} (hs : starts s) {other : index_key}
    (hfit : sizes (ix.ents.filter fun e => e.key != key && decide (s < last e.key)) ≤ limit - size)
    (hhas : index_has ix other = true) (hlate : s < last other) :
    index_has r.2 other = true := by
  rw [← h.limit] at hfit
  rw [index_has_iff _ _ p.wf, p.ents]
  by_cases hko : key = other
  · exact ⟨⟨key, size, ix.newest⟩, by simp, hko⟩
  obtain ⟨e, he, rfl⟩ := (index_has_iff _ _ h.wf).mp hhas
  obtain ⟨g', -, hi⟩ := h.since s hs
  refine ⟨e, ?_, rfl⟩
  suffices hg : g ≤ e.group.toNat by simp [he, hg, Ne.symm hko]
  refine Nat.not_lt.mp fun hlt => ?_
  -- Else that group and those after it would not fit, though they do.
  refine p.least g' ⟨e, by simp [he, Ne.symm hko], (hi e he).mp hlate, hlt⟩ ?_
  have hsub : ((ix.ents.filter fun e => e.key != key).filter fun x => decide (g' ≤ x.group.toNat)) =
      ix.ents.filter fun e => e.key != key && decide (s < last e.key) := by
    rw [List.filter_filter]
    refine List.filter_congr fun x hx => ?_
    rw [Bool.and_comm, decide_eq_decide.mpr (hi x hx)]
  rw [hsub]
  exact hfit

/-- What the index is after any history. -/
theorem inv_after {S : Type} [CArray S index_event] (limit : UInt64) (events : S) (k : Nat) (hk : k < 2 ^ 64) :
    Held limit k (fun key => used_after limit events key k)
      (started (fun i => (event_at events i).kind = INDEX_START_GROUP) k) (index_after (index_new limit) events k) := by
  induction k with
  | zero => exact (Held.start limit).of_starts fun s hs => hs.resolve_right fun ⟨_, h, _⟩ => absurd h (Nat.not_lt_zero _)
  | succ k ih =>
    have ih := ih (by omega)
    have hk : k + 1 < 2 ^ 64 := hk
    have next := fun s => started_next (p := fun i => (event_at events i).kind = INDEX_START_GROUP) (k := k) (s := s)
    simp only [index_after, used_after]
    generalize index_after (index_new limit) events k = ix at ih ⊢
    generalize started _ k = starts at ih next
    generalize started _ (k + 1) = starts' at next ⊢
    generalize event_at events k = event at next ⊢
    have none (hg : event.kind ≠ INDEX_START_GROUP) (s : Nat) (hs : starts' s) : starts s :=
      (next s hs).resolve_right fun h => hg h.2
    have yes : ∀ r : Bool × storage_index, index_apply ix event = r → r.1 = true →
        Held limit (k + 1) (use_now (fun key => used_after limit events key k) k event.key) starts' r.2 →
        Held limit (k + 1) (fun key => if (index_apply ix event).1 = true ∧ event.key = key then k + 1
          else used_after limit events key k) starts' (index_apply ix event).2 := by
      intro r hr h1 h2
      simp only [hr, h1, true_and]
      exact h2
    have no : ∀ r : Bool × storage_index, index_apply ix event = r → r.1 = false →
        Held limit (k + 1) (fun key => used_after limit events key k) starts' r.2 →
        Held limit (k + 1) (fun key => if (index_apply ix event).1 = true ∧ event.key = key then k + 1
          else used_after limit events key k) starts' (index_apply ix event).2 := by
      intro r hr h1 h2
      simpa only [hr, h1, Bool.false_eq_true, false_and, ite_false] using h2
    have he := index_apply_eq ix event
    split at he
    next hkind =>
      have hg := none (by rw [hkind]; decide)
      by_cases hs : event.size ≤ ix.limit
      · obtain ⟨g, p⟩ := ih.put_spec hk event.key event.size hs
        exact yes _ he p.ok ((ih.put hk _ _ hs).of_starts hg)
      · rw [index_put_refused _ _ _ hs] at he
        exact no _ he rfl (ih.same.of_starts hg)
    next =>
    split at he
    next hkind =>
      have hg := none (by rw [hkind]; decide)
      by_cases hp : ∃ e ∈ ix.ents, e.key = event.key
      · refine yes _ he ?_ ((ih.use _ hp).of_starts hg)
        rw [(index_use_spec ix event.key ih.wf ih.keys).1]
        exact (index_has_iff ix _ ih.wf).mpr hp
      · obtain ⟨u1, u2⟩ := index_use_absent ih.wf ih.keys hp
        obtain ⟨-, -, u3, u4, u5⟩ := index_use_spec ix event.key ih.wf ih.keys
        exact no _ he u1 ((ih.same.congr u3 u2 u4 u5).of_starts hg)
    next =>
    split at he
    next => exact no _ he rfl ((ih.start_group hk).of_starts fun s hs => (next s hs).imp_right (·.1))
    next hg => exact no _ he rfl (ih.same.of_starts (none hg))

/-! ## The memory that all entries take -/

/-- The sizes of the first `k` entries of an array, added up. -/
def totalTo (es : Array index_entry) : Nat → Nat
  | 0 => 0
  | k + 1 => totalTo es k + es[k]!.size.toNat

theorem totalTo_mono (es : Array index_entry) {j k : Nat} (h : j ≤ k) : totalTo es j ≤ totalTo es k := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem index_fits_to (ix : storage_index) (limit : uint64_t) :
    index_fits ix limit = decide (totalTo ix.entries ix.n.toNat ≤ limit.toNat) := by
  generalize h : index_fits ix limit = r
  apply Id.of_wp_run_eq h
  mvcgen
  invariants
  | inv1 => fun s => ULift.up (ix.n.toNat - s.2.2.toNat)
  | inv2 => ⇓ r => match r with
    | .inl s => ⌜s.1 = none ∧ s.2.2 ≤ ix.n ∧ s.2.1.toNat = totalTo ix.entries s.2.2.toNat ∧ s.2.1 ≤ limit⌝
    | .inr s => ⌜(s.1 = none ∧ totalTo ix.entries ix.n.toNat ≤ limit.toNat) ∨
        (s.1 = some false ∧ ¬ totalTo ix.entries ix.n.toNat ≤ limit.toNat)⌝
  all_goals (try simp only [WhileVariant.eval] at *)
  case vc1 =>
    rename_i s _ _ _ i hi _ _ hc hinv
    obtain ⟨-, -, -, h2, h3⟩ := hinv
    have hi' : s.2.2 < ix.n := by simpa +zetaDelta using hi
    have hc' : limit - s.2.1 < ix.entries[s.2.2.toNat]!.size := by simpa +zetaDelta using hc
    refine .inr ⟨trivial, ?_⟩
    have h4 := totalTo_mono ix.entries (Nat.succ_le_of_lt (UInt64.lt_iff_toNat_lt.mp hi'))
    rw [totalTo] at h4
    have h5 := UInt64.lt_iff_toNat_lt.mp hc'
    rw [UInt64.toNat_sub_of_le _ _ h3] at h5
    omega
  case vc2 =>
    rename_i s _ _ _ i hi _ _ hc hinv
    obtain ⟨hv, -, h1, h2, h3⟩ := hinv
    have hi' : s.2.2 < ix.n := by simpa +zetaDelta using hi
    have hc' : ix.entries[s.2.2.toNat]!.size ≤ limit - s.2.1 := by simpa +zetaDelta using hc
    obtain ⟨hs, hle⟩ := succ_u64 hi'
    have := UInt64.lt_iff_toNat_lt.mp hi'
    have h5 := UInt64.le_iff_toNat_le.mp hc'
    rw [UInt64.toNat_sub_of_le _ _ h3] at h5
    have h3' := UInt64.le_iff_toNat_le.mp h3
    have hl := UInt64.toNat_lt limit
    have h6 : (s.2.1 + ix.entries[s.2.2.toNat]!.size).toNat = s.2.1.toNat + ix.entries[s.2.2.toNat]!.size.toNat := by
      rw [UInt64.toNat_add]; exact Nat.mod_eq_of_lt (by omega)
    refine ⟨_, rfl, ?_, trivial, hle, ?_, ?_⟩
    · simp +zetaDelta [hs] at hv ⊢
      omega
    · show (s.2.1 + ix.entries[s.2.2.toNat]!.size).toNat = totalTo ix.entries (s.2.2 + 1).toNat
      rw [hs, totalTo, h6, h2]
    · show s.2.1 + ix.entries[s.2.2.toNat]!.size ≤ limit
      exact UInt64.le_iff_toNat_le.mpr (by omega)
  case vc5 =>
    rename_i s _ _ _ i hi hinv
    obtain ⟨-, -, h1, h2, h3⟩ := hinv
    have hi' : ix.n ≤ s.2.2 := by simpa +zetaDelta using hi
    rw [UInt64.le_antisymm h1 hi'] at h2
    exact .inl ⟨trivial, h2 ▸ UInt64.le_iff_toNat_le.mp h3⟩
  case vc6 => exact ⟨trivial, by simp [UInt64.le_iff_toNat_le], rfl, by simp [UInt64.le_iff_toNat_le]⟩
  case vc7 =>
    rename_i hx hinv
    rcases hinv with ⟨h1, -⟩ | ⟨h1, h2⟩ <;> rw [h1] at hx
    · cases hx
    · cases hx; exact (decide_eq_false h2).symm
  case vc8 =>
    rename_i hx hinv
    rcases hinv with ⟨-, h2⟩ | ⟨h1, -⟩
    · exact (decide_eq_true h2).symm
    · rw [h1] at hx; cases hx

theorem totalTo_total (ix : storage_index) (hw : ix.Wf) : totalTo ix.entries ix.n.toNat = total ix.ents := by
  have h : ∀ k, k ≤ ix.entries.size → totalTo ix.entries k = total (ix.entries.toList.take k) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih => intro hk; rw [totalTo, take_next _ _ hk, total_append, ih (by omega)]; simp
  exact h _ hw

theorem index_fits_iff (ix : storage_index) (hw : ix.Wf) (limit : uint64_t) :
    index_fits ix limit = true ↔ total ix.ents ≤ limit.toNat := by
  rw [index_fits_to, decide_eq_true_iff, totalTo_total ix hw]
