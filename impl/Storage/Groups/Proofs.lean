module

public import impl.Storage.Model.Proofs

/-! How much a full storage evicts at once, for calls that come one after another: each group, but for
one entry, takes a sixteenth of the limit at most, and `put` evicts no group more than it has to. -/

@[expose] public section

namespace Storage

variable {n : Nat} {place : Digest → Fin n}

theorem bytesOf_filter_le {xs : List Item} {p q : Item → Bool} (h : ∀ x ∈ xs, p x = true → q x = true) :
    bytesOf (xs.filter p) ≤ bytesOf (xs.filter q) := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have ih := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    have h1 := h x List.mem_cons_self
    cases hp : p x <;> cases hq : q x <;> simp only [hp, hq, Bool.false_eq_true, not_false_eq_true,
      List.filter_cons_of_neg, List.filter_cons_of_pos, bytesOf_cons] at h1 ⊢
    · exact ih
    · omega
    · exact absurd (h1 trivial) id
    · omega

/-- What is in one of two lots takes no more than both do. -/
theorem bytesOf_filter_or {xs : List Item} {p q r : Item → Bool} (h : ∀ x ∈ xs, p x = true → q x = true ∨ r x = true) :
    bytesOf (xs.filter p) ≤ bytesOf (xs.filter q) + bytesOf (xs.filter r) := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    have ih := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    have h1 := h x List.mem_cons_self
    cases hp : p x <;> cases hq : q x <;> cases hr : r x <;> simp only [hp, hq, hr, Bool.false_eq_true,
      not_false_eq_true, List.filter_cons_of_neg, List.filter_cons_of_pos, bytesOf_cons, or_self, forall_const] at h1 ⊢ <;>
      omega

theorem bytes_items (w : World n) : w.bytes = bytesOf w.items := by
  simp only [World.bytes, World.items]
  generalize List.finRange n = is
  induction is with
  | nil => rfl
  | cons i is ih => rw [List.flatMap_cons, bytesOf_append, ← ih]; rfl

/-- No group takes much more than a sixteenth of the limit. -/
structure Even (limit : Nat) (l : Ledger) (xs : List Item) : Prop where
  little : l.filled ≤ limit / 16
  newest : bytesOf (xs.filter fun x => x.2.group == l.newest) ≤ l.filled
  /-- The entry that filled a group may be of any size. -/
  each : ∀ g, ∃ key, bytesOf (xs.filter fun x => x.2.group == g && !(key == x.1)) ≤ limit / 16

theorem Even.perm {limit : Nat} {l : Ledger} {xs ys : List Item} (h : Even limit l xs) (hp : ys.Perm xs) :
    Even limit l ys := by
  refine ⟨h.little, ?_, fun g => ?_⟩
  · rw [bytesOf_perm (hp.filter _)]; exact h.newest
  · obtain ⟨key, hk⟩ := h.each g
    exact ⟨key, by rw [bytesOf_perm (hp.filter _)]; exact hk⟩

/-- An entry goes to the newest group, in place of the one with its key, and others may go. -/
theorem Even.fill {limit : Nat} {l l' : Ledger} {xs : List Item} (h : Even limit l xs) {key : index_key} {e : Entry}
    (hf : Filled limit (memoryOf e.data) l l') (he : e.group = l.newest) (hn : l.newest.toNat + 1 < 2 ^ 64)
    (hg : ∀ x ∈ xs, x.2.group ≤ l.newest) (p : Item → Bool) :
    Even limit l' ((key, e) :: xs.filter p) := by
  have h1 := h.little
  have h2 := h.newest
  have hle : ∀ q : Item → Bool, bytesOf ((xs.filter p).filter q) ≤ bytesOf (xs.filter q) := by
    intro q
    rw [List.filter_filter]
    exact bytesOf_filter_le fun x _ hx => (Bool.and_eq_true _ _ ▸ hx).1
  have all : bytesOf (((key, e) :: xs.filter p).filter fun x => x.2.group == l.newest) ≤ l.filled + memoryOf e.data := by
    rw [List.filter_cons_of_pos (by simp [he]), bytesOf_cons, Nat.add_comm]
    exact Nat.add_le_add_right (Nat.le_trans (hle _) h2) _
  have others : ∀ g, g ≠ l.newest → ∃ k, bytesOf (((key, e) :: xs.filter p).filter fun x =>
      x.2.group == g && !(k == x.1)) ≤ limit / 16 := by
    intro g hne
    obtain ⟨k, hk⟩ := h.each g
    refine ⟨k, ?_⟩
    rw [List.filter_cons_of_neg (by simp [he, Ne.symm hne])]
    exact Nat.le_trans (hle _) hk
  cases hf with
  | same hs hw hz =>
    refine ⟨by omega, by rw [hw, hz]; exact all, fun g => ?_⟩
    by_cases hne : g = l.newest
    · refine ⟨key, Nat.le_trans (bytesOf_filter_le fun x _ hx => ?_) (Nat.le_trans all (Nat.le_of_lt hs))⟩
      rw [← hne]; exact (Bool.and_eq_true _ _ ▸ hx).1
    · exact others g hne
  | next hw hz =>
    refine ⟨by omega, ?_, fun g => ?_⟩
    · have hnone : (((key, e) :: xs.filter p).filter fun x => x.2.group == l'.newest) = [] := by
        rw [List.filter_eq_nil_iff]
        have hlt : l'.newest.toNat = l.newest.toNat + 1 := by rw [hw, UInt64.toNat_add]; simp; omega
        intro x hx
        have : x.2.group.toNat ≤ l.newest.toNat := by
          rcases List.mem_cons.mp hx with rfl | hx
          · exact Nat.le_of_eq (by rw [he])
          · exact UInt64.le_iff_toNat_le.mp (hg x (List.mem_filter.mp hx).1)
        intro h3
        have h3 : x.2.group = l'.newest := by simpa using h3
        rw [h3] at this; omega
      rw [hnone]; exact Nat.zero_le _
    · by_cases hne : g = l.newest
      · -- What filled the group is the new entry.
        refine ⟨key, ?_⟩
        rw [List.filter_cons_of_neg (by simp)]
        refine Nat.le_trans (bytesOf_filter_le fun x _ hx => ?_) (Nat.le_trans (Nat.le_trans (hle _) h2) h1)
        rw [← hne]; exact (Bool.and_eq_true _ _ ▸ hx).1
      · exact others g hne

/-- After any calls, there is room to count one group more. -/
theorem ready (place : Digest → Fin n) (limit : UInt64) (ops : List Op) (hs : ∀ op ∈ ops, op.small)
    (hlen : 2 * ops.length + 2 < 2 ^ 64) :
    let w := ops.foldl (Op.run place limit.toNat) {}
    Home place w ∧ Says w.ledger w.items ∧ bytesOf w.items ≤ limit.toNat ∧ w.ledger.newest.toNat + 1 < 2 ^ 64 := by
  obtain ⟨events, upTo, h0, h1, h⟩ := runs_throughout place limit ops hs hlen
  obtain ⟨-, -, h⟩ := h ops.length (Nat.le_refl _)
  rw [List.take_length] at h
  refine ⟨h.home, h.ledger, h.within, ?_⟩
  have := (inv_after limit events (upTo ops.length) (by omega)).newest
  rw [h.newest]; omega

theorem append_induction {α : Type} {p : List α → Prop} (nil : p [])
    (append_singleton : ∀ xs x, p xs → p (xs ++ [x])) (xs : List α) : p xs := by
  have h (ys : List α) : p ys.reverse := by
    induction ys with
    | nil => exact nil
    | cons y ys ih => rw [List.reverse_cons]; exact append_singleton _ _ ih
  simpa using h xs.reverse

theorem even_after (place : Digest → Fin n) (limit : UInt64) (ops : List Op) (hs : ∀ op ∈ ops, op.small)
    (hlen : 2 * ops.length + 2 < 2 ^ 64) :
    let w := ops.foldl (Op.run place limit.toNat) {}
    Even limit.toNat w.ledger w.items := by
  induction ops using append_induction with
  | nil =>
    have h0 : ({} : World n).items = [] := by simp [World.items]
    show Even _ _ ({} : World n).items
    rw [h0]
    exact ⟨Nat.zero_le _, Nat.zero_le _, fun _ => ⟨default, Nat.zero_le _⟩⟩
  | append_singleton ops op ih =>
    rw [List.length_append, List.length_singleton] at hlen
    have hs' : ∀ o ∈ ops, o.small := fun o ho => hs o (by simp [ho])
    have ih := ih hs' (by omega)
    obtain ⟨hh, hl, hw, hn⟩ := ready place limit ops hs' (by omega)
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize ops.foldl (Op.run place limit.toNat) {} = w at ih hh hl hw hn ⊢
    cases op with
    | use key =>
      rcases (use_run limit.toNat key w hh hl).moved with h | ⟨e, -, hf, hp⟩
      · show Even _ ((useP place limit.toNat w.ledger.newest key).run w).2.ledger _
        simp only [Op.run, h]; exact ih
      · exact (ih.fill (e := { e with group := w.ledger.newest }) hf rfl hn hl.newest _).perm hp
    | put key data =>
      by_cases hsize : memoryOf data ≤ limit.toNat
      · have st := put_run (place := place) limit.toNat key data hsize w hh hl hw
        obtain ⟨g, hp, -⟩ := st.items
        rw [from', List.filter_filter] at hp
        exact (ih.fill (e := ⟨data, w.ledger.newest⟩) st.filled rfl hn hl.newest _).perm hp
      · have : ((putP place limit.toNat key data).run w).2 = w := by
          simp only [putP, put]
          rw [ite_eq_left (by omega)]; rfl
        simp only [Op.run, this]; exact ih

theorem exists_max {α : Type} (f : α → Nat) {p : α → Prop} {xs : List α} (h : ∃ x ∈ xs, p x) :
    ∃ x ∈ xs, p x ∧ ∀ y ∈ xs, p y → f y ≤ f x := by
  induction xs with
  | nil => obtain ⟨_, h, _⟩ := h; simp at h
  | cons a xs ih =>
    by_cases ht : ∃ x ∈ xs, p x
    · obtain ⟨x, hx, hpx, hm⟩ := ih ht
      by_cases ha : p a ∧ f x < f a
      · refine ⟨a, by simp, ha.1, fun y hy hpy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · exact Nat.le_refl _
        · have := hm y hy hpy; omega
      · refine ⟨x, by simp [hx], hpx, fun y hy hpy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · exact Nat.not_lt.mp fun h => ha ⟨hpy, h⟩
        · exact hm y hy hpy
    · obtain ⟨x, hx, hpx⟩ := h
      rcases List.mem_cons.mp hx with rfl | hx
      · refine ⟨x, by simp, hpx, fun y hy hpy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy
        · exact Nat.le_refl _
        · exact absurd ⟨y, hy, hpy⟩ ht
      · exact absurd ⟨x, hx, hpx⟩ ht

/-- If `put` evicts something, then without some entry of what it evicts, that would be a sixteenth of the limit
at most, beyond what it had to. -/
theorem put_leaves {limit : Nat} {key : index_key} {data : ByteArray} (hsize : memoryOf data ≤ limit) {w : World n}
    (hh : Home place w) (hl : Says w.ledger w.items) (hw : bytesOf w.items ≤ limit) (even : Even limit w.ledger w.items) :
    let r := (putP place limit key data).run w
    (∃ other, other ≠ key ∧ w.data place other ≠ none ∧ r.2.data place other = none) →
    ∃ other d, other ≠ key ∧ w.data place other = some d ∧ r.2.data place other = none ∧
      limit < r.2.bytes + limit / 16 + memoryOf d := by
  intro r ⟨other, ho, h1, h2⟩
  have st : Stored place limit key data w r := put_run limit key data hsize w hh hl hw
  obtain ⟨g, hp, hf⟩ := st.items
  have mem : ∀ x : Item, x ∈ from' g (w.items.filter fun x => !(key == x.1)) ↔
      (x ∈ w.items ∧ x.1 ≠ key) ∧ g ≤ x.2.group.toNat := by
    intro x
    simp only [from', List.mem_filter, Bool.not_eq_true', beq_eq_false_iff_ne, decide_eq_true_eq]
    exact ⟨fun h => ⟨⟨h.1.1, Ne.symm h.1.2⟩, h.2⟩, fun h => ⟨⟨h.1.1, Ne.symm h.1.2⟩, h.2⟩⟩
  -- What is gone is what was in an older group.
  have gone : ∀ x ∈ w.items, x.1 ≠ key → x.2.group.toNat < g → r.2.data place x.1 = none := by
    intro x hx hk hlt
    cases hd : r.2.data place x.1 with
    | none => rfl
    | some d =>
      obtain ⟨e, he, -⟩ := (data_iff st.home x.1 d).mp hd
      rcases List.mem_cons.mp (hp.mem_iff.mp he) with he | he
      · exact absurd (congrArg Prod.fst he) hk
      · obtain ⟨⟨he, -⟩, hge⟩ := (mem _).mp he
        have h3 := (find_iff hh x.1 e).mpr he
        rw [(find_iff hh x.1 x.2).mpr hx] at h3
        rw [Option.some.inj h3] at hlt
        exact absurd hge (Nat.not_le.mpr hlt)
  have some_gone : ∃ x ∈ w.items, x.1 ≠ key ∧ x.2.group.toNat < g := by
    obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.mp h1
    obtain ⟨e, he, -⟩ := (data_iff hh other d).mp hd
    refine ⟨_, he, ho, Nat.not_le.mp fun hge => ?_⟩
    have h3 := (data_iff st.home other e.data).mpr ⟨e, hp.mem_iff.mpr (List.mem_cons_of_mem _ ((mem _).mpr ⟨⟨he, ho⟩, hge⟩)), rfl⟩
    rw [h2] at h3; cases h3
  -- The last group that went.
  obtain ⟨x, hx, ⟨hxk, hxg⟩, hmax⟩ := exists_max (fun x : Item => x.2.group.toNat) some_gone
  have h3 := hf x.2.group.toNat ⟨x, by simp [hx, Ne.symm hxk], Nat.le_refl _, hxg⟩
  have h4 : bytesOf (from' x.2.group.toNat (w.items.filter fun x => !(key == x.1))) ≤
      bytesOf (w.items.filter fun y => !(key == y.1) && y.2.group == x.2.group) +
        bytesOf (from' g (w.items.filter fun x => !(key == x.1))) := by
    simp only [from', List.filter_filter]
    refine bytesOf_filter_or fun y hy h => ?_
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq] at h ⊢
    by_cases hg : g ≤ y.2.group.toNat
    · exact .inr ⟨hg, h.2⟩
    · have := hmax y hy ⟨Ne.symm h.2, Nat.not_le.mp hg⟩
      exact .inl ⟨h.2, UInt64.toNat_inj.mp (Nat.le_antisymm this h.1)⟩
  have h5 : r.2.bytes = memoryOf data + bytesOf (from' g (w.items.filter fun x => !(key == x.1))) := by
    rw [bytes_items, bytesOf_perm hp]; rfl
  obtain ⟨k, hk⟩ := even.each x.2.group
  suffices h : ∃ y ∈ w.items, y.1 ≠ key ∧ y.2.group.toNat < g ∧
      bytesOf (w.items.filter fun y => !(key == y.1) && y.2.group == x.2.group) ≤ limit / 16 + memoryOf y.2.data by
    obtain ⟨y, hy, hyk, hyg, h⟩ := h
    exact ⟨y.1, y.2.data, hyk, (data_iff hh _ _).mpr ⟨y.2, hy, rfl⟩, gone y hy hyk hyg, by omega⟩
  by_cases hy : ∃ y ∈ w.items, y.1 = k ∧ y.1 ≠ key ∧ y.2.group = x.2.group
  · obtain ⟨y, hy, rfl, hyk, hyg⟩ := hy
    refine ⟨y, hy, hyk, by rw [hyg]; exact hxg, ?_⟩
    rw [bytesOf_perm ((items_with hh hy).filter _), List.filter_cons_of_pos (by simp [hyg, Ne.symm hyk]), bytesOf_cons,
      List.filter_filter]
    refine Nat.le_trans (Nat.add_le_add_left (Nat.le_trans (bytesOf_filter_le fun z _ hz => ?_) hk) _)
      (Nat.le_of_eq (Nat.add_comm _ _))
    simp only [Bool.and_eq_true] at hz ⊢
    exact ⟨hz.1.2, hz.2⟩
  · refine ⟨x, hx, hxk, hxg, Nat.le_trans (Nat.le_trans (bytesOf_filter_le fun z hz h => ?_) hk) (Nat.le_add_right _ _)⟩
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, beq_iff_eq] at h ⊢
    exact ⟨h.2, fun hkz => hy ⟨z, hz, hkz.symm, Ne.symm h.1, h.2⟩⟩

end Storage
