module

public import impl.Platform
public import Std.Data.HashMap.Lemmas
public import Std.Data.HashSet.Lemmas
public import Std.Data.String.ToNat
import all impl.Platform
import all spec.claims.Platform.Layout

/-! Proof that numbers stand for the same names, whatever names come and go: what turns names into numbers gives the same again, as long as
the names of the numbers that it gave are there. -/

public section

namespace Platform

/-- No two names have one number, and none has that of a whole worker. -/
structure Names.Good (n : Names) : Prop where
  apart : ∀ (a b : String) (x : UInt32), n.numbers[a]? = some x → n.numbers[b]? = some x → a = b
  below : ∀ (a : String) (x : UInt32), n.numbers[a]? = some x → 1 ≤ x.toNat ∧ x.toNat < n.next
  next : 1 ≤ n.next

theorem Names.good_empty : ({} : Names).Good := ⟨by simp, by simp, by simp⟩

/-- Whether names have the numbers there that they have here, if `which` has them. -/
@[expose] def Names.Keeps (a b : Names) (which : UInt32 → Prop) : Prop :=
  ∀ (s : String) (x : UInt32), which x → a.numbers[s]? = some x → b.numbers[s]? = some x

theorem Names.Keeps.trans {a b c : Names} {p : UInt32 → Prop} (h : a.Keeps b p) (h' : b.Keeps c p) : a.Keeps c p :=
  fun s x hx ha => h' s x hx (h s x hx ha)

theorem Names.only_iff (n : Names) (used : List UInt32) (s : String) (x : UInt32) :
    (n.only used).numbers[s]? = some x ↔ n.numbers[s]? = some x ∧ x ∈ used := by
  simp only [Names.only, Std.HashMap.getElem?_filter', Option.filter_eq_some_iff]
  refine and_congr_right fun _ => ?_
  rw [Std.HashSet.contains_ofList, List.contains_iff_mem]

theorem Names.only_next (n : Names) (used : List UInt32) : (n.only used).next = n.next := by simp only [Names.only]

theorem Names.Good.only {n : Names} (h : n.Good) (used : List UInt32) :
    (n.only used).Good ∧ n.Keeps (n.only used) (· ∈ used) := by
  have he := n.only_iff used
  exact ⟨⟨fun a b x ha hb => h.apart a b x ((he _ _).mp ha).1 ((he _ _).mp hb).1,
    fun a x ha => h.below a x ((he _ _).mp ha).1, h.next⟩, fun s x hx hs => (he _ _).mpr ⟨hs, hx⟩⟩

/-- What turns names into numbers, all of which `has` finds in what it gives. It gives the same whenever the names have the same numbers. -/
@[expose] def Fine (act : StateT Names (Except String) α) (has : UInt32 → α → Prop) : Prop :=
  ∀ names a names', act names = .ok (a, names') → names.Good →
    names'.Good ∧ names.Keeps names' (fun _ => True) ∧
    ∀ m : Names, names'.Keeps m (has · a) → act m = .ok (a, m)

theorem fine_pure {a : α} {has : UInt32 → α → Prop} : Fine (pure a) has := by
  intro names b names' h hn
  cases h
  exact ⟨hn, fun _ _ _ h => h, fun _ _ => rfl⟩

theorem bind_ok {act : StateT Names (Except String) α} {f : α → StateT Names (Except String) β} {names : Names}
    {r : β × Names} : (act >>= f) names = .ok r ↔ ∃ a n, act names = .ok (a, n) ∧ f a n = .ok r := by
  show Except.bind (act names) (fun p => f p.1 p.2) = _ ↔ _
  cases act names with
  | error e => simp [Except.bind]
  | ok p =>
    obtain ⟨a, n⟩ := p
    exact ⟨fun h => ⟨a, n, rfl, h⟩, fun ⟨a', n', h1, h2⟩ => by cases h1; exact h2⟩

/-- What gives something that all is still in that was in what it was given. -/
def Mono (has : UInt32 → Prop) (act : StateT Names (Except String) β) (has' : UInt32 → β → Prop) : Prop :=
  ∀ names b names', act names = .ok (b, names') → ∀ x, has x → has' x b

theorem Fine.bind {act : StateT Names (Except String) α} {f : α → StateT Names (Except String) β}
    {has : UInt32 → α → Prop} {has' : UInt32 → β → Prop} (h : Fine act has) (hf : ∀ a, Fine (f a) has')
    (hs : ∀ a, Mono (has · a) (f a) has') : Fine (act >>= f) has' := by
  intro names b names' hr hn
  obtain ⟨a, n, ha, hr⟩ := bind_ok.mp hr
  obtain ⟨g1, k1, a1⟩ := h _ _ _ ha hn
  obtain ⟨g2, k2, a2⟩ := hf a _ _ _ hr g1
  exact ⟨g2, k1.trans k2, fun m hm => bind_ok.mpr ⟨a, m,
    a1 m fun s x hx hs' => hm s x (hs a _ _ _ hr x hx) (k2 s x trivial hs'), a2 m hm⟩⟩

theorem mono_pure {has : UInt32 → Prop} {b : β} {has' : UInt32 → β → Prop} (h : ∀ x, has x → has' x b) :
    Mono has (pure b) has' := by
  intro names b' names' hr; cases hr; exact h

theorem Mono.bind {has : UInt32 → Prop} {act : StateT Names (Except String) α} {f : α → StateT Names (Except String) β}
    {has' : UInt32 → β → Prop} (hf : ∀ a, Mono has (f a) has') : Mono has (act >>= f) has' := by
  intro names b names' hr
  obtain ⟨a, n, -, hr⟩ := bind_ok.mp hr
  exact hf a _ _ _ hr

theorem run_number (s : String) (m : Names) : Names.number s m = match m.numbers[s]? with
    | some n => .ok (n, m)
    | none => if m.numbers.size ≥ maxNames || m.next ≥ UInt32.size
      then .error s!"there are more than {maxNames} names of kinds and types"
      else .ok (m.next.toUInt32, { numbers := m.numbers.insert s m.next.toUInt32, next := m.next + 1 }) := by
  have run (g : Names → StateT Names (Except String) UInt32) : (get >>= g) m = g m m := rfl
  unfold Names.number
  rw [run]
  cases m.numbers[s]? with
  | some n => rfl
  | none =>
    dsimp only
    rw [run, run]
    split
    · rfl
    · rfl

theorem fine_number (s : String) : Fine (Names.number s) (fun x n => x = n) := by
  intro names n names' hr hn
  have run := run_number s
  rw [run] at hr
  split at hr
  · rename_i n' h
    cases hr
    refine ⟨hn, fun _ _ _ h => h, fun m hm => ?_⟩
    rw [run, hm s n rfl h]
  · split at hr
    · cases hr
    · rename_i h hc
      simp only [ge_iff_le, Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_le] at hc
      cases hr
      have hx : names.next.toUInt32.toNat = names.next := by simp [Nat.mod_eq_of_lt hc.2]
      have he (t : String) (x : UInt32) :
          (names.numbers.insert s names.next.toUInt32)[t]? = some x ↔
            (t ≠ s ∧ names.numbers[t]? = some x) ∨ t = s ∧ x = names.next.toUInt32 := by
        rw [Std.HashMap.getElem?_insert]
        by_cases ht : s = t
        · simp [ht, eq_comm]
        · simp [ht, Ne.symm ht]
      have old {t : String} {x : UInt32} (ht : names.numbers[t]? = some x) : x ≠ names.next.toUInt32 := by
        rintro rfl; have := (hn.below t _ ht).2; omega
      refine ⟨⟨fun a b x ha hb => ?_, fun a x ha => ?_, Nat.le_succ_of_le hn.next⟩, fun t x _ ht => ?_, fun m hm => ?_⟩
      · rcases (he _ _).mp ha with ⟨-, ha'⟩ | ⟨rfl, rfl⟩ <;> rcases (he _ _).mp hb with ⟨-, hb'⟩ | ⟨rfl, hx⟩
        · exact hn.apart a b x ha' hb'
        · exact absurd hx (old ha')
        · exact absurd rfl (old hb')
        · rfl
      · rcases (he _ _).mp ha with ⟨-, ha⟩ | ⟨rfl, rfl⟩
        · have := hn.below a x ha; exact ⟨this.1, Nat.lt_succ_of_lt this.2⟩
        · rw [hx]; exact ⟨hn.next, Nat.lt_succ_self _⟩
      · refine (he _ _).mpr (.inl ⟨?_, ht⟩); rintro rfl; rw [h] at ht; cases ht
      · rw [run, hm s _ rfl ((he _ _).mpr (.inr ⟨rfl, rfl⟩))]

theorem Fine.mapM {f : α → StateT Names (Except String) β} {has : UInt32 → β → Prop} (hf : ∀ a, Fine (f a) has)
    (l : List α) : Fine (l.mapM f) (fun x bs => ∃ b ∈ bs, has x b) := by
  induction l with
  | nil => rw [List.mapM_nil]; exact fine_pure
  | cons a l ih =>
    rw [List.mapM_cons]
    refine (hf a).bind (fun b => ih.bind (fun bs => fine_pure) fun bs => ?_) fun b => .bind fun bs => ?_
    · exact mono_pure fun x ⟨c, hc, hx⟩ => ⟨c, .tail _ hc, hx⟩
    · exact mono_pure fun x hx => ⟨b, .head _, hx⟩

theorem mono_fold {f : β → α → StateT Names (Except String) β} {has : UInt32 → β → Prop} (l : List α)
    (hm : ∀ b, ∀ a ∈ l, Mono (has · b) (f b a) has) : ∀ b, Mono (has · b) (l.foldlM f b) has := by
  induction l with
  | nil => exact fun b => mono_pure fun _ h => h
  | cons a l ih =>
    intro b names c names' hr x hx
    rw [List.foldlM_cons] at hr
    obtain ⟨d, n, h1, h2⟩ := bind_ok.mp hr
    exact ih (fun b a ha => hm b a (.tail _ ha)) d _ _ _ h2 x (hm b a (.head _) _ _ _ h1 x hx)

/-- What the first gives, if there is one, is still there at the end. -/
theorem mono_fold_first {f : β → α → StateT Names (Except String) β} {has : UInt32 → β → Prop} {p : UInt32 → Prop}
    {l : List α} (hl : l ≠ []) (hp : ∀ b a, Mono p (f b a) has) (hm : ∀ b, ∀ a ∈ l, Mono (has · b) (f b a) has) (b : β) :
    Mono p (l.foldlM f b) has := by
  cases l with
  | nil => exact absurd rfl hl
  | cons a l =>
    intro names c names' hr x hx
    rw [List.foldlM_cons] at hr
    obtain ⟨d, n, h1, h2⟩ := bind_ok.mp hr
    exact mono_fold l (fun b a ha => hm b a (.tail _ ha)) d _ _ _ h2 x (hp b a _ _ _ h1 x hx)

theorem Fine.fold {f : β → α → StateT Names (Except String) β} {has : UInt32 → β → Prop} (l : List α)
    (hf : ∀ b, ∀ a ∈ l, Fine (f b a) has) (hm : ∀ b, ∀ a ∈ l, Mono (has · b) (f b a) has) :
    ∀ b, Fine (l.foldlM f b) has := by
  induction l with
  | nil => exact fun b => fine_pure
  | cons a l ih =>
    intro b
    rw [List.foldlM_cons]
    exact (hf b a (.head _)).bind (ih (fun b a ha => hf b a (.tail _ ha)) fun b a ha => hm b a (.tail _ ha))
      (mono_fold l fun b a ha => hm b a (.tail _ ha))

theorem fine_request (a : Asked) : Fine a.request (fun x r => x ∈ numbersOfRequest r) := by
  unfold Asked.request
  refine Fine.bind (has := fun x ps => ∃ p ∈ ps, x = p.type ∨ x ∈ p.demands.toList.map (·.kind))
    (Fine.mapM (fun p => ?_) a.parts) (fun ps => ?_) fun ps => ?_
  · refine Fine.bind (has := fun x ds => ∃ d ∈ ds, x = d.kind) (Fine.mapM (fun d => ?_) _) (fun ds => ?_) fun ds => ?_
    · exact (fine_number d.2).bind (fun _ => fine_pure) fun k => mono_pure fun x h => by simp [h]
    · refine Fine.bind (has := fun x n => x = n) ?_ (fun _ => fine_pure) fun _ => mono_pure fun x h => .inl h
      dsimp only; split
      · exact fine_pure
      · exact fine_number _
    · refine .bind fun _ => mono_pure fun x ⟨d, hd, hx⟩ => .inr ?_
      simp only [List.mem_map]; exact ⟨d, hd, hx.symm⟩
  · refine Fine.bind (has := fun x n => x = n) ?_ (fun _ => fine_pure) fun _ => mono_pure fun x h => ?_
    · dsimp only; split
      · exact fine_pure
      · exact fine_number _
    · exact h ▸ .head _
  · refine .bind fun _ => mono_pure fun x ⟨p, hp, hx⟩ => .tail _ (List.mem_flatMap.mpr ?_)
    exact ⟨p, by simpa using hp, hx.elim (fun e => e ▸ .head _) (.tail _)⟩

theorem fine_numbered (p : Placed) : Fine p.numbered (fun x q => x = q.2) :=
  (fine_number p.name).bind (fun _ => fine_pure) fun _ => mono_pure fun _ h => h

/-- The number of each group and device is among the numbers of the shape. -/
theorem mem_shapeWith {all : List (Placed × UInt32)} {p : Placed × UInt32} (h : p ∈ all) :
    p.2 ∈ numbersOfShape (shapeWith all) := by
  obtain ⟨q, x⟩ := p
  simp only [numbersOfShape, shapeWith, List.mem_append, List.mem_cons, List.mem_map, List.mem_filterMap]
  cases q with
  | group type parent => exact .inr (.inr ⟨(x, parent.toUInt32), ⟨_, h, rfl⟩, rfl⟩)
  | device kind home => exact .inl ⟨(x, home.toUInt32), ⟨_, h, rfl⟩, rfl⟩

theorem fine_shape (items : List Item) : Fine (shapeOf items) (fun x s => x ∈ numbersOfShape s) := by
  unfold shapeOf
  refine (Fine.mapM fine_numbered _).bind (fun _ => fine_pure) fun all => mono_pure ?_
  rintro x ⟨p, hp, rfl⟩
  exact mem_shapeWith hp

/-- With other names, what they need being the same, it is the same again. -/
theorem Fine.again {act : StateT Names (Except String) α} {has : UInt32 → α → Prop} (h : Fine act has) {a : α}
    {n m : Names} (ha : act n = .ok (a, n)) (hn : n.Good) (hm : n.Keeps m (has · a)) : act m = .ok (a, m) :=
  (h _ _ _ ha hn).2.2 m hm

/-! ## Room for names -/

/-- What turns these names into numbers. It fails only if there are too many, with those that are there, or if too many ever got a number,
and then it says something; and never if it has no new ones. -/
@[expose] def Takes (act : StateT Names (Except String) α) (l : List String) : Prop := ∀ names, match act names with
  | .ok (_, now) => (∀ s, s ∈ now.numbers ↔ s ∈ names.numbers ∨ s ∈ l) ∧
    now.next + names.numbers.size = names.next + now.numbers.size
  | .error e => e ≠ "" ∧ ∃ all : List String, all.Nodup ∧ (∀ s ∈ names.numbers, s ∈ all) ∧
    (∀ s ∈ all, s ∈ names.numbers ∨ s ∈ l) ∧ (∃ s ∈ l, s ∉ names.numbers) ∧
    (maxNames < all.length ∨ UInt32.size + names.numbers.size ≤ names.next + all.length)

theorem size_le {a b : Std.HashMap String UInt32} (h : ∀ s, s ∈ a → s ∈ b) : a.size ≤ b.size := by
  rw [← a.length_keys, ← b.length_keys]
  have hn : a.keys.Nodup := by simpa [List.Nodup] using a.distinct_keys
  exact hn.length_le_of_subset fun s hs => Std.HashMap.mem_keys.mpr (h s (Std.HashMap.mem_keys.mp hs))

/-- If there are more names than before, then one is new. -/
theorem new_name {a b : Std.HashMap String UInt32} {l : List String} (h : ∀ s, s ∈ b ↔ s ∈ a ∨ s ∈ l)
    (hs : a.size < b.size) : ∃ s ∈ l, s ∉ a := by
  refine Classical.byContradiction fun hn => Nat.not_le_of_lt hs (size_le fun s hb => ?_)
  exact ((h s).mp hb).elim (fun h => h) fun hl => Classical.byContradiction fun ha => hn ⟨s, hl, ha⟩

theorem takes_pure {a : α} : Takes (pure a) [] := fun _ => ⟨fun _ => by simp, rfl⟩

theorem Takes.bind {act : StateT Names (Except String) α} {f : α → StateT Names (Except String) β} {l l' : List String}
    (h : Takes act l) (h' : ∀ a, Takes (f a) l') : Takes (act >>= f) (l ++ l') := by
  intro names
  have h1 := h names
  rw [show (act >>= f) names = Except.bind (act names) (fun p => f p.1 p.2) from rfl]
  cases ha : act names with
  | error e =>
    rw [ha] at h1
    obtain ⟨said, all, a0, a1, a2, ⟨x, hx, a3⟩, a4⟩ := h1
    exact ⟨said, all, a0, a1, fun s hs => (a2 s hs).imp_right (List.mem_append_left _), ⟨x, List.mem_append_left _ hx, a3⟩, a4⟩
  | ok p =>
    obtain ⟨a, mid⟩ := p
    rw [ha] at h1
    obtain ⟨h1, n1⟩ := h1
    have h2 := h' a mid
    simp only [Except.bind]
    cases hb : f a mid with
    | error e =>
      rw [hb] at h2
      obtain ⟨said, all, a0, a1, a2, ⟨x, hx, a3⟩, a4⟩ := h2
      refine ⟨said, all, a0, fun s hs => a1 s ((h1 s).mpr (.inl hs)), fun s hs => ?_,
        ⟨x, List.mem_append_right _ hx, fun h => a3 ((h1 x).mpr (.inl h))⟩, a4.imp_right fun h => by omega⟩
      rcases a2 s hs with hs | hs
      · exact ((h1 s).mp hs).imp_right (List.mem_append_left _)
      · exact .inr (List.mem_append_right _ hs)
    | ok q =>
      obtain ⟨b, now⟩ := q
      rw [hb] at h2
      obtain ⟨h2, n2⟩ := h2
      refine ⟨fun s => ?_, by omega⟩
      rw [h2, h1, List.mem_append, or_assoc]

theorem Takes.congr {act : StateT Names (Except String) α} {l l' : List String} (h : Takes act l)
    (hl : ∀ s, s ∈ l ↔ s ∈ l') : Takes act l' := by
  intro names
  have := h names
  simpa only [hl] using this

theorem takes_number (s : String) : Takes (Names.number s) [s] := by
  intro names
  rw [run_number]
  cases hs : names.numbers[s]? with
  | some n =>
    have : s ∈ names.numbers := by rw [Std.HashMap.mem_iff_isSome_getElem?, hs]; rfl
    exact ⟨fun t => ⟨.inl, fun h => h.elim (fun h => h) fun h => List.mem_singleton.mp h ▸ this⟩, rfl⟩
  | none =>
    have hn : s ∉ names.numbers := by rw [Std.HashMap.mem_iff_isSome_getElem?, hs]; simp
    dsimp only
    by_cases hc : (names.numbers.size ≥ maxNames || names.next ≥ UInt32.size) = true
    · rw [if_pos hc]
      have hl : (s :: names.numbers.keys).length = names.numbers.size + 1 := by simp
      refine ⟨by simp [toString], s :: names.numbers.keys, List.nodup_cons.mpr ⟨fun h => hn (Std.HashMap.mem_keys.mp h),
          by simpa [List.Nodup] using names.numbers.distinct_keys⟩,
        fun t ht => .tail _ (Std.HashMap.mem_keys.mpr ht), fun t ht => ?_, ⟨s, .head _, hn⟩, ?_⟩
      · rcases List.mem_cons.mp ht with rfl | ht
        · exact .inr (.head _)
        · exact .inl (Std.HashMap.mem_keys.mp ht)
      · rw [hl]
        simp only [Bool.or_eq_true, decide_eq_true_eq] at hc
        omega
    · rw [if_neg hc]
      refine ⟨fun t => ?_, ?_⟩
      · simp only [Std.HashMap.mem_insert, beq_iff_eq, List.mem_singleton]
        rw [or_comm, eq_comm]
      · simp only [Std.HashMap.size_insert, hn, if_false]; omega

theorem Takes.mapM {f : α → StateT Names (Except String) β} {l : α → List String} (hf : ∀ a, Takes (f a) (l a))
    (as : List α) : Takes (as.mapM f) (as.flatMap l) := by
  induction as with
  | nil => rw [List.mapM_nil]; exact takes_pure
  | cons a as ih =>
    rw [List.mapM_cons]
    exact ((hf a).bind fun _ => ih.bind fun _ => takes_pure).congr fun s => by simp

theorem Takes.fold {f : β → α → StateT Names (Except String) β} {l : α → List String} (as : List α)
    (hf : ∀ b, ∀ a ∈ as, Takes (f b a) (l a)) : ∀ b, Takes (as.foldlM f b) (as.flatMap l) := by
  induction as with
  | nil => exact fun _ => takes_pure
  | cons a as ih =>
    intro b
    rw [List.foldlM_cons, List.flatMap_cons]
    exact (hf b a (.head _)).bind (ih fun b a ha => hf b a (.tail _ ha))

theorem takes_request (a : Asked) : Takes a.request a.names := by
  unfold Asked.request
  have type (t : Option String) : Takes (match t with | none => pure WHOLE_WORKER | some t => Names.number t) t.toList := by
    cases t with
    | none => exact takes_pure
    | some t => exact takes_number t
  refine Takes.congr (.bind (.mapM (l := fun p : Part => (p.demands.filter (·.1 != 0)).map (·.2) ++ p.type.toList)
    (fun p => ?_) _) (l' := a.within.toList) fun ps => ?_) fun s => Iff.rfl
  · refine Takes.congr (.bind (.mapM (l := fun d : Nat × String => [d.2]) (fun d => ?_) _) (l' := p.type.toList)
      fun ds => ?_) fun s => by simp only [List.mem_append, List.mem_flatMap, List.mem_map, List.mem_singleton, eq_comm]
    · exact ((takes_number d.2).bind fun _ => takes_pure).congr fun s => by simp
    · exact ((type p.type).bind fun _ => takes_pure).congr fun s => by simp
  · exact ((type a.within).bind fun _ => takes_pure).congr fun s => by simp

theorem takes_shape (items : List Item) : Takes (shapeOf items) (laid items).names := by
  unfold shapeOf
  refine Takes.congr (.bind (.mapM (l := fun p : Placed => [p.name]) (fun p => ?_) _) (l' := []) fun _ => takes_pure) fun s => ?_
  · exact ((takes_number p.name).bind fun _ => takes_pure).congr fun s => by simp
  · simp [Layout.names, eq_comm]

/-! ## Numbers -/

theorem twice_iff (cs : List Char) : twice cs = true ↔ ['_', '_'] <:+: cs := by
  induction cs with
  | nil => simp [twice]
  | cons a rest ih =>
    cases rest with
    | nil => simp [twice, List.infix_cons_iff]
    | cons b rest =>
      rw [twice, Bool.or_eq_true, ih, List.infix_cons_iff (l₁ := ['_', '_']) (a := a)]
      refine or_congr ?_ Iff.rfl
      rw [List.cons_prefix_cons, List.cons_prefix_cons, Bool.and_eq_true, beq_iff_eq, beq_iff_eq]
      simp [eq_comm]

theorem isNumber_iff (w : String) : isNumber w.toList = true ↔ w.isNat = true := by
  rw [String.isNat_iff]
  have ht := twice_iff w.toList
  simp only [isNumber, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff, List.all_eq_true, Bool.or_eq_true,
    beq_iff_eq, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩
    refine ⟨fun e => h1 (by simp [e]), h2, fun h => ?_, h4, h5⟩
    rw [ht.mpr h] at h3; cases h3
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨⟨⟨⟨fun e => h1 (String.toList_eq_nil_iff.mp e), h2⟩, ?_⟩, h4⟩, h5⟩
    exact Bool.eq_false_iff.mpr fun h => h3 (ht.mp h)

/-- A word is the number that `String.toNat?` takes it for. -/
theorem number_eq (w : String) : number w = w.toNat? := by
  unfold number
  by_cases h : w.isNat = true
  · rw [String.toNat?_eq_some_ofDigitChars h, Nat.ofDigitChars_eq_foldl, if_pos ((isNumber_iff w).mpr h)]
  · rw [String.toNat?_eq_none (by simpa using h), if_neg fun hn => h ((isNumber_iff w).mp hn)]

theorem digit_eq {n : Nat} (h : n < 10) : Char.ofNat (48 + n) = n.digitChar := by
  have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> rfl

theorem digits_eq : ∀ (calls n : Nat) (after : List Char), n < calls → digits calls n after = Nat.toDigits 10 n ++ after := by
  intro calls
  induction calls with
  | zero => intro n _ h; omega
  | succ calls ih =>
    intro n after h
    rw [digits]
    by_cases hn : n < 10
    · rw [if_pos hn, Nat.toDigits_of_lt_base hn, digit_eq hn]; rfl
    · rw [if_neg hn, ih _ _ (by omega), Nat.toDigits_eq_if (b := 10) (n := n) (by decide), if_neg hn, digit_eq (Nat.mod_lt _ (by decide)),
        List.append_assoc]
      rfl

/-- The name of a device is its kind and then a number, as `toString` writes it. -/
theorem nameOf_eq (kind : String) (n : Nat) : nameOf kind n = kind ++ toString n := by
  rw [nameOf, digits_eq _ _ _ (Nat.lt_succ_self n), List.append_nil, Nat.toString_eq_ofList_toDigits]

/-! ## Words -/

/-- The words and signs in characters, as `scan` finds them, or none where it has a message. -/
def scanned (letters : List Char) : List Char → Option (List Token)
  | [] => if letters.length > maxName then none else some (wordOf letters)
  | c :: rest =>
    if isWordChar c then scanned (c :: letters) rest
    else if letters.length > maxName then none
    else if !isSign c && !c.isWhitespace then none
    else (scanned [] rest).map fun more => wordOf letters ++ (if isSign c then [String.singleton c] else []) ++ more

theorem scan_eq (whole : String) : ∀ (cs letters : List Char), (scan whole letters cs).toOption = scanned letters cs := by
  intro cs
  induction cs with
  | nil => intro letters; simp only [scan, scanned]; split <;> rfl
  | cons c rest ih =>
    intro letters
    simp only [scan, scanned]
    split
    · exact ih _
    · split
      · rfl
      · split
        · rfl
        · rw [← ih []]
          cases scan whole [] rest <;> rfl

theorem tokens_eq (s : String) (most : Nat) :
    (tokens s most).toOption = if s.utf8ByteSize > most then none else scanned [] s.toList := by
  unfold tokens
  split
  · rfl
  · exact scan_eq s _ _

/-- Characters of names alone are one word, with the letters before them, if that is not too long. -/
theorem scanned_name : ∀ (cs letters : List Char), (∀ c ∈ cs, isWordChar c = true) →
    scanned letters cs = if letters.length + cs.length > maxName then none else some (wordOf (cs.reverse ++ letters)) := by
  intro cs
  induction cs with
  | nil => intro letters _; simp [scanned]
  | cons c rest ih =>
    intro letters h
    rw [scanned, if_pos (h c (.head _)), ih _ fun x hx => h x (.tail _ hx)]
    simp only [List.length_cons, List.reverse_cons, List.append_assoc, List.singleton_append]
    have e : letters.length + 1 + rest.length = letters.length + (rest.length + 1) := by omega
    simp only [e]

/-- A sign or a blank ends the word before it, and what comes after it is read by itself. -/
theorem scanned_split {c : Char} (hw : isWordChar c = false) (hc : isSign c = true ∨ c.isWhitespace = true) (b : List Char) :
    ∀ (a letters : List Char), scanned letters (a ++ c :: b) = match scanned letters a, scanned [] b with
      | some x, some y => some (x ++ (if isSign c then [String.singleton c] else []) ++ y)
      | _, _ => none := by
  have ok : (!isSign c && !c.isWhitespace) = false := by rcases hc with h | h <;> simp [h]
  intro a
  induction a with
  | nil =>
    intro letters
    simp only [List.nil_append, scanned, hw, ok, Bool.false_eq_true, if_false]
    split
    · rfl
    · cases scanned [] b <;> rfl
  | cons x a ih =>
    intro letters
    simp only [List.cons_append, scanned]
    split
    · exact ih _
    · split
      · rfl
      · split
        · rfl
        · rw [ih []]
          cases scanned [] a <;> cases scanned [] b <;> simp

/-- Any other character has the text refused. -/
theorem scanned_other {c : Char} (hw : isWordChar c = false) (hs : isSign c = false) (hb : c.isWhitespace = false) (b : List Char) :
    ∀ (a letters : List Char), scanned letters (a ++ c :: b) = none := by
  intro a
  induction a with
  | nil => intro letters; simp [scanned, hw, hs, hb]
  | cons x a ih =>
    intro letters
    simp only [List.cons_append, scanned]
    split
    · exact ih _
    · split
      · rfl
      · split
        · rfl
        · rw [ih []]; rfl

theorem sign_not_word {c : Char} (h : isSign c = true) : isWordChar c = false := by
  simp only [isSign, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with ((rfl | rfl) | rfl) | rfl <;> decide

theorem blank_not_word {c : Char} (h : c.isWhitespace = true) : isWordChar c = false := by
  simp only [Char.isWhitespace, Bool.or_eq_true, decide_eq_true_eq] at h
  rcases h with ((rfl | rfl) | rfl) | rfl <;> decide

/-! ## The names of devices -/

theorem namesOf_length : ∀ (kinds before : List String), (namesOf before kinds).length = kinds.length := by
  intro kinds
  induction kinds with
  | nil => intro _; rfl
  | cons k rest ih => intro before; simp [namesOf, ih]

/-- The name of a device is its kind, and how many of that kind there are before it. -/
theorem namesOf_get : ∀ (kinds before : List String) (i : Nat),
    (namesOf before kinds)[i]? = kinds[i]?.map fun k => nameOf k ((before ++ kinds.take i).count k) := by
  intro kinds
  induction kinds with
  | nil => intro _ _; simp [namesOf]
  | cons k rest ih =>
    intro before i
    cases i with
    | zero => simp [namesOf]
    | succ i =>
      simp only [namesOf, List.getElem?_cons_succ, ih, List.take_succ_cons]
      congr 1
      funext x
      congr 1
      simp only [List.count_append, List.count_cons]
      omega

/-! ## What is made of names -/

/-- The number that a name has, or 0 if it has none. -/
def Names.at (names : Names) (s : String) : UInt32 := (names.numbers[s]?).getD 0

/-- Whether the names that have numbers here have the same there. -/
def Names.Within (a b : Names) : Prop := ∀ (s : String) (x : UInt32), a.numbers[s]? = some x → b.numbers[s]? = some x

/-- What turns names into numbers, and gives `spec` of the numbers that the names have afterwards, which `used` all have then. The names
keep their numbers, so it is also `spec` of the numbers that they have at any time after. -/
def Reads (act : StateT Names (Except String) α) (spec : (String → UInt32) → α) (used : List String) : Prop :=
  ∀ names a after, act names = .ok (a, after) → names.Within after ∧
    ∀ m : Names, after.Within m → a = spec m.at ∧ ∀ s ∈ used, ∃ x, m.numbers[s]? = some x

theorem reads_pure {a : α} : Reads (pure a) (fun _ => a) [] := by
  intro names b after h
  cases h
  exact ⟨fun _ _ h => h, fun _ _ => ⟨rfl, fun _ h => by cases h⟩⟩

theorem reads_number (s : String) : Reads (Names.number s) (fun g => g s) [s] := by
  intro names a after h
  rw [run_number] at h
  have known {m : Names} {x : UInt32} (hm : m.numbers[s]? = some x) : x = m.at s ∧ ∀ t ∈ [s], ∃ y, m.numbers[t]? = some y :=
    ⟨by simp [Names.at, hm], fun t ht => by rw [List.mem_singleton.mp ht]; exact ⟨x, hm⟩⟩
  split at h
  · rename_i n hn
    cases h
    exact ⟨fun _ _ h => h, fun m hm => known (hm s _ hn)⟩
  · rename_i hn
    split at h
    · cases h
    · cases h
      refine ⟨fun t x ht => ?_, fun m hm => known (hm s _ (by simp))⟩
      rw [Std.HashMap.getElem?_insert]
      split
      · rename_i e
        rw [beq_iff_eq] at e
        rw [← e, hn] at ht; cases ht
      · exact ht

theorem Reads.bind {act : StateT Names (Except String) α} {f : α → StateT Names (Except String) β}
    {spec : (String → UInt32) → α} {spec' : α → (String → UInt32) → β} {used used' : List String}
    (h : Reads act spec used) (hf : ∀ a, Reads (f a) (spec' a) used') :
    Reads (act >>= f) (fun g => spec' (spec g) g) (used ++ used') := by
  intro names b after hr
  obtain ⟨a, mid, ha, hb⟩ := bind_ok.mp hr
  obtain ⟨w1, r1⟩ := h _ _ _ ha
  obtain ⟨w2, r2⟩ := hf a _ _ _ hb
  refine ⟨fun s x hs => w2 s x (w1 s x hs), fun m hm => ?_⟩
  obtain ⟨e1, u1⟩ := r1 m fun s x hs => hm s x (w2 s x hs)
  obtain ⟨e2, u2⟩ := r2 m hm
  refine ⟨by rw [e2, e1], fun s hs => ?_⟩
  rcases List.mem_append.mp hs with hs | hs
  · exact u1 s hs
  · exact u2 s hs

theorem Reads.congr {act : StateT Names (Except String) α} {spec spec' : (String → UInt32) → α} {used used' : List String}
    (h : Reads act spec used) (hs : ∀ g, spec g = spec' g) (hu : ∀ s ∈ used', s ∈ used) : Reads act spec' used' := by
  intro names a after hr
  obtain ⟨w, r⟩ := h _ _ _ hr
  exact ⟨w, fun m hm => ⟨(r m hm).1.trans (hs _), fun s hs => (r m hm).2 s (hu s hs)⟩⟩

theorem Reads.mapM {f : α → StateT Names (Except String) β} {spec : α → (String → UInt32) → β} {used : α → List String}
    (hf : ∀ a, Reads (f a) (spec a) (used a)) (l : List α) :
    Reads (l.mapM f) (fun g => l.map (spec · g)) (l.flatMap used) := by
  induction l with
  | nil => rw [List.mapM_nil]; exact reads_pure
  | cons a l ih =>
    rw [List.mapM_cons]
    exact ((hf a).bind fun b => ih.bind fun bs => reads_pure).congr (fun g => rfl) fun s hs => by simpa using hs

/-- The request of what is asked for, by the numbers that names have. -/
def requestWith (g : String → UInt32) (a : Asked) : device_request :=
  let type : Option String → UInt32
    | none => WHOLE_WORKER
    | some t => g t
  let parts := a.parts.map fun p =>
    let demands := (p.demands.filter (·.1 != 0)).map fun d =>
      ((Inhabited.default : device_demand).modify_kind fun _ => g d.2).modify_count fun _ => d.1.toUInt32
    ({ type := type p.type, n_demands := demands.length.toUInt32, demands := demands.toArray } : request_part)
  { within := type a.within, n_parts := parts.length.toUInt32, parts := parts.toArray }

theorem reads_request (a : Asked) : Reads a.request (requestWith · a) a.names := by
  have type (t : Option String) : Reads (match t with | none => pure WHOLE_WORKER | some t => Names.number t)
      (fun g => match t with | none => WHOLE_WORKER | some t => g t) t.toList := by
    cases t with
    | none => exact reads_pure
    | some t => exact reads_number t
  unfold Asked.request
  refine Reads.congr (.bind (.mapM (fun (p : Part) => .bind (.mapM (fun (d : Nat × String) =>
    (reads_number d.2).bind fun _ => reads_pure) _) fun ds => (type p.type).bind fun _ => reads_pure) _)
    fun ps => (type a.within).bind fun _ => reads_pure) (fun g => ?_) fun s hs => ?_
  · rfl
  · simpa [Asked.names] using hs

theorem reads_numbered (p : Placed) : Reads p.numbered (fun g => (p, g p.name)) [p.name] :=
  ((reads_number p.name).bind fun _ => reads_pure).congr (fun _ => rfl) fun s hs => by simpa using hs

theorem reads_shape (items : List Item) :
    Reads (shapeOf items) (fun g => shapeWith ((laid items).placed.map fun p => (p, g p.name))) (laid items).names := by
  unfold shapeOf
  exact ((Reads.mapM reads_numbered _).bind fun _ => reads_pure).congr (fun _ => rfl) fun s hs => by simpa [Layout.names, eq_comm] using hs

/-! ## How many groups and devices -/

mutual

theorem lay_size : ∀ (item : Item) (parent : Nat) (l : Layout), (item.lay parent l).placed.length = l.placed.length + item.size
  | .devices n kind, parent, l => by simp [Item.lay, Item.size]
  | .groups n type items, parent, l => by
    simp only [Item.lay, Item.size]
    induction n with
    | zero => simp [times]
    | succ n ih =>
      rw [times, layAll_size items, List.length_append, ih, Nat.succ_mul]
      simp only [List.length_cons, List.length_nil]
      omega

theorem layAll_size : ∀ (items : List Item) (parent : Nat) (l : Layout),
    (Item.layAll parent l items).placed.length = l.placed.length + Item.sizeAll items
  | [], _, _ => by simp [Item.layAll, Item.sizeAll]
  | item :: rest, parent, l => by rw [Item.layAll, layAll_size rest, lay_size item, Item.sizeAll]; omega

end

/-- The size of items is how many groups and devices they are, laid out. -/
theorem sizeAll_eq (items : List Item) : Item.sizeAll items = (laid items).placed.length := by
  rw [laid, layAll_size]; simp

mutual

theorem same_iff : ∀ (a b : Item), a.same b = true ↔ a = b
  | .devices n k, .devices n' k' => by simp [Item.same]
  | .groups n t is, .groups n' t' is' => by simp [Item.same, sameAll_iff is is', and_assoc]
  | .devices _ _, .groups _ _ _ => by simp [Item.same]
  | .groups _ _ _, .devices _ _ => by simp [Item.same]

theorem sameAll_iff : ∀ (as bs : List Item), Item.sameAll as bs = true ↔ as = bs
  | [], [] => by simp [Item.sameAll]
  | a :: as, b :: bs => by simp [Item.sameAll, same_iff a b, sameAll_iff as bs]
  | [], _ :: _ => by simp [Item.sameAll]
  | _ :: _, [] => by simp [Item.sameAll]

end

/-! ## A whole machine -/

theorem eraseDups_nodup (l : List String) : l.eraseDups.Nodup := by
  match l with
  | [] => simp
  | a :: as =>
    rw [List.eraseDups_cons, List.nodup_cons]
    refine ⟨fun h => ?_, eraseDups_nodup _⟩
    have := (List.mem_filter.mp (List.mem_eraseDups.mp h)).2
    simp at this
termination_by l.length
decreasing_by simp only [List.length_cons]; exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- Of names that are different, one at most is of a kind. -/
theorem sum_of_kind {l : List String} (hn : l.Nodup) (f : String → Nat) (kind : String) :
    (((l.map fun k => (k, f k)).filter (·.1 == kind)).map (·.2)).sum = if kind ∈ l then f kind else 0 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have hc := List.nodup_cons.mp hn
    rw [List.map_cons, List.filter_cons]
    by_cases h : a = kind
    · subst h
      simp [ih hc.2, hc.1]
    · have hk : ¬ kind = a := fun e => h e.symm
      simp [h, hk, ih hc.2]

theorem totals_perm (items : List Item) :
    (totals items).Perm ((laid items).kinds.eraseDups.map fun kind => (kind, (laid items).kinds.count kind)) :=
  List.mergeSort_perm _ _

/-- What is asked for of a kind, by its name, is how many devices of that kind there are. -/
theorem totals_sum (items : List Item) (kind : String) :
    (((totals items).filter (·.1 == kind)).map (·.2)).sum = (laid items).kinds.count kind := by
  rw [(((totals_perm items).filter _).map _).sum_nat, sum_of_kind (eraseDups_nodup _)]
  split
  · rfl
  · rename_i h
    exact (List.count_eq_zero.mpr fun hm => h (List.mem_eraseDups.mpr hm)).symm

theorem totals_pos (items : List Item) : ∀ p ∈ totals items, p.2 ≠ 0 := by
  intro p hp
  obtain ⟨kind, hk, rfl⟩ := List.mem_map.mp ((totals_perm items).mem_iff.mp hp)
  exact Nat.ne_of_gt (List.count_pos_iff.mpr (List.mem_eraseDups.mp hk))

theorem totals_length (items : List Item) : (totals items).length = (laid items).kinds.eraseDups.length := by
  rw [(totals_perm items).length_eq, List.length_map]

/-- The parts are all the kinds, in their order, and each part has some and no more than it may. -/
theorem split_spec : ∀ (most : Nat) (kinds : List (String × Nat)), kinds.length ≤ most * 16 →
    (Asked.split kinds most).flatMap (·.demands) = kinds.map (fun x => (x.2, x.1)) ∧ (Asked.split kinds most).length ≤ most ∧
    ∀ p ∈ Asked.split kinds most, p.type = none ∧ p.demands.length ≠ 0 ∧ p.demands.length ≤ 16 ∧
      ∀ d ∈ p.demands, ∃ x ∈ kinds, d = (x.2, x.1) := by
  have h16 : MAX_PART_DEMANDS.toNat = 16 := rfl
  intro most
  induction most with
  | zero =>
    intro kinds h
    have : kinds = [] := List.length_eq_zero_iff.mp (by omega)
    subst this
    simp [Asked.split]
  | succ most ih =>
    intro kinds h
    rw [Asked.split]
    by_cases he : kinds.isEmpty = true
    · rw [if_pos he]
      have : kinds = [] := List.isEmpty_iff.mp he
      subst this
      simp
    · rw [if_neg he, h16]
      have hl : kinds.length ≠ 0 := fun e => he (List.isEmpty_iff.mpr (List.length_eq_zero_iff.mp e))
      obtain ⟨h1, h2, h3⟩ := ih (kinds.drop 16) (by rw [List.length_drop, Nat.succ_mul] at *; omega)
      refine ⟨?_, by simp only [List.length_cons]; omega, fun p hp => ?_⟩
      · rw [List.flatMap_cons, h1, ← List.map_append, List.take_append_drop]
      · rcases List.mem_cons.mp hp with rfl | hp
        · refine ⟨rfl, ?_, ?_, fun d hd => ?_⟩
          · simp only [List.length_map, List.length_take]; omega
          · simp only [List.length_map, List.length_take]; omega
          · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hd
            exact ⟨x, List.mem_of_mem_take hx, rfl⟩
        · obtain ⟨t, n, m, hd⟩ := h3 p hp
          exact ⟨t, n, m, fun d hm => let ⟨x, hx, e⟩ := hd d hm; ⟨x, List.mem_of_mem_drop hx, e⟩⟩

/-- A whole machine can be asked for just if it has a device, and no more kinds than a request has room for. -/
theorem all_isSome (has : List Item) :
    (Asked.all has).isSome = (decide ((laid has).kinds ≠ []) && decide ((laid has).kinds.eraseDups.length ≤ 128)) := by
  have e : MAX_REQUEST_PARTS.toNat * MAX_PART_DEMANDS.toNat = 128 := rfl
  have hempty : (totals has).isEmpty = true ↔ (laid has).kinds = [] := by
    rw [List.isEmpty_iff, ← List.length_eq_zero_iff, totals_length, List.length_eq_zero_iff]
    cases (laid has).kinds with
    | nil => simp
    | cons a l => simp [List.eraseDups_cons]
  unfold Asked.all
  simp only [e, totals_length]
  by_cases h1 : (laid has).kinds = []
  · simp [hempty.mpr h1, h1]
  · have : (totals has).isEmpty = false := Bool.eq_false_iff.mpr fun h => h1 (hempty.mp h)
    by_cases h2 : (laid has).kinds.eraseDups.length ≤ 128
    · simp [this, h1, h2, Nat.not_lt.mpr h2]
    · simp [this, h1, h2, Nat.lt_of_not_le h2]

/-- What asks for a whole machine is the kinds of its devices, with how many there are of each, in parts. -/
theorem all_parts {has : List Item} {asked : Asked} (h : Asked.all has = some asked) :
    asked.within = none ∧ asked.parts = Asked.split (totals has) 8 ∧ (totals has).length ≤ 8 * 16 := by
  have e : MAX_REQUEST_PARTS.toNat * MAX_PART_DEMANDS.toNat = 128 := rfl
  have e8 : MAX_REQUEST_PARTS.toNat = 8 := rfl
  unfold Asked.all at h
  simp only [e, e8] at h
  split at h
  · cases h
  · rename_i hc
    cases h
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt] at hc
    exact ⟨rfl, rfl, hc.2⟩

end Platform
