module

public import impl.Platform
public import Std.Data.HashMap.Lemmas
public import Std.Data.HashSet.Lemmas
import all impl.Platform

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

theorem fine_add (item : Item) (parent : UInt32) (shape : worker_shape) :
    Fine (item.add parent shape) (fun x s => x ∈ numbersOfShape s) ∧
      Mono (· ∈ numbersOfShape shape) (item.add parent shape) (fun x s => x ∈ numbersOfShape s) := by
  unfold Item.add
  split
  · exact ⟨fine_pure, mono_pure fun _ h => h⟩
  · exact ⟨fine_pure, mono_pure fun _ h => h⟩
  · rename_i n kind hn
    refine ⟨(fine_number kind).bind (fun _ => fine_pure) fun k => mono_pure ?_, .bind fun k => mono_pure ?_⟩
    · rintro x rfl
      have : n ≠ 0 := by simpa using hn
      simp [numbersOfShape, this]
    · intro x hx; simp only [numbersOfShape, Array.toList_append, List.mem_append] at hx ⊢; grind
  · rename_i n type items hn
    have mono (group : UInt32) (l : List { x // x ∈ items }) :=
      mono_fold (f := fun shape (i : { x // x ∈ items }) => i.1.add group shape)
        (has := fun x s => x ∈ numbersOfShape s) l fun b a _ => (fine_add a.1 group b).2
    have fine (group : UInt32) (l : List { x // x ∈ items }) :=
      Fine.fold (f := fun shape (i : { x // x ∈ items }) => i.1.add group shape)
        (has := fun x s => x ∈ numbersOfShape s) l (fun b a _ => (fine_add a.1 group b).1)
        fun b a _ => (fine_add a.1 group b).2
    have pushed (sh : worker_shape) (type : UInt32) (x : UInt32) (h : x ∈ numbersOfShape sh ∨ x = type) :
        x ∈ numbersOfShape { sh with
          n_groups := sh.n_groups + 1, types := sh.types.push type, parents := sh.parents.push parent } := by
      simp only [numbersOfShape, Array.toList_push, List.mem_append, List.mem_singleton] at h ⊢
      rcases h with (h | h) | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr h)
    have some : List.range n ≠ [] := by
      have : n ≠ 0 := by simpa using hn
      simpa [List.range_eq_nil] using this
    have keeps (t : UInt32) (b : worker_shape) (i : Nat) (_ : i ∈ List.range n) :
        Mono (· ∈ numbersOfShape b) (items.attach.foldlM (init := { b with
          n_groups := b.n_groups + 1, types := b.types.push t, parents := b.parents.push parent })
          fun shape i => i.1.add b.n_groups shape) (fun x s => x ∈ numbersOfShape s) := fun names c names' h x hx =>
      mono b.n_groups items.attach _ names c names' h x (pushed b t x (.inl hx))
    constructor
    · refine (fine_number type).bind (fun t => ?_) fun t => ?_
      · exact Fine.fold _ (fun b _ _ => fine _ _ _) (keeps t) _
      · exact mono_fold_first some (fun b _ names c names' h x hx =>
          mono b.n_groups items.attach _ names c names' h x (pushed b t x (.inr hx))) (keeps t) _
    · exact .bind fun t => mono_fold _ (keeps t) _
termination_by sizeOf item
decreasing_by all_goals subst_vars; have := List.sizeOf_lt_of_mem a.2; simp only [Item.groups.sizeOf_spec]; omega

theorem fine_shape (items : List Item) : Fine (shapeOf items) (fun x s => x ∈ numbersOfShape s) :=
  .fold _ (fun b a _ => (fine_add a 0 b).1) (fun b a _ => (fine_add a 0 b).2) _

/-- With other names, what they need being the same, it is the same again. -/
theorem Fine.again {act : StateT Names (Except String) α} {has : UInt32 → α → Prop} (h : Fine act has) {a : α}
    {n m : Names} (ha : act n = .ok (a, n)) (hn : n.Good) (hm : n.Keeps m (has · a)) : act m = .ok (a, m) :=
  (h _ _ _ ha hn).2.2 m hm

/-! ## Room for names -/

/-- What turns these names into numbers. It fails only if there are too many, with those that are there, or if too many ever got a number;
and never if it has no new ones. -/
@[expose] def Takes (act : StateT Names (Except String) α) (l : List String) : Prop := ∀ names, match act names with
  | .ok (_, now) => (∀ s, s ∈ now.numbers ↔ s ∈ names.numbers ∨ s ∈ l) ∧
    now.next + names.numbers.size = names.next + now.numbers.size
  | .error _ => ∃ all : List String, all.Nodup ∧ (∀ s ∈ names.numbers, s ∈ all) ∧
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
    obtain ⟨all, a0, a1, a2, ⟨x, hx, a3⟩, a4⟩ := h1
    exact ⟨all, a0, a1, fun s hs => (a2 s hs).imp_right (List.mem_append_left _), ⟨x, List.mem_append_left _ hx, a3⟩, a4⟩
  | ok p =>
    obtain ⟨a, mid⟩ := p
    rw [ha] at h1
    obtain ⟨h1, n1⟩ := h1
    have h2 := h' a mid
    simp only [Except.bind]
    cases hb : f a mid with
    | error e =>
      rw [hb] at h2
      obtain ⟨all, a0, a1, a2, ⟨x, hx, a3⟩, a4⟩ := h2
      refine ⟨all, a0, fun s hs => a1 s ((h1 s).mpr (.inl hs)), fun s hs => ?_,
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
      refine ⟨s :: names.numbers.keys, List.nodup_cons.mpr ⟨fun h => hn (Std.HashMap.mem_keys.mp h),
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

theorem takes_add (item : Item) (parent : UInt32) (shape : worker_shape) : Takes (item.add parent shape) item.names := by
  unfold Item.add Item.names
  split
  · exact takes_pure
  · exact takes_pure
  · rename_i n kind hn
    have : n ≠ 0 := by simpa using hn
    simp only [this, if_false]
    exact (takes_number kind).bind fun _ => takes_pure
  · rename_i n type items hn
    have hn : n ≠ 0 := by simpa using hn
    simp only [hn, if_false]
    refine ((takes_number type).bind fun t => Takes.fold (l := fun _ => items.attach.flatMap fun (i : { x // x ∈ items }) => i.1.names)
      (List.range n) (fun b _ _ => Takes.fold (l := fun (i : { x // x ∈ items }) => i.1.names) _
        (fun b a _ => takes_add a.1 _ b) _) _).congr ?_
    intro s
    have : ∃ i, i < n := ⟨0, Nat.pos_of_ne_zero hn⟩
    simp only [List.mem_append, List.mem_singleton, List.mem_cons, List.mem_flatMap, List.mem_range]
    exact or_congr (by simp) ⟨fun ⟨_, _, h⟩ => h, fun h => let ⟨i, hi⟩ := this; ⟨i, hi, h⟩⟩
termination_by sizeOf item
decreasing_by all_goals subst_vars; have := List.sizeOf_lt_of_mem a.2; simp only [Item.groups.sizeOf_spec]; omega

theorem takes_shape (items : List Item) : Takes (shapeOf items) (items.flatMap Item.names) :=
  .fold _ (fun b a _ => takes_add a 0 b) _

end Platform
