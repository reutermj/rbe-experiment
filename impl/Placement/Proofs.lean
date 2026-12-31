module

public import impl.Placement
import all impl.Placement

/-! Proof that `Placement.place` finds devices that do, and finds them whenever there are any. -/

public section

namespace Placement

/-! ## Groups in groups -/

/-- The first group with a number of at most `v` that `g` is, or is in. It is `v` just if `g` is in `v`. -/
def Problem.climb (p : Problem) (v g : Nat) : Nat :=
  if g ≤ v then g else p.climb v (min (p.parent g) (g - 1))
termination_by g
decreasing_by omega

variable {p : Problem}

theorem climb_of_le {v g : Nat} (h : g ≤ v) : p.climb v g = g := by rw [Problem.climb, if_pos h]

theorem climb_of_lt {v g : Nat} (h : v < g) : p.climb v g = p.climb v (min (p.parent g) (g - 1)) := by
  rw [Problem.climb, if_neg (by omega)]

theorem climb_le (v g : Nat) : p.climb v g ≤ v := by
  induction g using Nat.strongRecOn with
  | ind g ih =>
    by_cases h : g ≤ v
    · rwa [climb_of_le h]
    · rw [climb_of_lt (by omega)]; exact ih _ (by omega)

theorem climb_le_self (v g : Nat) : p.climb v g ≤ g := by
  by_cases h : g ≤ v
  · rw [climb_of_le h]; exact Nat.le_refl _
  · have := climb_le (p := p) v g; omega

theorem climb_climb {v w : Nat} (h : v ≤ w) (g : Nat) : p.climb v (p.climb w g) = p.climb v g := by
  induction g using Nat.strongRecOn with
  | ind g ih =>
    by_cases hg : g ≤ w
    · rw [climb_of_le hg]
    · rw [climb_of_lt (v := w) (g := g) (by omega), climb_of_lt (v := v) (g := g) (by omega)]; exact ih _ (by omega)

/-- Of two groups that something is in, the inner one is in the outer. -/
theorem climb_of_both {v w d : Nat} (h : v ≤ w) (hv : p.climb v d = v) (hw : p.climb w d = w) : p.climb v w = v := by
  rw [← hw, climb_climb h, hv]

theorem climb_trans {v w d : Nat} (hv : p.climb v w = v) (hw : p.climb w d = w) : p.climb v d = v := by
  have : v ≤ w := by rw [← hv]; exact climb_le_self v w
  rw [← climb_climb this, hw, hv]

theorem mem_around (v g : Nat) : v ∈ p.around g ↔ p.climb v g = v := by
  induction g using Nat.strongRecOn with
  | ind g ih =>
    rw [Problem.around]
    split
    · next h => subst h; rw [climb_of_le (Nat.zero_le _)]; simp [eq_comm]
    · next h =>
      rw [List.mem_cons, ih _ (by omega)]
      by_cases hv : v < g
      · rw [climb_of_lt hv]
        exact ⟨fun h => h.resolve_left (by omega), .inr⟩
      · rw [climb_of_le (v := v) (g := g) (by omega), climb_of_le (by omega)]
        omega

theorem around_nodup (g : Nat) : (p.around g).Nodup := by
  induction g using Nat.strongRecOn with
  | ind g ih =>
    rw [Problem.around]
    split
    · simp
    · next h =>
      refine List.nodup_cons.mpr ⟨fun hm => ?_, ih _ (by omega)⟩
      have h1 := climb_le_self (p := p) g (min (p.parent g) (g - 1))
      rw [(mem_around _ _).mp hm] at h1
      omega

/-! ## Counting -/

theorem foldl_modify_getElem! (gs : List Nat) (hn : gs.Nodup) (f : Nat → Nat) (counts : Array Nat) (v : Nat)
    (hv : v < counts.size) : (gs.foldl (fun c g => c.modify g f) counts)[v]! = if v ∈ gs then f counts[v]! else counts[v]! := by
  induction gs generalizing counts with
  | nil => simp
  | cons g gs ih =>
    obtain ⟨h1, h2⟩ := List.nodup_cons.mp hn
    rw [List.foldl_cons, ih h2 _ (by simpa using hv)]
    simp only [getElem!_pos counts v hv, getElem!_pos (counts.modify g f) v (by simpa using hv), Array.getElem_modify,
      List.mem_cons]
    by_cases e : g = v
    · subst e; simp [h1]
    · simp [e, Ne.symm e]

theorem foldl_modify_size (gs : List Nat) (f : Nat → Nat) (counts : Array Nat) :
    (gs.foldl (fun c g => c.modify g f) counts).size = counts.size := by
  induction gs generalizing counts with
  | nil => rfl
  | cons g gs ih => rw [List.foldl_cons, ih]; simp

/-- How many of the devices that satisfy `which` are in group `v`. -/
def Problem.within' (p : Problem) (which : Nat → Bool) (v : Nat) : Nat :=
  (List.range p.devices).countP fun d => which d && p.climb v (p.home d) == v

theorem count_eq {arounds : Array (List Nat)} (ha : arounds = (Array.range p.devices).map fun d => p.around (p.home d))
    (which : Nat → Bool) {v : Nat} (hv : v < p.groups) : (p.count arounds which)[v]! = p.within' which v := by
  have key : ∀ (ds : List Nat) (counts : Array Nat), (∀ d ∈ ds, d < p.devices) → counts.size = p.groups →
      (ds.foldl (init := counts) fun counts d =>
        if which d then arounds[d]!.foldl (init := counts) fun counts g => counts.modify g (· + 1) else counts)[v]! =
        counts[v]! + ds.countP fun d => which d && p.climb v (p.home d) == v := by
    intro ds
    induction ds with
    | nil => intros; simp
    | cons d ds ih =>
      intro counts hd hs
      have hd' : arounds[d]! = p.around (p.home d) := by
        have := hd d (by simp)
        subst ha
        rw [getElem!_pos _ _ (by simpa using this)]; simp
      rw [List.foldl_cons, ih _ (fun d h => hd d (by simp [h])) (by split <;> simp [foldl_modify_size, hs]), List.countP_cons]
      by_cases hw : which d
      · rw [if_pos hw, hd', foldl_modify_getElem! _ (around_nodup _) _ _ _ (by omega)]
        simp only [mem_around, hw, Bool.true_and, beq_iff_eq]
        split <;> omega
      · simp [hw]
  rw [Problem.count, key _ _ (fun d h => List.mem_range.mp h) (by simp), Problem.within']
  simp [hv]

/-! ## Sets of parts -/

theorem testBit_setOf (which : Nat → Bool) (n i : Nat) : (setOf which n).testBit i = (decide (i < n) && which i) := by
  induction n with
  | zero => simp [setOf]
  | succ n ih =>
    rw [setOf]
    by_cases e : i = n
    · subst e; split <;> simp_all
    · have h1 : (1 <<< n).testBit i = false := by
        rw [Nat.testBit_shiftLeft]
        by_cases h : n ≤ i
        · have : i - n ≠ 0 := by omega
          rw [Bool.eq_false_iff]; simp [Nat.testBit_one_eq_true_iff_self_eq_zero]; omega
        · simp [h]
      have h2 : decide (i < n + 1) = decide (i < n) := by simp; omega
      split <;> simp [h1, h2, ih]

theorem setOf_lt (which : Nat → Bool) (n : Nat) : setOf which n < 2 ^ n := by
  refine Nat.lt_pow_two_of_testBit _ fun i hi => ?_
  rw [testBit_setOf]; simp; omega

/-- The parts in a set. -/
def partsOf (n : Nat) (set : Parts) : List Nat := (List.range n).filter set.testBit

theorem partsOf_eq_nil {n : Nat} {set : Parts} (h : set < 2 ^ n) (he : partsOf n set = []) : set = 0 := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.zero_testBit]
  by_cases hi : i < n
  · have := (List.filter_eq_nil_iff.mp he) i (List.mem_range.mpr hi)
    simpa using this
  · exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by omega) (by omega)))

theorem partsOf_all (n : Nat) : partsOf n (2 ^ n - 1) = List.range n := by
  refine List.filter_eq_self.mpr fun i hi => ?_
  rw [Nat.testBit_two_pow_sub_one]; simpa using hi

theorem partsOf_split {n : Nat} {set t : Parts} (h : t &&& set = t) :
    (partsOf n t ++ partsOf n (set ^^^ t)).Perm (partsOf n set) := by
  have hb (i : Nat) : (t.testBit i && set.testBit i) = t.testBit i := by rw [← Nat.testBit_and, h]
  refine List.Perm.trans ?_ (List.filter_append_perm t.testBit (partsOf n set))
  refine .of_eq (congr (congrArg _ ?_) ?_) <;> rw [partsOf, partsOf, List.filter_filter] <;>
    refine List.filter_congr fun i _ => ?_ <;> have := hb i <;> (try rw [Nat.testBit_xor]) <;> revert this <;>
    cases t.testBit i <;> cases set.testBit i <;> simp

theorem and_eq_iff {t set : Parts} : t &&& set = t ↔ ∀ i, t.testBit i → set.testBit i := by
  constructor
  · intro h i hi; rw [← h, Nat.testBit_and] at hi; simp_all
  · intro h; refine Nat.eq_of_testBit_eq fun i => ?_
    rw [Nat.testBit_and]; have := h i; revert this; cases t.testBit i <;> simp

theorem le_of_and_eq {t set : Parts} (h : t &&& set = t) : t ≤ set := by rw [← h]; exact Nat.and_le_right

/-! ## Searches -/

theorem cheapest_spec (candidates : Array Parts) (cost : Parts → Nat) :
    ((cheapest candidates cost).2 ≠ 0 →
      (cheapest candidates cost).1 ∈ candidates ∧ cost (cheapest candidates cost).1 = (cheapest candidates cost).2) ∧
    ((∃ t ∈ candidates, cost t ≠ 0) → (cheapest candidates cost).2 ≠ 0) := by
  rw [cheapest, ← Array.foldl_toList]
  simp only [← Array.mem_toList_iff]
  generalize candidates.toList = ts
  have key : ∀ (ts all : List Parts) (best : Parts × Nat), (∀ t ∈ ts, t ∈ all) →
      (best.2 ≠ 0 → best.1 ∈ all ∧ cost best.1 = best.2) →
      let out := ts.foldl (init := best) fun best t =>
        let c := cost t
        if c != 0 && (best.2 == 0 || c < best.2) then (t, c) else best
      (out.2 ≠ 0 → out.1 ∈ all ∧ cost out.1 = out.2) ∧ (best.2 ≠ 0 ∨ (∃ t ∈ ts, cost t ≠ 0) → out.2 ≠ 0) := by
    intro ts all
    induction ts with
    | nil => intro best _ h; exact ⟨h, fun h => by simpa using h⟩
    | cons t ts ih =>
      intro best hall h
      simp only [List.foldl_cons]
      have ht := hall t (by simp)
      have hts := fun u hu => hall u (List.mem_cons_of_mem _ hu)
      split
      · next hc =>
        simp only [Bool.and_eq_true, bne_iff_ne] at hc
        obtain ⟨a, b⟩ := ih (t, cost t) hts fun _ => ⟨ht, rfl⟩
        exact ⟨a, fun _ => b (.inl hc.1)⟩
      · next hc =>
        obtain ⟨a, b⟩ := ih best hts h
        refine ⟨a, fun hx => b ?_⟩
        simp only [Bool.and_eq_true, bne_iff_ne, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
        rcases hx with hx | ⟨u, hu, hne⟩
        · exact .inl hx
        · rcases List.mem_cons.mp hu with rfl | hu
          · exact .inl fun h0 => hc ⟨hne, .inl h0⟩
          · exact .inr ⟨u, hu, hne⟩
  obtain ⟨a, b⟩ := key ts ts (0, 0) (fun _ h => h) (fun h => absurd rfl h)
  exact ⟨a, fun h => b (.inr h)⟩

theorem pick_spec (n : Nat) (ok : Nat → Bool) (better : Nat → Nat → Bool) :
    (∀ d, pick n ok better = some d → d < n ∧ ok d) ∧ ((∃ d < n, ok d) → (pick n ok better).isSome) := by
  rw [pick]
  have key : ∀ (ds : List Nat) (best : Option Nat), (∀ d ∈ ds, d < n) → (∀ d, best = some d → d < n ∧ ok d) →
      let out := ds.foldl (init := best) fun best d =>
        if !ok d then best else
        match best with
        | none => some d
        | some b => if better d b then some d else best
      (∀ d, out = some d → d < n ∧ ok d) ∧ (best.isSome ∨ (∃ d ∈ ds, ok d) → out.isSome) := by
    intro ds
    induction ds with
    | nil => intro best _ h; exact ⟨h, fun h => by simpa using h⟩
    | cons d ds ih =>
      intro best hd h
      simp only [List.foldl_cons]
      have hds := fun u hu => hd u (List.mem_cons_of_mem _ hu)
      by_cases ho : ok d
      · simp only [ho, Bool.not_true, Bool.false_eq_true, if_false]
        have h1 : ∀ b : Option Nat, (b = some d ∨ b = best) → ∀ e, b = some e → e < n ∧ ok e := by
          rintro b (rfl | rfl) e he
          · cases he; exact ⟨hd _ (by simp), ho⟩
          · exact h e he
        cases best with
        | none => obtain ⟨a, b⟩ := ih (some d) hds (h1 _ (.inl rfl)); exact ⟨a, fun _ => b (.inl rfl)⟩
        | some b =>
          by_cases hb : better d b
          · simp only [hb, if_true]
            obtain ⟨a, b⟩ := ih (some d) hds (h1 _ (.inl rfl)); exact ⟨a, fun _ => b (.inl rfl)⟩
          · simp only [hb, if_false]
            obtain ⟨a, b⟩ := ih (some b) hds h; exact ⟨a, fun _ => b (.inl rfl)⟩
      · simp only [ho, Bool.not_false, if_true]
        obtain ⟨a, b⟩ := ih best hds h
        refine ⟨a, fun hx => b (hx.imp_right ?_)⟩
        rintro ⟨u, hu, hou⟩
        rcases List.mem_cons.mp hu with rfl | hu
        · exact absurd hou ho
        · exact ⟨u, hu, hou⟩
  obtain ⟨a, b⟩ := key (List.range n) none (fun d h => List.mem_range.mp h) (by simp)
  exact ⟨a, fun ⟨d, h1, h2⟩ => b (.inr ⟨d, List.mem_range.mpr h1, h2⟩)⟩

/-! ## Which groups parts can be in

`places` has parts with the group each is in. -/

/-- How many of a kind the parts in group `v` ask for. -/
def Problem.load (p : Problem) (places : List (Nat × Nat)) (v : Nat) (k : UInt32) : Nat :=
  (places.map fun a => if p.climb v a.2 = v then p.asks a.1 k else 0).sum

def Problem.has (p : Problem) (k : UInt32) (v : Nat) : Nat := p.within' (fun d => p.free d && p.kind d == k) v

/-- The parts of `set` are in groups past `g`, all of them in `h` and in no other group between that and `g`. -/
structure Problem.Beyond (p : Problem) (g h : Nat) (set : Parts) (places : List (Nat × Nat)) : Prop where
  parts : (places.map Prod.fst).Perm (partsOf p.parts set)
  groups : ∀ a ∈ places, g < a.2 ∧ a.2 < p.groups ∧ p.climb g a.2 = h ∧ p.type a.2 = p.partType a.1
  loads : ∀ v, g < v → v < p.groups → ∀ k ∈ p.kinds, p.load places v k ≤ p.has k v

/-- The parts of `set` are in group `g`: directly only if they are `among` a set, or in one of its inner groups. -/
structure Problem.Inside (p : Problem) (g : Nat) (among : Parts) (set : Parts) (places : List (Nat × Nat)) : Prop where
  parts : (places.map Prod.fst).Perm (partsOf p.parts set)
  groups : ∀ a ∈ places, a.2 = g ∧ among.testBit a.1 ∨
    g < a.2 ∧ a.2 < p.groups ∧ p.climb g a.2 = g ∧ p.type a.2 = p.partType a.1
  loads : ∀ v, g ≤ v → v < p.groups → ∀ k ∈ p.kinds, p.load places v k ≤ p.has k v

/-- A choice is a way to do something, if there is one. -/
def Choice.Right (c : Choice) (does : List (Nat × Nat) → Prop) : Prop :=
  (c.cost ≠ 0 → does c.places) ∧ ∀ places, does places → c.cost ≠ 0

theorem Choice.Right.costing {c : Choice} {does : List (Nat × Nat) → Prop} (h : c.Right does) (more : Nat) :
    (c.costing more).Right does := by
  unfold Choice.costing
  split
  · exact h
  · next hc =>
    have hc : c.cost ≠ 0 := by simpa using hc
    exact ⟨fun _ => h.1 hc, fun _ _ => by simp only; omega⟩

def Problem.TableRight (p : Problem) (t : Table) (does : Parts → List (Nat × Nat) → Prop) : Prop :=
  ∀ set < 2 ^ p.parts, (t.of set).Right (does set)

theorem load_append (l1 l2 : List (Nat × Nat)) (v : Nat) (k : UInt32) :
    p.load (l1 ++ l2) v k = p.load l1 v k + p.load l2 v k := by simp [Problem.load]

theorem load_eq_zero {l : List (Nat × Nat)} {v : Nat} (h : ∀ a ∈ l, p.climb v a.2 ≠ v) (k : UInt32) :
    p.load l v k = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [← List.singleton_append, load_append, ih fun a ha => h a (by simp [ha])]
    simp [Problem.load, h a]

theorem load_filter_le (l : List (Nat × Nat)) (q : Nat × Nat → Bool) (v : Nat) (k : UInt32) :
    p.load (l.filter q) v k ≤ p.load l v k := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [← List.singleton_append, load_append, List.filter_append, load_append]
    refine Nat.add_le_add ?_ ih
    by_cases h : q a <;> simp [h, Problem.load]

theorem load_all {l : List (Nat × Nat)} {v : Nat} (h : ∀ a ∈ l, p.climb v a.2 = v) (k : UInt32) :
    p.load l v k = ((l.map Prod.fst).map (p.asks · k)).sum := by
  rw [Problem.load, List.map_map]
  exact congrArg _ (List.map_congr_left fun a ha => by simp [h a ha])

theorem split_places {n : Nat} {set : Parts} {l : List (Nat × Nat)} (h : (l.map Prod.fst).Perm (partsOf n set))
    (q : Nat × Nat → Bool) : ∃ t : Parts, t &&& set = t ∧ t < 2 ^ n ∧
      ((l.filter q).map Prod.fst).Perm (partsOf n t) ∧ ((l.filter (!q ·)).map Prod.fst).Perm (partsOf n (set ^^^ t)) := by
  have hn : (l.map Prod.fst).Nodup := h.nodup_iff.mpr (List.nodup_range.filter _)
  let t := setOf (fun i => decide (i ∈ (l.filter q).map Prod.fst)) n
  have hmem (i : Nat) (hi : i ∈ (l.filter q).map Prod.fst) : i < n ∧ set.testBit i := by
    have : i ∈ l.map Prod.fst := (List.filter_sublist.map _).subset hi
    simpa [partsOf] using h.mem_iff.mp this
  have h1 : t &&& set = t := and_eq_iff.mpr fun i hi => by
    rw [testBit_setOf] at hi
    exact (hmem i (by simpa using (Bool.and_eq_true_iff.mp hi).2)).2
  have h2 : ((l.filter q).map Prod.fst).Perm (partsOf n t) := by
    refine (List.perm_ext_iff_of_nodup ((List.filter_sublist.map _).nodup hn) (List.nodup_range.filter _)).mpr fun i => ?_
    rw [List.mem_filter, testBit_setOf, List.mem_range]
    refine ⟨fun hi => ⟨(hmem i hi).1, by simpa [(hmem i hi).1] using hi⟩, fun hi => ?_⟩
    simpa using (Bool.and_eq_true_iff.mp hi.2).2
  refine ⟨t, h1, setOf_lt _ _, h2, ?_⟩
  have h3 : ((l.filter q).map Prod.fst ++ (l.filter (!q ·)).map Prod.fst).Perm (partsOf n t ++ partsOf n (set ^^^ t)) := by
    rw [← List.map_append]
    exact ((List.filter_append_perm q l).map _).trans (h.trans (partsOf_split h1).symm)
  exact (List.perm_append_left_iff _).mp (h3.trans (h2.symm.append_right _))

theorem join_places {n : Nat} {set t : Parts} {l1 l2 : List (Nat × Nat)} (h : t &&& set = t)
    (h1 : (l1.map Prod.fst).Perm (partsOf n t)) (h2 : (l2.map Prod.fst).Perm (partsOf n (set ^^^ t))) :
    ((l1 ++ l2).map Prod.fst).Perm (partsOf n set) := by
  rw [List.map_append]; exact (h1.append h2).trans (partsOf_split h)

theorem xor_lt {n : Nat} {set t : Parts} (h : set < 2 ^ n) (ht : t &&& set = t) : set ^^^ t < 2 ^ n :=
  Nat.xor_lt_two_pow h (Nat.lt_of_le_of_lt (le_of_and_eq ht) h)

/-! ## The search -/

/-- What the search looks up is right. -/
structure Problem.SetsRight (p : Problem) (s : Sets) : Prop where
  parts : s.parts = p.parts
  size : s.subsets.size = 2 ^ p.parts
  subsets : ∀ set < 2 ^ p.parts, ∀ t, t ∈ s.subsets[set]! ↔ t &&& set = t
  limits : ∀ set < 2 ^ p.parts, ∀ g < p.groups,
    s.limits.all (fun (needs, has) => needs[set]! ≤ has[g]!) = true ↔
      ∀ k ∈ p.kinds, ((partsOf p.parts set).map (p.asks · k)).sum ≤ p.has k g

theorem sets_right {arounds : Array (List Nat)} (ha : arounds = (Array.range p.devices).map fun d => p.around (p.home d)) :
    p.SetsRight (p.sets arounds) where
  parts := rfl
  size := by simp [Problem.sets]
  subsets set hs t := by
    rw [Problem.sets, getElem!_pos _ _ (by simpa using hs)]
    simp only [Array.getElem_map, Array.getElem_range, Array.mem_filter, Array.mem_range, beq_iff_eq]
    exact ⟨And.right, fun h => ⟨Nat.lt_succ_of_le (le_of_and_eq h), h⟩⟩
  limits set hs g hg := by
    simp only [Problem.sets, List.all_map, List.all_eq_true, Function.comp, decide_eq_true_eq]
    refine forall_congr' fun k => imp_congr_right fun _ => ?_
    rw [count_eq ha _ hg, getElem!_pos _ _ (by simpa using hs)]
    simp [Problem.has, partsOf]

variable {s : Sets}

theorem of_eq_empty {t : Table} {set : Parts} (h : t.size ≤ set) : t.of set = {} := by
  simp [Table.of, Array.getD, Nat.not_lt.mpr h]

theorem fit_right (hs : p.SetsRight s) {g : Nat} (hg : g < p.groups) (among : Parts) {inner : Table}
    (hi : p.TableRight inner (p.Beyond g g)) {set : Parts} (hset : set < 2 ^ p.parts) :
    (s.fit g among inner set).Right (p.Inside g among set) := by
  let more (t : Parts) : Bool := s.loose.all fun (needs, has) => needs[t]! ≤ has[g]!
  have hc := cheapest_spec s.subsets[set]! fun t => if t &&& among != t then 0 else
    let cost := (inner.of (set ^^^ t)).cost
    if cost == 0 || more t then cost else cost + 1
  have costs (t : Parts) : (if t &&& among != t then 0 else
      let cost := (inner.of (set ^^^ t)).cost
      if cost == 0 || more t then cost else cost + 1) ≠ 0 ↔ t &&& among = t ∧ (inner.of (set ^^^ t)).cost ≠ 0 := by
    by_cases h1 : t &&& among = t <;> cases more t <;> by_cases h2 : (inner.of (set ^^^ t)).cost = 0 <;> simp [h1, h2]
  unfold Sets.fit
  by_cases hl : s.limits.all fun (needs, has) => needs[set]! ≤ has[g]!
  · rw [if_neg (by simpa using hl)]
    have hl' := (hs.limits set hset g hg).mp hl
    generalize cheapest s.subsets[set]! _ = best at hc
    obtain ⟨here, cost⟩ := best
    simp only at hc ⊢
    constructor
    · intro h
      have hne : cost ≠ 0 := by intro h0; simp [h0] at h
      obtain ⟨h1, h2⟩ := hc.1 hne
      have hsub := (hs.subsets set hset here).mp h1
      obtain ⟨ham, h2⟩ := (costs here).mp (by rw [h2]; exact hne)
      have ham := and_eq_iff.mp ham
      have hin := (hi _ (xor_lt hset hsub)).1 h2
      rw [if_neg (by simpa using hne)]
      simp only [hs.parts]
      have hall : ∀ a ∈ (partsOf p.parts here).map (·, g) ++ (inner.of (set ^^^ here)).places, p.climb g a.2 = g := by
        intro a ha
        rcases List.mem_append.mp ha with ha | ha
        · obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha; exact climb_of_le (Nat.le_refl _)
        · exact (hin.groups a ha).2.2.1
      have hparts : (((partsOf p.parts here).map (·, g) ++ (inner.of (set ^^^ here)).places).map Prod.fst).Perm
          (partsOf p.parts set) := join_places hsub (by simp [List.map_map, Function.comp_def]) hin.parts
      refine ⟨hparts, fun a ha => ?_, fun v hv hvn k hk => ?_⟩
      · rcases List.mem_append.mp ha with ha | ha
        · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
          exact .inl ⟨rfl, ham i (List.mem_filter.mp hi).2⟩
        · exact .inr (hin.groups a ha)
      · by_cases e : v = g
        · subst e
          refine Nat.le_trans (Nat.le_of_eq ?_) (hl' k hk)
          exact (load_all hall k).trans (hparts.map _).sum_nat
        · refine Nat.le_trans (Nat.le_of_eq ?_) (hin.loads v (by omega) hvn k hk)
          refine (load_append _ _ _ _).trans ?_
          rw [load_eq_zero, Nat.zero_add]
          intro a ha
          obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
          rw [climb_of_le hv]; exact fun h => e h.symm
    · intro places h
      obtain ⟨t, h1, h2, h3, h4⟩ := split_places h.parts (·.2 == g)
      have hin : p.Beyond g g (set ^^^ t) (places.filter (!·.2 == g)) := by
        refine ⟨h4, fun a ha => ?_, fun v hv hvn k hk => Nat.le_trans (load_filter_le ..) (h.loads v (by omega) hvn k hk)⟩
        obtain ⟨ha, hne⟩ := List.mem_filter.mp ha
        exact (h.groups a ha).resolve_left fun h => by simp [h.1] at hne
      have ham : t &&& among = t := and_eq_iff.mpr fun i hi => by
        have : i ∈ partsOf p.parts t := List.mem_filter.mpr ⟨List.mem_range.mpr ?_, hi⟩
        · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (h3.mem_iff.mpr this)
          obtain ⟨ha, he⟩ := List.mem_filter.mp ha
          rcases h.groups a ha with h | h
          · exact h.2
          · simp at he; omega
        · exact Decidable.byContradiction fun hn => by
            have := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by omega) (Nat.not_lt.mp hn)))
            simp [this] at hi
      have := hc.2 ⟨t, (hs.subsets set hset t).mpr h1, by
        exact (costs t).mpr ⟨ham, (hi _ (xor_lt hset h1)).2 _ hin⟩⟩
      rw [if_neg (by simpa using this)]
      simp only
      split
      · omega
      · exact this
  · rw [if_pos (by simpa using hl)]
    refine ⟨fun h => absurd rfl h, fun places h => absurd ((hs.limits set hset g hg).mpr fun k hk => ?_) hl⟩
    refine Nat.le_trans (Nat.le_of_eq ?_) (h.loads g (Nat.le_refl _) hg k hk)
    refine ((h.parts.map _).sum_nat.symm).trans (load_all (fun a ha => ?_) k).symm
    rcases h.groups a ha with h | h
    · rw [h.1]; exact climb_of_le (Nat.le_refl _)
    · exact h.2.2.1

theorem Problem.Beyond.eq_nil {g h : Nat} {set : Parts} {places : List (Nat × Nat)} (b : p.Beyond g h set places)
    (hg : p.groups ≤ g + 1) : places = [] := by
  refine List.eq_nil_iff_forall_not_mem.mpr fun a ha => ?_
  have := b.groups a ha
  omega

/-- Before the search has gone through any group, no part fits. -/
theorem empty_right {g h : Nat} (hg : p.groups ≤ g + 1) : p.TableRight .empty (p.Beyond g h) := by
  intro set hs
  constructor
  · intro hc
    by_cases h0 : set = 0
    · subst h0
      refine ⟨?_, fun a ha => by simp [Table.empty, Table.of] at ha, fun v hv hvn => by omega⟩
      simp [Table.empty, Table.of, partsOf]
    · rw [of_eq_empty (Nat.pos_of_ne_zero h0 : 1 ≤ set)] at hc
      exact absurd rfl hc
  · intro places b
    have := b.parts
    rw [b.eq_nil hg] at this
    rw [partsOf_eq_nil hs (List.nil_perm.mp this)]
    simp [Table.empty, Table.of]

/-- What is known of the groups past `g`, for a group `h` before `g`, does not change with `g` itself, unless `g` is
in `h` directly. -/
theorem Problem.Beyond.back {g h : Nat} (hh : h ≤ g) {set : Parts} {places : List (Nat × Nat)}
    (b : p.Beyond (g + 1) h set places) : p.Beyond g h set places where
  parts := b.parts
  groups a ha := by
    obtain ⟨h1, h2, h3, h4⟩ := b.groups a ha
    refine ⟨by omega, h2, ?_, h4⟩
    rw [← climb_climb (Nat.le_add_right g 1), h3, climb_of_le hh]
  loads v hv hvn k hk := by
    by_cases e : v = g + 1
    · rw [load_eq_zero]
      · exact Nat.zero_le _
      · intro a ha; rw [e, (b.groups a ha).2.2.1]; omega
    · exact b.loads v (by omega) hvn k hk

theorem Problem.Beyond.forth {g h : Nat} {set : Parts} {places : List (Nat × Nat)}
    (b : p.Beyond g h set places) (hn : ∀ a ∈ places, p.climb (g + 1) a.2 ≠ g + 1) : p.Beyond (g + 1) h set places where
  parts := b.parts
  groups a ha := by
    obtain ⟨h1, h2, h3, h4⟩ := b.groups a ha
    have h5 := hn a ha
    have h6 : a.2 ≠ g + 1 := fun e => h5 (by rw [e, climb_of_le (Nat.le_refl _)])
    refine ⟨by omega, h2, ?_, h4⟩
    have h7 := climb_le (p := p) (g + 1) a.2
    rw [← h3, ← climb_climb (Nat.le_add_right g 1), climb_of_le (v := g) (by omega)]
  loads v hv hvn k hk := b.loads v (by omega) hvn k hk

/-- The parts in `g + 1`, among all that are in the group around it. -/
theorem Problem.Beyond.split {g h : Nat} (hg : g + 1 < p.groups) {among : Parts}
    (ham : among = setOf (fun i => p.partType i == p.type (g + 1)) p.parts) {set : Parts}
    {places : List (Nat × Nat)} (b : p.Beyond g h set places) :
    ∃ (t : Parts) (l1 l2 : List (Nat × Nat)), t &&& set = t ∧ t < 2 ^ p.parts ∧ p.Inside (g + 1) among t l1 ∧
      p.Beyond (g + 1) h (set ^^^ t) l2 := by
  obtain ⟨t, h1, h2, h3, h4⟩ := split_places b.parts (fun a => p.climb (g + 1) a.2 == g + 1)
  refine ⟨t, places.filter (fun a => p.climb (g + 1) a.2 == g + 1),
    places.filter (fun a => !p.climb (g + 1) a.2 == g + 1), h1, h2, ⟨h3, fun a ha => ?_, fun v hv hvn k hk => ?_⟩, ?_⟩
  · obtain ⟨ha', hin⟩ := List.mem_filter.mp ha
    obtain ⟨g1, g2, g3, g4⟩ := b.groups a ha'
    by_cases e : a.2 = g + 1
    · refine .inl ⟨e, ?_⟩
      have : a.1 ∈ partsOf p.parts t := h3.mem_iff.mp (List.mem_map_of_mem ha)
      rw [ham, testBit_setOf, ← e, g4]
      simpa using List.mem_range.mp (List.mem_filter.mp this).1
    · exact .inr ⟨by omega, g2, by simpa using hin, g4⟩
  · exact Nat.le_trans (load_filter_le ..) (b.loads v (by omega) hvn k hk)
  · refine Problem.Beyond.forth ⟨h4, fun a ha => b.groups a (List.mem_filter.mp ha).1, fun v hv hvn k hk =>
      Nat.le_trans (load_filter_le ..) (b.loads v hv hvn k hk)⟩ fun a ha => ?_
    simpa using (List.mem_filter.mp ha).2

theorem Problem.Beyond.join {g h : Nat} (hh : h ≤ g) (hp : p.climb g (g + 1) = h) (hg : g + 1 < p.groups)
    {among : Parts} (ham : among = setOf (fun i => p.partType i == p.type (g + 1)) p.parts) {set t : Parts}
    {l1 l2 : List (Nat × Nat)} (ht : t &&& set = t) (i : p.Inside (g + 1) among t l1)
    (b : p.Beyond (g + 1) h (set ^^^ t) l2) : p.Beyond g h set (l1 ++ l2) := by
  have hin : ∀ a ∈ l1, p.climb (g + 1) a.2 = g + 1 := fun a ha => by
    rcases i.groups a ha with h | h
    · rw [h.1]; exact climb_of_le (Nat.le_refl _)
    · exact h.2.2.1
  refine ⟨join_places ht i.parts b.parts, fun a ha => ?_, fun v hv hvn k hk => ?_⟩
  · rcases List.mem_append.mp ha with ha | ha
    · have hc : p.climb g a.2 = h := by rw [← climb_climb (Nat.le_add_right g 1), hin a ha, hp]
      rcases i.groups a ha with h | h
      · refine ⟨by omega, by omega, hc, ?_⟩
        have := h.2
        rw [ham, testBit_setOf] at this
        rw [h.1]; simp at this; exact this.2.symm
      · exact ⟨by omega, h.2.1, hc, h.2.2.2⟩
    · exact (b.back hh).groups a ha
  · rw [load_append]
    by_cases hv' : p.climb (g + 1) v = g + 1
    · have : p.load l2 v k = 0 := load_eq_zero (fun a ha e => by
        have h1 := climb_trans hv' e
        rw [(b.groups a ha).2.2.1] at h1; omega) k
      rw [this]; exact i.loads v (by omega) hvn k hk
    · have : p.load l1 v k = 0 := load_eq_zero (fun a ha e => hv' (climb_of_both (by omega) (hin a ha) e)) k
      rw [this, Nat.zero_add]
      exact (b.back hh).loads v hv hvn k hk

theorem of_mapIdx {α : Type} (xs : Array α) (f : Nat → α → Choice) [Inhabited α] {set : Parts} (h : set < xs.size) :
    Table.of (xs.mapIdx f) set = f set xs[set]! := by
  simp [Table.of, Array.getD, h, getElem!_pos]

theorem of_map_range (n : Nat) (f : Parts → Choice) {set : Parts} (h : set < n) :
    Table.of ((Array.range n).map f) set = f set := by
  simp [Table.of, Array.getD, h]

theorem beside_right (hs : p.SetsRight s) {g h : Nat} (hh : h ≤ g) (hp : p.climb g (g + 1) = h) (hg : g + 1 < p.groups)
    {among : Parts} (ham : among = setOf (fun i => p.partType i == p.type (g + 1)) p.parts) {a b : Table}
    (ha : p.TableRight a (p.Beyond (g + 1) h)) (hb : p.TableRight b (p.Inside (g + 1) among)) :
    p.TableRight (s.beside a b) (p.Beyond g h) := by
  intro set hset
  unfold Sets.beside
  by_cases h1 : b.size == 1
  · rw [if_pos h1]
    refine ⟨fun hc => ((ha set hset).1 hc).back hh, fun places hb' => ?_⟩
    obtain ⟨t, l1, l2, h2, h3, h4, h5⟩ := hb'.split hg ham
    have h6 := (hb t h3).2 _ h4
    have h0 : t = 0 := Decidable.byContradiction fun h0 => h6 (by
      rw [of_eq_empty (by rw [beq_iff_eq.mp h1]; exact Nat.pos_of_ne_zero h0)])
    subst h0
    rw [Nat.xor_zero] at h5
    exact (ha set hset).2 _ h5
  · rw [if_neg h1, of_mapIdx _ _ (by rw [hs.size]; exact hset)]
    have hc := cheapest_spec s.subsets[set]! fun t =>
      let y := (b.of t).cost
      if y == 0 then 0 else
      let x := (a.of (set ^^^ t)).cost
      if x == 0 then 0 else x + y - 1
    generalize cheapest s.subsets[set]! _ = best at hc
    obtain ⟨inB, cost⟩ := best
    simp only [beq_iff_eq] at hc ⊢
    have key (t : Parts) : (if (b.of t).cost = 0 then 0 else if (a.of (set ^^^ t)).cost = 0 then 0 else
        (a.of (set ^^^ t)).cost + (b.of t).cost - 1) ≠ 0 ↔ (b.of t).cost ≠ 0 ∧ (a.of (set ^^^ t)).cost ≠ 0 := by
      split
      · simp [*]
      · split
        · simp [*]
        · simp only [ne_eq, *, not_false_eq_true, and_self, iff_true]; omega
    constructor
    · intro h
      have hne : cost ≠ 0 := by intro h0; simp [h0] at h
      obtain ⟨h2, h3⟩ := hc.1 hne
      have hsub := (hs.subsets set hset inB).mp h2
      obtain ⟨h4, h5⟩ := (key inB).mp (by rw [h3]; exact hne)
      rw [if_neg hne]
      exact .join hh hp hg ham hsub ((hb _ (Nat.lt_of_le_of_lt (le_of_and_eq hsub) hset)).1 h4)
        ((ha _ (xor_lt hset hsub)).1 h5)
    · intro places hb'
      obtain ⟨t, l1, l2, h2, h3, h4, h5⟩ := hb'.split hg ham
      have := hc.2 ⟨t, (hs.subsets set hset t).mpr h2, (key t).mpr ⟨(hb t h3).2 _ h4, (ha _ (xor_lt hset h2)).2 _ h5⟩⟩
      rw [if_neg this]; exact this

/-- All parts are in a group of the type that they have to be in together, directly if that group is in one of the type
that a part needs. -/
def Problem.Together (p : Problem) (g : Nat) (places : List (Nat × Nat)) : Prop :=
  g < p.groups ∧ p.type g = p.within ∧
    p.Inside g (setOf (fun i => ((p.around g).map p.type).contains (p.partType i)) p.parts) (2 ^ p.parts - 1) places

theorem getElem!_modify {α : Type} [Inhabited α] (xs : Array α) (i j : Nat) (f : α → α) (h : j < xs.size) :
    (xs.modify i f)[j]! = if i = j then f xs[j]! else xs[j]! := by
  rw [getElem!_pos (xs.modify i f) j (by simpa using h), getElem!_pos xs j h, Array.getElem_modify]

theorem search_right (hs : p.SetsRight s) (hp : ∀ g, 0 < g → g < p.groups → p.parent g < g) (n : Nat) (hn : n ≤ p.groups)
    (inner : Array Table) (best : Choice) (hsize : inner.size = p.groups)
    (hi : ∀ g, n = g + 1 → ∀ h ≤ g, p.TableRight inner[h]! (p.Beyond g h))
    (hb : best.Right fun places => ∃ g, n ≤ g ∧ p.Together g places) :
    (p.search s n inner best).Right fun places => ∃ g, p.Together g places := by
  induction n generalizing inner best with
  | zero =>
    rw [Problem.search]
    exact ⟨fun h => (hb.1 h).imp fun _ h => h.2, fun l ⟨g, h⟩ => hb.2 l ⟨g, Nat.zero_le _, h⟩⟩
  | succ g ih =>
    rw [Problem.search]
    have hg : g < p.groups := by omega
    have hin := hi g rfl g (Nat.le_refl _)
    have hbest : Choice.Right (if p.type g != p.within then best else
        let types := (p.around g).map p.type
        let all := s.fit g (setOf (fun i => types.contains (p.partType i)) p.parts) inner[g]! (2 ^ p.parts - 1)
        let all := all.costing <| ((p.around g).drop 1).countP fun g => s.taken[g]! == 0
        if all.cost != 0 && (best.cost == 0 || all.cost < best.cost) then all else best)
        fun places => ∃ g', g ≤ g' ∧ p.Together g' places := by
      split
      · next ht =>
        refine ⟨fun h => (hb.1 h).imp fun _ h => ⟨by omega, h.2⟩, fun l ⟨g', h1, h2⟩ => hb.2 l ⟨g', ?_, h2⟩⟩
        have : g' ≠ g := by rintro rfl; simp [h2.2.1] at ht
        omega
      · next ht =>
        have hr := fit_right hs hg (setOf (fun i => ((p.around g).map p.type).contains (p.partType i)) p.parts) hin
          (set := 2 ^ p.parts - 1) (Nat.sub_lt (Nat.two_pow_pos _) Nat.one_pos)
          |>.costing (((p.around g).drop 1).countP fun g => s.taken[g]! == 0)
        simp only
        generalize (s.fit g _ _ _).costing _ = all at hr ⊢
        have ht : p.type g = p.within := by simpa using ht
        constructor
        · intro h
          split at h
          · next hc => rw [if_pos hc]; exact ⟨g, Nat.le_refl _, hg, ht, hr.1 h⟩
          · next hc => rw [if_neg hc]; exact (hb.1 h).imp fun _ h => ⟨by omega, h.2⟩
        · intro l ⟨g', h1, h2⟩
          by_cases e : g' = g
          · subst e
            have := hr.2 l h2.2.2
            split
            · exact this
            · next hc => intro h0; simp [this, h0] at hc
          · have := hb.2 l ⟨g', by omega, h2⟩
            split
            · next hc => simp at hc; exact hc.1
            · exact this
    simp only
    generalize (if p.type g != p.within then best else _) = best' at hbest ⊢
    cases g with
    | zero =>
      split
      all_goals rw [Problem.search]; exact ⟨fun h => (hbest.1 h).imp fun _ h => h.2, fun l ⟨g, h⟩ => hbest.2 l ⟨g, Nat.zero_le _, h⟩⟩
    | succ g =>
      have hpar := hp (g + 1) (by omega) hg
      have hc : p.climb g (g + 1) = p.parent (g + 1) := by
        rw [climb_of_lt (by omega), Nat.min_eq_left (by omega), climb_of_le (by omega)]
      -- What is right after the group, for each group before it.
      have hstep (new : Array Table) (hn1 : new.size = p.groups)
          (hn2 : ∀ h ≤ g, h ≠ p.parent (g + 1) → new[h]! = inner[h]!)
          (hn3 : p.TableRight new[p.parent (g + 1)]! (p.Beyond g (p.parent (g + 1)))) :
          (p.search s (g + 1) new best').Right fun places => ∃ g, p.Together g places := by
        refine ih (by omega) new best' hn1 (fun g' hg' h hh => ?_) hbest
        cases hg'
        by_cases e : h = p.parent (g + 1)
        · rw [e]; exact hn3
        · rw [hn2 h hh e]
          intro set hset
          have hr := hi _ rfl h (by omega) set hset
          refine ⟨fun h1 => (hr.1 h1).back hh, fun l h1 => hr.2 l (h1.forth fun a ha h2 => e ?_)⟩
          rw [← (h1.groups a ha).2.2.1, ← climb_climb (Nat.le_add_right g 1), h2, hc]
      split
      · next hskip =>
        refine hstep inner hsize (fun _ _ _ => rfl) fun set hset => ?_
        have hr := hi _ rfl (p.parent (g + 1)) (by omega) set hset
        refine ⟨fun h1 => (hr.1 h1).back (by omega), fun l h1 => ?_⟩
        obtain ⟨t, l1, l2, h2, h3, h4, h5⟩ := h1.split hg rfl
        simp only [Bool.and_eq_true, beq_iff_eq] at hskip
        have h6 := (hin t h3).2 l1 ⟨h4.parts, fun a ha => (h4.groups a ha).resolve_left fun h => by simp [hskip.1] at h,
          fun v hv => h4.loads v (by omega)⟩
        have h0 : t = 0 := Decidable.byContradiction fun h0 => h6 (by rw [of_eq_empty (by rw [hskip.2]; exact Nat.pos_of_ne_zero h0)])
        subst h0
        rw [Nat.xor_zero] at h5
        exact hr.2 _ h5
      · refine hstep _ (by simp [hsize]) (fun h hh hne => ?_) ?_
        · rw [getElem!_modify _ _ _ _ (by omega), if_neg (Ne.symm hne)]
        · rw [getElem!_modify _ _ _ _ (by omega), if_pos rfl]
          refine beside_right hs (by omega) hc hg rfl (hi _ rfl _ (by omega)) fun set hset => ?_
          rw [of_map_range _ _ hset]
          exact fit_right hs hg _ hin hset

/-! ## Giving devices -/

theorem countP_erase (f : Nat → Bool) (n d : Nat) :
    (List.range n).countP f = (List.range n).countP (fun x => f x && x != d) + if d < n ∧ f d then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.countP_append, List.countP_append, ih]
    simp only [List.countP_singleton]
    by_cases e : n = d
    · subst e; simp
    · have h1 : (d < n + 1 ∧ f d) ↔ (d < n ∧ f d) := by constructor <;> rintro ⟨a, b⟩ <;> exact ⟨by omega, b⟩
      simp only [h1, bne_iff_ne.mpr e, Bool.and_true]
      omega

theorem getElem!_set! {α : Type} [Inhabited α] (xs : Array α) (i j : Nat) (x : α) (h : j < xs.size) :
    (xs.set! i x)[j]! = if i = j then x else xs[j]! := by
  rw [getElem!_pos (xs.set! i x) j (by simpa using h), getElem!_pos xs j h]
  simp only [Array.set!_eq_setIfInBounds]; exact Array.getElem_setIfInBounds h

/-- The number by which a device is given to a part. -/
theorem number_inj {i j : Nat} (hi : i < 2 ^ 32 - 1) (hj : j < 2 ^ 32 - 1) (h : (i + 1).toUInt32 = (j + 1).toUInt32) : i = j := by
  have := congrArg UInt32.toNat h
  simp at this; omega

theorem number_ne_zero {i : Nat} (hi : i < 2 ^ 32 - 1) : (i + 1).toUInt32 ≠ 0 := by
  intro h
  have := congrArg UInt32.toNat h
  simp at this; omega

/-- How many devices of a kind a part has. -/
def Problem.gets (p : Problem) (out : Nat → UInt32) (i : Nat) (k : UInt32) : Nat :=
  (List.range p.devices).countP fun d => out d == (i + 1).toUInt32 && p.kind d == k

/-- There is enough for all wants, in every group from `low` on. -/
def Problem.Enough (p : Problem) (low : Nat) (wants : List Want) (out : Nat → UInt32) : Prop :=
  ∀ v, low ≤ v → v < p.groups → ∀ k, wants.countP (fun w => w.kind == k && p.climb v w.group == v) ≤
    p.within' (fun d => (p.free d && out d == 0) && p.kind d == k) v

theorem give_right {arounds : Array (List Nat)} (ha : arounds = (Array.range p.devices).map fun d => p.around (p.home d))
    {low : Nat} (wants : List Want) (hsort : wants.Pairwise fun a b => b.group ≤ a.group)
    (hw : ∀ w ∈ wants, w.part < 2 ^ 32 - 1 ∧ low ≤ w.group ∧ w.group < p.groups) (sizes left : Array Nat) (got : Array UInt32)
    (hs : got.size = p.devices) (he : p.Enough low wants (got[·]!)) :
    let out := p.give arounds sizes wants left got
    out.size = p.devices ∧ (∀ d < p.devices, got[d]! ≠ 0 → out[d]! = got[d]!) ∧
    (∀ d < p.devices, got[d]! = 0 → out[d]! ≠ 0 → ∃ w ∈ wants, out[d]! = (w.part + 1).toUInt32 ∧ p.free d ∧
      p.kind d = w.kind ∧ p.climb w.group (p.home d) = w.group) ∧
    ∀ i < 2 ^ 32 - 1, ∀ k, p.gets (out[·]!) i k = p.gets (got[·]!) i k + wants.countP fun w => w.part == i && w.kind == k := by
  induction wants generalizing left got with
  | nil => simp [Problem.give, hs]
  | cons w wants ih =>
    obtain ⟨hs1, hs2⟩ := List.pairwise_cons.mp hsort
    obtain ⟨w1, w2, w3⟩ := hw w (by simp)
    have hok (d : Nat) (hd : d < p.devices) :
        (p.free d && got[d]! == 0 && p.kind d == w.kind && arounds[d]!.contains w.group) = true ↔
          (p.free d ∧ got[d]! = 0 ∧ p.kind d = w.kind ∧ p.climb w.group (p.home d) = w.group) := by
      have : arounds[d]! = p.around (p.home d) := by
        subst ha; rw [getElem!_pos _ _ (by simpa using hd)]; simp
      simp [this, mem_around, and_assoc]
    rw [Problem.give]
    simp only
    have hp := pick_spec p.devices (fun d => p.free d && got[d]! == 0 && p.kind d == w.kind && arounds[d]!.contains w.group)
      (fun d b => decide (arounds[d]!.countP (fun g => left[g]! == sizes[g]!) :: arounds[d]!.map (left[·]!) <
        arounds[b]!.countP (fun g => left[g]! == sizes[g]!) :: arounds[b]!.map (left[·]!)))
    have hex : ∃ d < p.devices, (p.free d && got[d]! == 0 && p.kind d == w.kind && arounds[d]!.contains w.group) = true := by
      have h1 := he w.group w2 w3 w.kind
      rw [List.countP_cons_of_pos (by simp [climb_of_le])] at h1
      obtain ⟨d, hd, h2⟩ := List.countP_pos_iff.mp (Nat.lt_of_lt_of_le (Nat.succ_pos _) h1)
      refine ⟨d, List.mem_range.mp hd, (hok d (List.mem_range.mp hd)).mpr ?_⟩
      simpa [and_assoc] using h2
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp (hp.2 hex)
    rw [hd]
    obtain ⟨d1, d2⟩ := hp.1 d hd
    obtain ⟨d2, d3, d4, d5⟩ := (hok d d1).mp d2
    simp only
    have hset (x : Nat) (hx : x < p.devices) : (got.set! d (w.part + 1).toUInt32)[x]! =
        if d = x then (w.part + 1).toUInt32 else got[x]! := getElem!_set! _ _ _ _ (by omega)
    obtain ⟨i1, i2, i3, i4⟩ := ih hs2 (fun u hu => hw u (by simp [hu]))
      (arounds[d]!.foldl (init := left) fun left g => left.modify g (· - 1)) (got.set! d (w.part + 1).toUInt32)
      (by simpa using hs) (by
        intro v hv hvn k
        have h1 := he v hv hvn k
        unfold Problem.within' at h1; rw [countP_erase _ _ d] at h1; simp only at h1
        have h2 : p.within' (fun d_1 => (p.free d_1 && (got.set! d (w.part + 1).toUInt32)[d_1]! == 0) && p.kind d_1 == k) v =
            (List.range p.devices).countP fun x =>
              ((p.free x && got[x]! == 0) && p.kind x == k && p.climb v (p.home x) == v) && x != d := by
          refine List.countP_congr fun x hx => ?_
          simp only
          rw [hset x (List.mem_range.mp hx)]
          by_cases e : d = x
          · subst e; rw [if_pos rfl, beq_false_of_ne (number_ne_zero w1)]; simp
          · simp [e, Ne.symm e]
        rw [h2]
        by_cases hk : w.kind = k ∧ p.climb v w.group = v
        · rw [List.countP_cons_of_pos (by simpa using hk)] at h1
          split at h1 <;> omega
        · rw [List.countP_cons_of_neg (by simpa using hk)] at h1
          split at h1
          · next hc =>
            -- The device is in an inner group of the one it is taken for, and no want is for that one.
            obtain ⟨-, hc⟩ := hc
            simp only [Bool.and_eq_true, beq_iff_eq, d4] at hc
            rw [List.countP_eq_zero.mpr]
            · exact Nat.zero_le _
            · intro u hu h3
              simp only [Bool.and_eq_true, beq_iff_eq] at h3
              have h4 := climb_le_self (p := p) v u.group
              have h5 := hs1 u hu
              exact hk ⟨hc.1.2, climb_of_both (by omega) hc.2 d5⟩
          · omega)
    refine ⟨i1, fun x hx h1 => ?_, fun x hx h1 h2 => ?_, fun i hi k => ?_⟩
    · have hne : d ≠ x := by rintro rfl; exact h1 d3
      have := i2 x hx
      rw [hset x hx, if_neg hne] at this
      exact this h1
    · by_cases e : d = x
      · subst e
        have := i2 d hx
        rw [hset d hx, if_pos rfl] at this
        exact ⟨w, by simp, this (number_ne_zero w1), d2, d4, d5⟩
      · have := i3 x hx
        rw [hset x hx, if_neg e] at this
        obtain ⟨u, hu, h⟩ := this h1 h2
        exact ⟨u, by simp [hu], h⟩
    · rw [i4 i hi k, List.countP_cons]
      have h1 : p.gets ((got.set! d (w.part + 1).toUInt32)[·]!) i k = p.gets (got[·]!) i k +
          if w.part == i && w.kind == k then 1 else 0 := by
        rw [Problem.gets, countP_erase _ _ d, Problem.gets, countP_erase (fun x => got[x]! == _ && _) _ d]
        have h2 : (got[d]! == (i + 1).toUInt32) = false := by
          rw [d3]; simpa using (number_ne_zero hi).symm
        rw [if_neg (c := d < p.devices ∧ (got[d]! == (i + 1).toUInt32 && p.kind d == k) = true) (fun h => by have := h.2; rw [h2] at this; simp at this), Nat.add_zero]
        congr 1
        · refine List.countP_congr fun x hx => ?_
          rw [hset x (List.mem_range.mp hx)]
          by_cases e : d = x
          · subst e; simp
          · simp [e]
        · rw [hset d d1, if_pos rfl, d4]
          have h3 : ((w.part + 1).toUInt32 == (i + 1).toUInt32) = (w.part == i) := by
            rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
            exact ⟨number_inj w1 hi, fun h => by rw [h]⟩
          rw [h3]; simp only [d1, true_and]
      rw [h1]; omega

/-! ## What the parts want -/

theorem sum_zero {α : Type} (l : List α) : (l.map fun _ => 0).sum = 0 := by
  induction l with
  | nil => rfl
  | cons _ _ ih => simpa using ih

theorem sum_ite_eq {ks : List UInt32} (hn : ks.Nodup) {k : UInt32} (hk : k ∈ ks) (f : UInt32 → Nat) :
    (ks.map fun x => if x == k then f x else 0).sum = f k := by
  induction ks with
  | nil => simp at hk
  | cons x ks ih =>
    obtain ⟨h1, h2⟩ := List.nodup_cons.mp hn
    rw [List.map_cons, List.sum_cons]
    by_cases e : x = k
    · subst e
      rw [List.map_congr_left (g := fun _ => 0) fun y hy => if_neg (by rintro h; exact h1 (beq_iff_eq.mp h ▸ hy))]
      simp [sum_zero]
    · rw [ih h2 ((List.mem_cons.mp hk).resolve_left (Ne.symm e))]; simp [e]

theorem countP_kinds (hn : p.kinds.Nodup) (i g : Nat) (q : Nat → Nat → Bool) (k : UInt32) :
    (p.kinds.flatMap fun kind => List.replicate (p.asks i kind) (⟨i, g, kind⟩ : Want)).countP
      (fun w => w.kind == k && q w.part w.group) = if k ∈ p.kinds ∧ q i g then p.asks i k else 0 := by
  rw [List.countP_flatMap]
  have h1 : (List.countP (fun w : Want => w.kind == k && q w.part w.group) ∘
      fun kind => List.replicate (p.asks i kind) (⟨i, g, kind⟩ : Want)) =
      fun x => if x == k then (if q i g then p.asks i x else 0) else 0 := by
    funext x
    simp only [Function.comp, List.countP_replicate]
    cases x == k <;> cases q i g <;> simp
  rw [h1]
  by_cases hk : k ∈ p.kinds
  · rw [sum_ite_eq hn hk]; simp [hk]
  · rw [List.map_congr_left (g := fun _ => 0) fun y hy => if_neg (by rintro h; exact hk (beq_iff_eq.mp h ▸ hy))]
    simp [hk, sum_zero]

theorem countP_wants (hn : p.kinds.Nodup) (places : List (Nat × Nat)) (q : Nat → Nat → Bool) (k : UInt32) :
    (p.wants places).countP (fun w => w.kind == k && q w.part w.group) =
      (places.map fun a => if k ∈ p.kinds ∧ q a.1 a.2 then p.asks a.1 k else 0).sum := by
  rw [Problem.wants, List.countP_flatMap]
  refine Eq.trans ?_ ((List.mergeSort_perm places fun a b => b.2 ≤ a.2).map _).sum_nat
  refine congrArg _ (List.map_congr_left fun a _ => ?_)
  exact countP_kinds hn a.1 a.2 q k

theorem mem_wants {places : List (Nat × Nat)} {w : Want} (h : w ∈ p.wants places) :
    (w.part, w.group) ∈ places ∧ w.kind ∈ p.kinds ∧ p.asks w.part w.kind ≠ 0 := by
  obtain ⟨a, ha, h⟩ := List.mem_flatMap.mp h
  obtain ⟨k, hk, h⟩ := List.mem_flatMap.mp h
  obtain ⟨h0, rfl⟩ := List.mem_replicate.mp h
  exact ⟨(List.mergeSort_perm places _).mem_iff.mp ha, hk, h0⟩

theorem wants_sorted (places : List (Nat × Nat)) : (p.wants places).Pairwise fun a b => b.group ≤ a.group := by
  have hs : (places.mergeSort fun a b => b.2 ≤ a.2).Pairwise fun a b => b.2 ≤ a.2 := by
    have := List.pairwise_mergeSort (le := fun a b : Nat × Nat => decide (b.2 ≤ a.2))
      (by intro a b c; simp; omega) (by intro a b; simp; omega) places
    simpa using this
  have hmem {a : Nat × Nat} {w : Want}
      (h : w ∈ p.kinds.flatMap fun kind => List.replicate (p.asks a.1 kind) (⟨a.1, a.2, kind⟩ : Want)) : w.group = a.2 := by
    obtain ⟨k, hk, h⟩ := List.mem_flatMap.mp h
    rw [(List.mem_replicate.mp h).2]
  unfold Problem.wants
  generalize (places.mergeSort fun a b => b.2 ≤ a.2) = l at hs
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp hs
    rw [List.flatMap_cons, List.pairwise_append]
    refine ⟨List.pairwise_of_forall_mem_list fun x hx y hy => ?_, ih h2, fun x hx y hy => ?_⟩
    · rw [hmem hx, hmem hy]; exact Nat.le_refl _
    · obtain ⟨b, hb, hy⟩ := List.mem_flatMap.mp hy
      rw [hmem hx, hmem hy]; exact h1 b hb

/-! ## All of it -/

/-- `server.Placement` for a problem: `out` says what each device is for. -/
structure Problem.Does (p : Problem) (out : Nat → UInt32) : Prop where
  free : ∀ d < p.devices, out d ≠ 0 → p.free d ∧ ∃ i < p.parts, out d = (i + 1).toUInt32 ∧ p.asks i (p.kind d) ≠ 0
  counts : ∀ i < p.parts, ∀ k ∈ p.kinds, p.gets out i k = p.asks i k
  together : ∀ i < p.parts, ∃ g < p.groups, p.type g = p.partType i ∧
    ∀ d < p.devices, out d = (i + 1).toUInt32 → p.climb g (p.home d) = g
  all : ∃ g < p.groups, p.type g = p.within ∧ ∀ d < p.devices, out d ≠ 0 → p.climb g (p.home d) = g

/-- A problem that makes sense. -/
structure Problem.Valid (p : Problem) : Prop where
  parents : ∀ g, 0 < g → g < p.groups → p.parent g < g
  parts : p.parts < 2 ^ 32 - 1
  kinds : p.kinds.Nodup
  asks : ∀ i < p.parts, ∃ k ∈ p.kinds, p.asks i k ≠ 0

theorem search_solves (hv : p.Valid) {arounds : Array (List Nat)}
    (ha : arounds = (Array.range p.devices).map fun d => p.around (p.home d)) :
    (p.search (p.sets arounds) p.groups (Array.replicate p.groups .empty) {}).Right fun places => ∃ g, p.Together g places := by
  refine search_right (sets_right ha) hv.parents _ (Nat.le_refl _) _ _ (by simp) (fun g hg h hh => ?_)
    ⟨fun h => absurd rfl h, fun l ⟨g, h1, h2⟩ => absurd h2.1 (by omega)⟩
  rw [getElem!_pos _ _ (by simp; omega), Array.getElem_replicate]
  exact empty_right (by omega)

theorem give_does (hv : p.Valid) {arounds : Array (List Nat)}
    (ha : arounds = (Array.range p.devices).map fun d => p.around (p.home d)) {g : Nat} {places : List (Nat × Nat)}
    (h : p.Together g places) (sizes left : Array Nat) :
    p.Does ((p.give arounds sizes (p.wants places) left (Array.replicate p.devices 0))[·]!) := by
  obtain ⟨hg, hty, hin⟩ := h
  have hparts := hin.parts
  rw [partsOf_all] at hparts
  have hzero (d : Nat) (hd : d < p.devices) : (Array.replicate p.devices (0 : UInt32))[d]! = 0 := by
    rw [getElem!_pos _ _ (by simpa using hd)]; simp
  have hplace {a : Nat × Nat} (h : a ∈ places) : a.1 < p.parts :=
    List.mem_range.mp (hparts.mem_iff.mp (List.mem_map_of_mem h))
  have hinG {a : Nat × Nat} (h : a ∈ places) : p.climb g a.2 = g := by
    rcases hin.groups a h with h | h
    · rw [h.1]; exact climb_of_le (Nat.le_refl _)
    · exact h.2.2.1
  obtain ⟨-, -, h3, h4⟩ := give_right ha (low := g) (p.wants places) (wants_sorted places) (fun w hw => by
      obtain ⟨h1, -⟩ := mem_wants hw
      refine ⟨Nat.lt_trans (hplace h1) hv.parts, ?_, ?_⟩
      · have := climb_le_self (p := p) g w.group; rw [hinG h1] at this; exact this
      · rcases hin.groups _ h1 with h | h
        · simp only at h; omega
        · exact h.2.1) sizes left (Array.replicate p.devices 0) (by simp) (by
      intro v hv1 hvn k
      rw [countP_wants hv.kinds places (fun _ q => p.climb v q == v) k]
      by_cases hk : k ∈ p.kinds
      · refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.le_trans (hin.loads v hv1 hvn k hk) (Nat.le_of_eq ?_))
        · simp [hk, Problem.load]
        · refine List.countP_congr fun d hd => ?_
          simp [hzero d (List.mem_range.mp hd)]
      · simp [hk, sum_zero])
  have hdev (d : Nat) (hd : d < p.devices) := h3 d hd (hzero d hd)
  refine ⟨fun d hd hne => ?_, fun i hi k hk => ?_, fun i hi => ?_, g, hg, hty, fun d hd hne => ?_⟩
  · obtain ⟨w, hw, h5, h6, h7, h8⟩ := hdev d hd hne
    obtain ⟨m1, m2, m3⟩ := mem_wants hw
    exact ⟨h6, w.part, hplace m1, h5, by rw [h7]; exact m3⟩
  · have h5 := h4 i (Nat.lt_trans hi hv.parts) k
    refine h5.trans ?_
    have h6 : p.gets ((Array.replicate p.devices (0 : UInt32))[·]!) i k = 0 := by
      refine List.countP_eq_zero.mpr fun d hd => ?_
      simp only
      rw [hzero d (List.mem_range.mp hd)]
      rw [beq_false_of_ne (number_ne_zero (Nat.lt_trans hi hv.parts)).symm]; simp
    rw [h6, Nat.zero_add]
    have h7 := countP_wants hv.kinds places (fun q _ => q == i) k
    simp only [Bool.and_comm (_ == k)] at h7
    rw [h7]
    simp only [hk, true_and]
    have h8 : places.map (fun a => if (a.1 == i) = true then p.asks a.1 k else 0) =
        (places.map Prod.fst).map fun j => if (j == i) = true then p.asks j k else 0 := by simp [Function.comp_def]
    rw [h8, (hparts.map _).sum_nat]
    have key : ∀ (js : List Nat), js.Nodup → i ∈ js →
        (js.map fun j => if (j == i) = true then p.asks j k else 0).sum = p.asks i k := by
      intro js
      induction js with
      | nil => intro _ h; simp at h
      | cons j js ih =>
        intro hn hi
        obtain ⟨n1, n2⟩ := List.nodup_cons.mp hn
        rw [List.map_cons, List.sum_cons]
        by_cases e : j = i
        · subst e
          rw [List.map_congr_left (g := fun _ => 0) fun y hy => if_neg (by rintro h; exact n1 (beq_iff_eq.mp h ▸ hy))]
          simp [sum_zero]
        · rw [ih n2 ((List.mem_cons.mp hi).resolve_left (Ne.symm e))]; simp [e]
    exact key _ List.nodup_range (List.mem_range.mpr hi)
  · -- The group that the part has its devices in, or one around it of the right type.
    have hfind : ∀ q, (i, q) ∈ places → ∃ t < p.groups, p.type t = p.partType i ∧ p.climb t q = t := by
      intro q hq
      rcases hin.groups _ hq with h | h
      · obtain ⟨rfl, h⟩ := h
        rw [testBit_setOf] at h
        simp only [Bool.and_eq_true, List.contains_iff_mem, List.mem_map] at h
        obtain ⟨-, t, ht, he⟩ := h
        have := (mem_around t q).mp ht
        have h9 := climb_le_self (p := p) t q
        exact ⟨t, by omega, he, this⟩
      · exact ⟨q, h.2.1, h.2.2.2, climb_of_le (Nat.le_refl _)⟩
    obtain ⟨a, haL, hai⟩ := List.mem_map.mp (hparts.mem_iff.mpr (List.mem_range.mpr hi))
    obtain ⟨i', q⟩ := a
    simp only at hai; subst hai
    obtain ⟨t, t1, t2, t3⟩ := hfind q haL
    refine ⟨t, t1, t2, fun d hd he => ?_⟩
    obtain ⟨w, hw, h5, h6, h7, h8⟩ := hdev d hd (by rw [he]; exact number_ne_zero (Nat.lt_trans hi hv.parts))
    obtain ⟨m1, -⟩ := mem_wants hw
    have h9 : w.part = i' := number_inj (Nat.lt_trans (hplace m1) hv.parts) (Nat.lt_trans hi hv.parts) (h5.symm.trans he)
    -- A part has only one group.
    have hn : (places.map Prod.fst).Nodup := hparts.nodup_iff.mpr List.nodup_range
    have huniq : ∀ (l : List (Nat × Nat)), (l.map Prod.fst).Nodup → ∀ x y z, (x, y) ∈ l → (x, z) ∈ l → y = z := by
      intro l
      induction l with
      | nil => intro _ x y z h; simp at h
      | cons b l ih =>
        intro hn x y z h1 h2
        obtain ⟨n1, n2⟩ := List.nodup_cons.mp hn
        rcases List.mem_cons.mp h1 with h1 | h1 <;> rcases List.mem_cons.mp h2 with h2 | h2
        · rw [← h1] at h2; exact (Prod.mk.inj h2).2.symm
        · exact absurd (List.mem_map.mpr ⟨_, h2, by rw [← h1]⟩) n1
        · exact absurd (List.mem_map.mpr ⟨_, h1, by rw [← h2]⟩) n1
        · exact ih n2 x y z h1 h2
    rw [h9] at m1
    have := huniq _ hn _ _ _ m1 haL
    rw [this] at h8
    exact climb_trans t3 h8
  · obtain ⟨w, hw, h5, h6, h7, h8⟩ := hdev d hd hne
    exact climb_trans (hinG (mem_wants hw).1) h8

/-- Devices for different parts are different. -/
theorem sum_gets_le (out : Nat → UInt32) (k : UInt32) (c : Nat → Bool) (is : List Nat) (hn : is.Nodup)
    (hi : ∀ i ∈ is, i < 2 ^ 32 - 1) (q : Nat → Bool)
    (hq : ∀ i ∈ is, c i → ∀ d < p.devices, out d = (i + 1).toUInt32 → p.kind d = k → q d) :
    (is.map fun i => if c i then p.gets out i k else 0).sum ≤ (List.range p.devices).countP q := by
  induction is generalizing q with
  | nil => simp
  | cons i is ih =>
    obtain ⟨n1, n2⟩ := List.nodup_cons.mp hn
    rw [List.map_cons, List.sum_cons]
    have h1 := ih n2 (fun j hj => hi j (by simp [hj])) (fun d => q d && out d != (i + 1).toUInt32) (fun j hj hc d hd h1 h2 => by
      have h3 : out d ≠ (i + 1).toUInt32 := fun h => n1 (number_inj (hi j (by simp [hj])) (hi i (by simp)) (h1.symm.trans h) ▸ hj)
      show (q d && out d != (i + 1).toUInt32) = true
      rw [hq j (by simp [hj]) hc d hd h1 h2, Bool.true_and]; exact bne_iff_ne.mpr h3)
    have h2 : (if c i then p.gets out i k else 0) ≤ (List.range p.devices).countP fun d => q d && out d == (i + 1).toUInt32 := by
      split
      · next hc =>
        refine List.countP_mono_left fun d hd h => ?_
        simp only [Bool.and_eq_true, beq_iff_eq] at h ⊢
        exact ⟨hq i (by simp) hc d (List.mem_range.mp hd) h.1 h.2, h.1⟩
      · exact Nat.zero_le _
    have h3 : ∀ ds : List Nat, ds.countP q = (ds.countP fun d => q d && out d == (i + 1).toUInt32) +
        ds.countP fun d => q d && out d != (i + 1).toUInt32 := by
      intro ds
      induction ds with
      | nil => rfl
      | cons d ds ih =>
        simp only [List.countP_cons, ih, bne]
        cases q d <;> cases out d == (i + 1).toUInt32 <;> simp <;> omega
    rw [h3]; omega

theorem together_of_does (hv : p.Valid) {out : Nat → UInt32} (h : p.Does out) : ∃ g places, p.Together g places := by
  obtain ⟨w, hw, hty, hall⟩ := h.all
  let own (i : Nat) : Nat := if hi : i < p.parts then (h.together i hi).choose else 0
  have hown (i : Nat) (hi : i < p.parts) : own i < p.groups ∧ p.type (own i) = p.partType i ∧
      ∀ d < p.devices, out d = (i + 1).toUInt32 → p.climb (own i) (p.home d) = own i := by
    simp only [own, dif_pos hi]; exact (h.together i hi).choose_spec
  -- The inner one of the part's own group and the one that all are in.
  let inner (i : Nat) : Nat := if w < own i then own i else w
  have hinner (i : Nat) (hi : i < p.parts) (d : Nat) (hd : d < p.devices) (ho : out d = (i + 1).toUInt32) :
      p.climb (inner i) (p.home d) = inner i := by
    simp only [inner]; split
    · exact (hown i hi).2.2 d hd ho
    · exact hall d hd (by rw [ho]; exact number_ne_zero (Nat.lt_trans hi hv.parts))
  refine ⟨w, (List.range p.parts).map fun i => (i, inner i), hw, hty, ?_, fun a ha => ?_, fun v hv1 hvn k hk => ?_⟩
  · rw [partsOf_all]; simp [Function.comp_def]
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    have hi := List.mem_range.mp hi
    obtain ⟨k, hk, hne⟩ := hv.asks i hi
    obtain ⟨d, hd, hout⟩ := List.countP_pos_iff.mp (Nat.pos_of_ne_zero (h.counts i hi k hk ▸ hne))
    have hd := List.mem_range.mp hd
    simp only [Bool.and_eq_true, beq_iff_eq] at hout
    obtain ⟨o1, o2, o3⟩ := hown i hi
    have hw' := hall d hd (by rw [hout.1]; exact number_ne_zero (Nat.lt_trans hi hv.parts))
    simp only [inner]
    split
    · next hlt => exact .inr ⟨hlt, o1, climb_of_both (by omega) hw' (o3 d hd hout.1), o2⟩
    · next hge =>
      refine .inl ⟨rfl, ?_⟩
      rw [testBit_setOf]
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem, List.mem_map]
      exact ⟨hi, own i, (mem_around _ _).mpr (climb_of_both (by omega) (o3 d hd hout.1) hw'), o2⟩
  · rw [Problem.load, List.map_map]
    refine Nat.le_trans (Nat.le_of_eq ?_) (sum_gets_le (p := p) out k (fun i => p.climb v (inner i) == v) (List.range p.parts)
      List.nodup_range (fun i hi => Nat.lt_trans (List.mem_range.mp hi) hv.parts) _ fun i hi hc d hd ho hkd => ?_)
    · refine congrArg _ (List.map_congr_left fun i hi => ?_)
      simp [h.counts i (List.mem_range.mp hi) k hk]
    · have hi := List.mem_range.mp hi
      have h1 := (h.free d hd (by rw [ho]; exact number_ne_zero (Nat.lt_trans hi hv.parts))).1
      simp [h1, hkd, climb_trans (beq_iff_eq.mp hc) (hinner i hi d hd ho)]

/-- The search finds what does, if anything does. -/
theorem solve_right (hv : p.Valid) :
    (∀ out, p.solve = some out → p.Does (out[·]!)) ∧ ((∃ out, p.Does out) → p.solve.isSome) := by
  have h := search_solves hv rfl
  unfold Problem.solve
  simp only
  generalize p.search _ _ _ _ = best at h ⊢
  constructor
  · intro out ho
    split at ho
    · simp at ho
    · next hc =>
      obtain ⟨g, hg⟩ := h.1 (by simpa using hc)
      rw [← Option.some.inj ho]
      exact give_does hv rfl hg _ _
  · intro ⟨out, ho⟩
    obtain ⟨g, places, hg⟩ := together_of_does hv ho
    rw [if_neg (by simpa using h.2 places ⟨g, hg⟩)]
    rfl

end Placement
