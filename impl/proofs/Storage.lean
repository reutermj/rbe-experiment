module

public import spec.claims.Storage.Threads
public import impl.proofs.Store

/-! Proofs about the storage, for the code that the server runs: every function of `impl.Storage` is a sequence of steps, and a `Prog` is
one written down.

The first half is about many threads. Between two steps of one thread, any others may take theirs, in any order, and yet memory never
exceeds the limit. -/

@[expose] public section

namespace Storage

/-! ## The memory that entries take -/

@[simp] theorem sum_nil : sum [] = 0 := rfl
@[simp] theorem sum_cons (a : Nat) (l : List Nat) : sum (a :: l) = a + sum l := rfl

theorem sum_append (a b : List Nat) : sum (a ++ b) = sum a + sum b := by
  induction a with
  | nil => simp
  | cons x a ih => simp [ih, Nat.add_assoc]

theorem sum_perm {a b : List Nat} (h : a.Perm b) : sum a = sum b := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [sum_cons]; omega
  | trans _ _ h1 h2 => exact h1.trans h2

theorem bytesOf_perm {a b : List (index_key × Entry)} (h : a.Perm b) : bytesOf a = bytesOf b :=
  sum_perm (h.map _)

@[simp] theorem bytesOf_cons (e : index_key × Entry) (es : List (index_key × Entry)) :
    bytesOf (e :: es) = memoryOf e.2.data + bytesOf es := rfl

theorem bytesOf_filter (es : List (index_key × Entry)) (p : index_key × Entry → Bool) :
    bytesOf (es.filter p) + bytesOf (es.filter fun e => !p e) = bytesOf es := by
  induction es with
  | nil => rfl
  | cons e es ih => cases h : p e <;> simp [h] <;> omega

end Storage

/-! ## The entries of a table, as a list

What `Std.HashMap` has of its own list, for the list of `Entries` with the model's keys. -/

namespace Entries

@[simp] theorem toList_empty : (∅ : Entries).toList = [] := by
  simp [toList, EmptyCollection.emptyCollection]

/-- An entry is in the list just if looking its key up finds it. -/
theorem mem_toList_iff_getElem?_eq_some {es : Entries} {k : index_key} {v : Entry} : (k, v) ∈ es.toList ↔ es[k]? = some v := by
  rw [getElem?_eq, ← Std.HashMap.mem_toList_iff_getElem?_eq_some, toList, List.mem_map]
  constructor
  · rintro ⟨⟨f, e⟩, h, he⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
    exact h
  · exact fun h => ⟨_, h, rfl⟩

/-- No key is in the list twice. -/
theorem distinct_keys_toList {es : Entries} : es.toList.Pairwise fun a b => (a.1 == b.1) = false := by
  rw [toList, List.pairwise_map]
  refine (Std.HashMap.distinct_keys_toList (m := es.table)).imp fun {a b} h => ?_
  rw [← Key.of_beq]
  exact h

theorem filter_toList (l : List (Key × Entry)) (p : index_key × Entry → Bool) :
    (l.map fun x => (x.1.key, x.2)).filter p = (l.filter fun x => p (x.1.key, x.2)).map fun x => (x.1.key, x.2) := by
  rw [List.filter_map]; rfl

theorem toList_insert_perm {es : Entries} {k : index_key} {v : Entry} :
    (es.insert k v).toList.Perm ((k, v) :: es.toList.filter fun x => decide ¬(k == x.1) = true) := by
  simp only [toList, filter_toList]
  refine ((Std.HashMap.toList_insert_perm (m := es.table) (k := .of k) (v := v)).map _).trans (.of_eq ?_)
  simp only [List.map_cons, Key.key_of]
  congr 3
  funext x
  rw [← Key.of_beq]
  rfl

theorem fold_eq_foldl_toList {es : Entries} {δ : Type} {f : δ → index_key → Entry → δ} {init : δ} :
    es.fold f init = es.toList.foldl (fun a b => f a b.1 b.2) init := by
  simp only [fold, toList, Std.HashMap.fold_eq_foldl_toList, List.foldl_map]

theorem toList_filter {es : Entries} {f : index_key → Entry → Bool} :
    (es.filter f).toList.Perm (es.toList.filter fun p => f p.1 p.2) := by
  simp only [toList, filter_toList]
  exact Std.HashMap.toList_filter.map _

end Entries

namespace Store

open Storage

theorem nodup (s : Store) : s.entries.toList.Nodup :=
  s.entries.distinct_keys_toList.imp fun h he => by simp [he] at h

theorem mem_iff (s : Store) (e : index_key × Entry) : e ∈ s.entries.toList ↔ s.entries[e.1]? = some e.2 :=
  Entries.mem_toList_iff_getElem?_eq_some

/-- What the entry for a key takes, or 0. -/
def sizeAt (s : Store) (key : index_key) : Nat := (s.entries[key]?.map fun e : Entry => memoryOf e.data).getD 0

/-- What is left without a key. -/
theorem bytes_without (s : Store) (key : index_key) :
    bytesOf (s.entries.toList.filter fun e => !(key == e.1)) + s.sizeAt key = s.bytes := by
  have hsplit := bytesOf_filter s.entries.toList fun e => !(key == e.1)
  suffices h : bytesOf (s.entries.toList.filter fun e => !!(key == e.1)) = s.sizeAt key by
    simp only [bytes]; omega
  cases he : s.entries[key]? with
  | none =>
    have : s.entries.toList.filter (fun e => !!(key == e.1)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro e hm hk
      have hk : key = e.1 := by simpa using hk
      rw [s.mem_iff, ← hk, he] at hm
      simp at hm
    rw [this]; simp [sizeAt, he, bytesOf]
  | some x =>
    have hp : (s.entries.toList.filter fun e => !!(key == e.1)).Perm [(key, x)] := by
      rw [List.perm_ext_iff_of_nodup (s.nodup.filter _) (by simp)]
      intro e
      simp only [List.mem_filter, s.mem_iff, Bool.not_not, beq_iff_eq, List.mem_singleton]
      constructor
      · rintro ⟨h, rfl⟩
        rw [he] at h
        exact Prod.ext rfl (Option.some.inj h).symm
      · rintro rfl
        exact ⟨he, rfl⟩
    rw [bytesOf_perm hp]; simp [sizeAt, he, bytesOf]

theorem insert_perm (s : Store) (key : index_key) (e : Entry) :
    (s.entries.insert key e).toList.Perm ((key, e) :: s.entries.toList.filter fun e => !(key == e.1)) := by
  refine Entries.toList_insert_perm.trans (.of_eq ?_)
  congr 2

theorem erase_perm (s : Store) (key : index_key) :
    (s.entries.erase key).toList.Perm (s.entries.toList.filter fun e => !(key == e.1)) := by
  have hn := ({ s with entries := s.entries.erase key } : Store).nodup
  rw [List.perm_ext_iff_of_nodup hn (s.nodup.filter _)]
  intro e
  rw [({ s with entries := s.entries.erase key } : Store).mem_iff, List.mem_filter, s.mem_iff]
  simp only [Entries.getElem?_erase]
  by_cases h : key = e.1 <;> simp [h]

theorem bytes_insert (s : Store) (key : index_key) (e : Entry) :
    ({ s with entries := s.entries.insert key e } : Store).bytes + s.sizeAt key = s.bytes + memoryOf e.data := by
  have := s.bytes_without key
  have h : ({ s with entries := s.entries.insert key e } : Store).bytes = _ := bytesOf_perm (s.insert_perm key e)
  rw [bytesOf_cons] at h
  dsimp only at h
  omega

theorem bytes_erase (s : Store) (key : index_key) :
    ({ s with entries := s.entries.erase key } : Store).bytes + s.sizeAt key = s.bytes := by
  have := s.bytes_without key
  have h : ({ s with entries := s.entries.erase key } : Store).bytes = _ := bytesOf_perm (s.erase_perm key)
  omega

end Store

namespace Storage

theorem use_bytes (group : UInt64) (key : index_key) (s : Store) :
    (Store.use group key s).2.bytes = s.bytes := by
  simp only [Store.use]
  cases he : s.entries[key]? with
  | none => rfl
  | some e =>
    simp only
    split
    · rfl
    · have := s.bytes_insert key { e with group := group }
      simp only [Store.sizeAt, he, Option.map_some, Option.getD_some] at this
      dsimp only
      omega

theorem remove_bytes (key : index_key) (s : Store) :
    (Store.remove key s).2.bytes + (Store.remove key s).1 = s.bytes := by
  simp only [Store.remove]
  cases he : s.entries[key]? with
  | none => rfl
  | some e =>
    have := s.bytes_erase key
    simpa only [Store.sizeAt, he, Option.map_some, Option.getD_some] using this

theorem put_bytes (key : index_key) (e : Entry) (s : Store) :
    (Store.put key e s).2.bytes + (Store.put key e s).1 = s.bytes + memoryOf e.data := by
  have := s.bytes_insert key e
  simp only [Store.put]
  cases he : s.entries[key]? <;>
    simpa only [Store.sizeAt, he, Option.map_some, Option.map_none, Option.getD_some, Option.getD_none] using this

theorem renew_eq (key : index_key) (e : Entry) (s : Store) :
    (∃ old, s.entries[key]? = some old ∧ memoryOf old.data = memoryOf e.data ∧
      Store.renew key e s = (none, (Store.put key e s).2)) ∨
    Store.renew key e s = (some (Store.remove key s).1, (Store.remove key s).2) := by
  simp only [Store.renew, Store.remove, Store.put]
  cases h : s.entries[key]? with
  | none => exact .inr rfl
  | some old =>
    by_cases hs : memoryOf old.data = memoryOf e.data
    · exact .inl ⟨old, rfl, hs, by simp only [ite_eq_left hs]⟩
    · exact .inr (by simp only [ite_eq_right hs])

/-- What a sweep adds up for one entry. -/
def sweepOne (group : UInt64) (e : Entry) : Swept :=
  if e.group ≤ group then { bytes := memoryOf e.data } else { oldest := some e.group }

theorem swept_foldl (group : UInt64) (es : List (index_key × Entry)) (init : Swept) :
    (es.foldl (fun swept e => swept.and (sweepOne group e.2)) init).bytes =
      init.bytes + bytesOf (es.filter fun e => e.2.group ≤ group) := by
  induction es generalizing init with
  | nil => rfl
  | cons e es ih =>
    rw [List.foldl_cons, ih]
    by_cases h : e.2.group ≤ group <;> simp [h, sweepOne, Swept.and, Nat.add_assoc]

theorem sweep_eq (group : UInt64) (s : Store) :
    (Store.sweep group s).1 = s.entries.toList.foldl (fun swept e => swept.and (sweepOne group e.2)) {} := by
  simp only [Store.sweep, Entries.fold_eq_foldl_toList]
  split <;> rfl

theorem sweep_bytes (group : UInt64) (s : Store) :
    (Store.sweep group s).2.bytes + (Store.sweep group s).1.bytes = s.bytes := by
  have h1 : (Store.sweep group s).1.bytes = bytesOf (s.entries.toList.filter fun e => e.2.group ≤ group) := by
    rw [sweep_eq, swept_foldl]; simp
  have h2 := bytesOf_filter s.entries.toList fun e => e.2.group ≤ group
  rw [h1]
  rw [sweep_eq, swept_foldl] at h1
  by_cases h : (Store.sweep group s).1.bytes = 0
  · have hs : (Store.sweep group s).2 = s := by
      simp only [Store.sweep] at h ⊢
      split
      · rfl
      · next hn => rw [ite_eq_right hn] at h; exact absurd h hn
    have h1' : (Store.sweep group s).1.bytes = bytesOf (s.entries.toList.filter fun e => e.2.group ≤ group) := by
      rw [sweep_eq, swept_foldl]; simp
    rw [hs]; omega
  · have hs : (Store.sweep group s).2 = { s with entries := s.entries.filter fun _ e => e.group > group } := by
      simp only [Store.sweep] at h ⊢
      split
      · next hn => rw [ite_eq_left hn] at h; exact absurd hn h
      · rfl
    have hp : (Store.sweep group s).2.bytes = bytesOf (s.entries.toList.filter fun e => !decide (e.2.group ≤ group)) := by
      rw [hs]
      refine (bytesOf_perm Entries.toList_filter).trans ?_
      congr 2
      funext e
      rw [Bool.eq_iff_iff]; simp
    have h2 : _ = s.bytes := h2
    omega

/-! ## Memory, whatever the threads do -/

/-- That the steps left to a thread keep memory in check, if it holds `held` bytes now: those that it has in the ledger for entries that it
has not added yet, or has removed. `post` is what holds at the end. -/
def Safe {n : Nat} {α : Type} (limit : Nat) (post : α → Nat → Prop) : Prog n α → Nat → Prop
  | .done a, held => post a held
  | .ledger f next, held => ∀ l : Ledger, held ≤ l.bytes → l.bytes ≤ limit →
      ∃ held', (f l).2.bytes + held = l.bytes + held' ∧ (f l).2.bytes ≤ limit ∧ Safe limit post (next (f l).1) held'
  | .part _ f next, held => ∀ s : Store,
      ∃ held', (f s).2.bytes + held' = s.bytes + held ∧ Safe limit post (next (f s).1) held'

theorem Safe.bind {n : Nat} {α β : Type} {limit : Nat} {post : α → Nat → Prop} {post' : β → Nat → Prop}
    {p : Prog n α} {k : α → Prog n β} {held : Nat} (h : Safe limit post p held)
    (hk : ∀ a held, post a held → Safe limit post' (k a) held) : Safe limit post' (p.bind k) held := by
  induction p generalizing held with
  | done a => exact hk a held h
  | ledger f next ih =>
    intro l h1 h2
    obtain ⟨held', h3, h4, h5⟩ := h l h1 h2
    exact ⟨held', h3, h4, ih _ h5⟩
  | part i f next ih =>
    intro s
    obtain ⟨held', h3, h5⟩ := h s
    exact ⟨held', h3, ih _ h5⟩

/-- A thread sweeping parts holds what it has removed so far. -/
theorem Safe.each {n : Nat} {limit : Nat} (f : Store → Swept × Store)
    (hf : ∀ s, (f s).2.bytes + (f s).1.bytes = s.bytes) (is : List (Fin n)) (all : Swept) :
    Safe limit (fun swept held => held = swept.bytes) (Prog.each f Swept.and all is) all.bytes := by
  induction is generalizing all with
  | nil => rfl
  | cons i is ih =>
    intro s
    refine ⟨(all.and (f s).1).bytes, ?_, ih _⟩
    have := hf s
    simp only [Swept.and]
    omega

section
variable {n : Nat} (place : Digest → Fin n) (limit : Nat)

/-- Nothing is held once a call is over. -/
def Free {α : Type} (_ : α) (held : Nat) : Prop := held = 0

theorem newest_safe : Safe limit Free (newestP place) 0 := fun _ _ h => ⟨0, rfl, h, rfl⟩

theorem fill_bytes (size : Nat) (l : Ledger) : (Ledger.fill limit size l).2.bytes = l.bytes := by
  simp only [Ledger.fill]; split <;> rfl

theorem use_safe (group : UInt64) (key : index_key) : Safe limit Free (useP place limit group key) 0 := by
  intro s
  refine ⟨0, by rw [use_bytes], ?_⟩
  show Safe limit Free (Prog.bind _ _) 0
  simp only [Prog.bind]
  split
  · exact rfl
  · intro l _ h
    exact ⟨0, by rw [fill_bytes], by rwa [fill_bytes], rfl⟩

/-- What a call that reserves memory holds: that, if it got it. -/
def Reserved (size : Nat) (group : Option UInt64) (held : Nat) : Prop := held = if group.isSome then size else 0

theorem tryReserve_safe (size : Nat) :
    Safe limit (Reserved size) (letI := Prog.steps place; tryReserve limit size : Prog n _) 0 := by
  intro l _ h
  dsimp only
  split
  · next hfits => exact ⟨size, rfl, hfits, rfl⟩
  · exact ⟨0, rfl, h, rfl⟩

theorem makeRoom_safe (size rounds : Nat) :
    Safe limit (Reserved size) (letI := Prog.steps place; makeRoom limit size rounds : Prog n _) 0 := by
  let _ := Prog.steps place
  induction rounds with
  | zero => exact rfl
  | succ rounds ih =>
    refine Safe.bind (tryReserve_safe place limit size) fun group held h => ?_
    cases group with
    | some group => exact h
    | none =>
      have h : held = 0 := h
      subst h
      intro l _ hl
      refine ⟨0, rfl, hl, ?_⟩
      change Safe limit _ (Prog.bind (Prog.each (Store.sweep l.oldest) Swept.and {} (List.finRange n)) _) 0
      refine Safe.bind (Safe.each (Store.sweep l.oldest) (sweep_bytes _) _ {}) fun swept held h => ?_
      subst h
      intro l h1 hl
      exact ⟨0, by dsimp only; omega, by dsimp only; omega, ih⟩

theorem reserve_safe (size : Nat) :
    Safe limit (Reserved size) (letI := Prog.steps place; reserve limit size : Prog n _) 0 := by
  let _ := Prog.steps place
  refine Safe.bind (tryReserve_safe place limit size) fun group held h => ?_
  cases group with
  | some group => exact h
  | none =>
    have h : held = 0 := h
    subst h
    intro l _ hl
    exact ⟨0, rfl, hl, makeRoom_safe place limit size _⟩

theorem put_safe (key : index_key) (data : ByteArray) : Safe limit Free (putP place limit key data) 0 := by
  let _ := Prog.steps place
  show Safe limit Free (put limit key data : Prog n Bool) 0
  simp only [put]
  split
  · exact rfl
  intro l _ hl
  refine ⟨0, rfl, hl, ?_⟩
  change Safe limit Free (Prog.part _ (Store.renew key { data, group := l.newest }) _) 0
  intro s
  rcases renew_eq key { data, group := l.newest } s with ⟨old, h1, h2, h3⟩ | h3
  · rw [h3]
    have hb := put_bytes key { data, group := l.newest } s
    have hq : (Store.put key { data, group := l.newest } s).1 = memoryOf data := by simp only [Store.put, h1, h2]
    refine ⟨0, by dsimp only at hb ⊢; omega, ?_⟩
    intro l _ hl
    exact ⟨0, by rw [fill_bytes], by rw [fill_bytes]; exact hl, rfl⟩
  rw [h3]
  refine ⟨(Store.remove key s).1, remove_bytes key s, ?_⟩
  -- What comes once the old entry's memory is given back.
  have rest : Safe limit Free (do
      let some group ← (reserve limit (memoryOf data) : Prog n _) | return false
      let old ← Steps.part key.digest (Store.put key { data, group })
      Steps.ledger fun l => ((), (Ledger.fill limit (memoryOf data) { l with bytes := l.bytes - old }).2)
      return true) 0 := by
    refine Safe.bind (reserve_safe place limit _) fun group held h => ?_
    cases group with
    | none => exact h
    | some group =>
      have h : held = memoryOf data := h
      subst h
      intro s
      refine ⟨(Store.put key { data, group } s).1, put_bytes key { data, group } s, ?_⟩
      intro l h1 hl
      exact ⟨0, by rw [fill_bytes]; dsimp only; omega, by rw [fill_bytes]; dsimp only; omega, rfl⟩
  generalize (Store.remove key s).1 = old
  change Safe limit Free (if old > 0 then _ else _) old
  split
  · intro l h1 hl
    exact ⟨0, by dsimp only; omega, by dsimp only; omega, rest⟩
  · have : old = 0 := by omega
    subst this
    exact rest

end

theorem sum_set {n : Nat} (f : Fin n → Store) (i : Fin n) (s : Store) (is : List (Fin n)) (hn : is.Nodup) :
    sum (is.map fun j => (set f i s j).bytes) + (if i ∈ is then (f i).bytes else 0) =
      sum (is.map fun j => (f j).bytes) + if i ∈ is then s.bytes else 0 := by
  induction is with
  | nil => rfl
  | cons j is ih =>
    rw [List.nodup_cons] at hn
    have ih := ih hn.2
    by_cases h : j = i
    · subst h
      simp only [hn.1, ite_false] at ih
      simp [set] at ih ⊢
      omega
    · have h' : ¬ i = j := fun e => h e.symm
      simp only [List.map_cons, sum_cons, List.mem_cons, h', false_or]
      simp only [show set f i s j = f j from ite_eq_right h]
      omega

/-- What a thread may call. -/
inductive Call {n : Nat} (place : Digest → Fin n) (limit : Nat) :
    ((α : Type) × Prog n α) → Prop where
  | newest : Call place limit ⟨_, newestP place⟩
  | use (group : UInt64) (key : index_key) : Call place limit ⟨_, useP place limit group key⟩
  | put (key : index_key) (data : ByteArray) : Call place limit ⟨_, putP place limit key data⟩

/-- Whatever can happen: a thread makes a call, or any thread takes its next step. -/
inductive Reachable {n : Nat} (place : Digest → Fin n) (limit : Nat) :
    World n → Threads n → Prop where
  | start : Reachable place limit {} []
  | call {w ts t} (h : Reachable place limit w ts) (ht : Call place limit t) :
      Reachable place limit w (t :: ts)
  | ledger {w as bs} {α β : Type} {f : Ledger → β × Ledger} {next : β → Prog n α}
      (h : Reachable place limit w (as ++ ⟨α, .ledger f next⟩ :: bs)) :
      Reachable place limit { w with ledger := (f w.ledger).2 }
        (as ++ ⟨α, next (f w.ledger).1⟩ :: bs)
  | part {w as bs} {α β : Type} {i : Fin n} {f : Store → β × Store} {next : β → Prog n α}
      (h : Reachable place limit w (as ++ ⟨α, .part i f next⟩ :: bs)) :
      Reachable place limit { w with parts := set w.parts i (f (w.parts i)).2 }
        (as ++ ⟨α, next (f (w.parts i)).1⟩ :: bs)

/-- What the ledger says is what entries take and threads hold, and within the limit. -/
theorem Reachable.counted {n : Nat} {place : Digest → Fin n} {limit : Nat} {w : World n} {ts : Threads n}
    (h : Reachable place limit w ts) :
    ∃ held : List (((α : Type) × Prog n α) × Nat), held.map (·.1) = ts ∧
      (∀ t ∈ held, Safe limit Free t.1.2 t.2) ∧ w.ledger.bytes = w.bytes + sum (held.map (·.2)) ∧
      w.ledger.bytes ≤ limit := by
  induction h with
  | start =>
    refine ⟨[], rfl, by simp, ?_, Nat.zero_le _⟩
    have : ∀ is : List (Fin n), sum (is.map fun _ => ({} : Store).bytes) = 0 := by
      intro is
      induction is with
      | nil => rfl
      | cons _ _ ih => simpa [Store.bytes, bytesOf] using ih
    exact (this (List.finRange n)).symm
  | @call w ts t _ ht ih =>
    obtain ⟨held, h1, h2, h3, h4⟩ := ih
    refine ⟨(t, 0) :: held, by simp [h1], ?_, by simpa using h3, h4⟩
    intro t' h
    rcases List.mem_cons.mp h with rfl | h
    · cases ht with
      | newest => exact newest_safe place limit
      | use group key => exact use_safe place limit group key
      | put key data => exact put_safe place limit key data
    · exact h2 _ h
  | @ledger w as bs α β f next _ ih =>
    obtain ⟨held, h1, h2, h3, h4⟩ := ih
    obtain ⟨xs, ys, rfl, rfl, h0⟩ := List.map_eq_append_iff.mp h1
    obtain ⟨⟨_, x⟩, ys, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.mp h0
    simp only [List.map_append, List.map_cons, sum_append, sum_cons] at h3
    obtain ⟨x', h5, h6, h7⟩ := h2 (⟨α, .ledger f next⟩, x) (by simp) w.ledger (by omega) h4
    refine ⟨xs ++ (⟨α, next (f w.ledger).1⟩, x') :: ys, by simp, ?_, ?_, h6⟩
    · intro t h
      simp only [List.mem_append, List.mem_cons] at h
      rcases h with h | rfl | h
      · exact h2 _ (by simp [h])
      · exact h7
      · exact h2 _ (by simp [h])
    · simp only [List.map_append, List.map_cons, sum_append, sum_cons, World.bytes] at h3 ⊢
      omega
  | @part w as bs α β i f next _ ih =>
    obtain ⟨held, h1, h2, h3, h4⟩ := ih
    obtain ⟨xs, ys, rfl, rfl, h0⟩ := List.map_eq_append_iff.mp h1
    obtain ⟨⟨_, x⟩, ys, rfl, rfl, rfl⟩ := List.map_eq_cons_iff.mp h0
    obtain ⟨x', h5, h7⟩ := h2 (⟨α, .part i f next⟩, x) (by simp) (w.parts i)
    refine ⟨xs ++ (⟨α, next (f (w.parts i)).1⟩, x') :: ys, by simp, ?_, ?_, h4⟩
    · intro t h
      simp only [List.mem_append, List.mem_cons] at h
      rcases h with h | rfl | h
      · exact h2 _ (by simp [h])
      · exact h7
      · exact h2 _ (by simp [h])
    · have hs := sum_set w.parts i (f (w.parts i)).2 (List.finRange n) (List.nodup_finRange n)
      simp only [List.mem_finRange, ite_true] at hs
      simp only [List.map_append, List.map_cons, sum_append, sum_cons, World.bytes] at h3 ⊢
      omega

/-- Entries never take more memory than the limit, whatever threads call, and in whichever order they take their steps. -/
theorem memory_within_the_limit {n : Nat} {place : Digest → Fin n} {limit : Nat} {w : World n} {ts : Threads n}
    (h : Reachable place limit w ts) : w.bytes ≤ limit := by
  obtain ⟨held, -, -, h1, h2⟩ := h.counted
  omega

theorem reachable_next {n : Nat} {place : Digest → Fin n} {limit : Nat} {r : Running n} (h : Reachable place limit r.world r.threads)
    (e : ThreadEvent) : Reachable place limit (r.next place limit e).world (r.next place limit e).threads := by
  cases e with
  | call c => exact .call h (by cases c <;> constructor)
  | step i =>
    simp only [Running.next]
    split
    · next α β f next ht =>
      obtain ⟨hi, ht⟩ := List.getElem?_eq_some_iff.mp ht
      have hs : r.threads = r.threads.take i ++ ⟨α, .ledger f next⟩ :: r.threads.drop (i + 1) := by
        rw [← ht, List.getElem_cons_drop, List.take_append_drop]
      rw [hs] at h
      rw [List.set_eq_take_append_cons_drop, if_pos hi]
      exact .ledger h
    · next α β p f next ht =>
      obtain ⟨hi, ht⟩ := List.getElem?_eq_some_iff.mp ht
      have hs : r.threads = r.threads.take i ++ ⟨α, .part p f next⟩ :: r.threads.drop (i + 1) := by
        rw [← ht, List.getElem_cons_drop, List.take_append_drop]
      rw [hs] at h
      rw [List.set_eq_take_append_cons_drop, if_pos hi]
      exact .part h
    · exact h

theorem reachable_after {n : Nat} (place : Digest → Fin n) (limit : Nat) (events : List ThreadEvent) :
    Reachable place limit (Threads.after place limit events).world (Threads.after place limit events).threads := by
  suffices h : ∀ r : Running n, Reachable place limit r.world r.threads →
      let s := events.foldl (Running.next place limit) r
      Reachable place limit s.world s.threads from h {} .start
  induction events with
  | nil => exact fun _ h => h
  | cons e es ih => exact fun r h => ih _ (reachable_next h e)

end Storage
