module

public import impl.Storage
public import spec.model.storage.History

/-! What the properties in `spec.claims.Storage` are about: threads that take their steps in any order, and calls that come one after
another. The code that runs is `impl.Storage`; here its steps are written down in place of being taken under locks. That memory stays
within the limit is claimed of what `Threads.after` says can come about, so it is as true of the server as that is. -/

@[expose] public section

namespace Storage

/-! ## Threads, step by step -/

/-- What a thread is still to do, on storage with `n` parts. -/
inductive Prog (n : Nat) (α : Type) : Type 1 where
  | done (a : α)
  | ledger {β : Type} (f : Ledger → β × Ledger) (next : β → Prog n α)
  | part {β : Type} (i : Fin n) (f : Store → β × Store) (next : β → Prog n α)

namespace Prog

variable {n : Nat} {α β γ : Type}

def bind : Prog n α → (α → Prog n β) → Prog n β
  | done a, k => k a
  | ledger f next, k => ledger f fun b => (next b).bind k
  | part i f next, k => part i f fun b => (next b).bind k

instance : Monad (Prog n) where
  pure := done
  bind := bind

/-- `f` on each part of a list, one step for each. -/
def each (f : Store → β × Store) (and : β → β → β) : β → List (Fin n) → Prog n β
  | all, [] => done all
  | all, i :: is => part i f fun b => each f and (and all b) is

/-- `place` says which part a digest is in. That only one thread runs steps `alone` is left out: whatever holds for threads in any order
holds for those too. -/
@[reducible] def steps (place : Digest → Fin n) : Steps (Prog n) where
  ledger f := ledger f done
  part d f := part (place d) f done
  parts f init and := each f and init (List.finRange n)
  alone p := p

end Prog

/-- The storage: what `Locked` has, without the locks. -/
structure World (n : Nat) where
  ledger : Ledger := {}
  parts : Fin n → Store := fun _ => {}

/-- `f` with another value for `i`. -/
def set {n : Nat} {α : Type} (f : Fin n → α) (i : Fin n) (a : α) : Fin n → α :=
  fun j => if j = i then a else f j

section
variable {n : Nat} (place : Digest → Fin n) (limit : Nat)

/-- What calls do with the storage, as steps. -/
def newestP : Prog n UInt64 := letI := Prog.steps place; newest
def useP (group : UInt64) (key : index_key) : Prog n (Option ByteArray × UInt64) :=
  letI := Prog.steps place; use limit group key
def putP (key : index_key) (data : ByteArray) : Prog n Bool :=
  letI := Prog.steps place; put limit key data

end

end Storage

/-! ## The entries of a part -/

/-- The entries of a table, each with its key as the model has it. A table has an `Entries.Key` for each, which is that key in one object.
`spec.claims.Storage` says what pins this list: looking a key up finds an entry if the list has it, and only then, and no key is there
twice. -/
def Entries.toList (es : Entries) : List (index_key × Entry) := es.table.toList.map fun x => (x.1.key, x.2)

namespace Storage

/-! ## The memory that entries take -/

def sum (l : List Nat) : Nat := l.foldr (· + ·) 0

/-- The memory that some entries take. -/
def bytesOf (es : List (index_key × Entry)) : Nat := sum (es.map fun e => memoryOf e.2.data)

end Storage

/-- The memory that a part's entries take. -/
def Store.bytes (s : Store) : Nat := Storage.bytesOf s.entries.toList

namespace Storage

/-- The memory that all entries take. -/
def World.bytes {n : Nat} (w : World n) : Nat :=
  sum ((List.finRange n).map fun i => (w.parts i).bytes)

/-- The threads that are at some call, and what each is still to do. -/
abbrev Threads (n : Nat) := List ((α : Type) × Prog n α)

/-- What a thread may call: it asks for the newest group, looks a key up, or stores something. -/
inductive ThreadCall where
  | newest
  | use (group : UInt64) (key : index_key)
  | put (key : index_key) (data : ByteArray)

/-- The steps of such a call. -/
def ThreadCall.prog {n : Nat} (place : Digest → Fin n) (limit : Nat) : ThreadCall → (α : Type) × Prog n α
  | newest => ⟨_, newestP place⟩
  | use group key => ⟨_, useP place limit group key⟩
  | put key data => ⟨_, putP place limit key data⟩

/-- What can happen: a thread makes a call, or the thread at some place in the list takes its next step, if there is one. -/
inductive ThreadEvent where
  | call (c : ThreadCall)
  | step (thread : Nat)

/-- The storage, and the threads that are at some call, the latest first. One whose call is over stays in the list and does nothing. -/
structure Running (n : Nat) where
  world : World n := {}
  threads : Threads n := []

def Running.next {n : Nat} (place : Digest → Fin n) (limit : Nat) (r : Running n) : ThreadEvent → Running n
  | .call c => { r with threads := c.prog place limit :: r.threads }
  | .step i => match r.threads[i]? with
    | some ⟨α, .ledger f next⟩ =>
      { world := { r.world with ledger := (f r.world.ledger).2 }, threads := r.threads.set i ⟨α, next (f r.world.ledger).1⟩ }
    | some ⟨α, .part p f next⟩ =>
      { world := { r.world with parts := set r.world.parts p (f (r.world.parts p)).2 }
        threads := r.threads.set i ⟨α, next (f (r.world.parts p)).1⟩ }
    | _ => r

/-- What came of some events, one after the other, from storage without entries. -/
def Threads.after {n : Nat} (place : Digest → Fin n) (limit : Nat) (events : List ThreadEvent) : Running n :=
  events.foldl (Running.next place limit) {}

/-! ## Calls one after another -/

section
variable {n : Nat} {α : Type}

/-- Takes all steps of a call, with no other thread's between them. -/
def Prog.run : Prog n α → World n → α × World n
  | .done a, w => (a, w)
  | .ledger f next, w => (next (f w.ledger).1).run { w with ledger := (f w.ledger).2 }
  | .part i f next, w =>
    (next (f (w.parts i)).1).run { w with parts := set w.parts i (f (w.parts i)).2 }

/-- An entry and its key. -/
abbrev Item := index_key × Entry

/-- All entries, by part. -/
def World.items (w : World n) : List Item :=
  (List.finRange n).flatMap fun i => (w.parts i).entries.toList

/-- The entry for a key, which is in the part of its digest. -/
def World.find (place : Digest → Fin n) (w : World n) (key : index_key) : Option Entry :=
  (w.parts (place key.digest)).entries[key]?

/-- The data that the storage has for a key. -/
def World.data (place : Digest → Fin n) (w : World n) (key : index_key) : Option ByteArray :=
  (w.find place key).map (·.data)

/-- A call on the storage. -/
inductive Op where
  | use (key : index_key)
  | put (key : index_key) (data : ByteArray)

/-- The key that it is about. -/
def Op.key : Op → index_key
  | use key => key
  | put key _ => key

/-- The event that the model has for it. -/
def Op.event : Op → index_event
  | use key => { kind := INDEX_USE, key, size := 0 }
  | put key data => { kind := INDEX_PUT, key, size := (memoryOf data).toUInt64 }

/-- That its size fits the model's 64 bits. -/
def Op.small : Op → Bool
  | use _ => true
  | put _ data => memoryOf data < 2 ^ 64

/-- Makes the call, on its own. -/
def Op.run (place : Digest → Fin n) (limit : Nat) (w : World n) : Op → World n
  | use key => ((useP place limit w.ledger.newest key).run w).2
  | put key data => ((putP place limit key data).run w).2

/-- So many groups start, one after the other. -/
def startsOf (groups : Nat) : List index_event := List.replicate groups { kind := INDEX_START_GROUP, key := default, size := 0 }

/-- The group that a call used its entry in, if there is one: between those that were the newest before and after the call. -/
def groupOf (old new : Nat) : Option Entry → Nat
  | some e => max old (min e.group.toNat new)
  | none => old

/-- What the model's index goes through for some calls on `w`: the event of each, and as many groups start as the storage started during the
call. Those up to the group that the call's entry is in then start before its event, and the others after it. -/
def eventsOf (place : Digest → Fin n) (limit : Nat) (w : World n) : List Op → List index_event
  | [] => []
  | op :: ops =>
    let after := op.run place limit w
    let old := w.ledger.newest.toNat
    let new := after.ledger.newest.toNat
    let used := groupOf old new (after.find place op.key)
    startsOf (used - old) ++ op.event :: startsOf (new - used) ++ eventsOf place limit after ops

/-- An entry as the model has it. -/
def entryOf (x : Item) : index_entry := ⟨x.1, (memoryOf x.2.data).toUInt64, x.2.group⟩

end

end Storage
