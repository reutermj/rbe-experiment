module

public import impl.Storage
public import spec.model.storage.History

/-! What the theorems about `impl.Storage` in `spec.claims.Claims` are stated in: threads that take their steps in any order, and calls that
come one after another. The code that runs is `impl.Storage`; here its steps are written down in place of being taken under locks. The
claim that memory stays within the limit is about what `Reachable` says can come about, so it is as true of the server as that is. -/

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
`spec.claims.Claims` says what pins this list: looking a key up finds an entry if the list has it, and only then, and no
key is there twice. -/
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

/-- The event that the model has for it. -/
def Op.event : Op → index_event
  | use key => { kind := INDEX_USE, key, size := 0 }
  | put key data => { kind := INDEX_PUT, key, size := (memoryOf data).toUInt64 }

/-- That its size fits the model's 64 bits. -/
def Op.small : Op → Prop
  | use _ => True
  | put _ data => memoryOf data < 2 ^ 64

/-- Makes the call, on its own. -/
def Op.run (place : Digest → Fin n) (limit : Nat) (w : World n) : Op → World n
  | use key => ((useP place limit w.ledger.newest key).run w).2
  | put key data => ((putP place limit key data).run w).2

/-- An entry as the model has it. -/
def entryOf (x : Item) : index_entry := ⟨x.1, (memoryOf x.2.data).toUInt64, x.2.group⟩

end

end Storage
