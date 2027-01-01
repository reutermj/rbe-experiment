module

public import impl.Store

/-! What the server keeps in memory, within a limit: `spec.model.storage.Index`, for many threads at once.

The entries are in parts by digest, and a ledger has what all parts share. Each has a lock of its own, and every function here is a sequence
of steps that each hold one lock. The steps are those of `Steps`, so the code that runs with real locks is the code that the proofs are
about. -/

@[expose] public section

/-- What all parts of the storage share. -/
structure Ledger where
  /-- The memory that entries take, and that calls have set aside for those they are about to add or have just removed. -/
  bytes : Nat := 0
  /-- The group that uses move entries to. -/
  newest : UInt64 := 0
  /-- How much went to the newest group. -/
  filled : Nat := 0
  /-- No group before this one has entries. -/
  oldest : UInt64 := 0
deriving Inhabited

/-- Steps that no other thread's come between. -/
class Steps (m : Type → Type u) where
  /-- Looks at the ledger, and may change it. -/
  ledger : (Ledger → β × Ledger) → m β
  /-- The same for the part that a digest is in. -/
  part : Digest → (Store → β × Store) → m β
  /-- The same for each part in turn, one step for each. The results are put together. -/
  parts : (Store → β × Store) → β → (β → β → β) → m β
  /-- Runs steps while no other thread runs any in `alone`. Others may do anything else meanwhile. -/
  alone : m β → m β

namespace Storage

/-- What an entry takes besides its data: the key, the objects and the table's slots. `//impl:overhead_test` measures it, for several
sizes of data: small entries take somewhat less than this, and larger ones more, by what the allocator rounds their data up to. -/
def overhead : Nat := 256

def memoryOf (data : ByteArray) : Nat := data.size + overhead

/-- Some more of the newest group is filled. Once that is a sixteenth of the limit, the next group starts, so a full server evicts about
that much at a time. -/
def Ledger.fill (limit size : Nat) (l : Ledger) : UInt64 × Ledger :=
  if l.filled + size < limit / 16 then (l.newest, { l with filled := l.filled + size })
  else (l.newest + 1, { l with newest := l.newest + 1, filled := 0 })

/-- Looks an entry up, and moves it to the group `newest`. Also gives how much memory moved. -/
def Store.use (newest : UInt64) (key : index_key) (s : Store) : (Option ByteArray × Nat) × Store :=
  match s.entries[key]? with
  | none => ((none, 0), s)
  | some e =>
    if e.group ≥ newest then ((some e.data, 0), s)
    else ((some e.data, memoryOf e.data), { s with entries := s.entries.insert key { e with group := newest } })

/-- Removes an entry, and gives how much memory it took. -/
def Store.remove (key : index_key) (s : Store) : Nat × Store :=
  match s.entries[key]? with
  | none => (0, s)
  | some e => (memoryOf e.data, { s with entries := s.entries.erase key })

/-- Adds an entry, and gives how much memory the one took that it replaces. -/
def Store.put (key : index_key) (e : Entry) (s : Store) : Nat × Store :=
  let old := match s.entries[key]? with
    | none => 0
    | some e => memoryOf e.data
  (old, { s with entries := s.entries.insert key e })

/-- Makes way for an entry. One that takes as much memory is replaced at once, and `none` comes back: so storing a blob again never has it
missing. Any other is removed, with how much memory it took. -/
def Store.renew (key : index_key) (e : Entry) (s : Store) : Option Nat × Store :=
  match s.entries[key]? with
  | none => (some 0, s)
  | some old =>
    if memoryOf old.data = memoryOf e.data then (none, { s with entries := s.entries.insert key e })
    else (some (memoryOf old.data), { s with entries := s.entries.erase key })

/-- What a sweep of some parts removed, and the oldest group left in them, if any. -/
structure Swept where
  bytes : Nat := 0
  oldest : Option UInt64 := none
deriving Inhabited

def Swept.and (a b : Swept) : Swept where
  bytes := a.bytes + b.bytes
  oldest := match a.oldest, b.oldest with
    | some a, some b => some (min a b)
    | some a, none => some a
    | none, b => b

/-- Removes the entries of `group` and older. -/
def Store.sweep (group : UInt64) (s : Store) : Swept × Store :=
  let swept := s.entries.fold (init := {}) fun swept _ e =>
    swept.and (if e.group ≤ group then { bytes := memoryOf e.data } else { oldest := some e.group })
  if swept.bytes = 0 then (swept, s)
  else (swept, { s with entries := s.entries.filter fun _ e => e.group > group })

variable {m : Type → Type u} [Monad m] [Steps m]

/-- The group that uses move entries to. -/
@[inline] def newest : m UInt64 := Steps.ledger fun l => (l.newest, l)

/-- Something is read, or a client is told that it is there. `group` is the newest group, and the one that comes back is so afterwards. A
caller with many keys asks for it once. -/
@[inline] def use (limit : Nat) (group : UInt64) (key : index_key) : m (Option ByteArray × UInt64) := do
  let (data, moved) ← Steps.part key.digest (Store.use group key)
  if moved = 0 then return (data, group)
  return (data, ← Steps.ledger (Ledger.fill limit moved))

/-- Sets memory aside for `size` bytes, if that much is free, and gives the newest group. -/
@[inline] def tryReserve (limit size : Nat) : m (Option UInt64) := Steps.ledger fun l =>
  if l.bytes + size ≤ limit then (some l.newest, { l with bytes := l.bytes + size }) else (none, l)

/-- Evicts the oldest groups until it can set memory aside for `size` bytes. `rounds` is how often to try. -/
def makeRoom (limit size : Nat) : (rounds : Nat) → m (Option UInt64)
  | 0 => return none
  | rounds + 1 => do
    if let some group ← tryReserve limit size then return some group
    let group ← Steps.ledger fun l => (l.oldest, l)
    let swept ← Steps.parts (Store.sweep group) {} Swept.and
    Steps.ledger fun l =>
      ((), { l with bytes := l.bytes - swept.bytes, oldest := max l.oldest (swept.oldest.getD l.newest) })
    makeRoom limit size rounds

/-- Sets memory aside for `size` bytes. One thread at a time evicts: the others would each evict a group more before they see what the first
one freed. -/
def reserve (limit size : Nat) : m (Option UInt64) := do
  if let some group ← tryReserve limit size then return some group
  Steps.alone do
    -- As many as there are groups, and some for the memory that others take meanwhile.
    let rounds ← Steps.ledger fun l => ((l.newest - l.oldest).toNat + 100, l)
    makeRoom limit size rounds

/-- Stores something, in place of what the key had before. False if it can never fit, or if other calls took the memory every time that this
one had made room. -/
def put (limit : Nat) (key : index_key) (data : ByteArray) : m Bool := do
  let size := memoryOf data
  if size > limit then return false
  let some old ← Steps.part key.digest (Store.renew key { data, group := ← newest }) | do
    Steps.ledger fun l => ((), (Ledger.fill limit size l).2)
    return true
  if old > 0 then Steps.ledger fun l => ((), { l with bytes := l.bytes - old })
  let some group ← reserve limit size | return false
  let old ← Steps.part key.digest (Store.put key { data, group })
  Steps.ledger fun l => ((), (Ledger.fill limit size { l with bytes := l.bytes - old }).2)
  return true

end Storage
