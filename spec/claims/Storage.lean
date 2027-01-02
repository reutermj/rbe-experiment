module

public import CStyle
public import spec.claims.Storage.Threads
public import spec.model.storage.Server

/-! What is proved of what the server keeps in memory, and evicts: blobs and results of actions, which take no more than the server's
`--memory`. `impl.Storage` has them in parts by digest, each with a lock of its own, and a ledger with what all parts share. Its functions
are sequences of steps that each hold one lock: `use` looks something up, `put` stores something, and `newest` begins a call.

`spec.model.storage.Index` is the model: the names and sizes of entries, in groups by when they were last used, of which the oldest goes
first. `spec.requirements.Eviction` has the rules about it. Here is that the storage has the entries of the model, for calls that come one
after another, and so follows these rules; and that memory stays within the limit whatever threads do at the same time.

`spec.claims.Storage.Threads` says what calls and threads can do to the storage.

Not proved:

- That `Locked` in `impl.Cache` takes each step of `Storage` under a lock, as `Storage.Steps` says. It has locks and threads.
  `//impl:cache_test` has eight of them fill a storage.
- Anything about calls that overlap but the limit on memory: which entries go, whether storing succeeds, and what lookups give. Eight
  threads in that test have nothing refused that can fit.
- Memory for anything but what is stored: uploads in progress take up to the size of a blob each, and replies take some. And that an entry
  takes about `Storage.overhead` bytes beside its data: `//impl:overhead_test` measures 180 to 195 for entries of 100 bytes, with pages of
  4096 bytes, where the server counts 256, and fails at 16 more. Larger entries take more than is counted, as the allocator has blocks
  of some sizes only: 657 to 698 for 2100 bytes, 732 to 773 for 2025, which is just above the size of a block, and 2.8 KB for
  100,000. Where the system gives large pages, all of a large block counts: 17 KB for 100,000, on a quiet machine. So the server may
  have more memory than its limit says, by up to about a fifth, just above a block size.

Not covered:

- A limit of 2^64 bytes or more: `--memory` may be any number, but no machine has as much.
- 2^63 calls, each of which may start a group, and data of nearly 2^64 bytes. No server lives to see either.

There is no example here in which something is stored or evicted, as Lean's kernel does not evaluate a hash table. `//impl:cache_test` has
some: it stores three times what fits. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

/-- How the storage is divided: into how many parts, and which one a digest is in. Any way to do so. -/
structure Storage.Division where
  count : Nat
  part_of : Digest → Fin count

abbrev storage_division := Storage.Division

/-- Threads that call the storage and take their steps, in any order. Calls, one after another, each over before the next. -/
abbrev thread_events := List Storage.ThreadEvent
abbrev storage_calls := List Storage.Op

/-- What is stored for a key, or to be stored, and what is found for one, if anything. -/
abbrev stored_data := ByteArray
abbrev found_data := Option ByteArray

/-- The entries of one part, and one entry: the data, and the group that it was last used in. -/
abbrev entries_of_part := Entries
abbrev storage_entry := Entry

/-- The storage between two calls, with its limit in bytes. -/
structure Storage.State where
  division : Storage.Division
  limit : UInt64
  world : Storage.World division.count := {}

abbrev storage_state := Storage.State

namespace Storage

deriving instance DecidableEq for index_entry

/-! ## What the properties ask of the Lean code -/

/-- Whether entries take at most `limit` bytes, after what threads did. -/
def memory_is_within (limit : UInt64) (division : Division) (events : thread_events) : Bool :=
  (Threads.after division.part_of limit.toNat events).world.bytes ≤ limit.toNat

/-- The bytes that are counted for an entry with some data. Whether that is the size of the data and so much more. -/
def is_counted_with (data : stored_data) (more : UInt64) : Bool := memoryOf data == data.size + more.toNat

/-- The storage after some calls, from when it had nothing. After one more, which stores something, or looks something up. -/
def after_calls (division : Division) (limit : UInt64) (calls : storage_calls) : State :=
  { division, limit, world := calls.foldl (Op.run division.part_of limit.toNat) {} }
def stores (s : State) (key : index_key) (data : stored_data) : Bool × World s.division.count :=
  (putP s.division.part_of s.limit.toNat key data).run s.world
def after_storing (s : State) (key : index_key) (data : stored_data) : State := { s with world := (stores s key data).2 }
def says_stored (s : State) (key : index_key) (data : stored_data) : Bool := (stores s key data).1

/-- A lookup, as a call does it: it asks for the newest group, and looks up with that. What it finds, the storage after it, and whether the
group that it gives for the next lookup of the same call is the newest one then. -/
def looks_up (s : State) (key : index_key) : (Option ByteArray × UInt64) × World s.division.count :=
  ((newestP s.division.part_of).bind fun group => useP s.division.part_of s.limit.toNat group key).run s.world
def found_by_lookup (s : State) (key : index_key) : found_data := (looks_up s key).1.1
def after_lookup (s : State) (key : index_key) : State := { s with world := (looks_up s key).2 }
def lookup_gives_newest_group (s : State) (key : index_key) : Bool := (looks_up s key).1.2 == (looks_up s key).2.ledger.newest

/-- The data that the storage has for a key, if any. -/
def has_for (s : State) (key : index_key) : found_data := s.world.data s.division.part_of key
def is_same_data (a b : found_data) : Bool := a == b
def is_data (a : found_data) (data : stored_data) : Bool := a == some data
def is_nothing (a : found_data) : Bool := a.isNone

/-- Whether data can fit under a limit, with what is counted besides it. -/
def can_fit (data : stored_data) (limit : UInt64) : Bool := data.size + ENTRY_OVERHEAD.toNat ≤ limit.toNat

/-- Whether calls are few enough to be numbered, and each of data whose size can be. -/
def can_be_counted (calls : storage_calls) : Bool := 2 * calls.length + 2 < 2 ^ 64 && calls.all Op.small

/-- What the model's index goes through for some calls: what each of them does, and that a group starts where the storage started
one. How many events that are. -/
def events_of (division : Division) (limit : UInt64) (calls : storage_calls) : Array index_event :=
  (eventsOf division.part_of limit.toNat {} calls).toArray
def number_of (events : Array index_event) : UInt64 := events.size.toUInt64

/-- Whether the storage and the index have the same entries: keys, sizes, and groups, in any order. -/
def has_entries_of (s : State) (ix : storage_index) : Bool := (s.world.items.map entryOf).isPerm (ix.entries.toList.take ix.n.toNat)

/-- The entries that storing something for `key` evicted, and the most bytes that one of them took. What it replaced is none of them. -/
def evicted (before after : State) (key : index_key) : List Item :=
  before.world.items.filter fun x => x.1 != key && (has_for after x.1).isNone
def evicts_any (before after : State) (key : index_key) : Bool := !(evicted before after key).isEmpty
def largest_evicted (before after : State) (key : index_key) : Nat :=
  ((evicted before after key).map fun x => memoryOf x.2.data).foldl max 0

/-- Whether more than half the limit would be taken still, together with the largest entry that was evicted. -/
def has_half_with_the_largest_evicted (before after : State) (key : index_key) : Bool :=
  after.world.bytes + largest_evicted before after key + after.limit.toNat / 2 > after.limit.toNat

/-- Whether an entry is among those of a part, and whether looking its key up finds it. Whether there are two at different places with the
same key. -/
def is_listed (entries : entries_of_part) (key : index_key) (e : storage_entry) : Bool :=
  entries.toList.any fun x => x.1 == key && x.2.data == e.data && x.2.group == e.group
def is_found (entries : entries_of_part) (key : index_key) (e : storage_entry) : Bool :=
  entries[key]?.any fun x => x.data == e.data && x.group == e.group
def have_same_key (entries : entries_of_part) (i j : Nat) : Bool := match entries.toList[i]?, entries.toList[j]? with
  | some a, some b => a.1 == b.1
  | _, _ => false

end Storage

open Storage

/-- A place in a list, counted from 0. -/
abbrev entry_place := Nat

/-! ## Memory -/

-- Whatever calls any number of threads make, and in whichever order they take their steps: what is stored never takes more memory than the
-- limit.
--
-- Why: whoever starts the server says how much memory it may take.
bool prop_memory_stays_within_the_limit_whatever_threads_do(storage_division division, uint64_t limit, thread_events events) {
  return memory_is_within(limit, division, events);
}

-- What is counted for an entry is the size of its data and as much besides as in the model.
--
-- Why: what is counted is what the limit is about.
bool prop_an_entry_counts_as_much_as_in_the_model(stored_data data) {
  return is_counted_with(data, ENTRY_OVERHEAD);
}

/-! ## The same entries as the model -/

-- After any calls, one after another, the storage has the entries of the model's index, and no others.
--
-- Why: so what `spec.requirements.Eviction` says of which entries are there, and of what one more call does to them, holds for the storage.
-- When a group starts is open there, and here it is when the storage starts one, be it before or after a call uses its entry.
bool prop_the_storage_has_the_entries_of_the_models(storage_division division, uint64_t limit, storage_calls calls) {
  if (!can_be_counted(calls)) return true;
  storage_index ix = index_new(limit);
  index_run<&ix>(events_of(division, limit, calls), number_of(events_of(division, limit, calls)));
  return has_entries_of(after_calls(division, limit, calls), ix);
}

-- And there is data for a key if the model has an entry for it, and not otherwise.
--
-- Why: an entry in a part where nobody looks for it takes memory for nothing.
bool prop_there_is_data_for_a_key_if_the_model_has_it(storage_division division, uint64_t limit, storage_calls calls, index_key key) {
  if (!can_be_counted(calls)) return true;
  storage_index ix = index_new(limit);
  index_run<&ix>(events_of(division, limit, calls), number_of(events_of(division, limit, calls)));
  return is_nothing(has_for(after_calls(division, limit, calls), key)) == !index_has(ix, key);
}

-- If storing something evicts anything, then what is stored afterwards takes more than half the limit together with the largest entry that
-- was evicted. So if that is small, more than half the limit is stored still.
--
-- Why: our choice. What is evicted has to be made or uploaded again. An entry may be as large as the limit, and goes with its group, so its
-- size has to count.
--
-- Not covered: how much less than half goes at a time, which is tuning. And an entry larger than half the limit: if one goes, this says
-- nothing.
bool prop_eviction_leaves_half_but_for_one_entry(
    storage_division division, uint64_t limit, storage_calls calls, index_key key, stored_data data) {
  if (!can_be_counted(calls) || !can_fit(data, limit)) return true;
  storage_state before = after_calls(division, limit, calls);
  storage_state after = after_storing(before, key, data);
  return !evicts_any(before, after, key) || has_half_with_the_largest_evicted(before, after, key);
}

/-! ## Looking up -/

-- After any calls, one after another, looking up a key finds the data that is stored for it, or nothing if there is none.
--
-- Why: this is what `Read` and `GetActionResult` answer with.
bool prop_a_lookup_finds_what_is_stored(storage_division division, uint64_t limit, storage_calls calls, index_key key) {
  if (!can_be_counted(calls)) return true;
  storage_state s = after_calls(division, limit, calls);
  return is_same_data(found_by_lookup(s, key), has_for(s, key));
}

-- And it changes the data of no key, such as `other`.
--
-- Why: a lookup makes its entry a newer one, and so may take it out and put it back. Nothing may be lost by that.
bool prop_a_lookup_changes_no_data(storage_division division, uint64_t limit, storage_calls calls, index_key key, index_key other) {
  if (!can_be_counted(calls)) return true;
  storage_state s = after_calls(division, limit, calls);
  return is_same_data(has_for(after_lookup(s, key), other), has_for(s, other));
}

-- And it gives the newest group.
--
-- Why: a call with many lookups asks for that once, and goes on with what each lookup gives. With an older group, what it uses would be
-- evicted too early.
bool prop_a_lookup_gives_the_newest_group(storage_division division, uint64_t limit, storage_calls calls, index_key key) {
  return !can_be_counted(calls) || lookup_gives_newest_group(after_calls(division, limit, calls), key);
}

/-! ## Storing -/

-- After any calls, one after another, storing something that can fit succeeds.
--
-- Why: our choice, as in `spec.requirements.Eviction`. Nothing is refused for lack of space, as others are evicted for it.
bool prop_what_can_fit_is_not_refused(storage_division division, uint64_t limit, storage_calls calls, index_key key, stored_data data) {
  return !can_be_counted(calls) || !can_fit(data, limit) || says_stored(after_calls(division, limit, calls), key, data);
}

-- And it is there afterwards.
--
-- Why: a client that was told `OK` counts on it.
bool prop_what_can_fit_is_there_once_stored(
    storage_division division, uint64_t limit, storage_calls calls, index_key key, stored_data data) {
  if (!can_be_counted(calls) || !can_fit(data, limit)) return true;
  return is_data(has_for(after_storing(after_calls(division, limit, calls), key, data), key), data);
}

-- What is stored for any other key, such as `other`, stays the same then, or is evicted.
--
-- Why: nobody may get the bytes of one blob for another.
bool prop_storing_leaves_or_evicts_others(
    storage_division division, uint64_t limit, storage_calls calls, index_key key, stored_data data, index_key other) {
  if (!can_be_counted(calls) || !can_fit(data, limit) || index_key_equal(key, other)) return true;
  storage_state s = after_calls(division, limit, calls);
  found_data now = has_for(after_storing(s, key, data), other);
  return is_nothing(now) || is_same_data(now, has_for(s, other));
}

-- What can never fit is refused.
--
-- Why: the client is told `RESOURCE_EXHAUSTED`. If it were told `OK`, it would count on something that is not there.
bool prop_what_cannot_fit_is_refused(storage_division division, uint64_t limit, storage_calls calls, index_key key, stored_data data) {
  return can_fit(data, limit) || !says_stored(after_calls(division, limit, calls), key, data);
}

-- And it changes the data of no key, such as `other`. That may be `key` itself.
--
-- Why: nothing has to make way for what does not come.
bool prop_what_cannot_fit_changes_no_data(
    storage_division division, uint64_t limit, storage_calls calls, index_key key, stored_data data, index_key other) {
  if (can_fit(data, limit)) return true;
  storage_state s = after_calls(division, limit, calls);
  return is_same_data(has_for(after_storing(s, key, data), other), has_for(s, other));
}

/-! ## The list of entries

What memory is counted of, and what is compared with the model, is a list of the entries of each part: `Entries.toList`, with the keys of
the model. The table has keys of its own inside, so that list is made from it. -/

-- The list has an entry for a key if looking the key up in the table finds that entry, and not otherwise.
--
-- Why: an entry that the list leaves out would take memory that is not counted here.
bool prop_the_list_has_the_entries_that_are_found(entries_of_part entries, index_key key, storage_entry e) {
  return is_listed(entries, key, e) == is_found(entries, key, e);
}

-- No key is in the list twice. `i` and `j` are any two places.
--
-- Why: an entry that is there twice would count twice.
bool prop_the_list_has_each_key_once(entries_of_part entries, entry_place i, entry_place j) {
  return i == j || !have_same_key(entries, i, j);
}
