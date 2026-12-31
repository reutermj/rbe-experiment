module

public import asm.Sha256.Proofs
public import impl.ActionCache.Proofs
public import impl.Placement.Model.Proofs
public import impl.Schedule.Proofs
public import impl.Shards.Proofs
public import impl.Shared.Proofs
public import impl.Storage.Groups.Proofs
public import impl.Store.Proofs

/-! What is proved of the server's code, and so what there is to review of it: the statements here,
and not their proofs, which are elsewhere. For each, ask whether it says what we want of the code
that runs, and whether what it assumes, before the `:`, is true whenever the server calls that code.

What is not proved:

- How the parts are put together. `impl.Cache` calls these functions, decodes requests, encodes
  replies and cuts blobs into the pieces that `Read` sends. That its `Locked` takes each step of
  `Storage` under a lock, as `Storage.Steps` says, is one such thing.
- That what the storage has is some `cas` of the model's. The theorems about the CAS take one, and
  compare one call at a time. When calls overlap there may be none: `FindMissingBlobs` looks digests
  up one by one while others store and evict.
- Anything about calls that overlap but the limit on memory: which entries go, whether storing
  succeeds, and what lookups give.
- Memory for anything but what is stored: uploads in progress take up to the size of a blob each,
  and replies take some. And that an entry takes `Storage.overhead` bytes beside its data, which was
  measured.
- That `asm/sha256.c` does what `asm.Sha256.Call` says.
- That what `server.Uses` says holds of the calls here. They do not use quite what those of
  `model.storage.Server` do:
  - A group may start in the middle of a call here, as `FindMissingBlobs` and `GetActionResult` look
    up one blob after another, and then part of what the call uses goes before the rest. In the
    model, groups start between calls. `server.Uses` allows both. With that the order matters:
    `GetActionResult` looks up files, stdout, stderr, and then each tree with its files, and the
    model uses stdout, stderr, files, all trees, and then their files.
  - `GetActionResult` is proved to look up all that a result refers to, and a lookup is a use. But
    it looks up a result that turns out to miss a blob too, and what comes before that one. The
    model uses nothing then. `server.Uses` allows both.
  - A `Write` that fails looks up the blob that it names, and the model uses nothing then.
    `server.Uses` allows both.
- That the messages mean what we decode them to: which blobs an `ActionResult` and a `Tree` refer
  to, for one. HTTP/2, gRPC and the messages have tests alone.
- Running actions, all of it: `impl.Execution` is tested, and follows the model's `Execute` by
  hand. Nor is it proved that a command is kept to its own directory, as it is not: there is no
  sandbox.
- That `files.c` and `socket.c` do what `impl.Files` and `impl.Socket` say.
- That finding devices for an action leaves whole groups whole where it could, and that it is
  fast. That has a test. -/

public section

namespace Claims

/-! ## SHA-256 -/

/-- The server's SHA-256 is the spec's, for every blob whose size is that of its data. -/
theorem hash_is_sha256 (b : blob) (hb : b.size.toNat = b.data.size) :
    Sha256.hash b.data = sha256 b :=
  Sha256.hash_eq b hb

/-- The assembly does what `Sha256.blocks` does, as far as `asm.X86` describes the processor. Called
with the state at `rdi`, at `rsi` the blocks of `data` from byte `i` on, and in `rdx` how many, `n`,
it ends, leaves the new state at `rdi`, and changes no other memory. The checks of `state`, `n` and
`data` are in `asm/sha256.c`. -/
theorem assembly_computes_blocks (m : X86.Machine) (state data : ByteArray) (i n : USize)
    (hstate : Sha256.Asm.At m.mem (m.gpr .rdi) state 0 32)
    (hdata : Sha256.Asm.At m.mem (m.gpr .rsi) data i.toNat (64 * n.toNat))
    (hn : m.gpr .rdx = n.toUInt64)
    (hs : state.size = 32) (h0 : n ≠ 0) (hi : i.toNat + 64 * n.toNat ≤ data.size) :
    ∃ m', Sha256.Asm.program.exec n.toNat m = some m' ∧
      Sha256.Asm.At m'.mem (m.gpr .rdi) (Sha256.Asm.blocksBytes state data i n) 0 32 ∧
      ∀ p, 32 ≤ p - m.gpr .rdi → m'.mem p = m.mem p :=
  Sha256.Asm.program_correct m state data i n hstate hdata hn hs h0 hi

/-! ## Answers of the CAS

`cas` is the model's store. The server looks blobs up in its storage, and these say that its answer
is the model's if what it found is what `cas` has. -/

/-- `FindMissingBlobs`: the model lists the digests that the server does, in the same order. `has`
is what the server looks up. -/
theorem FindMissingBlobs_is_the_models (cas : blob_map) (has : Digest → Bool)
    (hhas : ∀ d, has d = cas_has cas d) (ds : Array Digest) (hn : ds.size < 2 ^ 32) :
    let r := FindMissingBlobs cas { blob_digests := ds, n_blob_digests := ds.size.toUInt32 }
    r.missing_blob_digests.toList.take r.n_missing_blob_digests.toNat =
      (ds.filter (!has ·)).toList := by
  obtain ⟨-, h1, h2⟩ := Store.FindMissingBlobs_lists cas has hhas ds hn
  intro r
  rw [show r.n_missing_blob_digests.toNat = _ from h1]; exact h2

/-- `Read`: the same status, and the same bytes on success. `b` is the blob that the server found.
-/
theorem Read_is_the_models (cas : blob_map) (q : ReadRequest) (out : ReadResponse)
    (b : Option ByteArray)
    (hb : (if q.resource = digest_of empty_blob then some empty_blob else cas.find q.resource) =
      b.map toBlob)
    (hsize : ∀ data, b = some data → data.size < 2 ^ 63) :
    Read cas q out = ((Store.readFrom b q).1,
      if (Store.readFrom b q).1 = RPC_OK then { data := toBlob (Store.readFrom b q).2 } else out) :=
  Store.readFrom_eq cas q out b hb hsize

/-- A message as the model has it: the server decodes it apart from its data, which stays where it
is. -/
def message (r : WriteRequest × Bytes) : WriteRequest := { r.1 with data := toBlob r.2.toByteArray }

/-- `Write`: the same status, the same size committed, and the same blob to store, if any. `rs` are
all messages of the upload, which the server takes in one by one. The model counts bytes in 64 bits
and messages in 32, so there may be no more than that. The model then has room for the blob; the
server may not, and answers `RESOURCE_EXHAUSTED`. -/
theorem Write_is_the_models (cas : blob_map) (rs : Array (WriteRequest × Bytes))
    (out : WriteResponse) (hn : rs.size < 2 ^ 32)
    (hs : (rs.toList.map fun r => r.2.toByteArray.size).sum < 2 ^ 63) :
    let u := (rs.foldl (fun u r => u.add r.1 r.2) ({} : Store.Upload)).done
    let r := Store.verdict (cas_has cas u.resource) u
    Write cas (rs.map message) rs.size.toUInt32 out =
      (r.1, match r.2 with
        | none => cas
        | some data => blob_map_put cas u.resource (toBlob data),
      if r.1 = RPC_OK then out.modify_committed_size fun _ => u.resource.size_bytes else out) := by
  have h := Store.verdict_eq cas (rs.map message) out
    (fun r hr => by obtain ⟨x, -, rfl⟩ := Array.mem_map.mp hr; rfl) (by simpa using hn)
    (Store.bytesAfter_size (rs.map message) ▸ by
      simpa [Function.comp_def, message, toBlob] using hs)
  rw [Array.foldl_map, Array.size_map] at h
  simp only [Store.Upload.add_eq]
  exact h

/-- What `Write` stores is no larger than the limit that `GetCapabilities` gives, which `Read`
relies on: blobs come into the storage in no other way. `is` says whether the blob is there already.
-/
theorem stored_blobs_are_not_too_large (is : Bool) (rs : Array (WriteRequest × Bytes))
    (data : ByteArray)
    (h : (Store.verdict is (rs.foldl (fun u r => u.add r.1 r.2) ({} : Store.Upload)).done).2 =
      some data) :
    data.size ≤ MAX_CAS_BLOB_SIZE_BYTES.toUInt64.toNat := by
  refine Store.verdict_size is (rs.map message) data ?_
  rw [Array.foldl_map]
  simp only [Store.Upload.add_eq] at h
  exact h

/-! ## Answers of the action cache

Its results are stored encoded, as they came. `ActionCache.toModel` is what one is in the model, as
far as the server decodes it. -/

/-- `GetActionResult`: the same status, and the same result on success. If there is one, all blobs
that it refers to were looked up, which uses them. `found` is what the server has for the action,
encoded, and `r.2` what it looked up. `blob?` is what the storage has, which does not change
meanwhile here: in the server, a blob can go after it was looked up. `hcas` also assumes that a
tree refers to what we decode, as `tree_of` leaves that open. `hasAll` is any way to look up
several blobs: the next theorem is about the server's own storage, and
`asking_shards_is_asking_one` about shards. -/
theorem GetActionResult_is_the_models (ac : action_map) (cas : blob_map)
    (q : GetActionResultRequest) (out : ActionResult) (found : Option ByteArray)
    (blob? : Digest → Option ByteArray) (hcas : ActionCache.Ties cas blob?)
    (hasAll : Array Digest → StateM (List Digest) Bool) (hall : ActionCache.AsksAll blob? hasAll)
    (hac : ac.find q.action_digest = found.bind ActionCache.toModel)
    (hn : ∀ data r, found = some data → Messages.actionResultBlobs data = some r →
      r.files.size < 2 ^ 32 ∧ r.trees.size < 2 ^ 32) :
    let r := (ActionCache.get (ActionCache.recorded blob?) hasAll (ActionCache.find found)).run []
    ∃ result, GetActionResult ac cas q out = (r.1.1, result) ∧
      if r.1.1 = RPC_OK then
        ActionCache.toModel r.1.2 = some result ∧
          ∀ d, result_refers_to cas result d = true → d ∈ r.2
      else result = out :=
  ActionCache.get_is_the_models hcas hall ac q out found hac hn

/-- Looking them up one by one is such a way. -/
theorem one_by_one_asks_all (blob? : Digest → Option ByteArray) :
    ActionCache.AsksAll blob? (ActionCache.oneByOne blob?) :=
  ActionCache.oneByOne_asks

/-- `UpdateActionResult`: the server refuses what does not decode, which the model cannot have, and
stores nothing then. Else it stores what it was sent, once and as it is, and answers as the model
does, or `RESOURCE_EXHAUSTED` if `put` finds no room. The list is what it gave to `put`.

On success the server sends `data` back, which is the result that the model returns. The model then
has it for `d`, as `hac` of `GetActionResult_is_the_models` asks, and for all others what it had. -/
theorem UpdateActionResult_is_the_models (ac : action_map) (d : Digest) (data : ByteArray)
    (out : ActionResult) (put : ByteArray → Bool) :
    (ActionCache.update (ActionCache.recordedPut put) data).run [] =
      (match ActionCache.toModel data with
      | none => (RPC_INVALID_ARGUMENT, [])
      | some result =>
        if put data then
          ((UpdateActionResult ac { action_digest := d, action_result := result } out).1, [data])
        else (RPC_RESOURCE_EXHAUSTED, [data])) ∧
    ∀ result, ActionCache.toModel data = some result →
      let r := UpdateActionResult ac { action_digest := d, action_result := result } out
      r.2.2 = result ∧ r.2.1.find d = (some data).bind ActionCache.toModel ∧
        ∀ other, other ≠ d → r.2.1.find other = ac.find other := by
  constructor
  · rw [ActionCache.update_eq]
    cases ActionCache.toModel data <;> cases put data <;> simp [UpdateActionResult_eq]
  · intro result h
    simp +contextual [UpdateActionResult_eq, action_map_put, h]

/-! ## Shards

With `--shards`, the storage is spread over several hosts, each with a storage as below. Not proved:
the messages between them (`impl.Frames`, `impl.Shards.find` and `impl.ShardServer`), and what
clients see while a shard cannot be reached, which is `UNAVAILABLE`. -/

/-- Asking each of `n` shards for the blobs that are in it, and putting together what they answer,
gives for each digest what `has` says, in order. `has` is whether a digest's own shard has it, and
so the answer is that of one store with all that the shards have. -/
theorem asking_shards_is_asking_one (n : Nat) (hn : 0 < n) (digests : List Digest)
    (has : Digest → Bool) :
    Shards.merge n digests
        ((Array.range n).map fun shard => (Shards.split n digests shard).map has) =
      digests.map has :=
  Shards.merge_split n hn digests has

/-- For as many shards as `model.cluster.Cas` has, a digest is in the same one. -/
theorem shards_are_the_models (d : Digest) :
    Shards.shardOf NUM_SHARDS.toNat d = (shard_of d).toNat :=
  Shards.shardOf_eq d

/-! ## Memory and eviction

`limit` is the server's `--memory`, in bytes. `place` says which part of the storage a digest is in,
and may be anything. The words these are written in are in `impl.Storage.Threads`. -/

/-- What an entry takes besides its data is the same number in the model. -/
theorem overhead_is_the_models : Storage.overhead = ENTRY_OVERHEAD.toNat := rfl

/-- Whatever calls any number of threads make, and in whichever order they take their steps: what is
stored never takes more memory than the limit. -/
theorem memory_stays_within_the_limit {n : Nat} {place : Digest → Fin n} {limit : Nat}
    {w : Storage.World n} {ts : Storage.Threads n} (h : Storage.Reachable place limit w ts) :
    w.bytes ≤ limit :=
  Storage.memory_within_the_limit h

/-- For calls that come one after another, there is one history of the model's index, with groups
started in between, that the storage follows: after the first `k` calls, for every `k`, it has just
the entries that the index has `upTo k` events into that history. So what `server.Eviction` says of
which entries are there, and of what one more call does to them, holds for it. -/
theorem eviction_is_the_models {n : Nat} (place : Digest → Fin n) (limit : UInt64)
    (ops : List Storage.Op) (hs : ∀ op ∈ ops, op.small) (hlen : 2 * ops.length + 2 < 2 ^ 64) :
    ∃ (events : Array index_event) (upTo : Nat → Nat), ∀ k ≤ ops.length,
      upTo k ≤ 2 * ops.length ∧
      (events.toList.take (upTo k)).filter (fun e => e.kind != INDEX_START_GROUP) =
        (ops.take k).map Storage.Op.event ∧
      let w := (ops.take k).foldl (Storage.Op.run place limit.toNat) {}
      let ix := (index_run (index_new limit) events (upTo k).toUInt64).2
      (w.items.map Storage.entryOf).Perm (ix.entries.toList.take ix.n.toNat) := by
  obtain ⟨events, upTo, -, h1, h2⟩ := Storage.runs_throughout place limit ops hs hlen
  refine ⟨events, upTo, fun k hk => ?_⟩
  obtain ⟨h3, h4, h5⟩ := h2 k hk
  rw [Storage.run_upTo _ _ (by omega)]
  exact ⟨by omega, h4, h5.items⟩

/-- How much stays, after any calls, one after another. If storing something evicts anything, then
one of the entries that it evicts, `d`, is such that more is stored afterwards than the limit
without a sixteenth of it and without `d`. So a full server stays full but for that. An entry may be
as large as the limit, so its size has to be in the bound: what fills a group may be of any size,
and a group goes as a whole. -/
theorem eviction_leaves_most {n : Nat} (place : Digest → Fin n) (limit : UInt64)
    (ops : List Storage.Op) (hs : ∀ op ∈ ops, op.small) (hlen : 2 * ops.length + 2 < 2 ^ 64)
    (key : index_key) (data : ByteArray) (hfit : Storage.memoryOf data ≤ limit.toNat) :
    let w := ops.foldl (Storage.Op.run place limit.toNat) {}
    let r := (Storage.putP place limit.toNat key data).run w
    (∃ other, other ≠ key ∧ w.data place other ≠ none ∧ r.2.data place other = none) →
    ∃ other d, other ≠ key ∧ w.data place other = some d ∧ r.2.data place other = none ∧
      limit.toNat < r.2.bytes + limit.toNat / 16 + Storage.memoryOf d := by
  obtain ⟨hh, hl, hw, -⟩ := Storage.ready place limit ops hs hlen
  exact Storage.put_leaves hfit hh hl hw (Storage.even_after place limit ops hs hlen)

/-- After any calls, one after another: looking up a key gives the data that is stored for it, if
any, and changes no data. -/
theorem lookups_give_what_is_stored {n : Nat} (place : Digest → Fin n) (limit : UInt64)
    (ops : List Storage.Op) (hs : ∀ op ∈ ops, op.small) (hlen : 2 * ops.length + 2 < 2 ^ 64)
    (key other : index_key) :
    let w := ops.foldl (Storage.Op.run place limit.toNat) {}
    let r := (Storage.useP place limit.toNat w.ledger.newest key).run w
    r.1.1 = w.data place key ∧ r.2.data place other = w.data place other := by
  obtain ⟨_, h⟩ := Storage.runs_the_model place limit ops hs hlen
  exact Storage.use_data _ key other _ h.home h.ledger

/-- After any calls, one after another: storing something that can fit succeeds, and it is there
afterwards. What is stored for any other key stays the same, or is evicted. -/
theorem what_is_stored_is_there {n : Nat} (place : Digest → Fin n) (limit : UInt64)
    (ops : List Storage.Op) (hs : ∀ op ∈ ops, op.small) (hlen : 2 * ops.length + 2 < 2 ^ 64)
    (key other : index_key) (data : ByteArray) (hfit : Storage.memoryOf data ≤ limit.toNat) :
    let w := ops.foldl (Storage.Op.run place limit.toNat) {}
    let r := (Storage.putP place limit.toNat key data).run w
    r.1 = true ∧ r.2.data place key = some data ∧
      (other ≠ key → r.2.data place other = w.data place other ∨ r.2.data place other = none) := by
  obtain ⟨_, h⟩ := Storage.runs_the_model place limit ops hs hlen
  exact ⟨(Storage.put_run _ key data hfit _ h.home h.ledger h.within).ok,
    Storage.put_data _ key other data hfit _ h.home h.ledger h.within⟩

/-! ## Input files that are kept

`impl.Shared` keeps input files for the next actions. `after ops` is what it knows after any
changes, each made under a lock. Not proved: that the files are as it knows them, for which it looks
at their size, time and permissions, and that it removes those that it is told to. -/

/-- All sizes together are never above `maxBytes`, nor are there more files than `maxFiles`. Files
that have to be removed take their space until they are, and those that an action has a link to
until that is done. -/
theorem kept_inputs_stay_within_the_limits (ops : List Shared.Op) :
    let s := Shared.after ops
    s.young.total + s.old.total ≤ Shared.maxBytes ∧
      s.young.files.size + s.old.files.size ≤ Shared.maxFiles :=
  Shared.within_the_limits ops

/-- No file is left behind: what was kept or is to be added is kept after a change, or among those
to be removed, which `run` gives. -/
theorem kept_inputs_are_not_lost (ops : List Shared.Op) (op : Shared.Op) (k : Shared.Kept)
    (h : op = .add k ∨ (Shared.after ops).Keeps k) :
    (op.run (Shared.after ops)).2.Keeps k ∨ k ∈ (op.run (Shared.after ops)).1 :=
  Shared.loses_none _ op k h

/-- A file that is given out is one that was kept for this digest, and may be executed if asked
for. -/
theorem kept_inputs_are_what_was_asked_for (ops : List Shared.Op) (digest : Digest)
    (executable : Bool) (k : Shared.Kept)
    (h : ((Shared.after ops).use digest executable).1.1 = some k) :
    k.digest = digest ∧ k.executable = executable :=
  Shared.use_gives h

/-! ## Devices for an action

`server.Placement` says which devices do for a request, on a worker of some shape of which some
are free. -/

/-- What the server gives an action does, and says so for each device. -/
theorem place_gives_what_does (shape : worker_shape) (free : Array Bool) (request : device_request)
    (given : Array UInt32) (h : Placement.place shape free request = some given) :
    placement_ok shape free request given = true ∧ given.size = shape.n_devices.toNat :=
  ⟨Placement.place_gives shape free request given h, Placement.place_size h⟩

/-- For a valid request it gives none only if there are none that do: such an action never waits
while it would fit. With all devices `free`, that is an action that can never run on this worker.
If a request is not valid, `none` says nothing: it may ask for more parts than we look for. -/
theorem place_finds_what_does (shape : worker_shape) (free : Array Bool) (request : device_request)
    (hs : shape_valid shape = true) (hr : request_valid request = true)
    (h : Placement.place shape free request = none) (given : Array UInt32) :
    placement_ok shape free request given = false :=
  Placement.place_none hs hr h given

/-- A worker with four GPUs, of kind 7: a quad, of type 1, of two pairs, of type 2. -/
def fourGpus : worker_shape :=
  { n_groups := 4, types := #[WHOLE_WORKER, 1, 2, 2], parents := #[0, 0, 1, 1]
    n_devices := 4, kinds := #[7, 7, 7, 7], homes := #[2, 2, 3, 3] }

/-- `count` GPUs that are in one group of a type. -/
def gpusIn (type count : UInt32) : request_part :=
  { type, n_demands := 1
    demands := #[((default : device_demand).modify_kind fun _ => 7).modify_count fun _ => count] }

/-- Two pairs in a quad may be the first two GPUs and the last two, and not every other one. A pair
and two single ones fit beside each other, but not in one pair. With one GPU of each pair taken, two
single ones fit, and a pair does not, though as many are free. A taken GPU does not do, nor one too
few or too many. -/
theorem examples_of_devices :
    let twoPairs : device_request :=
      { within := 1, n_parts := 2, parts := #[gpusIn 2 2, gpusIn 2 2] }
    let mixed (within : UInt32) : device_request :=
      { within, n_parts := 3, parts := #[gpusIn 2 2, gpusIn WHOLE_WORKER 1, gpusIn WHOLE_WORKER 1] }
    let singles : device_request :=
      { within := WHOLE_WORKER, n_parts := 2
        parts := #[gpusIn WHOLE_WORKER 1, gpusIn WHOLE_WORKER 1] }
    let pair : device_request := { within := WHOLE_WORKER, n_parts := 1, parts := #[gpusIn 2 2] }
    let ok (free : Array Bool) (request : device_request) (given : Array UInt32) :=
      placement_ok fourGpus free request given
    let all := #[true, true, true, true]
    let halves := #[true, false, true, false]
    shape_valid fourGpus = true ∧ request_valid twoPairs = true ∧ request_valid (mixed 2) = true ∧
    ok all twoPairs #[1, 1, 2, 2] = true ∧ ok all twoPairs #[1, 2, 1, 2] = false ∧
    ok all (mixed WHOLE_WORKER) #[2, 3, 1, 1] = true ∧ ok all (mixed 2) #[2, 3, 1, 1] = false ∧
    ok halves singles #[1, 0, 2, 0] = true ∧ ok halves singles #[1, 2, 0, 0] = false ∧
    ok halves pair #[1, 0, 1, 0] = false ∧ ok all pair #[1, 0, 0, 0] = false ∧
    ok all pair #[1, 1, 1, 0] = false := by
  c_eval

/-- Two cores, of kind 3, and two GPUs, of kind 7. A core and a GPU are not two cores, and not a
core alone. What a part asks for of one kind adds up: 1 and 1 are 2. It may ask for 0 of a kind,
but not for nothing. -/
theorem examples_of_kinds :
    let demand (kind count : UInt32) :=
      ((default : device_demand).modify_kind fun _ => kind).modify_count fun _ => count
    let worker : worker_shape :=
      { n_groups := 1, types := #[WHOLE_WORKER], parents := #[0]
        n_devices := 4, kinds := #[3, 3, 7, 7], homes := #[0, 0, 0, 0] }
    let asks (demands : Array device_demand) : device_request :=
      { within := WHOLE_WORKER, n_parts := 1
        parts := #[{ type := WHOLE_WORKER, n_demands := demands.size.toUInt32, demands }] }
    let ok (request : device_request) (given : Array UInt32) :=
      placement_ok worker #[true, true, true, true] request given
    let both := asks #[demand 3 1, demand 7 1]
    let twice := asks #[demand 7 1, demand 7 1]
    ok both #[1, 0, 1, 0] = true ∧ ok both #[1, 1, 0, 0] = false ∧ ok both #[1, 0, 0, 0] = false ∧
    ok twice #[0, 0, 1, 1] = true ∧ ok twice #[0, 0, 1, 0] = false ∧
    ok twice #[1, 0, 1, 1] = false ∧
    request_valid both = true ∧ request_valid (asks #[demand 7 0, demand 3 1]) = true ∧
    request_valid (asks #[demand 7 0]) = false ∧ request_valid (asks #[]) = false := by
  c_eval

/-! ## Which action runs next

The queue of one platform. `after events` is what came of any events, one after the other: actions
that arrive or leave, workers that join or are lost, and `start`, which has all actions start that
can. The server calls the same functions with a lock held, and `start` after each of the others.
Actions have numbers, in the order they came.

Not proved: `impl.Pool`, which gives the actions to threads, and tells the queue when one is done.
-/

open Schedule

/-- What starts came with that request, and gets devices of its worker that do for it. -/
theorem starts_get_what_they_asked_for (events : List Event) : ∀ s ∈ (after events).starts,
    (s.action, s.request) ∈ (after events).arrived ∧
    placement_ok s.worker.shape (allFree s.worker.shape) s.request s.gets = true :=
  starts_do events

/-- What waits came with that request, has not left, and has not started: so nothing holds up others
that nobody wants any more. -/
theorem only_what_is_wanted_waits (events : List Event) (action : Nat) (request : device_request)
    (h : (after events).waits action request) : (action, request) ∈ (after events).arrived ∧
    action ∉ (after events).left ∧ ∀ s ∈ (after events).starts, s.action ≠ action :=
  what_waits events h

/-- What starts next waited until then, and so has not left. Its worker is there. -/
theorem only_what_waits_starts (events : List Event) : ∀ s ∈ (after events).queue.start.2,
    (∃ request, (after events).waits s.action request) ∧ s.action ∉ (after events).left ∧
    (s.worker.id, s.worker.shape) ∈ (after events).joined ∧ s.worker.id ∉ (after events).lost := by
  intro s hs
  obtain ⟨⟨request, h⟩, h1⟩ := starts_are_there events s hs
  exact ⟨⟨request, h⟩, left_do_not_wait events h, h1⟩

/-- The workers are those that joined, with the devices they had then, but for those that were
lost. -/
theorem workers_are_those_that_joined (events : List Event) :
    (after events).queue.workers.map (fun w => (w.id, w.shape)) =
      (after events).joined.filter fun p => !(after events).lost.contains p.1 :=
  (after_tied events).here

/-- No action starts twice, and no two have one number. -/
theorem nothing_starts_twice (events : List Event) :
    (after events).starts.Pairwise (·.action ≠ ·.action) ∧
    (after events).arrived.Pairwise (·.1 ≠ ·.1) :=
  ⟨starts_once events, numbers_differ events⟩

/-- No device is for two actions that run on one worker, whatever came before. -/
theorem no_device_is_given_twice (events : List Event) (r s : Start)
    (hr : r ∈ (after events).running) (hs : s ∈ (after events).running)
    (hw : r.worker.id = s.worker.id) (d : Nat) (hd : d < r.worker.shape.n_devices.toNat)
    (h1 : r.gets[d]! ≠ 0) (h2 : s.gets[d]! ≠ 0) : r.action = s.action :=
  no_device_twice events hr hs hw hd h1 h2

/-- Whatever arrived waits, or has started, or was said to have left. -/
theorem no_action_is_forgotten (events : List Event) : ∀ p ∈ (after events).arrived,
    (after events).waits p.1 p.2 ∨ (∃ s ∈ (after events).starts, s.action = p.1) ∨
      p.1 ∈ (after events).left :=
  nothing_forgotten events

/-- An action waits, though there are devices that do for it on a worker, only if the worker is
kept for an older one. That one waits too, could run there if the worker had nothing else to do,
and was overtaken as often as is allowed. -/
theorem nothing_waits_without_a_reason (events : List Event) (action : Nat) (request : device_request)
    (h : (after (events ++ [.start])).waits action request)
    (w : Worker) (hw : w ∈ (after (events ++ [.start])).queue.workers)
    (hr : request_valid request = true) (hs : shape_valid w.shape = true)
    (gets : Array UInt32) (ok : placement_ok w.shape w.free request gets = true) :
    ∃ older asks, older < action ∧ (after (events ++ [.start])).waits older asks ∧
      couldRun w.shape asks = true ∧
      (after (events ++ [.start])).starts.countP
        (fun s => older < s.action && couldRun s.worker.shape asks) = MAX_OVERTAKEN := by
  obtain ⟨_, hp⟩ := Option.isSome_iff_exists.mp ((Placement.place_spec hs hr).2 ⟨gets, ok⟩)
  exact waits_for_a_reason events h hw hp

/-- What a start says of its worker is so: a device was free then if nothing had it that ran
already, or started earlier in the same round. What started last is first in the list. -/
theorem starts_say_what_was_free (events : List Event) (s : Start) (later earlier : List Start)
    (hs : (after events).queue.start.2 = later ++ s :: earlier)
    (d : Nat) (hd : d < s.worker.shape.n_devices.toNat) :
    s.worker.free[d]! = true ↔ ¬∃ r ∈ earlier ++ (after events).running,
      r.worker.id = s.worker.id ∧ r.gets[d]! ≠ 0 :=
  starts_know_what_is_free events hs hd

/-- The oldest goes first. If an action still waits once a younger one started, then what was free
on that worker did not do for it, or the worker is kept for one that is older still, as above. -/
theorem the_oldest_goes_first (events : List Event) (s : Start)
    (hs : s ∈ (after events).queue.start.2) (action : Nat) (request : device_request)
    (older : action < s.action) (h : (after (events ++ [.start])).waits action request)
    (hr : request_valid request = true) (hw : shape_valid s.worker.shape = true) :
    (∀ gets : Array UInt32, placement_ok s.worker.shape s.worker.free request gets = false) ∨
    ∃ oldest asks, oldest < action ∧ (after (events ++ [.start])).waits oldest asks ∧
      couldRun s.worker.shape asks = true ∧
      (after (events ++ [.start])).starts.countP
        (fun s => oldest < s.action && couldRun s.worker.shape asks) = MAX_OVERTAKEN :=
  (oldest_first events hs older h).imp_left (Placement.place_none hw hr)

/-- While an action waits, at most `MAX_OVERTAKEN` younger ones start on workers that could run it.
-/
theorem nothing_is_overtaken_for_ever (events : List Event) (action : Nat) (request : device_request)
    (h : (after events).waits action request) :
    (after events).starts.countP
      (fun s => action < s.action && couldRun s.worker.shape request) ≤ MAX_OVERTAKEN :=
  overtaken_few events h

/-- An action is let in if its request is valid, and some worker could run it, or no worker is
there yet. -/
theorem accepts_what_could_run (events : List Event) (request : device_request) :
    (after events).queue.accepts request = true ↔ request_valid request = true ∧
      ((after events).queue.workers = [] ∨
        ∃ w ∈ (after events).queue.workers, couldRun w.shape request = true) :=
  accepts_iff _ _

/-- What `couldRun` says of a worker: there are devices that do, if they are all free. -/
theorem couldRun_says_if_it_could (shape : worker_shape) (request : device_request)
    (hs : shape_valid shape = true) (hr : request_valid request = true) :
    couldRun shape request = true ↔
      ∃ gets : Array UInt32, placement_ok shape (allFree shape) request gets = true :=
  couldRun_iff hr hs

/-- That a device is free means that no action which runs has it. -/
theorem free_devices_are_nobodys (events : List Event) (w : Worker) (hw : w ∈ (after events).queue.workers)
    (d : Nat) (hd : d < w.shape.n_devices.toNat) :
    w.free[d]! = true ↔
      ¬∃ r ∈ (after events).running, r.worker.id = w.id ∧ r.gets[d]! ≠ 0 :=
  free_iff_nobodys events hw hd

end Claims
