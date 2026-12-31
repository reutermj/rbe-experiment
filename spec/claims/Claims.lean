module

public import impl.proofs.asm.Sha256
public import impl.proofs.ActionCache
public import impl.proofs.Inputs
public import impl.proofs.Nodes
public import impl.proofs.Combine
public import impl.proofs.Pool.Group
public import impl.proofs.Outputs
public import impl.proofs.Placement.Model
public import impl.proofs.Pool
public import impl.proofs.Schedule
public import impl.proofs.Shards
public import impl.proofs.Shared
public import impl.proofs.Storage.Groups
public import impl.proofs.Store

/-! What is proved of the server's code, and so what there is to review of it: the statements here, and not their proofs, which are
elsewhere. For each, ask whether it says what we want of the code that runs, and whether what it assumes, before the `:`, is true whenever
the server calls that code.

`spec/NOT_PROVED.md` has all that is not proved, here and in the sections below, each with a name and with what is to become of it.

What is not proved:

- How the parts are put together. `impl.Cache` calls these functions, decodes requests, encodes replies and cuts blobs into the pieces that
  `Read` sends. That its `Locked` takes each step of `Storage` under a lock, as `Storage.Steps` says, is one such thing.
- That what the storage has is some `cas` of the model's. The theorems about the CAS take one, and compare one call at a time. When calls
  overlap there may be none: `FindMissingBlobs` looks digests up one by one while others store and evict.
- Anything about calls that overlap but the limit on memory: which entries go, whether storing succeeds, and what lookups give.
- Memory for anything but what is stored: uploads in progress take up to the size of a blob each, and replies take some. And that an entry
  takes `Storage.overhead` bytes beside its data, which was measured.
- That `impl/asm/sha256.c` does what `impl.asm.Sha256.Call` says.
- That what `spec.requirements.Uses` says holds of the calls here. They do not use quite what those of `spec.model.storage.Server` do:
  - A group may start in the middle of a call here, as `FindMissingBlobs` and `GetActionResult` look up one blob after another, and then
    part of what the call uses goes before the rest. In the model, groups start between calls. `spec.requirements.Uses` allows both. With
    that the order matters: `GetActionResult` looks up files, stdout, stderr, and then each tree with its files, and the model uses stdout,
    stderr, files, all trees, and then their files.
  - `GetActionResult` is proved to look up all that a result refers to, and a lookup is a use. But it looks up a result that turns out to
    miss a blob too, and what comes before that one. The model uses nothing then. `spec.requirements.Uses` allows both.
  - A `Write` that fails looks up the blob that it names, and the model uses nothing then. `spec.requirements.Uses` allows both.
- That the messages mean what we decode them to: which blobs an `ActionResult` and a `Tree` refer to, for one. HTTP/2, gRPC and the messages
  have tests alone.
- Running actions, but for which inputs they have and what is stored of their outputs: `impl.Execution` is tested, and follows the model's
  `Execute` by hand. Nor is it proved that a command is kept to its own directory, as it is not: there is no sandbox.
- That `files.c` and `socket.c` do what `impl.Files` and `impl.Socket` say.
- Which whole groups an action takes devices from, but for what `one_part_leaves_whole_groups_whole` says, and that finding devices is fast.
  Both have tests. -/

public section

namespace Claims

/-! ## SHA-256 -/

/-- The server's SHA-256 is the spec's, for every blob whose size is that of its data. -/
theorem hash_is_sha256 (b : blob) (hb : b.size.toNat = b.data.size) :
    Sha256.hash b.data = sha256 b :=
  Sha256.hash_eq b hb

/-- The assembly does what `Sha256.blocks` does, as far as `spec.assumptions.X86` describes the processor. Called with the state at `rdi`,
at `rsi` the blocks of `data` from byte `i` on, and in `rdx` how many, `n`, it ends, leaves the new state at `rdi`, and changes no other
memory. The checks of `state`, `n` and `data` are in `impl/asm/sha256.c`. -/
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

`cas` is the model's store. The server looks blobs up in its storage, and these say that its answer is the model's if what it found is what
`cas` has. -/

/-- `FindMissingBlobs`: the model lists the digests that the server does, in the same order. `has` is what the server looks up. -/
theorem FindMissingBlobs_is_the_models (cas : blob_map) (has : Digest → Bool)
    (hhas : ∀ d, has d = cas_has cas d) (ds : Array Digest) (hn : ds.size < 2 ^ 32) :
    let r := FindMissingBlobs cas { blob_digests := ds, n_blob_digests := ds.size.toUInt32 }
    r.missing_blob_digests.toList.take r.n_missing_blob_digests.toNat =
      (ds.filter (!has ·)).toList := by
  obtain ⟨-, h1, h2⟩ := Store.FindMissingBlobs_lists cas has hhas ds hn
  intro r
  rw [show r.n_missing_blob_digests.toNat = _ from h1]; exact h2

/-- `Read`: the same status, and the same bytes on success. `b` is the blob that the server found. -/
theorem Read_is_the_models (cas : blob_map) (q : ReadRequest) (out : ReadResponse)
    (b : Option ByteArray)
    (hb : (if q.resource = digest_of empty_blob then some empty_blob else cas.find q.resource) =
      b.map toBlob)
    (hsize : ∀ data, b = some data → data.size < 2 ^ 63) :
    Read cas q out = ((Store.readFrom b q).1,
      if (Store.readFrom b q).1 = RPC_OK then { data := toBlob (Store.readFrom b q).2 } else out) :=
  Store.readFrom_eq cas q out b hb hsize

/-- A message as the model has it: the server decodes it apart from its data, which stays where it is. -/
def message (r : WriteRequest × Bytes) : WriteRequest := { r.1 with data := toBlob r.2.toByteArray }

/-- `Write`: the same status, the same size committed, and the same blob to store, if any. `rs` are all messages of the upload, which the
server takes in one by one. The model counts bytes in 64 bits and messages in 32, so there may be no more than that. The model then has room
for the blob; the server may not, and answers `RESOURCE_EXHAUSTED`. -/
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

/-- What `Write` stores is no larger than the limit that `GetCapabilities` gives, which `Read` relies on. The only other blobs that come
into the storage are those of actions, for which there is `stored_outputs_are_not_too_large`. `is` says whether the blob is there already.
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

Its results are stored encoded, as they came. `ActionCache.toModel` is what one is in the model, as far as the server decodes it. -/

/-- `GetActionResult`: the same status, and the same result on success. If there is one, all blobs that it refers to were looked up, which
uses them, but for the empty one, which is always there. `found` is what the server has for the action, encoded, and `r.2` what it looked
up. `blob?` is what the storage has, which does not change meanwhile here: in the server, a blob can go after it was looked up. `hcas` also
assumes that a tree refers to what we decode, as `tree_of` leaves that open. `hasAll` is any way to look up several blobs: the next two
theorems have the server's own, without shards and with them. -/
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
          ∀ d, result_refers_to cas result d = true → d = Store.emptyDigest ∨ d ∈ r.2
      else result = out :=
  ActionCache.get_is_the_models hcas hall ac q out found hac hn

/-- Looking them up one by one is such a way. -/
theorem one_by_one_asks_all (blob? : Digest → Option ByteArray) :
    ActionCache.AsksAll blob? (ActionCache.oneByOne blob?) :=
  ActionCache.oneByOne_asks

/-- So is asking shards, for many at once, if they answer (`ActionCache.found`) and the empty blob is there, as it is for every `blob?` that
has the `Ties` above. -/
theorem shards_ask_all (blob? : Digest → Option ByteArray)
    (he : (blob? Store.emptyDigest).isSome) :
    ActionCache.AsksAll blob? fun digests =>
      Shards.hasAll (ActionCache.found blob?) digests.toList :=
  ActionCache.shards_ask he

/-- `UpdateActionResult`: the server refuses what does not decode, which the model cannot have, and stores nothing then. Else it stores what
it was sent, once and as it is, and answers as the model does, or `RESOURCE_EXHAUSTED` if `put` finds no room. The list is what it gave to
`put`.

On success the server sends `data` back, which is the result that the model returns. The model then has it for `d`, as `hac` of
`GetActionResult_is_the_models` asks, and for all others what it had. -/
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

With `--shards`, the storage is spread over several hosts, each with a storage as below. Not proved: the messages between them
(`impl.Frames`, the rest of `impl.Shards` and `impl.ShardServer`), that memory for blobs that clients are to get has a limit, and what
clients see while a shard cannot be reached, which is `UNAVAILABLE`. -/

/-- Asking each of `n` shards for the blobs that are in it, and putting together what they answer, gives for each digest what `has` says, in
order. `has` is whether a digest's own shard has it, and so the answer is that of one store with all that the shards have. -/
theorem asking_shards_is_asking_one (n : Nat) (hn : 0 < n) (digests : List Digest)
    (has : Digest → Bool) :
    Shards.merge n digests
        ((Array.range n).map fun shard => (Shards.split n digests shard).map has) =
      digests.map has :=
  Shards.merge_split n hn digests has

/-- For as many shards as `spec.model.cluster.Cas` has, a digest is in the same one. -/
theorem shards_are_the_models (d : Digest) :
    Shards.shardOf NUM_SHARDS.toNat d = (shard_of d).toNat :=
  Shards.shardOf_eq d

/-! ## Memory and eviction

`limit` is the server's `--memory`, in bytes. `place` says which part of the storage a digest is in, and may be anything. The words these
are written in are in `impl.Storage.Threads`. -/

/-- What an entry takes besides its data is the same number in the model. -/
theorem overhead_is_the_models : Storage.overhead = ENTRY_OVERHEAD.toNat := rfl

/-- Whatever calls any number of threads make, and in whichever order they take their steps: what is stored never takes more memory than the
limit. -/
theorem memory_stays_within_the_limit {n : Nat} {place : Digest → Fin n} {limit : Nat}
    {w : Storage.World n} {ts : Storage.Threads n} (h : Storage.Reachable place limit w ts) :
    w.bytes ≤ limit :=
  Storage.memory_within_the_limit h

/-- For calls that come one after another, there is one history of the model's index, with groups started in between, that the storage
follows: after the first `k` calls, for every `k`, it has just the entries that the index has `upTo k` events into that history. So what
`spec.requirements.Eviction` says of which entries are there, and of what one more call does to them, holds for it. -/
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

/-- How much stays, after any calls, one after another. If storing something evicts anything, then one of the entries that it evicts, `d`,
is such that more is stored afterwards than the limit without a sixteenth of it and without `d`. So a full server stays full but for that.
An entry may be as large as the limit, so its size has to be in the bound: what fills a group may be of any size, and a group goes as a
whole. -/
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

/-- After any calls, one after another: looking up a key gives the data that is stored for it, if any, and changes no data. -/
theorem lookups_give_what_is_stored {n : Nat} (place : Digest → Fin n) (limit : UInt64)
    (ops : List Storage.Op) (hs : ∀ op ∈ ops, op.small) (hlen : 2 * ops.length + 2 < 2 ^ 64)
    (key other : index_key) :
    let w := ops.foldl (Storage.Op.run place limit.toNat) {}
    let r := (Storage.useP place limit.toNat w.ledger.newest key).run w
    r.1.1 = w.data place key ∧ r.2.data place other = w.data place other := by
  obtain ⟨_, h⟩ := Storage.runs_the_model place limit ops hs hlen
  exact Storage.use_data _ key other _ h.home h.ledger

/-- After any calls, one after another: storing something that can fit succeeds, and it is there afterwards. What is stored for any other
key stays the same, or is evicted. -/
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

/-! ## Inputs of an action

`Execution.inputs` walks all that is below an action's input root. `fits` says how large all of it may be: in the server that is
`Size.fits`. `blob?` is what the storage has, which does not change meanwhile here. In the server it can, but each reference to a blob is
looked up once, and what that finds is kept. `Id` means that a lookup does nothing else.

Not proved:

- That `impl.Execution` answers as `found` says, and makes the inputs on disk as they are found, in their order. Two may have the same path,
  and then making the second one has to fail. That matters: a link may point anywhere, and what is in a directory of the same name must not
  go there.
- What happens if a lookup fails with an error: the walk ends then, and so does the action. Here a lookup finds a blob, or does not.
- If some are missing: that files that are count towards the limit, too, so that the walk ends soon, which has a test. And that `refused`
  has a reason then, unless it is `tooLarge`.
- That `directory_of`, which the model leaves open, is what we decode, which `Execution.Ties` assumes. -/

/-- The walk ends as the model's `inputs_check` does: with all inputs, or with the same blob as the first one missing, or because the inputs
are invalid. It may also find them too large, which the model does not know of: the next two theorems say when. -/
theorem inputs_are_the_models (cas : blob_map) (blob? : Digest → Option ByteArray)
    (hcas : Execution.Ties cas blob?) (fits : Execution.Size → Bool) (root before : Digest)
    (old : uint32_t) :
    let found := Execution.inputs (m := Id) blob? fits root
    let model := inputs_check cas root before old
    match found.missing[0]? with
    | some digest => model.1 = INPUTS_MISSING ∧ model.2.1 = digest
    | none => match found.refused with
      | none => model.1 = INPUTS_COMPLETE
      | some .malformed | some .tooMany => model.1 = INPUTS_INVALID
      | some .tooLarge => True :=
  Execution.inputs_answer blob? fits root hcas before old

/-- Inputs are too large only if what a walk without that limit finds does not fit. -/
theorem only_large_inputs_are_too_large (blob? : Digest → Option ByteArray) (root : Digest)
    (h : (Execution.inputs (m := Id) blob? Execution.Size.fits root).refused = some .tooLarge) :
    (Execution.inputs (m := Id) blob? (fun _ => true) root).size.fits = false :=
  Execution.inputs_too_large blob? root h

/-- And all that are too large are refused. The `size` of what was found is that of all inputs, if none is missing. However the walk ends,
it had no more inputs than fit, but for the last one. -/
theorem inputs_fit (blob? : Digest → Option ByteArray) (root : Digest) :
    let found := Execution.inputs (m := Id) blob? Execution.Size.fits root
    (found.refused = none → found.size.fits = true) ∧
      (found.missing = #[] → Execution.sizeOf found.inputs.toList = found.size) ∧
      (Execution.sizeOf found.inputs.pop.toList).fits = true :=
  let h := Execution.inputs_limits blob? root
  ⟨h.fits, h.exact, h.last⟩

/-- What is named as missing is, and the action needs it. No blob is named twice, and no more than `maxMissing` are. If the walk did not end
early and named fewer, it named all. -/
theorem missing_inputs_are_named (blob? : Digest → Option ByteArray)
    (fits : Execution.Size → Bool) (root : Digest) :
    let found := Execution.inputs (m := Id) blob? fits root
    (∀ digest ∈ found.missing, Execution.Needs blob? root digest ∧ blob? digest = none) ∧
      found.missing.toList.Nodup ∧ found.missing.size ≤ Execution.maxMissing ∧
      (found.refused = none → found.missing.size < Execution.maxMissing →
        ∀ digest, Execution.Needs blob? root digest → blob? digest = none →
          digest ∈ found.missing) :=
  Execution.inputs_missing blob? fits root

/-- If nothing is wrong, the walk has listed all that is below the root, each file with its data, as often as it is there. So it has found
what is below the root, and nothing else. And each comes after the directory that it is in. -/
theorem all_inputs_are_found (blob? : Digest → Option ByteArray) (fits : Execution.Size → Bool)
    (root : Digest) :
    let found := Execution.inputs (m := Id) blob? fits root
    found.refused = none → found.missing = #[] →
      Execution.IsListing blob? [("", root)] found.inputs.toList ∧
        (∀ input, input ∈ found.inputs ↔ Execution.IsBelow blob? "" root input) ∧
        Execution.InOrder found.inputs.toList :=
  Execution.inputs_all blob? fits root

/-! ## Outputs of an action

`Execution.storeOutputs` stores what an action left at the paths it names. Here each path stands for a `Node`, which does not change
meanwhile, and `room` says for which blobs the storage has room. `runOutputs` gives the answer, and all that is stored then. `before` is
what is known already: the exit code, and what the command wrote to its standard output and error.

Not proved:

- That `Blobs.disk` in `impl.Execution` says what there is on disk, and that nothing that the action left running changes it. Looking at a
  file can fail, too, as can reading it, and if the name of one or the target of a link is not UTF-8. The action has no result then.
- That a client decodes the messages to what we encoded.
- That what was stored is there still when the client asks: the storage may evict it.
- That all blobs of an action go through `store`, also what the command wrote to its standard output and error. And that the server checks
  the size again of what a worker on another host sends.
- That hashes do not collide. And that no two entries of a directory have the same name, which the file system sees to. -/

/-- If the outputs are stored, the result says what there was at each path, in their order: files and directories with the digest of a blob
that was stored, and links with their targets. None of these blobs is too large. `Shows` and `IsTree` say what that is for a directory. -/
theorem outputs_are_what_was_left (room : ByteArray → Bool)
    (left : List (String × Execution.Node)) (before outputs : Messages.Outputs)
    (stored stored' : Execution.Stored)
    (h : Execution.runOutputs (Execution.storeOutputs (Execution.Node.disk room) left before)
      stored = (.ok outputs, stored')) :
    Execution.ShowsOutputs stored' before outputs left :=
  Execution.storeOutputs_shows left before outputs stored stored' h

/-- If they are not, the answer is an error, and that has a reason: something there cannot be an output, or a blob that has to be stored for
one is too large, or there was no room for it. There may be 4096 directories in one another, more than fit into a path. For a directory, the
blob is a file in it or any `Tree` that `IsTree` allows for it. -/
theorem outputs_fail_for_a_reason (room : ByteArray → Bool)
    (left : List (String × Execution.Node)) (before : Messages.Outputs)
    (stored stored' : Execution.Stored) (failure : Execution.Failure)
    (h : Execution.runOutputs (Execution.storeOutputs (Execution.Node.disk room) left before)
      stored = (.error failure, stored')) :
    failure.1 ≠ RPC_OK ∧ ∃ output ∈ left, output.2 ≠ .nothing ∧
      (¬Execution.CanBeOutput Execution.maxDepth output.2 ∨
        ∃ data, Execution.IsBlobOf data output.2 ∧
          (Execution.IsSmall data → room data = false)) :=
  Execution.storeOutputs_error left before stored stored' failure h

/-- No blob that `store` stores for an action is too large, whether it fails or not. -/
theorem stored_outputs_are_not_too_large (room : ByteArray → Bool) (path : String)
    (data : ByteArray) (stored : Execution.Stored) :
    let after := (Execution.runOutputs (Execution.store (Execution.Node.disk room) path data)
      stored).2
    after = stored ∨ after = (Execution.digestOf data, data) :: stored ∧ Execution.IsSmall data :=
  Execution.store_small path data stored

/-- `byName` has the same entries, sorted by name. -/
theorem by_name_is_sorted (entries : List (String × Execution.Node)) :
    (Execution.byName entries).Perm entries ∧
      (Execution.byName entries).Pairwise fun a b => a.1 ≤ b.1 :=
  ⟨Execution.byName_perm entries, Execution.byName_sorted entries⟩

/-! ## Input files that are kept

`impl.Shared` keeps input files for the next actions. `after ops` is what it knows after any changes, each made under a lock. Not proved:
that the files are as it knows them, for which it looks at their size, time and permissions, and that it removes those that it is told to.
-/

/-- All sizes together are never above `maxBytes`, nor are there more files than `maxFiles`. Files that have to be removed take their space
until they are, and those that an action has a link to until that is done. -/
theorem kept_inputs_stay_within_the_limits (ops : List Shared.Op) :
    let s := Shared.after ops
    s.young.total + s.old.total ≤ Shared.maxBytes ∧
      s.young.files.size + s.old.files.size ≤ Shared.maxFiles :=
  Shared.within_the_limits ops

/-- No file is left behind: what was kept or is to be added is kept after a change, or among those to be removed, which `run` gives. -/
theorem kept_inputs_are_not_lost (ops : List Shared.Op) (op : Shared.Op) (k : Shared.Kept)
    (h : op = .add k ∨ (Shared.after ops).Keeps k) :
    (op.run (Shared.after ops)).2.Keeps k ∨ k ∈ (op.run (Shared.after ops)).1 :=
  Shared.loses_none _ op k h

/-- A file that is given out is one that was kept for this digest, and may be executed if asked for. -/
theorem kept_inputs_are_what_was_asked_for (ops : List Shared.Op) (digest : Digest)
    (executable : Bool) (k : Shared.Kept)
    (h : ((Shared.after ops).use digest executable).1.1 = some k) :
    k.digest = digest ∧ k.executable = executable :=
  Shared.use_gives h

/-! ## Devices for an action

`spec.requirements.Placement` says which devices do for a request, on a worker of some shape of which some are free. -/

/-- What the server gives an action does, and says so for each device. -/
theorem place_gives_what_does (shape : worker_shape) (free : Array Bool) (request : device_request)
    (given : Array UInt32) (h : Placement.place shape free request = some given) :
    placement_ok shape free request given = true ∧ given.size = shape.n_devices.toNat :=
  ⟨Placement.place_gives shape free request given h, Placement.place_size h⟩

/-- For a valid request it gives none only if there are none that do: such an action never waits while it would fit. With all devices
`free`, that is an action that can never run on this worker. If a request is not valid, `none` says nothing: it may ask for more parts than
we look for. -/
theorem place_finds_what_does (shape : worker_shape) (free : Array Bool) (request : device_request)
    (hs : shape_valid shape = true) (hr : request_valid request = true)
    (h : Placement.place shape free request = none) (given : Array UInt32) :
    placement_ok shape free request given = false :=
  Placement.place_none hs hr h given

/-- If an action asks for a single part, then it takes no device from a group that is whole, if it can do without on that worker. So a GPU
comes from a pair that is broken already, and other pairs stay for those that need one.

Not proved: which groups it breaks if it has to break any, as it always does on a worker that has nothing else to do. Then this says nothing
of the others, either. Nor what an action of several parts breaks. We prefer to break few, and that has tests, but in rare cases there is a
better way that we do not find. Which worker it is, `one_part_goes_where_groups_stay_whole` says below. -/
theorem one_part_leaves_whole_groups_whole (shape : worker_shape) (free : Array Bool)
    (request : device_request) (hs : shape_valid shape = true) (hr : request_valid request = true)
    (one : request.n_parts = 1) (given : Array UInt32)
    (h : Placement.place shape free request = some given)
    (other : Array UInt32) (does : placement_ok shape free request other = true)
    (without : placement_breaks_none shape free other = true) :
    placement_breaks_none shape free given = true :=
  Placement.place_breaks_none hs hr one h does without

/-- A worker with four GPUs, of kind 7: a quad, of type 1, of two pairs, of type 2. -/
def fourGpus : worker_shape :=
  { n_groups := 4, types := #[WHOLE_WORKER, 1, 2, 2], parents := #[0, 0, 1, 1]
    n_devices := 4, kinds := #[7, 7, 7, 7], homes := #[2, 2, 3, 3] }

/-- `count` GPUs that are in one group of a type. -/
def gpusIn (type count : UInt32) : request_part :=
  { type, n_demands := 1
    demands := #[((default : device_demand).modify_kind fun _ => 7).modify_count fun _ => count] }

/-- Two pairs in a quad may be the first two GPUs and the last two, and not every other one. A pair and two single ones fit beside each
other, but not in one pair. With one GPU of each pair taken, two single ones fit, and a pair does not, though as many are free. A taken GPU
does not do, nor one too few or too many. -/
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

/-- With one GPU taken, its pair and the quad are not whole, and the other pair is. The last GPU breaks that pair, and the one that is left
in the first does not. With none taken, any breaks some. -/
theorem examples_of_whole_groups :
    let breaks (free : Array Bool) (given : Array UInt32) (group : UInt32) :=
      placement_breaks_group fourGpus free given group
    let none (free : Array Bool) (given : Array UInt32) := placement_breaks_none fourGpus free given
    let three := #[false, true, true, true]
    let all := #[true, true, true, true]
    breaks three #[0, 0, 0, 1] 3 = true ∧ breaks three #[0, 0, 0, 1] 1 = false ∧
    breaks three #[0, 1, 0, 0] 2 = false ∧ breaks three #[0, 1, 0, 0] 3 = false ∧
    none three #[0, 0, 0, 1] = false ∧ none three #[0, 1, 0, 0] = true ∧
    breaks all #[0, 1, 0, 0] 0 = true ∧ breaks all #[0, 1, 0, 0] 2 = true ∧
    breaks all #[0, 1, 0, 0] 3 = false ∧ none all #[0, 1, 0, 0] = false ∧
    none all #[0, 0, 0, 0] = true := by
  c_eval

/-- Two cores, of kind 3, and two GPUs, of kind 7. A core and a GPU are not two cores, and not a core alone. What a part asks for of one
kind adds up: 1 and 1 are 2. It may ask for 0 of a kind, but not for nothing. -/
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

The queue of one platform. `after events` is what came of any events, one after the other: actions that arrive or leave, workers that join
or are lost, and `start`, which has all actions start that can. The server calls the same functions with a lock held, and `start` after each
of the others. Actions have numbers, in the order they came.

The actions and workers around it are in the next section. -/

open Schedule

/-- What starts came with that request, and gets devices of its worker that do for it. -/
theorem starts_get_what_they_asked_for (events : List Event) : ∀ s ∈ (after events).starts,
    (s.action, s.request) ∈ (after events).arrived ∧
    placement_ok s.worker.shape (allFree s.worker.shape) s.request s.gets = true :=
  starts_do events

/-- What waits came with that request, has not left, and has not started: so nothing holds up others that nobody wants any more. -/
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

/-- The workers are those that joined, with the devices they had then, but for those that were lost. -/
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

/-! Small actions would keep a large one waiting for ever if they took each device that becomes free. So an action that was overtaken
`MAX_OVERTAKEN` times holds devices on one worker, which younger ones do not get, unless `MAX_HOLDS` older ones hold some already. Younger
ones still get all others, and may go on to overtake it with these. `Schedule.Hold` has the worker and the devices, and `busy` says how many
of these some action has.

No action that some worker could run waits for ever, if each that runs ends some time and workers are not lost all the time. That is not a
theorem here, but follows from those up to `what_is_held_becomes_free`. Take the oldest action that some worker could run:

- If it holds nothing, then it was overtaken fewer than `MAX_OVERTAKEN` times. So it holds devices after some more, or no more start on
  workers that could run it, and once one of these is empty, it has no reason to wait.
- If it holds devices, then no step has more of them busy, and fewer are once an action that has some is done. It changes to others only if
  fewer of those are busy, so that it cannot go back and forth.
- With none busy, it starts. Then another is the oldest.

If the worker is lost, then the action starts elsewhere or holds others with the next `start`, if some worker could still run it. If one
joins that could run an older action, then that is the oldest now. But only so many are older.

Not proved: that what is held has the fewest busy devices that there could be, which it often has not, as we look at few workers. That has
tests. And two actions may hold the same devices: if we find no others for the younger one, or if the older one comes to hold them later.
Then the older one gets them first. -/

/-- An action waits, though there are devices that do for it on a worker, only if some of these are held for an older one. -/
theorem nothing_waits_without_a_reason (events : List Event) (action : Nat)
    (request : device_request)
    (h : (after (events ++ [.start])).waits action request)
    (w : Worker) (hw : w ∈ (after (events ++ [.start])).queue.workers)
    (hr : request_valid request = true) (hs : shape_valid w.shape = true)
    (gets : Array UInt32) (ok : placement_ok w.shape w.free request gets = true) :
    ∃ older hold, older < action ∧ (after (events ++ [.start])).holds older hold ∧
      hold.worker = w.id ∧ ∃ d < w.shape.n_devices.toNat, gets[d]! ≠ 0 ∧ hold.gets[d]! ≠ 0 :=
  waits_for_a_reason events h hw hr hs ok

/-- An action that waits and was overtaken `MAX_OVERTAKEN` times, by younger ones that started on workers that could run it, holds devices
if there is such a worker now. Or an older one does that asks for the same, and so goes first. Or `MAX_HOLDS` older ones do: so this may be
so of many, but the oldest that some worker could run holds some itself. -/
theorem what_is_overtaken_often_holds_devices (events : List Event) (action : Nat)
    (request : device_request) (h : (after (events ++ [.start])).waits action request)
    (often : MAX_OVERTAKEN ≤ (after (events ++ [.start])).starts.countP
      fun s => action < s.action && couldRun s.worker.shape request)
    (w : Worker) (hw : w ∈ (after (events ++ [.start])).queue.workers)
    (could : couldRun w.shape request = true) :
    (∃ first hold, first ≤ action ∧ (after (events ++ [.start])).waits first request ∧
      (after (events ++ [.start])).holds first hold) ∨
    ∃ olders : List Nat, olders.length = MAX_HOLDS ∧ olders.Pairwise (· ≠ ·) ∧
      ∀ o ∈ olders, o < action ∧ ∃ hold, (after (events ++ [.start])).holds o hold :=
  overtaken_holds events h often hw could

/-- Only what was overtaken that often holds devices: so nothing is kept from younger ones before. -/
theorem only_what_is_overtaken_often_holds_devices (events : List Event) (action : Nat)
    (request : device_request) (hold : Hold) (h : (after events).holds action hold)
    (hw : (after events).waits action request) :
    MAX_OVERTAKEN ≤ (after events).starts.countP
      fun s => action < s.action && couldRun s.worker.shape request :=
  holds_often events h hw

/-- `MAX_HOLDS` older ones that hold devices, as above, are at least one. -/
theorem some_may_hold_devices : 0 < MAX_HOLDS := some_hold

/-- What an action holds would do for it, if it were free. The action waits, and the worker is there. -/
theorem what_is_held_does (events : List Event) (action : Nat) (hold : Hold)
    (h : (after events).holds action hold) :
    ∃ request, (after events).waits action request ∧
      ∃ w ∈ (after events).queue.workers, w.id = hold.worker ∧
        couldRun w.shape request = true ∧
        placement_ok w.shape (allFree w.shape) request hold.gets = true :=
  holds_fit events h

/-- No younger action gets a device that is held. This is for one that was overtaken often enough before this `start`: if it is so only
during it, then younger ones may have started just before. -/
theorem younger_ones_do_not_get_what_is_held (events : List Event) (action : Nat)
    (request : device_request) (hold : Hold) (h : (after (events ++ [.start])).holds action hold)
    (hw : (after (events ++ [.start])).waits action request)
    (often : MAX_OVERTAKEN ≤ (after events).starts.countP
      fun s => action < s.action && couldRun s.worker.shape request)
    (s : Start) (hs : s ∈ (after events).queue.start.2) (younger : action < s.action)
    (same : s.worker.id = hold.worker) (d : Nat) (hd : d < s.worker.shape.n_devices.toNat)
    (held : hold.gets[d]! ≠ 0) : s.gets[d]! = 0 :=
  held_is_not_given events h hw often hs younger same d hd held

/-- If an action holds devices, and no worker could run any older one that waits, then with a `start` it starts, or it still waits for some
of what it holds. That is the same as before, and as much of it is busy, or it is something else, of which less is busy. -/
theorem the_oldest_starts_or_waits_for_no_more (events : List Event) (action : Nat) (hold : Hold)
    (h : (after events).holds action hold)
    (oldest : ∀ older request, older < action → (after events).waits older request →
      ∀ w ∈ (after events).queue.workers, couldRun w.shape request = false) :
    (∃ s ∈ (after events).queue.start.2, s.action = action) ∨
    ∃ now, (after (events ++ [.start])).holds action now ∧
      0 < now.busy (after (events ++ [.start])).queue.workers ∧
      (now = hold ∧ now.busy (after (events ++ [.start])).queue.workers =
          hold.busy (after events).queue.workers ∨
        now.busy (after (events ++ [.start])).queue.workers <
          hold.busy (after events).queue.workers) :=
  oldest_waits_for_less events h oldest

/-- With all else that may happen, an action holds the same, and no more of it is busy, unless the action leaves or the worker is lost.
Fewer are, once an action that has some of it is done. -/
theorem what_is_held_becomes_free (events : List Event) (event : Event) (action : Nat) (hold : Hold)
    (h : (after events).holds action hold) (other : event ≠ .start) (stays : event ≠ .leave action)
    (there : event ≠ .lose hold.worker) :
    let before := hold.busy (after events).queue.workers
    let now := hold.busy (after (events ++ [event])).queue.workers
    (after (events ++ [event])).holds action hold ∧ now ≤ before ∧
      ∀ r ∈ (after events).running, event = .leave r.action → r.worker.id = hold.worker →
        (∃ d < r.worker.shape.n_devices.toNat, r.gets[d]! ≠ 0 ∧ hold.gets[d]! ≠ 0) → now < before :=
  holds_until events event h other stays there

/-- What `busy` says: how many devices of its worker an action holds that another one has. -/
theorem busy_says_how_many_are_not_free (events : List Event) (hold : Hold) (w : Worker)
    (hw : w ∈ (after events).queue.workers) (same : w.id = hold.worker) :
    hold.busy (after events).queue.workers = (List.range w.shape.n_devices.toNat).countP
      fun (d : Nat) => hold.gets[d]! != 0 && !w.free[d]! :=
  busy_says events hw same

/-- What a start says of its worker is so: a device was free then if nothing had it that ran already, or started earlier in the same round.
What started last is first in the list. -/
theorem starts_say_what_was_free (events : List Event) (s : Start) (later earlier : List Start)
    (hs : (after events).queue.start.2 = later ++ s :: earlier)
    (d : Nat) (hd : d < s.worker.shape.n_devices.toNat) :
    s.worker.free[d]! = true ↔ ¬∃ r ∈ earlier ++ (after events).running,
      r.worker.id = s.worker.id ∧ r.gets[d]! ≠ 0 :=
  starts_know_what_is_free events hs hd

/-- The oldest goes first. If an action still waits once a younger one started, then what was free on that worker did not do for it, or only
with devices that are held for one that is older still. -/
theorem the_oldest_goes_first (events : List Event) (s : Start)
    (hs : s ∈ (after events).queue.start.2) (action : Nat) (request : device_request)
    (older : action < s.action) (h : (after (events ++ [.start])).waits action request)
    (hr : request_valid request = true) (hw : shape_valid s.worker.shape = true)
    (gets : Array UInt32) (ok : placement_ok s.worker.shape s.worker.free request gets = true) :
    ∃ oldest hold, oldest < action ∧ (after (events ++ [.start])).holds oldest hold ∧
      hold.worker = s.worker.id ∧
      ∃ d < s.worker.shape.n_devices.toNat, gets[d]! ≠ 0 ∧ hold.gets[d]! ≠ 0 :=
  oldest_first events hs older h hr hw ok

/-- An action that asks for a single part goes to a worker where all groups that are whole stay so, if there is one. `find` chooses the
worker, of those that are `able` to run it, and `open` are the devices that are free there and not in `holds`, which are those of older
actions. A group is whole here if all of it is open.

Not proved: that `round` calls `find` with these, which is there to read. -/
theorem one_part_goes_where_groups_stay_whole (request : device_request) (able : List Nat)
    (holds : List Hold) (workers : List Worker) (one : request.n_parts = 1)
    (w : Worker) (gets : Array UInt32) (h : find request able holds none workers = some (w, gets))
    (v : Worker) (hv : v ∈ workers) (ha : v.id ∈ able) (hs : shape_valid v.shape = true)
    (other : Array UInt32) (does : placement_ok v.shape (v.open holds) request other = true)
    (without : placement_breaks_none v.shape (v.open holds) other = true) :
    placement_breaks_none w.shape (w.open holds) gets = true :=
  find_breaks_none one h hv ha does without hs

/-- What `open` says of a worker. -/
theorem open_devices_are_free_and_not_held (w : Worker) (holds : List Hold)
    (hw : w.holders.size = w.shape.n_devices.toNat) (d : Nat) (hd : d < w.shape.n_devices.toNat) :
    (w.open holds)[d]! = true ↔
      w.free[d]! = true ∧ ¬∃ h ∈ holds, h.worker = w.id ∧ h.gets[d]! ≠ 0 :=
  open_says hw holds hd

/-- An action is let in if its request is valid, and some worker could run it, or no worker is there yet. -/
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
theorem free_devices_are_nobodys (events : List Event) (w : Worker)
    (hw : w ∈ (after events).queue.workers)
    (d : Nat) (hd : d < w.shape.n_devices.toNat) :
    w.free[d]! = true ↔
      ¬∃ r ∈ (after events).running, r.worker.id = w.id ∧ r.gets[d]! ≠ 0 :=
  free_iff_nobodys events hw hd

/-! ## Machines for an action that runs on several

An action may ask for several machines, each of which it has to itself, and that they are in one place of a type: `nodes` and `nodes-within`
in Bazel's `exec_properties`. `impl.Nodes` says which machines it is to have: `State.grant` gives machines to those that wait, the oldest
first. The machines are taken for the devices of one large worker, whose groups are the places that the machines say they are in, and so
`spec.requirements.Placement` says which ones do.

Not proved:

- That `impl.Pool` asks for the action on each of its machines with all of that machine's devices, so that nothing else runs there, as the
  last sections say of any devices. That has tests, also with Bazel. When it begins and stops, and what it ends with, is in the next two
  sections.
- That `Nodes.shapeOf` has the places as the machines say them, and is a valid shape, and that `Nodes.requestOf` asks for as many machines
  as the action does, in a place of that type.
- That an action which has its machines begins some time. On each machine it waits like any that asks for all devices, behind those that
  waited there before, and the claims of the last section are about that. But while it waits for one machine it has the others, with nothing
  running there. If eight older actions hold devices of such machines, and the last machine always has something to do, then nothing moves
  until whoever asked leaves.
- That the machines it gets have little else to do. They are the first that do. -/

section Nodes

open Nodes

/-- The machines that an action gets do for what it asks, of those that are `free`. `named` are the names of those that `gets` has, and they
are different ones. -/
theorem machines_do (nodes : List Node) (free : Node → Bool) (g : Gang) (names : List String)
    (unlike : (nodes.map (·.name)).Nodup) (h : find nodes free g = some names) :
    names.Nodup ∧
    ∃ gets, placement_ok (shapeOf (nodes.map (·.location))) (nodes.map free).toArray
        (requestOf (nodes.map (·.location)) g.count g.within) gets = true ∧
      names = named nodes gets :=
  ⟨find_nodup unlike h, find_gives h⟩

/-- It gets none only if none do. -/
theorem machines_are_found (nodes : List Node) (free : Node → Bool) (g : Gang)
    (hs : shape_valid (shapeOf (nodes.map (·.location))) = true)
    (hr : request_valid (requestOf (nodes.map (·.location)) g.count g.within) = true)
    (asks : g.count ≠ 0) (few : g.count ≤ nodes.length) (h : find nodes free g = none)
    (gets : Array UInt32) :
    placement_ok (shapeOf (nodes.map (·.location))) (nodes.map free).toArray
      (requestOf (nodes.map (·.location)) g.count g.within) gets = false :=
  find_none hs hr asks few h gets

/-- What an action is given is what was found for it: for one that waited, among the machines that are there, of which some may have just
been given to older ones. With `machines_do`, these do for what it asks. -/
theorem machines_given_are_those_found (s : State) : ∀ p ∈ s.grant.1, ∃ g ∈ s.waiting,
    g.id = p.1 ∧ ∃ before : List Node, before.map (·.name) = s.nodes.map (·.name) ∧
      before.map (·.location) = s.nodes.map (·.location) ∧
      find before (·.gang.isNone) g = some p.2 :=
  grant_found s

/-- No machine is given to two actions. What is given was nobody's, and is that action's then. No two actions are given a machine of one
name at once. And who had a machine before has it still. -/
theorem no_machine_is_given_twice (s : State) (few : s.nodes.length ≤ maxNodes)
    (unlike : (s.nodes.map (·.name)).Nodup) :
    (∀ p ∈ s.grant.1, ∀ name ∈ p.2, ∃ n ∈ s.nodes, n.name = name ∧ n.gang = none) ∧
    (∀ p ∈ s.grant.1, ∀ m ∈ s.grant.2.nodes, m.name ∈ p.2 → m.gang = some p.1) ∧
    s.grant.1.Pairwise (fun a b => ∀ name ∈ a.2, name ∉ b.2) ∧
    ∀ (i : Nat) (n m : Node), s.nodes[i]? = some n → s.grant.2.nodes[i]? = some m →
      n.gang.isSome → m = n :=
  have h := grant_right s few unlike
  ⟨h.unused, h.taken, h.apart, h.kept⟩

/-- No two machines have one name: one that comes with a name that is there is refused, and the names stay as they are when machines are
given, and given back. -/
theorem machines_have_names_of_their_own (s : State) (unlike : (s.nodes.map (·.name)).Nodup) :
    (∀ name location gang after, s.join name location gang = .ok after →
      (after.nodes.map (·.name)).Nodup) ∧
    (s.nodes.length ≤ maxNodes → s.grant.2.nodes.map (·.name) = s.nodes.map (·.name)) ∧
    ∀ id, (s.release id).nodes.map (·.name) = s.nodes.map (·.name) :=
  ⟨fun _ _ _ _ h => join_unlike h unlike, fun few => (grant_right s few unlike).names,
    fun id => (release_right s id).1⟩

/-- Whatever happens, no two machines have one name, and there are at most `maxNodes`. `Nodes.after events` is what came of any events,
one after the other: machines that come and go, actions that ask for machines and are done, and machines being given. So what the last
theorem asks for is so at all times, and what is given then is given to one action each.

Not proved: that an action has its machines until it is done, over many events. The number of an action is no other's, a machine that is
somebody's stays so until `release`, and a machine that went and came back is not given again before the action that had it is done with:
`impl.Pool` sees to the last, and that is tested. -/
theorem machines_stay_apart (events : List Nodes.Event) :
    ((Nodes.after events).nodes.map (·.name)).Nodup ∧
      (Nodes.after events).nodes.length ≤ maxNodes ∧
      ((Nodes.after events).grant.1.Pairwise fun a b => ∀ name ∈ a.2, name ∉ b.2) ∧
      ∀ p ∈ (Nodes.after events).grant.1, ∀ m ∈ (Nodes.after events).grant.2.nodes,
        m.name ∈ p.2 → m.gang = some p.1 :=
  have h := after_sound events
  have g := grant_right _ h.few h.unlike
  ⟨h.unlike, h.few, g.apart, g.taken⟩

/-- The oldest goes first, and none overtakes. An action still waits, though it could have machines if no other had any, only if there are
none for `first` among those that are free: that is itself, or an older one that could have machines too. No action that came after `first`
is given any. One that can never run is thus in nobody's way. -/
theorem machines_go_to_the_oldest (s : State) (g : Gang) (waits : g ∈ s.grant.2.waiting)
    (could : s.could g = true) :
    ∃ older first younger, s.waiting = older ++ first :: younger ∧ g ∈ first :: younger ∧
      s.could first = true ∧ find s.grant.2.nodes (·.gang.isNone) first = none ∧
      (∀ p ∈ s.grant.1, ∃ o ∈ older, o.id = p.1) ∧
      ∃ before, s.grant.2.waiting = before ++ first :: younger :=
  grant_order s g waits could

/-- Whoever waits is given machines, or still waits. And one that comes is the last of those that wait, so that their order is the order in
which they came. -/
theorem none_that_waits_is_forgotten (s : State) :
    (∀ g ∈ s.waiting, g ∈ s.grant.2.waiting ∨ ∃ p ∈ s.grant.1, p.1 = g.id) ∧
    ∀ count within, (s.arrive count within).2.waiting =
      s.waiting ++ [{ id := (s.arrive count within).1, count, within }] :=
  ⟨grant_keeps s, fun count within => (arrive_last s count within).1⟩

/-- An action that is done has no machine any more, and the others have theirs. -/
theorem done_gives_machines_back (s : State) (id : Nat) :
    (∀ n ∈ (s.release id).nodes, n.gang ≠ some id) ∧
    ∀ (i : Nat) (n : Node), s.nodes[i]? = some n → n.gang ≠ some id →
      (s.release id).nodes[i]? = some n :=
  (release_right s id).2

end Nodes

/-! ## One action on its machines

Once an action has machines, it is one action for each of them to the queue of the platform, and `spec.claims.Pool.Group` says what follows
from what happens to these. `Group.after count events` is the state after any events, and all effects that they had: a machine has the
action and is `ready`, a machine has `said` what came of it, one is `lost`, or whoever asked has `left`. Ranks are the numbers of the
machines, below `count`.

The theorems about `after` say what never goes wrong, whatever happens. Those about `step` say what one event does, from any state: what it
leaves in the state, when that has it begin, what the answer is, and just when it is called off.

Not proved:

- That `impl.Pool` takes each step with a lock and does what the effects say. They are done after the lock is given back, so those of two
  steps may come in either order.
- That the events are true: that `count` is the number of machines it was given, that a machine is `ready` when a line of its worker has the
  action, that `lost` comes for each machine that goes, and that what a machine `said` is what came of the action there. It `failed` also if
  it never got to run, such as for a missing blob.
- That a machine which is told to begin runs the action, and one that is told to stop ends it; and that each machine says something in the
  end, without which there is no answer.

That has tests, also with Bazel. Few of them are about what happens once it has begun. -/

section Group

open Pool Pool.Group

/-- It is told to begin, or not to, at most once. It begins only when each machine has it: as many as it has machines, each another one, and
each has said that it is ready. -/
theorem begins_on_all_machines_or_none (count : Nat) (events : List Group.Event) :
    (begun (Group.after count events).2).length ≤ 1 ∧
    (true ∈ begun (Group.after count events).2 →
      (Group.after count events).1.ready.Nodup ∧ (Group.after count events).1.ready.length = count ∧
      ∀ rank ∈ (Group.after count events).1.ready, rank < count ∧ .ready rank ∈ events) :=
  begins_together count events

/-- It has at most one answer, and has it just when every machine has said something: so nothing of it runs any more then, and it does not
wait for ever once they have. -/
theorem answered_once_all_machines_are_done (count : Nat) (events : List Group.Event)
    (any : events ≠ []) :
    (answers (Group.after count events).2).length ≤ 1 ∧
    (answers (Group.after count events).2 ≠ [] ↔
      ∀ rank < count, ∃ what, .said rank what ∈ events) :=
  answers_once count events any

/-- What an event leaves in the state, which the theorems below are about: no more and no less than it says. That a machine went, or whoever
asked left, is known from then on. A machine is ready from when it says so, if nothing is decided yet, and no other becomes ready. What a
machine says first is added, and nothing else. And it has begun just if it had, or is told to now, and likewise for that it does not begin.
When `stop` and `withdraw` are told is said below, and that there is one answer above. -/
theorem events_are_what_the_state_knows (s : Group.State) (e : Group.Event) :
    ((s.step e).1.lost = true ↔ s.lost = true ∨ e = .lost) ∧
    ((s.step e).1.left = true ↔ s.left = true ∨ e = .left) ∧
    ((s.step e).1.ready = s.ready ∨ ∃ rank, e = .ready rank ∧ s.began = none ∧ rank < s.count ∧
      rank ∉ s.ready ∧ (s.step e).1.ready = rank :: s.ready) ∧
    (∀ rank, e = .ready rank → s.began = none → rank < s.count → rank ∉ s.ready →
      (s.step e).1.ready = rank :: s.ready) ∧
    ((s.step e).1.said = s.said ∨ ∃ rank what, e = .said rank what ∧ rank < s.count ∧
      s.said.any (·.1 == rank) = false ∧ (s.step e).1.said = (rank, what) :: s.said) ∧
    ((s.step e).1.began = some true ↔ s.began = some true ∨ .begin true ∈ (s.step e).2) ∧
    ((s.step e).1.began = some false ↔ s.began = some false ∨ .begin false ∈ (s.step e).2) :=
  records s e

/-- It begins just when the last machine has it and nothing was decided before: so it does begin once all have it. -/
theorem begins_once_all_machines_have_it (s : Group.State) (e : Group.Event) :
    .begin true ∈ (s.step e).2 ↔ ∃ rank, e = .ready rank ∧ s.began = none ∧ rank < s.count ∧
      rank ∉ s.ready ∧ s.ready.length + 1 = s.count :=
  begin_when s e

/-- It is answered just when the last machine has said something, with what `verdict` says then. -/
theorem answered_with_the_verdict (s : Group.State) (e : Group.Event) (f : Final) :
    .answer f ∈ (s.step e).2 ↔
      s.final = none ∧ (s.take e).1.allSaid = true ∧ f = (s.take e).1.verdict :=
  answer_when s e f

/-- The answer is what the machines made of it just if it began, no machine went away, and none said that it did not run there. It is that
nobody wants it just if it had not begun when whoever asked left. Else it is that the client may ask again. -/
theorem what_the_verdict_is (s : Group.State) :
    (s.verdict = .all ↔ s.began = some true ∧ s.lost = false ∧ ∀ p ∈ s.said, p.2 ≠ .unwanted) ∧
    (s.verdict = .nobody ↔ s.began ≠ some true ∧ s.left = true) :=
  verdict_right s

/-- Just when it is called off. It is told not to begin if nothing was decided yet, and a machine went away, whoever asked left, or a
machine says something already, which can only be that it will not run there. It is told to stop, once, for the same, or if a machine says
anything but that it succeeded. And it is taken back from where it waits, once, for the same as it is told not to begin, also if it has been
by then. Never else. -/
theorem called_off_just_for_a_reason (s : Group.State) (e : Group.Event) :
    (.begin false ∈ (s.step e).2 ↔
      s.began = none ∧ (e = .lost ∨ e = .left ∨ First s e fun _ => True)) ∧
    (.stop ∈ (s.step e).2 ↔ s.stopping = false ∧
      (e = .lost ∨ e = .left ∨ First s e fun what => s.began ≠ some true ∨ what ≠ .succeeded)) ∧
    (.withdraw ∈ (s.step e).2 ↔ s.withdrawn = false ∧
      (e = .lost ∨ e = .left ∨ First s e fun _ => s.began ≠ some true)) :=
  called_off_when s e

/-- What a machine says first is what is known of it. Once the action has begun, anything but that it succeeded has the others stop, unless
they were told to before. -/
theorem a_failure_stops_the_others (s : Group.State) (rank : Nat) (what : Said)
    (known : rank < s.count) (first : s.said.any (·.1 == rank) = false) :
    (rank, what) ∈ (s.step (.said rank what)).1.said ∧
      (s.began = some true → what ≠ .succeeded → s.stopping = false →
        .stop ∈ (s.step (.said rank what)).2) :=
  failed_stops s rank what known first

/-- Its answer is what the machines made of it only if it began, on all of them, and ran to an end on each. -/
theorem result_only_if_it_ran_on_all (count : Nat) (events : List Group.Event)
    (h : Final.all ∈ answers (Group.after count events).2) :
    true ∈ begun (Group.after count events).2 ∧
      ∀ rank < count, .said rank .succeeded ∈ events ∨ .said rank .failed ∈ events :=
  answer_right count events h

/-- Once it has begun, it was told to stop if anything is known of a machine but that it succeeded there. If a machine goes, or whoever
asked leaves, then it is told to stop, is taken back from where it waits, and has begun or is told not to. -/
theorem stopped_when_it_cannot_go_on (count : Nat) (events : List Group.Event) :
    (true ∈ begun (Group.after count events).2 →
      (∃ p ∈ (Group.after count events).1.said, p.2 ≠ .succeeded) →
      .stop ∈ (Group.after count events).2) ∧
    ((.lost ∈ events ∨ .left ∈ events) → (begun (Group.after count events).2).length = 1 ∧
      .stop ∈ (Group.after count events).2 ∧ .withdraw ∈ (Group.after count events).2) :=
  stops_right count events

end Group

/-! ## What an action on several machines ended with

`spec.claims.Combine.Rules` says what the action ended with, from how it ended on each machine. An `Ended` `succeeded` or `failed` with an
exit code, was `stopped`, or `broke`: something else kept it from an exit code, such as a timeout.

Not proved: that `impl.Combine` reads this from the results of the machines, and that the logs and what a test left are those of all
machines. That has tests, also with Bazel. -/

section Combine

open Combine

/-- It succeeded just if it did on every machine. So nothing else is cached. -/
theorem succeeds_only_on_all_machines (all : List Ended) :
    verdict all = .exited 0 ↔ ∀ e ∈ all, e.succeeded = true :=
  succeeded_iff all

/-- If it ends with the status of a machine, that is no success. That it was stopped is the status only if all others succeeded or were
stopped too: what a machine failed with by itself is not hidden by another that was stopped for it. Any other status is that of the first
machine that has one. -/
theorem a_status_is_a_machines_own (all : List Ended) (machine : Nat)
    (h : verdict all = .status machine) :
    ∃ e, all[machine]? = some e ∧ e.status ≠ RPC_OK ∧
      (e.stopped = true → ∀ x ∈ all, x.succeeded = true ∨ x.stopped = true) ∧
      (e.stopped = false →
        ∀ (i : Nat) (x : Ended), i < machine → all[i]? = some x → x.broke = false) :=
  status_right all machine h

/-- If it ends with an exit code, then nothing kept it from one on any machine. One that is not 0 is that of the first machine on which it
failed. -/
theorem an_exit_code_is_a_machines_own (all : List Ended) (code : UInt32)
    (h : verdict all = .exited code) :
    (∀ e ∈ all, e.broke = false) ∧
      (code ≠ 0 → ∃ (machine : Nat) (e : Ended), all[machine]? = some e ∧ e.failed = true ∧
        e.exit = code ∧
        ∀ (i : Nat) (x : Ended), i < machine → all[i]? = some x → x.failed = false) :=
  exited_right all code h

end Combine

/-! ## Actions and workers

The actions and workers of one platform, as `impl.Pool` has them. `Pool.Steps.after steps` is what came of any steps, one after the other:
actions that `arrive` and that nobody wants any more, lines of workers that `join`, that `look` for an action, and that `finish` it or
`fail`. Each step is taken with the platform's lock held, so whatever the server's threads do is some such steps, in the order in which they
got the lock. The steps here may be any, also ones that `impl.Pool` never takes.

`state` is what the server has, `jobs` in it the actions without an answer, and `Has worker place work` says that a line of a worker has an
action, or its inbox. The rest of what comes of steps is written down for these theorems alone: `arrived` and `joined`, all actions and
workers that ever came, `answers`, `failed`, the action of each line that went away once it had begun, `left`, the actions that whoever
asked for has left, and `lost`, what the workers that went away called themselves, the last one first.

Not proved:

- That `Pool.Site.step` takes each step with the lock, does what is in `out`, and has let nobody in before that is done. And that the lock,
  promises and wakers do what Lean and `socket.c` say.
- That a line that is woken looks again, that it says that it is done, and that a worker has as many lines as it can have actions. An inbox
  is for the next line that looks, and there has to be one.
- That `Platform.deviceNames` has the names in the order of the devices in `Platform.shapeOf`. That has tests alone.
- That `Asked.request` and `Platform.shapeOf`, which turn names into numbers, say what was asked for and what the worker has. They are used
  here as they are. -/

section Pool

open Pool.Steps

variable {J W : Type}

/-- The queue is one of the last section, with a `start` after all else that happened. So all that is said there holds of it, and an action
that waits has a reason to. One more step only adds to what happened: so what is said there of all that ever started, as how many overtook
an action, is said of all steps together. What waits there are the actions that say so, by their numbers and with their requests, its
workers are those that are there, and what runs is just what they have: so a device is free again once its action is done, and not before.
What a worker that was lost still has did start, on that worker. -/
theorem pool_follows_the_queue : ∃ events : List (Step J W) → List Schedule.Event,
    (∀ steps step, ∃ more, events (steps ++ [step]) = events steps ++ more) ∧ ∀ steps,
    let s := (Pool.Steps.after steps).state
    let h := Schedule.after (events steps)
    (∃ before, events steps = before ++ [.start]) ∧ s.queue = h.queue ∧
    (∀ number request, h.waits number request ↔ ∃ (id : Nat) (job : Job J),
      s.jobs[id]? = some job ∧ job.number = some number ∧ job.request = request) ∧
    (∀ worker, (∃ w ∈ h.queue.workers, w.id = worker) ↔ ∃ m, s.members[worker]? = some m) ∧
    (∀ start ∈ h.running, ∃ place work, s.Has start.worker.id place work ∧ work.start = start) ∧
    (∀ worker place work, s.Has worker place work →
      work.start ∈ h.starts ∧ work.start.worker.id = worker ∧
      ((∃ m, s.members[worker]? = some m) → work.start ∈ h.running)) :=
  the_queue

/-- What the queue has of actions and workers is what they said. An action's request is what it asked for, and so is the one that it started
with, and a worker's shape is what it joined with. Both have the same numbers for the same names, now, however many came and went: no two
names share one, and none has that of a whole worker. -/
theorem the_queue_has_what_they_said (steps : List (Step J W)) :
    let s := (Pool.Steps.after steps).state
    (∀ (id : Nat) (job : Job J), s.jobs[id]? = some job →
      job.wanted.asked.request s.names = .ok (job.request, s.names)) ∧
    (∀ worker place work (job : Job J), s.Has worker place work → s.jobs[work.job]? = some job →
      work.start.request = job.request) ∧
    (∀ w ∈ s.queue.workers, ∃ items, (w.id, items) ∈ (Pool.Steps.after steps).joined ∧
      Platform.shapeOf items s.names = .ok (w.shape, s.names)) ∧
    (∀ (a b : String) (number : UInt32), s.names.numbers[a]? = some number →
      s.names.numbers[b]? = some number → a = b) ∧
    ∀ (a : String) (number : UInt32), s.names.numbers[a]? = some number → number ≠ WHOLE_WORKER :=
  names_mean steps

/-- An action keeps its place in the queue: whatever happens, its number is the same until it waits no more. -/
theorem who_waits_keeps_its_place (steps : List (Step J W)) (step : Step J W) (id number : Nat)
    (job next : Job J) (hj : (Pool.Steps.after steps).state.jobs[id]? = some job)
    (hn : job.number = some number)
    (hj' : (Pool.Steps.after (steps ++ [step])).state.jobs[id]? = some next) :
    next.number = some number ∨ next.number = none :=
  numbers_stay steps step hj hn hj'

/-- The number that `arrive` gives is the one that the action has from then on. -/
theorem arrive_gives_its_number (steps : List (Step J W)) (to : J) (wanted : Platform.Wanted)
    (left : Bool) : (Pool.Steps.after (steps ++ [.arrive to wanted left])).arrived =
      (((Pool.Steps.after steps).state.arrive to wanted left).1, to, wanted) ::
        (Pool.Steps.after steps).arrived :=
  arrive_gives steps to wanted left

/-- The line that `join` gives was not there before, has nothing to run, and is one of the worker that calls itself that. -/
theorem join_gives_a_new_line (steps : List (Step J W)) (token : ByteArray)
    (items : List Platform.Item) (line : Nat)
    (h : ((Pool.Steps.after steps).state.join token items).1 = .ok line) :
    let next := (Pool.Steps.after (steps ++ [.join token items])).state
    (Pool.Steps.after steps).state.lines[line]? = none ∧
    ∃ (l : Pool.Steps.Line) (m : Member W), next.lines[line]? = some l ∧ l.work = none ∧
      next.members[l.worker]? = some m ∧ m.token = token :=
  join_gives steps h

/-- A worker that wants to join is refused only if it is one of the last `maxGone` that were lost, its names are too many, it has no
devices, or its groups make no sense. -/
theorem workers_are_refused_for_a_reason (steps : List (Step J W)) (token : ByteArray)
    (items : List Platform.Item) (e : String)
    (h : ((Pool.Steps.after steps).state.join token items).1 = .error e) :
    let s := (Pool.Steps.after steps).state
    token ∈ (Pool.Steps.after steps).lost.take maxGone ∨
    (∃ e, s.named (Platform.shapeOf items) = .error e) ∨
    ∃ shape names, s.named (Platform.shapeOf items) = .ok (shape, names) ∧
      (shape_valid shape = false ∨ shape.n_devices = 0) :=
  join_error steps h

/-- When the names of a worker or an action are too many, which the claims about refusals leave open: only if one of them is new, and `all`
of them, with those in use, are more than `maxNames`, or half as many for an action. Or if some 2 ^ 32 names had a number since the server
started, as none is given twice. -/
theorem names_are_refused_only_if_many (steps : List (Step J W)) (e : String) :
    let s := (Pool.Steps.after steps).state
    let tooMany (new : List String) (most : Nat) := ∃ all : List String, all.Nodup ∧
      (∀ name ∈ all, s.Uses name ∨ name ∈ new) ∧ (∃ name ∈ new, ¬ s.Uses name) ∧
      (most < all.length ∨ 2 ^ 32 ≤ s.names.next + all.length)
    (∀ items : List Platform.Item, s.named (Platform.shapeOf items) = .error e →
      tooMany (items.flatMap (·.names)) Platform.maxNames) ∧
    ∀ asked : Platform.Asked, s.named asked.request maxAskedNames = .error e →
      tooMany asked.names (Platform.maxNames / 2) :=
  ⟨fun items h => named_error steps (Platform.takes_shape items) (Nat.le_refl _) h,
    fun asked h => named_error steps (Platform.takes_request asked) (Nat.div_le_self _ _) h⟩

/-- A line that is there stays, whatever other lines, workers and actions do. It goes only if it fails itself, or if it looks and is told
that it is gone. -/
theorem lines_stay_until_they_go (steps : List (Step J W)) (step : Step J W) (line : Nat)
    (l : Pool.Steps.Line) (h : (Pool.Steps.after steps).state.lines[line]? = some l) :
    (∃ l', (Pool.Steps.after (steps ++ [step])).state.lines[line]? = some l') ∨
    (∃ began, step = .fail line began) ∨ ∃ wake gone e, step = .look line wake gone ∧
      ((Pool.Steps.after steps).state.look line wake gone).1 = .error e :=
  line_there steps step h

/-- An action that a worker has stays with it. A line keeps it until it finishes or fails itself, also if the worker is lost, or nobody
wants the action any more. What is in the inbox stays there until a line looks and takes it, or the worker is lost. -/
theorem actions_stay_with_their_worker (steps : List (Step J W)) (step : Step J W) (worker : Nat)
    (place : Place) (work : Work) (h : (Pool.Steps.after steps).state.Has worker place work) :
    let next := (Pool.Steps.after (steps ++ [step])).state
    next.Has worker place work ∨
    (∃ line, place = .line line ∧
      ((∃ p, step = .finish line p) ∨ ∃ began, step = .fail line began)) ∨
    (place = .inbox ∧
      ((∃ line wake gone, step = .look line wake gone ∧ next.Has worker (.line line) work) ∨
        next.members[worker]? = none)) :=
  work_stays steps step h

/-- A line is idle only since it looked itself, and is woken as it said then. -/
theorem only_looking_makes_a_line_idle (steps : List (Step J W)) (step : Step J W) (line : Nat)
    (wake : W) (h : (Pool.Steps.after (steps ++ [step])).state.Idle line wake) :
    (Pool.Steps.after steps).state.Idle line wake ∨ ∃ gone, step = .look line wake gone :=
  idle_new steps step h

/-- No two workers call themselves the same. A line has one worker as long as it is there, and that calls itself one thing. So lines have
the same worker just if they joined with the same token. -/
theorem workers_are_who_they_say (steps : List (Step J W)) (step : Step J W) :
    let s := (Pool.Steps.after steps).state
    let next := (Pool.Steps.after (steps ++ [step])).state
    (∀ (worker other : Nat) (m n : Member W), s.members[worker]? = some m →
      s.members[other]? = some n → m.token = n.token → worker = other) ∧
    (∀ (line : Nat) (l l' : Pool.Steps.Line), s.lines[line]? = some l →
      next.lines[line]? = some l' → l'.worker = l.worker) ∧
    ∀ (worker : Nat) (m m' : Member W), s.members[worker]? = some m →
      next.members[worker]? = some m' → m'.token = m.token := by
  refine ⟨fun _ _ _ _ h h' e => tokens_apart steps h h' e,
    fun _ _ _ h h' => line_stays steps step h h', fun worker m m' h h' => ?_⟩
  rcases worker_stays steps step h with ⟨n, h1, h2⟩ | ⟨line, l, hl, rfl, h2⟩
  · rw [h1] at h'; exact Option.some.inj h' ▸ h2
  · rw [worker_goes steps step hl h2] at h'; cases h'

/-- A worker is lost if one of its lines fails, or is found gone when it looks and has nothing to run. And it is lost for no other reason.
-/
theorem workers_are_lost_with_a_line (steps : List (Step J W)) (step : Step J W) (worker : Nat)
    (m : Member W) (h : (Pool.Steps.after steps).state.members[worker]? = some m) :
    (Pool.Steps.after (steps ++ [step])).state.members[worker]? = none ↔
    ∃ (line : Nat) (l : Pool.Steps.Line), (Pool.Steps.after steps).state.lines[line]? = some l ∧
      l.worker = worker ∧
      ((∃ began, step = .fail line began) ∨
        ∃ wake, step = .look line wake true ∧ l.work = none) := by
  refine ⟨fun hn => ?_, fun ⟨line, l, hl, e, h2⟩ => e ▸ worker_goes steps step hl h2⟩
  exact (worker_stays steps step h).resolve_left fun ⟨_, h1, _⟩ => by rw [hn] at h1; cases h1

/-- None of the last `maxGone` workers that were lost comes back: whatever joins and calls itself what one of them did is refused, and
changes nothing. -/
theorem lost_workers_stay_away (steps : List (Step J W)) (token : ByteArray)
    (items : List Platform.Item) (h : token ∈ (Pool.Steps.after steps).lost.take maxGone) :
    ∃ e, (Pool.Steps.after steps).state.join token items =
      (.error e, (Pool.Steps.after steps).state) :=
  join_refuses steps items h

/-- No two actions that a worker has share a device, while the worker is there. -/
theorem actions_of_a_worker_share_no_device (steps : List (Step J W)) (worker : Nat)
    (here : ∃ w ∈ (Pool.Steps.after steps).state.queue.workers, w.id = worker)
    (place other : Place) (a b : Work) (ha : (Pool.Steps.after steps).state.Has worker place a)
    (hb : (Pool.Steps.after steps).state.Has worker other b)
    (d : Nat) (hd : d < a.start.worker.shape.n_devices.toNat)
    (h1 : a.start.gets[d]! ≠ 0) (h2 : b.start.gets[d]! ≠ 0) : place = other ∧ a = b :=
  devices_apart steps here ha hb hd h1 h2

/-- No action gets two answers, no two actions have one number, and an answer goes to whoever asked for that action. -/
theorem nothing_is_answered_twice (steps : List (Step J W)) :
    (Pool.Steps.after steps).answers.Pairwise (·.1 ≠ ·.1) ∧
    (Pool.Steps.after steps).arrived.Pairwise (·.1 ≠ ·.1) ∧
    ∀ a ∈ (Pool.Steps.after steps).answers,
      ∃ wanted, (a.1, a.2.1, wanted) ∈ (Pool.Steps.after steps).arrived :=
  ⟨(answered_once steps).1, arrived_once steps, (answered_once steps).2⟩

/-- No action is lost: whatever arrived has an answer, or waits in the queue, or a worker has it. -/
theorem every_action_is_somewhere (steps : List (Step J W)) :
    ∀ a ∈ (Pool.Steps.after steps).arrived,
      (∃ performed, (a.1, a.2.1, performed) ∈ (Pool.Steps.after steps).answers) ∨
      ∃ job : Job J, (Pool.Steps.after steps).state.jobs[a.1]? = some job ∧
        job.to = a.2.1 ∧ job.wanted = a.2.2 ∧
        ((∃ number, job.number = some number) ∨
          ∃ worker place work, (Pool.Steps.after steps).state.Has worker place work ∧
            work.job = a.1) :=
  none_lost steps

/-- And it is in one place alone: what a line or an inbox has, no other has, and it neither waits nor has an answer. -/
theorem no_action_is_in_two_places (steps : List (Step J W)) (worker other : Nat) (p q : Place)
    (a b : Work) (ha : (Pool.Steps.after steps).state.Has worker p a)
    (hb : (Pool.Steps.after steps).state.Has other q b) (h : a.job = b.job) :
    worker = other ∧ p = q ∧ a = b ∧
    ∃ job : Job J, (Pool.Steps.after steps).state.jobs[a.job]? = some job ∧ job.number = none ∧
      ∀ x ∈ (Pool.Steps.after steps).answers, x.1 ≠ a.job :=
  one_place steps ha hb h

/-- A line is idle only while there is nothing for it: it has no action, its worker is there, and has nothing in its inbox. -/
theorem idle_lines_have_nothing_to_do (steps : List (Step J W)) (worker : Nat) (m : Member W)
    (hm : (Pool.Steps.after steps).state.members[worker]? = some m) : ∀ i ∈ m.idle,
    m.inbox = [] ∧ ∃ l : Pool.Steps.Line, (Pool.Steps.after steps).state.lines[i.1]? = some l ∧
      l.worker = worker ∧ l.work = none :=
  fun _ hi => idle_lines steps hm hi

/-- Once a line is not idle any more, because it has an action or its worker is lost, it is woken. -/
theorem idle_lines_are_woken (steps : List (Step J W)) (step : Step J W) (line : Nat) (wake : W)
    (h : (Pool.Steps.after steps).state.Idle line wake) :
    (Pool.Steps.after (steps ++ [step])).state.Idle line wake ∨
      .wake wake ∈ (step.run (Pool.Steps.after steps).state).flush.1 :=
  idle_or_woken steps step h

/-- A line that is told that there is nothing is idle, and is woken as it said, or as it said when it looked before. -/
theorem lines_with_nothing_are_idle (steps : List (Step J W)) (line : Nat) (wake : W) (gone : Bool)
    (h : ((Pool.Steps.after steps).state.look line wake gone).1 = .ok none) :
    ∃ w, (Pool.Steps.after (steps ++ [.look line wake gone])).state.Idle line w ∧
      (w = wake ∨ (Pool.Steps.after steps).state.Idle line w) :=
  look_none steps h

/-- A line that has an action is told of that one, however often it looks, and keeps it. -/
theorem lines_with_an_action_get_it (steps : List (Step J W)) (line : Nat) (wake : W) (gone : Bool)
    (l : Pool.Steps.Line) (work : Work) (hl : (Pool.Steps.after steps).state.lines[line]? = some l)
    (hw : l.work = some work) : ∃ (job : Job J) (devices : String),
      (Pool.Steps.after steps).state.jobs[work.job]? = some job ∧
      (Pool.Steps.after steps).state.look line wake gone =
        (.ok (some (job.to, devices)), (Pool.Steps.after steps).state) :=
  look_work steps wake gone hl hw

/-- A line that is told that it is gone is so from then on. It was already, or it had no action and either its worker was lost or its other
end had gone. -/
theorem lines_are_gone_for_a_reason (steps : List (Step J W)) (line : Nat) (wake : W) (gone : Bool)
    (e : String) (h : ((Pool.Steps.after steps).state.look line wake gone).1 = .error e) :
    (Pool.Steps.after (steps ++ [.look line wake gone])).state.lines[line]? = none ∧
    ((Pool.Steps.after steps).state.lines[line]? = none ∨ ∃ l : Pool.Steps.Line,
      (Pool.Steps.after steps).state.lines[line]? = some l ∧ l.work = none ∧
      (gone = true ∨ (Pool.Steps.after steps).state.members[l.worker]? = none)) :=
  look_error steps h

/-- What a line is told to run is an action that it has from then on, for whoever asked for it. If that said which devices it needs, the
line is told the names of those that the queue gave it, as the worker has them: with a space between those of one part, in order, and a
semicolon between parts. -/
theorem lines_run_what_they_were_given (steps : List (Step J W)) (line : Nat) (wake : W)
    (gone : Bool) (to : J) (devices : String)
    (h : ((Pool.Steps.after steps).state.look line wake gone).1 = .ok (some (to, devices))) :
    let next := Pool.Steps.after (steps ++ [.look line wake gone])
    ∃ (l : Pool.Steps.Line) (work : Work) (job : Job J) (items : List Platform.Item),
      next.state.lines[line]? = some l ∧ l.work = some work ∧
      (Pool.Steps.after steps).state.jobs[work.job]? = some job ∧ job.to = to ∧
      (l.worker, items) ∈ next.joined ∧
      (job.wanted.says = false → devices = "") ∧
      (job.wanted.says = true → ∃ parts : List (List Nat),
        let names := Platform.deviceNames items
        devices = ";".intercalate (parts.map fun ds => " ".intercalate (ds.map (names[·]!))) ∧
        parts.length = work.start.request.n_parts.toNat ∧
        ∀ (p : Nat) (ds : List Nat), parts[p]? = some ds → ds.Pairwise (· < ·) ∧
          ∀ d, d ∈ ds ↔ d < names.size ∧ work.start.gets[d]!.toNat = p + 1) := by
  obtain ⟨l, work, job, h1, h2, h3, h4, h5⟩ := look_gives steps line wake gone h
  obtain ⟨⟨items, h6, h7⟩, -⟩ := names_right _ h1
  refine ⟨l, work, job, items, h1, h2, h3, h4, h6, fun e => by simpa [e] using h5, fun e => ?_⟩
  rw [e, ite_eq_left rfl, h7] at h5
  exact h5 ▸ device_list _ _

/-- When a line says what came of its action, whoever asked for that one gets it, and nobody else gets anything. -/
theorem answers_go_to_who_asked (steps : List (Step J W)) (line : Nat) (l : Pool.Steps.Line)
    (work : Work) (hl : (Pool.Steps.after steps).state.lines[line]? = some l)
    (hw : l.work = some work) (performed : Execution.Performed) :
    ∃ job : Job J, (Pool.Steps.after steps).state.jobs[work.job]? = some job ∧
      (Pool.Steps.after (steps ++ [.finish line performed])).answers =
        (work.job, job.to, performed) :: (Pool.Steps.after steps).answers :=
  finish_answers steps hl hw performed

/-- Each answer that a step gives has a reason:
- whoever asked had left, or
- `MAX_LOST_WORKERS` workers went away while they ran the action, or
- a line that had it said what came of it, and that is the answer, or
- it had just arrived, and was refused: its names were too many, it makes no sense or no worker that is there could ever run it, or too many
  different requests wait already. -/
theorem answers_have_a_reason (steps : List (Step J W)) (step : Step J W) :
    let s := (Pool.Steps.after steps).state
    let next := Pool.Steps.after (steps ++ [step])
    ∀ a ∈ next.answers, a ∈ (Pool.Steps.after steps).answers ∨
      (a.2.2 = abandoned ∧ a.1 ∈ next.left) ∨
      (a.2.2 = tooManyLost MAX_LOST_WORKERS.toNat ∧
        next.failed.count a.1 = MAX_LOST_WORKERS.toNat) ∨
      (∃ (line : Nat) (l : Pool.Steps.Line) (work : Work), step = .finish line a.2.2 ∧
        s.lines[line]? = some l ∧ l.work = some work ∧ a.1 = work.job) ∨
      ∃ wanted left, step = .arrive a.2.1 wanted left ∧ a.1 = s.nextJob ∧
        ((∃ e, s.named wanted.asked.request maxAskedNames = .error e ∧
            a.2.2 = refused RPC_RESOURCE_EXHAUSTED e) ∨
          ∃ request names, s.named wanted.asked.request maxAskedNames = .ok (request, names) ∧
            ((a.2.2 = fitsNowhere ∧ s.queue.accepts request = false) ∨
              (a.2.2 = tooManyDifferent ∧ maxDifferent ≤ s.queue.lines.length))) := by
  intro s next a ha
  refine (why_answered steps step a ha).imp_right <| .imp_right <| .imp_right fun h => ?_
  cases step with
  | arrive to wanted left =>
    obtain ⟨h1, h2, rfl⟩ := h; exact .inr ⟨wanted, left, rfl, h2, admit_error h1⟩
  | finish line performed =>
    obtain ⟨l, work, h1, h2, h3, rfl⟩ := h; exact .inl ⟨line, l, work, rfl, h1, h2, h3⟩
  | _ => exact h.elim

/-- However often workers go away, an action takes at most `MAX_LOST_WORKERS` with it. -/
theorem no_action_takes_many_workers (steps : List (Step J W)) (id : Nat) :
    (Pool.Steps.after steps).failed.count id ≤ MAX_LOST_WORKERS.toNat :=
  lost_few steps id

/-- An action that was asked for by someone who has `left` does not wait for a worker, also if the one it had is lost: it has an answer, or
a worker has it. -/
theorem nothing_unwanted_waits (steps : List (Step J W)) : ∀ id ∈ (Pool.Steps.after steps).left,
    ∀ job : Job J, (Pool.Steps.after steps).state.jobs[id]? = some job → job.number = none :=
  fun _ hl _ hj => left_wait_not steps hl hj

end Pool

end Claims
