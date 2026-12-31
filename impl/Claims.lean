module

public import asm.Sha256.Proofs
public import impl.ActionCache.Proofs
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
  to, for one. HTTP/2, gRPC and the messages have tests alone. -/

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
meanwhile here: in the server, a blob can go after it was looked up. `hcas` also assumes that a tree
refers to what we decode, as `tree_of` leaves that open. -/
theorem GetActionResult_is_the_models (ac : action_map) (cas : blob_map)
    (q : GetActionResultRequest) (out : ActionResult) (found : Option ByteArray)
    (blob? : Digest → Option ByteArray) (hcas : ActionCache.Ties cas blob?)
    (hac : ac.find q.action_digest = found.bind ActionCache.toModel)
    (hn : ∀ data r, found = some data → Messages.actionResultBlobs data = some r →
      r.files.size < 2 ^ 32 ∧ r.trees.size < 2 ^ 32) :
    let r := (ActionCache.get (ActionCache.recorded blob?) (ActionCache.find found)).run []
    ∃ result, GetActionResult ac cas q out = (r.1.1, result) ∧
      if r.1.1 = RPC_OK then
        ActionCache.toModel r.1.2 = some result ∧
          ∀ d, result_refers_to cas result d = true → d ∈ r.2
      else result = out :=
  ActionCache.get_is_the_models hcas ac q out found hac hn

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
  obtain ⟨hh, hl, -⟩ := Storage.ready place limit ops hs hlen
  exact Storage.put_leaves hfit hh hl (Storage.even_after place limit ops hs hlen)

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
  exact ⟨(Storage.put_run _ key data hfit _ h.home h.ledger).ok,
    Storage.put_data _ key other data hfit _ h.home h.ledger⟩

end Claims
