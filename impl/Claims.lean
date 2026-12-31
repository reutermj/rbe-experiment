module

public import asm.Sha256.Proofs
public import impl.Storage.Model.Proofs
public import impl.Store.Proofs

/-! What is proved of the server's code, and so what there is to review of it: the statements here,
and not their proofs, which are elsewhere. For each, ask whether it says what we want of the code
that runs, and whether what it assumes, before the `:`, is true whenever the server calls that code.

What is not proved is how the parts are put together:

- `impl.Cache` calls these functions, decodes requests and encodes replies. That its `Locked` takes
  each step of `Storage` under a lock, as `Storage.Steps` says, is one such thing.
- For the action cache, only its storage is covered.
- HTTP/2, gRPC and the messages have tests alone. -/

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

/-- `Write`: the same status, the same size committed, and the same blob stored, if any. `rs` are
all messages of the upload, which the server takes in one by one. Each has its true size, as the
decoder gives it. The model counts bytes in 64 bits and messages in 32, so there may be no more than
that. -/
theorem Write_is_the_models (cas : blob_map) (rs : Array WriteRequest) (out : WriteResponse)
    (hok : ∀ r ∈ rs, r.data = toBlob r.data.data) (hn : rs.size < 2 ^ 32)
    (hs : (rs.toList.map fun r => r.data.data.size).sum < 2 ^ 63) :
    let u := (rs.foldl (fun u r => u.add r (.ofByteArray r.data.data)) ({} : Store.Upload)).done
    let r := Store.verdict (cas_has cas u.resource) u
    Write cas rs rs.size.toUInt32 out =
      (r.1, match r.2 with
        | none => cas
        | some data => blob_map_put cas u.resource (toBlob data),
      if r.1 = RPC_OK then out.modify_committed_size fun _ => u.resource.size_bytes else out) :=
  Store.verdict_eq cas rs out hok hn (Store.bytesAfter_size rs ▸ hs)

/-! ## Memory and eviction

`limit` is the server's `--memory`, in bytes. `place` says which part of the storage a digest is in,
and may be anything. The words these are written in are in `impl.Storage.Threads`. -/

/-- Whatever calls any number of threads make, and in whichever order they take their steps: what is
stored never takes more memory than the limit. -/
theorem memory_stays_within_the_limit {n : Nat} {place : Digest → Fin n} {limit : Nat}
    {w : Storage.World n} {ts : Storage.Threads n} (h : Storage.Reachable place limit w ts) :
    w.bytes ≤ limit :=
  Storage.memory_within_the_limit h

/-- Calls that come one after another leave the storage with just the entries that the model's index
has after the same events, with groups started in between. So all of `server.Eviction` holds for it.
-/
theorem eviction_is_the_models {n : Nat} (place : Digest → Fin n) (limit : UInt64)
    (ops : List Storage.Op) (hs : ∀ op ∈ ops, op.small) (hlen : 2 * ops.length + 2 < 2 ^ 64) :
    ∃ events : Array index_event,
      events.toList.filter (fun e => e.kind != INDEX_START_GROUP) = ops.map Storage.Op.event ∧
      let w := ops.foldl (Storage.Op.run place limit.toNat) {}
      let ix := (index_run (index_new limit) events events.size.toUInt64).2
      (w.items.map Storage.entryOf).Perm (ix.entries.toList.take ix.n.toNat) := by
  obtain ⟨events, h1, -, h2⟩ := Storage.runs_the_model place limit ops hs hlen
  exact ⟨events, h1, h2.items⟩

/-- After any calls, one after another: looking up a key gives the data that is stored for it, if
any, and changes no data. -/
theorem lookups_give_what_is_stored {n : Nat} (place : Digest → Fin n) (limit : UInt64)
    (ops : List Storage.Op) (hs : ∀ op ∈ ops, op.small) (hlen : 2 * ops.length + 2 < 2 ^ 64)
    (key other : index_key) :
    let w := ops.foldl (Storage.Op.run place limit.toNat) {}
    let r := (Storage.useP place limit.toNat w.ledger.newest key).run w
    r.1.1 = w.data place key ∧ r.2.data place other = w.data place other := by
  obtain ⟨_, -, -, h⟩ := Storage.runs_the_model place limit ops hs hlen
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
  obtain ⟨_, -, -, h⟩ := Storage.runs_the_model place limit ops hs hlen
  exact ⟨(Storage.put_run _ key data hfit _ h.home h.ledger).ok,
    Storage.put_data _ key other data hfit _ h.home h.ledger⟩

end Claims
