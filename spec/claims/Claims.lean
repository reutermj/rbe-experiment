module

public import impl.proofs.asm.Sha256
public import impl.proofs.ActionCache
public import impl.proofs.Inputs
public import impl.proofs.Nodes
public import impl.proofs.Outputs
public import impl.proofs.Placement.Model
public import impl.proofs.Plain
public import impl.proofs.Pool
public import impl.proofs.Schedule
public import impl.proofs.Shards
public import impl.proofs.Shared
public import impl.proofs.Storage.Groups
public import impl.proofs.Store

/-! What is proved of the server's code, and so what there is to review of it: the statements here, and not their proofs. Most of those are
below `impl/proofs/`, and the few lines that follow a statement here are proof as well. For each, ask whether it says what we want of the
code that runs, and whether what it assumes, before the `:`, is true whenever the server calls that code.

What is not proved is said here and at the top of the sections below.

What is not proved:

- How the parts are put together. `impl.Cache` calls these functions, decodes requests, encodes replies and cuts blobs into the pieces that
  `Read` sends. That its `Locked` takes each step of `Storage` under a lock, as `Storage.Steps` says, is one such thing.
- That what the storage has is some `cas` of the model's. The theorems about the CAS take one, and compare one call at a time. When calls
  overlap there may be none: `FindMissingBlobs` looks digests up one by one while others store and evict.
- Anything about calls that overlap but the limit on memory: which entries go, whether storing succeeds, and what lookups give.
- Memory for anything but what is stored: uploads in progress take up to the size of a blob each, and replies take some. And that an entry
  takes about `Storage.overhead` bytes beside its data: `//impl:overhead_test` measures 180 to 195 for entries of 100 bytes, with pages of
  4096 bytes, where the server counts 256, and fails at 16 more. Larger entries take more than is counted, as the allocator has blocks
  of some sizes only: 657 to 698 for 2100 bytes, 732 to 773 for 2025, which is just above the size of a block, and 2.8 KB for
  100,000. Where the system gives large pages, all of a large block counts: 17 KB for 100,000, on a quiet machine. So the server may
  have more memory than its limit says, by up to about a fifth, just above a block size.
- That the processor, the assembler and the linker do with the assembly what Kraken says of its program, and that compiled Lean calls it
  with objects as `spec.assumptions.LeanObject` has them. And that the processor has the instructions, which `impl.asm.Sha256.Call` asks
  the system for.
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
theorem hash_is_sha256 (b : Blob) (hb : b.size.toNat = b.data.size) :
    Sha256.hash b.data = sha256 b :=
  Sha256.hash_eq b hb

section
open Kraken.X64 Std.ExtHashMap LeanObject

/-- How a call passes its four arguments: the address `a` of the state in `rdi`, the address `d` of the data in `rsi`, and the numbers `i`
and `n` in `rdx` and `rcx`.

Why: these are the first four registers for arguments in the calling convention of x86-64 Unix, and compiled Lean passes an object by its
address. -/
def Passes (a d : BitVec 64) (i n : USize) (before : MachineData) : Prop :=
  before.regs.rdi.toBitVec = a ∧ before.regs.rsi.toBitVec = d ∧ before.regs.rdx.toNat = i.toNat ∧ before.regs.rcx.toNat = n.toNat

/-- The memory of a call that the assembly does in place. It has five parts, and `⋆` says that they do not overlap:
1. The reference count of the state, which is 1.
2. The size and the bytes of the state.
3. The size and the bytes of the data.
4. The constants of the program, after its code. `M.At a` is the part with the bytes `M` at address `a`.
5. `R`, which is all else there is.

Not covered: the count of the data. It is in `R`, as other threads may change it at any time. -/
def Memory (state data : ByteArray) (a d : BitVec 64) (constants : BitVec 64) (R : DataMem → Prop) : DataMem → Prop :=
  HasCount a 1 ⋆ HasBytes a state ⋆ HasBytes d data ⋆ Eq (Sha256.Asm.constants.At constants) ⋆ R

/-- If nobody else has the state, and it has 32 bytes, and there are `n` blocks of `data` from byte `i` on, and `n` is not 0, then the
assembly puts the new state where the old one was:
1. It returns to its caller, with the address of the state.
2. The array at that address is now `blocksPlain state data i n`, and its count is still 1.
3. The data, the constants and `R` are as they were, and so are the stack and the registers that the caller relies on.
4. It uses nothing of `R`. In Kraken, a load or a store where there is no memory has no result, and `R` may be that there is none.
5. On the way it writes no byte but the 32 of the state (`step`).

Why: `blocksPlain` is what Lean's proofs say that the call gives. The fifth is there because the others speak of memory when the call is
over: a program that changes a byte of `data`, or a count, and puts it back would satisfy them, and another thread that reads or changes it
meanwhile would go wrong.

Not covered: that the processor does what Kraken says, that the constants are where the program has them, and that Lean calls it like this.
How long it takes is not covered either. And Kraken's memory stands still but for what the program does, so this takes for granted that no
other thread changes the count, the state or the data during the call. That is so: with a count of 1 nobody else refers to the state
(`LeanObject.rcOffset`), and nobody changes `data` while it is lent. Its count may change, and is in `R`. -/
theorem assembly_computes_blocks [Kraken.WellFormedLayout Sha256.Asm.program] (state data : ByteArray) (i n : USize) (a d : BitVec 64)
    (ra : Int64) (R : DataMem → Prop) (h : state.size = 32 ∧ n ≠ 0 ∧ i.toNat + 64 * n.toNat ≤ data.size) :
    let constants := (Sha256.Asm.program.toExecutable.labels.label! ".Lconstants").toBitVec
    let inState (x : BitVec 64) := (x - (a + .ofNat 64 dataOffset)).toNat < 32
    Kraken.CallSpec (step inState) Sha256.Asm.program (some "rbe_sha256_blocks_bytes") ra
      (fun before => SysV.Call 0 (Memory state data a d constants R) ra before ∧ Passes a d i n before)
      (fun before after => SysV.Ret 0 (Memory (Sha256.Asm.blocksPlain state data i n) data a d constants R) ra before after ∧
        SysV.RetU64 after a)
      (by decide +kernel) :=
  Sha256.Asm.program_returns state data i n a d ra R h

/-- Every other call the assembly hands on to the compiled `blocksPlain`:
1. These are the calls with a count that is not 1, a state that has not 32 bytes, no blocks, or blocks that are not all there.
2. It jumps to the symbol of `blocksPlain`.
3. The machine is then as it was at the call, with the same arguments, stack and memory, but for `rax` and the flags.
4. On the way it writes nothing at all (`step`).

Example: if `data` has 100 bytes, then `i = 0` and `n = 2` is such a call, as two blocks have 128.

Why: no function expects anything of `rax` and the flags, so `blocksPlain` runs as if it had been called itself. The fourth is there because
the third speaks of memory at the jump alone: with a count that is not 1, other threads may read the state and change its count at any time,
so that writing to either does harm, even if it is put back. With the claim above it also says that nothing is written unless the count
is 1.

Not covered: what the compiled `blocksPlain` does then, which is Lean's compiler's to get right. And Kraken's memory stands still but for
what the program does, so this takes for granted that the count does not change during the call. A count of 1 does not, as only who refers
to an object changes its count, and with that count it is the program alone. Another count may, if other threads have the state. That does
no harm: the program reads the count once, with its first instruction, and hands the call on if that was not 1, whatever the count is
later. That it reads it once is to be seen in `impl/asm/Sha256.lean`, and is not proved. The state and the data may be one object here, or
overlap. -/
theorem assembly_hands_on_the_rest [Kraken.WellFormedLayout Sha256.Asm.program] (state data : ByteArray) (i n : USize) (a d : BitVec 64)
    (count : Int32) (h : ¬(count = 1 ∧ state.size = 32 ∧ n ≠ 0 ∧ i.toNat + 64 * n.toNat ≤ data.size)) :
    let nowhere (_ : BitVec 64) := False
    Kraken.CallSpec (step nowhere) Sha256.Asm.program (some "rbe_sha256_blocks_bytes")
      (Sha256.Asm.program.toExecutable.labels.label! "rbe_sha256_blocks_plain")
      (fun before => (∃ R, before.dmem =⋆ HasCount a count ⋆ HasBytes a state ⋆ R) ∧ (∃ R, before.dmem =⋆ HasBytes d data ⋆ R) ∧
        Passes a d i n before)
      (fun before after => after = { before with regs := { before.regs with rax := after.regs.rax }, status := after.status })
      (by decide +kernel) :=
  Sha256.Asm.program_hands_on state data i n a d count h

/-- There are calls that the two claims above are about:
1. The program can be put into memory.
2. Wherever it is, there is a call with the memory of `assembly_computes_blocks`, for every state and data that fit into half of memory.

Why: both claims begin with what they ask of a call. If nothing could be like that, they would be true of any program. -/
theorem assembly_can_be_called : Nonempty (Kraken.WellFormedLayout Sha256.Asm.program) ∧
    ∀ [Kraken.WellFormedLayout Sha256.Asm.program] (state data : ByteArray) (i n : USize) (ra : Int64),
      state.size + data.size < 2 ^ 63 → ∃ a d R before,
        SysV.Call 0 (Memory state data a d (Sha256.Asm.program.toExecutable.labels.label! ".Lconstants").toBitVec R) ra before ∧
          Passes a d i n before :=
  ⟨⟨Sha256.Asm.layout⟩, Sha256.Asm.call_exists⟩

end

/-- The server takes the processor to have the assembly's instructions if the text of `/proc/cpuinfo` says so, and else not:
1. What counts is the first line that starts with `flags`. Without one the answer is no.
2. That line has to have `ssse3` and `sha_ni`, each as a word between spaces.

Example: `flags : fpu sse2 ssse3 sha_ni` is enough, and `flags : fpu sse2 sha_ni` is not.

Why: the assembly uses SSE2, which is part of every x86-64 processor, `pshufb` and `palignr`, which are SSSE3, and the SHA instructions.
Linux has a line for each processor, with these names.

Not covered: that the system says what is so, and that no more than the first 16 KiB of the file are looked at. With a wrong answer the
program ends at an instruction that is not there, or is slower: it computes no other hash. -/
theorem instructions_are_those_listed (text : String) :
    Sha256.Asm.offers text = true ↔ ∃ before line after, text.splitOn "\n" = before ++ line :: after ∧
      (∀ other ∈ before, other.startsWith "flags" = false) ∧ line.startsWith "flags" = true ∧
      ∀ set ∈ ["ssse3", "sha_ni"], set ∈ line.splitOn " " :=
  Sha256.Asm.offers_iff text

/-! ## Answers of the CAS

`cas` is the model's store. The server looks blobs up in its storage, and these say that its answer is the model's if what it found is what
`cas` has. -/

/-- `FindMissingBlobs`: the model lists the digests that the server does, in the same order. `has` is what the server looks up. -/
theorem FindMissingBlobs_is_the_models (cas : blob_map) (has : Digest → Bool)
    (hhas : ∀ d, has d = Cas.has cas d) (ds : Array Digest) (hn : ds.size < 2 ^ 32) :
    let r := Cas.FindMissingBlobs cas { blob_digests := ds, n_blob_digests := ds.size.toUInt32 }
    r.missing_blob_digests.toList.take r.n_missing_blob_digests.toNat =
      (ds.filter (!has ·)).toList := by
  obtain ⟨-, h1, h2⟩ := Store.FindMissingBlobs_lists cas has hhas ds hn
  intro r
  rw [show r.n_missing_blob_digests.toNat = _ from h1]; exact h2

/-- `Read`: the same status, and the same bytes on success. `b` is the blob that the server found. -/
theorem Read_is_the_models (cas : blob_map) (q : ReadRequest) (out : ReadResponse)
    (b : Option ByteArray)
    (hb : (if q.resource = Digest.of Blob.empty then some Blob.empty else cas.find q.resource) =
      b.map toBlob)
    (hsize : ∀ data, b = some data → data.size < 2 ^ 63) :
    Cas.Read cas q out = ((Store.readFrom b q).1,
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
    let u := (rs.foldl (fun u r => u.add r.1 r.2) ({} : Store.PartialUpload)).done
    let r := Store.verdict (Cas.has cas u.resource) u
    Cas.Write cas (rs.map message) rs.size.toUInt32 out =
      (r.1, match r.2 with
        | none => cas
        | some data => blob_map_put cas u.resource (toBlob data),
      if r.1 = RPC_OK then out.modify_committed_size fun _ => u.resource.size_bytes else out) := by
  have h := Store.verdict_eq cas (rs.map message) out
    (fun r hr => by obtain ⟨x, -, rfl⟩ := Array.mem_map.mp hr; rfl) (by simpa using hn)
    (Store.bytesAfter_size (rs.map message) ▸ by
      simpa [Function.comp_def, message, toBlob] using hs)
  rw [Array.foldl_map, Array.size_map] at h
  simp only [Store.PartialUpload.add_eq]
  exact h

/-- What `Write` stores is no larger than the limit that `GetCapabilities` gives, which `Read` relies on. The only other blobs that come
into the storage are those of actions, for which there is `stored_outputs_are_not_too_large`. `is` says whether the blob is there already.
-/
theorem stored_blobs_are_not_too_large (is : Bool) (rs : Array (WriteRequest × Bytes))
    (data : ByteArray)
    (h : (Store.verdict is (rs.foldl (fun u r => u.add r.1 r.2) ({} : Store.PartialUpload)).done).2 =
      some data) :
    data.size ≤ MAX_CAS_BLOB_SIZE_BYTES.toUInt64.toNat := by
  refine Store.verdict_size is (rs.map message) data ?_
  rw [Array.foldl_map]
  simp only [Store.PartialUpload.add_eq] at h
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
    ∃ result, ActionCache.GetActionResult ac cas q out = (r.1.1, result) ∧
      if r.1.1 = RPC_OK then
        ActionCache.toModel r.1.2 = some result ∧
          ∀ d, ActionResult.refers_to cas result d = true → d = Store.emptyDigest ∨ d ∈ r.2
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
          ((ActionCache.UpdateActionResult ac { action_digest := d, action_result := result } out).1, [data])
        else (RPC_RESOURCE_EXHAUSTED, [data])) ∧
    ∀ result, ActionCache.toModel data = some result →
      let r := ActionCache.UpdateActionResult ac { action_digest := d, action_result := result } out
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
are written in are in `spec.claims.Storage.Threads`. -/

/-- What an entry takes besides its data is the same number in the model. -/
theorem overhead_is_the_models : Storage.overhead = ENTRY_OVERHEAD.toNat := rfl

/-- The entries of a part are spoken of as a list, `Entries.toList`, with the keys of the model. A table has keys of its own inside, so
that list is made from it. Looking a key up in the table finds an entry if the list has it, and only then. -/
theorem entries_are_what_lookups_find (es : Entries) (key : index_key) (e : Entry) :
    (key, e) ∈ es.toList ↔ es[key]? = some e :=
  Entries.mem_toList_iff_getElem?_eq_some

/-- And no key is in the list twice. -/
theorem entries_have_each_key_once (es : Entries) : es.toList.Pairwise fun a b => a.1 ≠ b.1 :=
  Entries.distinct_keys_toList.imp fun h he => by simp [he] at h

/-- Whatever calls any number of threads make, and in whichever order they take their steps: what is stored never takes more memory than the
limit. -/
theorem memory_stays_within_the_limit {n : Nat} {place : Digest → Fin n} {limit : Nat}
    {w : Storage.World n} {ts : Storage.Threads n} (h : Storage.Reachable place limit w ts) :
    w.bytes ≤ limit :=
  Storage.memory_within_the_limit h

/-- For calls that come one after another, there is one history of the model's index, with groups started in between, that the storage
follows: after the first `k` calls, for every `k`, it has the entries that the index has `upTo k` events into that history, and no others.
So what `spec.requirements.Eviction` says of which entries are there, and of what one more call does to them, holds for it. -/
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
is such that what is stored afterwards, half the limit and the size of `d` are together more than the limit. So if `d` is small, more than
half the limit is stored still. If `d` is larger than half the limit, this says nothing. How much less than half goes at a time is tuning,
which nothing here says.
An entry may be as large as the limit, so its size has to be in the bound: what fills a group may be of any size, and a group goes as a
whole. -/
theorem eviction_leaves_most {n : Nat} (place : Digest → Fin n) (limit : UInt64)
    (ops : List Storage.Op) (hs : ∀ op ∈ ops, op.small) (hlen : 2 * ops.length + 2 < 2 ^ 64)
    (key : index_key) (data : ByteArray) (hfit : Storage.memoryOf data ≤ limit.toNat) :
    let w := ops.foldl (Storage.Op.run place limit.toNat) {}
    let r := (Storage.putP place limit.toNat key data).run w
    (∃ other, other ≠ key ∧ w.data place other ≠ none ∧ r.2.data place other = none) →
    ∃ other d, other ≠ key ∧ w.data place other = some d ∧ r.2.data place other = none ∧
      limit.toNat < r.2.bytes + limit.toNat / 2 + Storage.memoryOf d := by
  obtain ⟨hh, hl, hw, -⟩ := Storage.ready place limit ops hs hlen
  dsimp only
  intro evicts
  obtain ⟨other, d, h1, h2, h3, h4⟩ := Storage.put_leaves hfit hh hl hw (Storage.even_after place limit ops hs hlen) evicts
  exact ⟨other, d, h1, h2, h3, by omega⟩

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

/-- The walk ends as the model's `Inputs.check` does: with all inputs, or with a blob missing, or because the inputs are invalid. Which
blob it names first is left open: `missing_inputs_are_named` says that each one named is missing, and needed. It may also find them too
large, which the model does not know of: the next two theorems say when. -/
theorem inputs_are_the_models (cas : blob_map) (blob? : Digest → Option ByteArray)
    (hcas : Execution.Ties cas blob?) (fits : Execution.Size → Bool) (root before : Digest)
    (old : uint32_t) :
    let found := Execution.inputs (m := Id) blob? fits root
    let model := Inputs.check cas root before old
    match found.missing[0]? with
    | some _ => model.1 = INPUTS_MISSING
    | none => match found.refused with
      | none => model.1 = INPUTS_COMPLETE
      | some .malformed | some .tooMany => model.1 = INPUTS_INVALID
      | some .tooLarge => True := by
  have h := Execution.inputs_answer blob? fits root hcas before old
  dsimp only at h ⊢
  cases hm : (Execution.inputs (m := Id) blob? fits root).missing[0]? with
  | some digest => rw [hm] at h; exact h.1
  | none => rw [hm] at h; exact h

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
- That hashes do not collide. And that no two entries of a directory have the same name, which the file system sees to.
- That a command which is run ends, or is ended after its timeout or when it is told to stop, with all that it started.
  `impl/ExecutionTest.lean` runs one that does not end and ones that start others, and checks that the answer comes in time.
  `tests/e2e/NodesTest.lean` has commands told to stop that would go on for minutes, and checks that Bazel has its answer in time. No
  test looks whether what a command started is gone. -/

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
blob is a file in it or any `Tree` that `IsTree` allows for it. For a blob, the status says which it was (`Execution.refusalFor`):
`INVALID_ARGUMENT` if the blob is too large, and `RESOURCE_EXHAUSTED` if it is not, so that there was no room.
`spec.claims.Statuses` says what Bazel does after each. -/
theorem outputs_fail_for_a_reason (room : ByteArray → Bool)
    (left : List (String × Execution.Node)) (before : Messages.Outputs)
    (stored stored' : Execution.Stored) (failure : Execution.Failure)
    (h : Execution.runOutputs (Execution.storeOutputs (Execution.Node.disk room) left before)
      stored = (.error failure, stored')) :
    failure.1 ≠ RPC_OK ∧ ∃ output ∈ left, output.2 ≠ .nothing ∧
      (¬Execution.CanBeOutput Execution.maxDepth output.2 ∨
        ∃ data, Execution.IsBlobOf data output.2 ∧
          (Execution.IsSmall data → room data = false) ∧ failure.1 = Execution.refusalFor data) :=
  Execution.storeOutputs_error left before stored stored' failure h

/-- What a command wrote to its standard output and its standard error is a blob that `store` is given. If it is not too large and there is
room, it is stored under its digest. If not, nothing is stored, and the action ends with the status that `Execution.refusalFor` says, as for
an output. -/
theorem what_a_command_wrote_is_stored_or_refused_for_a_reason (room : ByteArray → Bool) (path : String)
    (data : ByteArray) (stored : Execution.Stored) :
    let run := Execution.runOutputs (Execution.store (Execution.Node.disk room) path data) stored
    (Execution.IsSmall data ∧ room data = true ∧
        run = (.ok (Execution.digestOf data), (Execution.digestOf data, data) :: stored)) ∨
      (¬(Execution.IsSmall data ∧ room data = true) ∧ ∃ why, run = (.error (Execution.refusalFor data, why), stored)) :=
  (Execution.run_store path data stored).imp (fun h => ⟨h.1.1, h.1.2, h.2⟩) id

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
    Placement.is_good shape free request given = true ∧ given.size = shape.n_devices.toNat :=
  ⟨Placement.place_gives shape free request given h, Placement.place_size h⟩

/-- For a valid request it gives none only if there are none that do: such an action never waits while it would fit. With all devices
`free`, that is an action that can never run on this worker. If a request is not valid, `none` says nothing: it may ask for more parts than
we look for. -/
theorem place_finds_what_does (shape : worker_shape) (free : Array Bool) (request : device_request)
    (hs : shape_valid shape = true) (hr : request_valid request = true)
    (h : Placement.place shape free request = none) (given : Array UInt32) :
    Placement.is_good shape free request given = false :=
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
    (other : Array UInt32) (does : Placement.is_good shape free request other = true)
    (without : Placement.breaks_no_group shape free other = true) :
    Placement.breaks_no_group shape free given = true :=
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
      Placement.is_good fourGpus free request given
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
      Placement.breaks_group fourGpus free given group
    let none (free : Array Bool) (given : Array UInt32) := Placement.breaks_no_group fourGpus free given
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
      Placement.is_good worker #[true, true, true, true] request given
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

The actions and workers around it are in the section "Actions and workers". -/

open Schedule

/-- What starts came with that request, and gets devices of its worker that do for it. -/
theorem starts_get_what_they_asked_for (events : List Event) : ∀ s ∈ (after events).starts,
    (s.action, s.request) ∈ (after events).arrived ∧
    Placement.is_good s.worker.shape (allFree s.worker.shape) s.request s.gets = true :=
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
`MAX_OVERTAKEN` times holds devices on one worker, which younger ones do not get, unless `MAX_HOLDS` older ones hold some already on workers
that could run it. Younger ones still get all others, and may go on to overtake it with these. `Schedule.Hold` has the worker and the
devices, and `busy` says how many of these some action has.

What is held on workers that could not run an action does not keep it from holding devices. So an action that one worker alone could run,
as each of those is that an action on several machines is for its machines (`impl.Pool`), holds devices there once it was overtaken
so often, unless `MAX_HOLDS` older ones hold devices of that very worker, which go first there in any case. Its other machines wait
for that one with nothing to do, so it is not to wait for what others hold elsewhere: `impl.ScheduleTest` has that as a story.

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
    (gets : Array UInt32) (ok : Placement.is_good w.shape w.free request gets = true) :
    ∃ older hold, older < action ∧ (after (events ++ [.start])).holds older hold ∧
      hold.worker = w.id ∧ ∃ d < w.shape.n_devices.toNat, gets[d]! ≠ 0 ∧ hold.gets[d]! ≠ 0 :=
  waits_for_a_reason events h hw hr hs ok

/-- An action that waits and was overtaken `MAX_OVERTAKEN` times, by younger ones that started on workers that could run it, holds devices
if there is such a worker now. Or an older one does that asks for the same, and so goes first. Or `MAX_HOLDS` older ones do, each on a
worker that could run this one: so this may be so of many, but the oldest that some worker could run holds some itself, and so does one
for which no `MAX_HOLDS` older ones hold devices where it could run. -/
theorem what_is_overtaken_often_holds_devices (events : List Event) (action : Nat)
    (request : device_request) (h : (after (events ++ [.start])).waits action request)
    (often : MAX_OVERTAKEN ≤ (after (events ++ [.start])).starts.countP
      fun s => action < s.action && couldRun s.worker.shape request)
    (w : Worker) (hw : w ∈ (after (events ++ [.start])).queue.workers)
    (could : couldRun w.shape request = true) :
    (∃ first hold, first ≤ action ∧ (after (events ++ [.start])).waits first request ∧
      (after (events ++ [.start])).holds first hold) ∨
    ∃ olders : List Nat, olders.length = MAX_HOLDS ∧ olders.Pairwise (· ≠ ·) ∧
      ∀ o ∈ olders, o < action ∧ ∃ hold, (after (events ++ [.start])).holds o hold ∧
        ∃ v ∈ (after (events ++ [.start])).queue.workers, v.id = hold.worker ∧ couldRun v.shape request = true :=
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
        Placement.is_good w.shape (allFree w.shape) request hold.gets = true :=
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
    (gets : Array UInt32) (ok : Placement.is_good s.worker.shape s.worker.free request gets = true) :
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
    (other : Array UInt32) (does : Placement.is_good v.shape (v.open holds) request other = true)
    (without : Placement.breaks_no_group v.shape (v.open holds) other = true) :
    Placement.breaks_no_group w.shape (w.open holds) gets = true :=
  find_breaks_none one h hv ha does without hs

/-- What `open` says of a worker. -/
theorem open_devices_are_free_and_not_held (w : Worker) (holds : List Hold)
    (hw : w.holders.size = w.shape.n_devices.toNat) (d : Nat) (hd : d < w.shape.n_devices.toNat) :
    (w.open holds)[d]! = true ↔
      w.free[d]! = true ∧ ¬∃ h ∈ holds, h.worker = w.id ∧ h.gets[d]! ≠ 0 :=
  open_says hw holds hd

/-- An action is let in if its request is valid, and some worker that is there could run it. -/
theorem accepts_what_could_run (events : List Event) (request : device_request) :
    (after events).queue.accepts request = true ↔ request_valid request = true ∧
      ∃ w ∈ (after events).queue.workers, couldRun w.shape request = true :=
  accepts_iff _ _

/-- What `couldRun` says of a worker: there are devices that do, if they are all free. -/
theorem couldRun_says_if_it_could (shape : worker_shape) (request : device_request)
    (hs : shape_valid shape = true) (hr : request_valid request = true) :
    couldRun shape request = true ↔
      ∃ gets : Array UInt32, Placement.is_good shape (allFree shape) request gets = true :=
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
  sections "Devices for an action" and "Which action runs next" say of any devices: it does so on threads. That has tests, also with
  Bazel. What it asks with is all of the machine's devices: `spec.claims.Platform` says so. When it begins and stops, and what it ends
  with, is in `spec.claims.Group` and `spec.claims.Combine`.
- That an action which has its machines begins some time. On each machine it waits like any that asks for all devices, behind those that
  waited there before, and the claims of "Which action runs next" are about that. But while it waits for one machine it has the others, with
  nothing running there. If eight older actions hold devices of such machines, and the last machine always has something to do, then nothing
  moves until whoever asked leaves.
- That the machines it gets have little else to do. They are the first that do.

`spec.claims.Machines` says what `Nodes.shapeOf` and `Nodes.requestOf` make, which the theorems here are written with: each machine
is a device in the groups of the places that it says, and a request asks for so many in one place of the type that the action
names. -/

section Nodes

open Nodes

/-- The machines that an action gets do for what it asks, of those that are `free`, and are as many as it asks for. `named` are the names
of those that `gets` has, and they are different ones. -/
theorem machines_do (nodes : List Node) (free : Node → Bool) (g : Gang) (names : List String)
    (few : nodes.length ≤ maxNodes) (unlike : (nodes.map (·.name)).Nodup) (h : find nodes free g = some names) :
    names.Nodup ∧ names.length = g.count ∧
    ∃ gets, Placement.is_good (shapeOf (nodes.map (·.location))) (nodes.map free).toArray
        (requestOf (nodes.map (·.location)) g.count g.within) gets = true ∧
      names = named nodes gets :=
  ⟨find_nodup unlike h, find_count (Nat.lt_of_le_of_lt few few_enough) h, find_gives h⟩

/-- It gets none only if none do, for a machine or more. The machines are no more than twice `maxNodes`, and none is in more than
`maxDepth` places: `machines_are_within_limits` says that this is so of those that are there with those that went of late, which is
all that `find` is ever asked about. Then the shape that is made of them is valid, and so is the request. -/
theorem machines_are_found (nodes : List Node) (free : Node → Bool) (g : Gang)
    (many : nodes.length ≤ 2 * maxNodes) (shallow : ∀ n ∈ nodes, n.location.length ≤ maxDepth)
    (asks : g.count ≠ 0) (few : g.count ≤ nodes.length) (h : find nodes free g = none)
    (gets : Array UInt32) :
    Placement.is_good (shapeOf (nodes.map (·.location))) (nodes.map free).toArray
      (requestOf (nodes.map (·.location)) g.count g.within) gets = false :=
  find_none many shallow asks few h gets

/-- Whatever happens, there are at most `maxNodes` machines, and as many that went and are remembered, and none of them is in more
than `maxDepth` places. -/
theorem machines_are_within_limits (events : List Nodes.Event) :
    (Nodes.after events).nodes.length ≤ maxNodes ∧ (Nodes.after events).gone.length ≤ maxNodes ∧
      (∀ n ∈ (Nodes.after events).nodes, n.location.length ≤ maxDepth) ∧
      ∀ g ∈ (Nodes.after events).gone, g.1.location.length ≤ maxDepth :=
  have h := after_shallow events
  ⟨(after_sound events).few, h.fewGone, h.nodes, h.gone⟩

/-- So of the machines that are there, alone or with those that went of late, which is all that `find` is asked about, it gets none
only if none do. -/
theorem machines_that_are_there_are_found (events : List Nodes.Event) (soon : Bool) (free : Node → Bool) (g : Gang)
    (asks : g.count ≠ 0) :
    let nodes := (Nodes.after events).nodes ++ if soon then (Nodes.after events).gone.map (·.1) else []
    g.count ≤ nodes.length → find nodes free g = none → ∀ gets : Array UInt32,
      Placement.is_good (shapeOf (nodes.map (·.location))) (nodes.map free).toArray
        (requestOf (nodes.map (·.location)) g.count g.within) gets = false := by
  intro nodes few h gets
  obtain ⟨h1, h2, h3, h4⟩ := machines_are_within_limits events
  refine machines_are_found nodes free g ?_ (fun n hn => ?_) asks few h gets
  · cases soon <;> simp only [nodes, List.length_append, List.length_map, List.length_nil, if_true, Bool.false_eq_true, if_false] <;> omega
  · rcases List.mem_append.mp hn with hn | hn
    · exact h3 n hn
    · cases soon
      · cases hn
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hn
        exact h4 x hx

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
is given any. One that could have no machines even so is thus in nobody's way. Usually that is one which waits for a machine that went, but
it is not proved that no other waits so. -/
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
    ∀ count within id, (s.arrive count within).1 = some id →
      (s.arrive count within).2.waiting = s.waiting ++ [({ id, count, within } : Gang)] :=
  ⟨grant_keeps s, fun count within id h => arrive_last s count within id h⟩

/-- An action that is done has no machine any more, and the others have theirs. -/
theorem done_gives_machines_back (s : State) (id : Nat) :
    (∀ n ∈ (s.release id).nodes, n.gang ≠ some id) ∧
    ∀ (i : Nat) (n : Node), s.nodes[i]? = some n → n.gang ≠ some id →
      (s.release id).nodes[i]? = some n :=
  (release_right s id).2

end Nodes

/-! ## One action on its machines, and what it ended with

`spec.claims.Group` has what is proved of when an action begins on its machines, is stopped, and has its answer, and
`spec.claims.Combine` of what it ended with, from how it ended on each machine. They are written as properties in C, like those of
`spec/requirements/`: each is a function that returns `true` for every argument. -/

/-! ## What a client is told before the answer

`spec.claims.Progress` has what is proved of what whoever asked for an action is told while it waits and runs, as properties in C.
`who_arrives_hears_that_it_waits_unless_answered` below says when the queue is heard to say that an action waits. -/

/-! ## Actions and workers

The actions and workers of one platform, as `impl.Pool` has them. `Pool.Steps.after steps` is what came of any steps, one after the other:
actions that `arrive` and that nobody wants any more, lines of workers that `join`, that `look` for an action, and that `finish` it or
`fail`, and `expire`, which looks whether the time is over for workers that went. Each step is taken with the platform's lock held, so
whatever the server's threads do is some such steps, in the order in which they got the lock. The steps here may be any, also ones that
`impl.Pool` never takes, at any times: `now` in a step is what the clock said, in milliseconds.

`state` is what the server has, `jobs` in it the actions without an answer, `went` what the workers had that went of late, each with the
time that it went. A worker that comes back is another worker here, with another number, and what is remembered of the one that went
stays until its time is over: that is a choice. So a worker may count twice for a while for whether an action may wait, which lets
nothing in that it could not run. And `Has worker place work` says that a line of a worker has an action, or its inbox. The rest of what
comes of steps is written down for these theorems alone: `arrived` and `joined`, all actions and workers that ever came, `answers`,
`failed`, the action of each line that went away once it had begun, `left`, the actions that whoever asked for has left, and `lost`,
what the workers that went away called themselves, the last one first.

Not proved:

- That `impl.Pool` takes the step `expire` every now and then while a worker that went is remembered, which it does with a thread for
  each platform; that it remembers them for a quarter of an hour (`Pool.new` is given `Nodes.grace`, which `spec.claims.Waiting` says
  is that, and tests less); and that its clock does not go back. These are about threads and the clock, of which Lean proves
  nothing. The time of a step is read just before its lock is taken: so the times of two steps may be the other way round than the
  steps, by as long as one waited for the lock. No theorem here needs them in order. The thread ends when nothing is remembered:
  `who_waits_could_run` says that nothing waits in vain then.
- That `Pool.Site.step` takes each step with the lock, does what is in `out`, and has let nobody in before that is done. And that the lock,
  promises and wakers do what Lean and `socket.c` say.
- That a line that is woken looks again, that it says that it is done, and that a worker has as many lines as it can have actions. An inbox
  is for the next line that looks, and there has to be one.
- That `impl.Pool` has each answer told with the properties of the action that it is for: `Pool.run` hands the answer to `worded`
  with `Platform.linesOf` of the properties that a worker has to have, in one line without a choice, on the thread of the call.
  `//impl:pool_test` has a platform without workers and a request that fits nowhere, and reads the words.

`spec.claims.Platform` says what `Asked.request` and `Platform.shapeOf` make of what was asked for and of what a worker has, which are
used here as they are, and that `Platform.deviceNames` has the names in the order of the devices of the shape.

Left unproved though it could be proved, each for less work and not because it has to be so:

- `who_waits_could_run` is only for fewer than `maxGone` workers remembered. With that many, the oldest is forgotten early, and an
  action that waited for it waits in vain until the next `expire`, which the thread takes some seconds later. To close it, a step
  that forgets early would have those give up at once, as `expire` does.
- Nothing limits how many actions wait, so the part of `expire` that goes through them with the lock takes as long as there are
  many. To close it, it would go through the different requests that wait, of which there are at most `maxDifferent`.
- `answers_have_a_reason` says of an action that is told `workersWent` when a worker goes only that no worker could run it
  afterwards, and not that the worker which went had it. -/

section Pool

open Pool.Steps

variable {J W : Type}

/-- The queue is one of the section "Which action runs next", with a `start` after all else that happened. So all that is said there holds
of it, and an action that waits has a reason to. One more step only adds to what happened: so what is said there of all that ever started,
as how many overtook an action, is said of all steps together. What waits there are the actions that say so, by their numbers and with their
requests, its workers are those that are there, and what runs is what they have: so a device is free again once its action is done, and
not before. What a worker that was lost still has did start, on that worker. -/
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
with, and a worker's shape is what it joined with, also that of a worker that went and is remembered. All have the same numbers for the
same names, now, however many came and went: no two names share one, and none has that of a whole worker. -/
theorem the_queue_has_what_they_said (steps : List (Step J W)) :
    let s := (Pool.Steps.after steps).state
    (∀ (id : Nat) (job : Job J), s.jobs[id]? = some job →
      job.wanted.asked.request s.names = .ok (job.request, s.names)) ∧
    (∀ worker place work (job : Job J), s.Has worker place work → s.jobs[work.job]? = some job →
      work.start.request = job.request) ∧
    (∀ w ∈ s.queue.workers, ∃ items, (w.id, items) ∈ (Pool.Steps.after steps).joined ∧
      Platform.shapeOf items s.names = .ok (w.shape, s.names)) ∧
    (∀ g ∈ s.went, ∃ (worker : Nat) (items : List Platform.Item),
      (worker, items) ∈ (Pool.Steps.after steps).joined ∧
      Platform.shapeOf items s.names = .ok (g.1, s.names)) ∧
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

/-- If an action has no answer after the step in which it arrived, whoever asked hears that it waits: it is there then, and waits or has a
worker, as `every_action_is_somewhere` says. If it has one, as it was refused, or nobody wanted it any more when it came, they hear the
answer alone. `arriveAndHear` is the step as `impl.Pool` takes it: `arrive`, which `arrive_gives_its_number` is
about, with what is heard of it. -/
theorem who_arrives_hears_that_it_waits_unless_answered (steps : List (Step J W)) (to : J) (wanted : Platform.Wanted)
    (left : Bool) :
    let arrived := (Pool.Steps.after steps).state.arriveAndHear to wanted left
    arrived.2 = ((Pool.Steps.after steps).state.arrive to wanted left).2 ∧
    arrived.1.1 = ((Pool.Steps.after steps).state.arrive to wanted left).1 ∧
    (arrived.1.2 = some .queued ↔
      ∀ a ∈ (Pool.Steps.after (steps ++ [.arrive to wanted left])).answers, a.1 ≠ arrived.1.1) :=
  ⟨rfl, rfl, arrived_hears steps to wanted left⟩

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
      tooMany (Platform.laid items).names Platform.maxNames) ∧
    ∀ asked : Platform.Asked, s.named asked.request maxAskedNames = .error e →
      tooMany asked.names (Platform.maxNames / 2) :=
  ⟨fun items h => named_error steps (Platform.takes_shape items) (Nat.le_refl _) h,
    fun asked h => named_error steps (Platform.takes_request asked) (Nat.div_le_self _ _) h⟩

/-- A line that is there stays, whatever other lines, workers and actions do. It goes only if it fails itself, or if it looks and is told
that it is gone. -/
theorem lines_stay_until_they_go (steps : List (Step J W)) (step : Step J W) (line : Nat)
    (l : Pool.Steps.Line) (h : (Pool.Steps.after steps).state.lines[line]? = some l) :
    (∃ l', (Pool.Steps.after (steps ++ [step])).state.lines[line]? = some l') ∨
    (∃ began now, step = .fail line began now) ∨ ∃ wake gone now e, step = .look line wake gone now ∧
      ((Pool.Steps.after steps).state.look line wake gone now).1 = .error e :=
  line_there steps step h

/-- An action that a worker has stays with it. A line keeps it until it finishes or fails itself, also if the worker is lost, or nobody
wants the action any more. What is in the inbox stays there until a line looks and takes it, or the worker is lost. -/
theorem actions_stay_with_their_worker (steps : List (Step J W)) (step : Step J W) (worker : Nat)
    (place : Place) (work : Work) (h : (Pool.Steps.after steps).state.Has worker place work) :
    let next := (Pool.Steps.after (steps ++ [step])).state
    next.Has worker place work ∨
    (∃ line, place = .line line ∧
      ((∃ p, step = .finish line p) ∨ ∃ began now, step = .fail line began now)) ∨
    (place = .inbox ∧
      ((∃ line wake gone now, step = .look line wake gone now ∧ next.Has worker (.line line) work) ∨
        next.members[worker]? = none)) :=
  work_stays steps step h

/-- A line is idle only since it looked itself, and is woken as it said then. -/
theorem only_looking_makes_a_line_idle (steps : List (Step J W)) (step : Step J W) (line : Nat)
    (wake : W) (h : (Pool.Steps.after (steps ++ [step])).state.Idle line wake) :
    (Pool.Steps.after steps).state.Idle line wake ∨ ∃ gone now, step = .look line wake gone now :=
  idle_new steps step h

/-- No two workers call themselves the same. A line has one worker as long as it is there, and that calls itself one thing. So lines
that joined with the same token have the same worker, and others do not. -/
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
      ((∃ began now, step = .fail line began now) ∨
        ∃ wake now, step = .look line wake true now ∧ l.work = none) := by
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
theorem lines_with_nothing_are_idle (steps : List (Step J W)) (line : Nat) (wake : W) (gone : Bool) (now : Nat)
    (h : ((Pool.Steps.after steps).state.look line wake gone now).1 = .ok none) :
    ∃ w, (Pool.Steps.after (steps ++ [.look line wake gone now])).state.Idle line w ∧
      (w = wake ∨ (Pool.Steps.after steps).state.Idle line w) :=
  look_none steps h

/-- A line that has an action is told of that one, however often it looks, and keeps it. -/
theorem lines_with_an_action_get_it (steps : List (Step J W)) (line : Nat) (wake : W) (gone : Bool) (now : Nat)
    (l : Pool.Steps.Line) (work : Work) (hl : (Pool.Steps.after steps).state.lines[line]? = some l)
    (hw : l.work = some work) : ∃ (job : Job J) (devices : String),
      (Pool.Steps.after steps).state.jobs[work.job]? = some job ∧
      (Pool.Steps.after steps).state.look line wake gone now =
        (.ok (some (job.to, devices)), (Pool.Steps.after steps).state) :=
  look_work steps wake gone now hl hw

/-- A line that is told that it is gone is so from then on. It was already, or it had no action and either its worker was lost or its other
end had gone. -/
theorem lines_are_gone_for_a_reason (steps : List (Step J W)) (line : Nat) (wake : W) (gone : Bool) (now : Nat)
    (e : String) (h : ((Pool.Steps.after steps).state.look line wake gone now).1 = .error e) :
    (Pool.Steps.after (steps ++ [.look line wake gone now])).state.lines[line]? = none ∧
    ((Pool.Steps.after steps).state.lines[line]? = none ∨ ∃ l : Pool.Steps.Line,
      (Pool.Steps.after steps).state.lines[line]? = some l ∧ l.work = none ∧
      (gone = true ∨ (Pool.Steps.after steps).state.members[l.worker]? = none)) :=
  look_error steps h

/-- What a line is told to run is an action that it has from then on, for whoever asked for it. If that said which devices it needs, the
line is told the names of those that the queue gave it, as the worker has them: with a space between those of one part, in order, and a
semicolon between parts. -/
theorem lines_run_what_they_were_given (steps : List (Step J W)) (line : Nat) (wake : W)
    (gone : Bool) (now : Nat) (to : J) (devices : String)
    (h : ((Pool.Steps.after steps).state.look line wake gone now).1 = .ok (some (to, devices))) :
    let next := Pool.Steps.after (steps ++ [.look line wake gone now])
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
  obtain ⟨l, work, job, h1, h2, h3, h4, h5⟩ := look_gives steps line wake gone now h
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

/-- An action that comes while its platform has no worker, and none that went of late is remembered, is refused, whatever it asks for,
unless its names are too many, which is another refusal. `spec.claims.Statuses` says with which status. -/
theorem refused_without_workers (s : Pool.Steps.State J W) (wanted : Platform.Wanted) (request : device_request)
    (names : Platform.Names) (named : s.named wanted.asked.request maxAskedNames = .ok (request, names))
    (none : s.queue.workers = []) (remembered : s.went = []) : s.admit wanted = .error noWorkers :=
  admit_without_workers named none remembered

/-- What `couldRun` says of an action: what it asks for makes sense, and some worker could run it with nothing else to do, of those that
are there and those that went of late and are remembered. `couldRun_says_if_it_could` says what that is for one worker. -/
theorem could_run_says_if_a_worker_could (s : Pool.Steps.State J W) (request : device_request) :
    s.couldRun request = true ↔ request_valid request = true ∧
      ((∃ w ∈ s.queue.workers, Schedule.couldRun w.shape request = true) ∨
        ∃ g ∈ s.went, Schedule.couldRun g.1 request = true) :=
  could_iff s request

/-- An action that comes is let in to wait if a worker could run it that went of late and is remembered, as it may be back, unless
`maxDifferent` different requests wait already, or its names are too many. -/
theorem let_in_for_a_worker_that_went (s : Pool.Steps.State J W) (wanted : Platform.Wanted) (request : device_request)
    (names : Platform.Names) (named : s.named wanted.asked.request maxAskedNames = .ok (request, names))
    (valid : request_valid request = true) (g : worker_shape × Nat) (remembered : g ∈ s.went)
    (could : Schedule.couldRun g.1 request = true) (few : s.queue.lines.length < maxDifferent) :
    s.admit wanted = .ok (request, names) :=
  admit_could named ((could_iff s request).mpr ⟨valid, .inr ⟨g, remembered, could⟩⟩) few

/-- A worker that goes is remembered from then on, with what it had and the time of the step in which it went. -/
theorem workers_that_go_are_remembered (steps : List (Step J W)) (step : Step J W) (worker : Nat) (m : Member W)
    (there : (Pool.Steps.after steps).state.members[worker]? = some m)
    (gone : (Pool.Steps.after (steps ++ [step])).state.members[worker]? = none) :
    ∃ w ∈ (Pool.Steps.after steps).state.queue.workers, w.id = worker ∧
      ∃ now, (w.shape, now) ∈ (Pool.Steps.after (steps ++ [step])).state.went ∧
        ((∃ line began, step = .fail line began now) ∨ ∃ line wake, step = .look line wake true now) :=
  lost_remembered steps step there gone

/-- Nothing is remembered at first, and only a worker that goes in a step is remembered after it, if it was not before: with what
it had, and the time of that step. So what is remembered is of workers that went. -/
theorem only_workers_that_went_are_remembered (steps : List (Step J W)) (step : Step J W) :
    (Pool.Steps.after ([] : List (Step J W))).state.went = [] ∧
    ∀ g ∈ (Pool.Steps.after (steps ++ [step])).state.went, g ∈ (Pool.Steps.after steps).state.went ∨
      ∃ (worker : Nat) (m : Member W) (w : Schedule.Worker),
        (Pool.Steps.after steps).state.members[worker]? = some m ∧
        (Pool.Steps.after (steps ++ [step])).state.members[worker]? = none ∧
        w ∈ (Pool.Steps.after steps).state.queue.workers ∧ w.id = worker ∧ g.1 = w.shape ∧
        ((∃ line began, step = .fail line began g.2) ∨ ∃ line wake, step = .look line wake true g.2) :=
  ⟨rfl, fun _ h => remembered_went steps step h⟩

/-- And it stays remembered, whatever else happens, until it is looked whether the time is over for it, and it is. Unless `maxGone`
are remembered already: then some may be forgotten early when one more goes. -/
theorem workers_stay_remembered (steps : List (Step J W)) (step : Step J W) (g : worker_shape × Nat)
    (remembered : g ∈ (Pool.Steps.after steps).state.went) :
    g ∈ (Pool.Steps.after (steps ++ [step])).state.went ∨
      (∃ now grace, step = .expire now grace ∧ g.2 + grace ≤ now) ∨
      maxGone ≤ (Pool.Steps.after steps).state.went.length :=
  stays_remembered steps step remembered

/-- An action that comes and that no worker could run, of those that are there and those that are remembered, is refused: it does
not wait, and is told that no worker is there, if none is there nor remembered, and else that no worker has what it asks for. -/
theorem what_could_not_run_is_refused (steps : List (Step J W)) (to : J) (wanted : Platform.Wanted) (left : Bool)
    (request : device_request) (names : Platform.Names) :
    let s := (Pool.Steps.after steps).state
    let next := Pool.Steps.after (steps ++ [.arrive to wanted left])
    s.named wanted.asked.request maxAskedNames = .ok (request, names) → s.couldRun request = false →
    next.state.jobs[s.nextJob]? = none ∧ ∃ refusal, (refusal = noWorkers ∨ refusal = fitsNowhere) ∧
      next.answers = (s.nextJob, to, refusal) :: (Pool.Steps.after steps).answers := by
  intro s next named could
  rcases admit_hopeless named could with h | h
  · exact ⟨(refused_stays_out steps to wanted left h).1, _, .inl rfl, (refused_stays_out steps to wanted left h).2⟩
  · exact ⟨(refused_stays_out steps to wanted left h).1, _, .inr rfl, (refused_stays_out steps to wanted left h).2⟩

/-- An action that is let in is there after that step, without an answer, if whoever asked has not left: it waits, or a worker has
it, as `every_action_is_somewhere` says. And some worker could run it, of those that are there and those that are remembered. -/
theorem who_is_let_in_stays (steps : List (Step J W)) (to : J) (wanted : Platform.Wanted)
    (request : device_request) (names : Platform.Names)
    (h : (Pool.Steps.after steps).state.admit wanted = .ok (request, names)) :
    (Pool.Steps.after steps).state.couldRun request = true ∧
    ∃ job : Job J, (Pool.Steps.after (steps ++ [.arrive to wanted false])).state.jobs[
      (Pool.Steps.after steps).state.nextJob]? = some job ∧ job.to = to ∧ job.wanted = wanted :=
  ⟨admit_runs h, admitted_stays steps to h⟩

/-- After any steps, each action that waits could run on a worker that is there or is remembered, with nothing else to do: unless
`maxGone` workers are remembered, of which some may have been forgotten early. So when no worker is remembered, each action
that waits could run on one that is there, and none waits in vain: nobody has to look for such any more. -/
theorem who_waits_could_run (steps : List (Step J W)) (id : Nat) (job : Job J)
    (room : (Pool.Steps.after steps).state.went.length < maxGone)
    (there : (Pool.Steps.after steps).state.jobs[id]? = some job) (waits : job.number ≠ none) :
    (Pool.Steps.after steps).state.couldRun job.request = true :=
  (runnable steps).resolve_left (Nat.not_le.mpr room) id job there waits

/-- When it is looked whether the time is over for workers that went, at the time `now`:
- those that went `grace` or longer ago are forgotten, and the others are remembered still;
- an action that waited is gone after it if no worker could run it, of those that are there and those that are remembered still, and no
  other action is: so none gives up while others only have its worker's devices, or while its worker may still be back;
- so no action waits after it that no such worker could run;
- each that is gone is told that no worker is left, and nobody else is told anything.

That it is told once is `nothing_is_answered_twice`, and `spec.claims.Statuses` says with which status: it is another than that of
an action which is refused when it comes. -/
theorem who_waits_for_no_worker_gives_up (steps : List (Step J W)) (now grace : Nat) :
    let s := (Pool.Steps.after steps).state
    let next := Pool.Steps.after (steps ++ [.expire now grace])
    (∀ g, g ∈ next.state.went ↔ g ∈ s.went ∧ now < g.2 + grace) ∧
    (∀ (id : Nat) (job : Job J), s.jobs[id]? = some job →
      (next.state.jobs[id]? = none ↔ job.number ≠ none ∧ next.state.couldRun job.request = false)) ∧
    (∀ (id : Nat) (job : Job J), next.state.jobs[id]? = some job → job.number ≠ none →
      next.state.couldRun job.request = true) ∧
    ∀ a, a ∈ next.answers ↔ a ∈ (Pool.Steps.after steps).answers ∨
      a.2.2 = workersWent ∧ ∃ job : Job J, s.jobs[a.1]? = some job ∧ job.to = a.2.1 ∧
        next.state.jobs[a.1]? = none :=
  expired steps now grace

/-- Nothing else changes then: each line is there still, each worker too, and what a line or an inbox had it has. Those that wait
and did not give up are there still, by the last theorem, and may start, as what gave up may have been in their way. -/
theorem forgetting_workers_changes_nothing_else (steps : List (Step J W)) (now grace : Nat) :
    let s := (Pool.Steps.after steps).state
    let next := (Pool.Steps.after (steps ++ [.expire now grace])).state
    (∀ (line : Nat) (l : Pool.Steps.Line), s.lines[line]? = some l → ∃ l', next.lines[line]? = some l') ∧
    (∀ (worker : Nat) (m : Member W), s.members[worker]? = some m → ∃ m', next.members[worker]? = some m') ∧
    ∀ (worker : Nat) (place : Place) (work : Work), s.Has worker place work → next.Has worker place work := by
  refine ⟨fun line l h => ?_, fun worker m h => ?_, fun worker place work h => ?_⟩
  · rcases line_there steps (.expire now grace) h with h | ⟨_, _, h⟩ | ⟨_, _, _, _, h, _⟩
    · exact h
    · cases h
    · cases h
  · rcases worker_stays steps (.expire now grace) h with ⟨m', h, _⟩ | ⟨_, _, _, _, ⟨_, _, h⟩ | ⟨_, _, h, _⟩⟩
    · exact ⟨m', h⟩
    · cases h
    · cases h
  · rcases work_stays steps (.expire now grace) h with h' | ⟨_, _, ⟨_, h'⟩ | ⟨_, _, h'⟩⟩ | ⟨rfl, ⟨_, _, _, _, h', _⟩ | hn⟩
    · exact h'
    · cases h'
    · cases h'
    · cases h'
    · obtain ⟨m, hm, _⟩ := h
      rcases worker_stays steps (.expire now grace) hm with ⟨m', h, _⟩ | ⟨_, _, _, _, ⟨_, _, h⟩ | ⟨_, _, h, _⟩⟩
      · rw [hn] at h; cases h
      · cases h
      · cases h

/-- Each answer that a step gives has a reason:
- whoever asked had left, or
- `MAX_LOST_WORKERS` workers went away while they ran the action, or
- a line that had it said what came of it, and that is the answer, or
- it had just arrived, and was refused: its names were too many, no worker is there at all nor is one remembered that went of late, it
  makes no sense or none of these workers could ever run it, or too many different requests wait already, or
- no worker could run it after that step, of those that are there and those that are remembered: and either it waited, and the
  step looked whether the time is over for workers that went, or a worker went in that step. -/
theorem answers_have_a_reason (steps : List (Step J W)) (step : Step J W) :
    let s := (Pool.Steps.after steps).state
    let next := Pool.Steps.after (steps ++ [step])
    ∀ a ∈ next.answers, a ∈ (Pool.Steps.after steps).answers ∨
      (a.2.2 = abandoned ∧ a.1 ∈ next.left) ∨
      (a.2.2 = tooManyLost MAX_LOST_WORKERS.toNat ∧
        next.failed.count a.1 = MAX_LOST_WORKERS.toNat) ∨
      (∃ (line : Nat) (l : Pool.Steps.Line) (work : Work), step = .finish line a.2.2 ∧
        s.lines[line]? = some l ∧ l.work = some work ∧ a.1 = work.job) ∨
      (∃ wanted left, step = .arrive a.2.1 wanted left ∧ a.1 = s.nextJob ∧
        ((∃ e, s.named wanted.asked.request maxAskedNames = .error e ∧
            a.2.2 = refused RPC_RESOURCE_EXHAUSTED e) ∨
          ∃ request names, s.named wanted.asked.request maxAskedNames = .ok (request, names) ∧
            ((a.2.2 = noWorkers ∧ s.queue.workers = [] ∧ s.went = []) ∨
              (a.2.2 = fitsNowhere ∧ s.couldRun request = false) ∨
              (a.2.2 = tooManyDifferent ∧ maxDifferent ≤ s.queue.lines.length)))) ∨
      ∃ job : Job J, a.2.2 = workersWent ∧ s.jobs[a.1]? = some job ∧ job.to = a.2.1 ∧
        next.state.couldRun job.request = false ∧
        ((∃ now grace, step = .expire now grace ∧ job.number ≠ none) ∨
          (∃ line began now, step = .fail line began now) ∨
          ∃ line wake now, step = .look line wake true now) := by
  intro s next a ha
  refine (why_answered steps step a ha).imp_right <| .imp_right <| .imp_right fun h => ?_
  cases step with
  | arrive to wanted left =>
    obtain ⟨h1, h2, rfl⟩ := h; exact .inr (.inl ⟨wanted, left, rfl, h2, admit_error h1⟩)
  | finish line performed =>
    obtain ⟨l, work, h1, h2, h3, rfl⟩ := h; exact .inl ⟨line, l, work, rfl, h1, h2, h3⟩
  | expire now grace =>
    obtain ⟨h1, job, h2, h3, h4, h5⟩ := h
    exact .inr (.inr ⟨job, h1, h2, h3, (next_could steps _ _).trans ((expire_could _ _ _ _).trans h5),
      .inl ⟨now, grace, rfl, h4⟩⟩)
  | fail line began now =>
    obtain ⟨h1, job, h2, h3, h4⟩ := h
    exact .inr (.inr ⟨job, h1, h2, h3, (next_could steps _ _).trans h4, .inr (.inl ⟨line, began, now, rfl⟩)⟩)
  | look line wake gone now =>
    obtain ⟨h1, rfl, job, h2, h3, h4⟩ := h
    exact .inr (.inr ⟨job, h1, h2, h3, (next_could steps _ _).trans h4, .inr (.inr ⟨line, wake, now, rfl⟩)⟩)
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

/-- What whoever asked is told of an answer (`worded`, with the platform properties of their action, each in a line) differs from
the answer in its words alone: the status is the answer's, and so are the result, the blobs that are missing and whether it
succeeded. So what is said above of the status of an answer is so of what a client gets. -/
theorem a_client_is_told_the_answer_in_other_words (lines : List String) (answer : Execution.Performed) :
    worded lines answer = { answer with executed := { answer.executed with message := (worded lines answer).executed.message } } :=
  worded_words lines answer

/-- The words differ for three answers alone: that no worker is there that could run the action, to one that comes and to one that
waited, and that none has the devices for it. Every other answer is told as it is. An answer is one of the three if it has that
status and those words. -/
theorem other_answers_are_told_as_they_are (lines : List String) (answer : Execution.Performed)
    (other : ¬(answer.executed.status = RPC_FAILED_PRECONDITION ∧ answer.executed.message = noWorkers.executed.message))
    (waited : ¬(answer.executed.status = RPC_UNAVAILABLE ∧ answer.executed.message = workersWent.executed.message))
    (another : ¬(answer.executed.status = RPC_INVALID_ARGUMENT ∧ answer.executed.message = fitsNowhere.executed.message)) :
    worded lines answer = answer :=
  worded_same lines answer (by simpa [isRefusal, noWorkers, refused] using other)
    (by simpa [isRefusal, workersWent, refused] using waited) (by simpa [isRefusal, fitsNowhere, refused] using another)

/-- These three are told with the words for the platform, under their own status: the two about a platform without workers have
the same words, and each of the three has a status of its own. -/
theorem answers_about_workers_have_the_words_for_the_platform (lines : List String) :
    worded lines noWorkers = refused RPC_FAILED_PRECONDITION (noWorkersFor lines) ∧
      worded lines workersWent = refused RPC_UNAVAILABLE (noWorkersFor lines) ∧
      worded lines fitsNowhere = refused RPC_INVALID_ARGUMENT (fitsNowhereFor lines) :=
  worded_refusals lines

/-- What `impl.Pool` makes of an answer of the steps, at the time `now`, if the server started at `started` and remembers a worker
for `grace`: the refusal of an action that comes for a platform without workers is what `noWorkersAt` says for these times, of
which `spec.claims.Statuses` has the status before and after. Every other answer is as it is. An answer is that refusal if it has
its status and its words. -/
theorem the_refusal_without_workers_is_given_by_the_time (now started grace : Nat) (answer : Execution.Performed) :
    atTime now started grace noWorkers = noWorkersAt now started grace ∧
      (¬(answer.executed.status = RPC_FAILED_PRECONDITION ∧ answer.executed.message = noWorkers.executed.message) →
        atTime now started grace answer = answer) :=
  ⟨atTime_refusal now started grace, fun other => atTime_same now started grace answer
    (by simpa [isRefusal, noWorkers, refused] using other)⟩

/-- `listed` is the lines as one: nothing for none, the line for one, and for more the first, a comma, a space and the rest. -/
theorem listed_is_the_lines_with_commas (first second : String) (rest : List String) :
    listed [] = "" ∧ listed [first] = first ∧ listed (first :: second :: rest) = first ++ ", " ++ listed (second :: rest) :=
  ⟨rfl, rfl, rfl⟩

/-- Both of these words name the platform: each property of the action is in them, as its line is, if the lines as one have at
most `maxShown` characters. "Is in" is written out: something before it, the line, and something after it. -/
theorem the_words_have_each_property (lines : List String) (fits : (listed lines).length ≤ maxShown)
    (line : String) (one : line ∈ lines) :
    (∃ before after, noWorkersFor lines = before ++ line ++ after) ∧
      ∃ before after, fitsNowhereFor lines = before ++ line ++ after :=
  words_have_lines lines fits line one

/-- And if they have more, then their first `maxShown` characters are in both of the words. -/
theorem the_words_have_the_start_of_long_properties (lines : List String) (long : maxShown < (listed lines).length) :
    (∃ before after, noWorkersFor lines = before ++ String.ofList ((listed lines).toList.take maxShown) ++ after) ∧
      ∃ before after, fitsNowhereFor lines = before ++ String.ofList ((listed lines).toList.take maxShown) ++ after :=
  words_have_start lines long

/-- So each property of an action is in both of the words, as its name, `=` and its value, both in quotes as `String.quote` has
them, if the lines that `Platform.linesOf` makes of the properties fit. `properties` are those that `Pool.run` hands over. -/
theorem the_words_have_each_property_of_the_action (properties : Array (String × String))
    (fits : (listed (Platform.linesOf properties)).length ≤ maxShown) (p : String × String) (one : p ∈ properties) :
    (∃ before after, noWorkersFor (Platform.linesOf properties) = before ++ (p.1.quote ++ "=" ++ p.2.quote) ++ after) ∧
      ∃ before after, fitsNowhereFor (Platform.linesOf properties) = before ++ (p.1.quote ++ "=" ++ p.2.quote) ++ after :=
  words_have_properties properties fits p one

/-- For an action without such properties, both of the words say so. -/
theorem the_words_say_if_there_are_no_properties :
    (∃ before after, noWorkersFor [] = before ++ "without platform properties" ++ after) ∧
      ∃ before after, fitsNowhereFor [] = before ++ "without platform properties" ++ after :=
  words_without_properties

/-- However long the platform properties of an action are, what is told of an answer has at most `maxWords` characters, or as many as
the answer had: 500 and 200, by the first line. The properties are the client's, and are cut after `maxShown` characters. -/
theorem what_a_client_is_told_is_short (lines : List String) (answer : Execution.Performed) :
    maxWords = 500 ∧ maxShown = 200 ∧
      (worded lines answer).executed.message.length ≤ max answer.executed.message.length maxWords :=
  ⟨rfl, rfl, worded_short lines answer⟩

end Pool

/-! ## Words that others wrote, where people read them

A line of the server's log has words of clients and of workers in it, and a server and a worker write what the other said of why
it is not taken. `Plain.of` makes such text fit to print: so much of it, in one line, without control characters. Those are the
characters below `U+0020`, `U+007F`, and `U+0080` to `U+009F`, and no others: what else a terminal may make something of, such as
characters that turn the direction of writing, stays.

Not proved: that `impl.Main` writes each line of the log as `Grpc.Reply.logged` gives it, and that `impl.Workers` hands what it
sends and prints of a refusal to `Plain.of`: those are single calls in code with sockets and threads. And what is in a line of
the log between the code and the words of the status, the bytes and the time: it is there to read. -/

section Plain

/-- The control characters are those of Unicode: below `U+0020`, `U+007F`, and `U+0080` to `U+009F`. -/
theorem control_characters (c : Char) :
    Plain.isControl c = true ↔ c.val < 0x20 ∨ c.val = 0x7f ∨ (0x80 ≤ c.val ∧ c.val ≤ 0x9f) := by
  simp [Plain.isControl, or_assoc]

/-- Plain text has at most `most` characters and three more, whatever it was made of. -/
theorem plain_text_is_short (most : Nat) (text : String) : (Plain.of most text).length ≤ most + 3 :=
  Plain.of_short most text

/-- It has no control character: so it is one line, and has no escape sequence. -/
theorem plain_text_has_no_control_character (most : Nat) (text : String) :
    ∀ c ∈ (Plain.of most text).toList, Plain.isControl c = false :=
  Plain.of_plain most text

/-- Text that is short enough and has no control character is left as it is. -/
theorem short_text_without_control_characters_stays (most : Nat) (text : String) (short : text.length ≤ most)
    (plain : ∀ c ∈ text.toList, Plain.isControl c = false) : Plain.of most text = text :=
  Plain.of_same most text short plain

/-- Of any text, each of the first `most` characters that is no control character stays in its place, and text that is short
enough keeps its length: something stands for each control character. -/
theorem plain_text_keeps_what_is_plain (most : Nat) (text : String) :
    (∀ (i : Nat) (c : Char), i < most → text.toList[i]? = some c → Plain.isControl c = false →
      (Plain.of most text).toList[i]? = some c) ∧
    (text.length ≤ most → (Plain.of most text).length = text.length) :=
  ⟨fun i c first there plain => Plain.of_keeps most text i c first there plain, Plain.of_length most text⟩

/-- Text that is too long is seen to be cut: what is made of it is more than its first `most` characters. -/
theorem a_cut_is_marked (most : Nat) (text : String) (long : most < text.length) : most < (Plain.of most text).length :=
  Plain.of_marked most text long

/-- A line of the log is plain text, of 1000 characters before it is cut. Before it is made plain, it begins with the name of the
call, a space, and the number of the status that the client has: the one that a message tells, if the reply has such a one, and
else the status of the call. And it ends with a colon, a space and the words of that status, if it has any. -/
theorem a_line_of_the_log_has_the_status_that_the_client_has (reply : Grpc.Reply) (method : String) (ms : Nat) :
    let status := match reply.told with | some told => told | none => reply.status
    Grpc.maxLogged = 1000 ∧ ∃ between, reply.logged method ms =
      Plain.of Grpc.maxLogged (method ++ " " ++ toString status.code ++ " " ++ between
        ++ if status.message.isEmpty then "" else ": " ++ status.message) := by
  refine ⟨rfl, toString (reply.messages.foldl (· + ·.size) 0) ++ "B " ++ toString ms ++ "ms", ?_⟩
  cases h : reply.told <;> simp [Grpc.Reply.logged, h, toString, String.append_assoc]

end Plain

end Claims
