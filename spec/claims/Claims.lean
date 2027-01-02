module

public import impl.proofs.asm.Sha256
public import impl.proofs.Store

/-! What is proved of the server's code, and so what there is to review of it: the statements here, and not their proofs. Most of those are
below `impl/proofs/`, and the few lines that follow a statement here are proof as well. For each, ask whether it says what we want of the
code that runs, and whether what it assumes, before the `:`, is true whenever the server calls that code.

What is not proved is said here and at the top of the sections below.

What is not proved:

- How the parts are put together. `impl.Cache` calls these functions, decodes requests, encodes replies and cuts blobs into the pieces that
  `Read` sends. `spec.claims.Storage` says what is not proved of its locks.
- That what the storage has is some `cas` of the model's. The theorems about the CAS take one, and compare one call at a time. When calls
  overlap there may be none: `FindMissingBlobs` looks digests up one by one while others store and evict.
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
- That `files.c` and `socket.c` do what `impl.Files` and `impl.Socket` say. -/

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

/-- `Store.readStart`, for a `Read` that is answered step by step: the same status, and the bytes of the answer are those of the blob from
where it says on, which is no further than the blob goes. -/
theorem readStart_is_where_Read_begins (q : ReadRequest) (b : Option ByteArray) (hsize : ∀ data, b = some data → data.size < 2 ^ 63) :
    (Store.readStart (b.map (·.size)) q).1 = (Store.readFrom b q).1 ∧
      ∀ data, b = some data → (Store.readFrom b q).1 = RPC_OK →
        (Store.readStart (some data.size) q).2 ≤ data.size ∧
          (Store.readFrom b q).2 = data.extract (Store.readStart (some data.size) q).2 data.size :=
  Store.readStart_spec q b hsize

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
into the storage are those of actions, for which there are `prop_no_output_that_is_stored_is_too_large`,
`prop_what_a_command_wrote_is_stored_or_refused_for_a_reason` and `prop_nothing_but_what_a_command_wrote_is_stored` in
`spec.claims.Outputs`. `is` says whether the blob is there already. -/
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

`spec.claims.ActionCache` has what is proved of them, as properties in C. -/

/-! ## Shards

`spec.claims.Shards` has what is proved of storage that is spread over several hosts, as properties in C. -/

/-! ## Memory and eviction

`spec.claims.Storage` has what is proved of what the server keeps in memory, and evicts, as properties in C. -/

/-! ## Inputs of an action

`spec.claims.Inputs` has what is proved of which inputs an action has, as properties in C. -/

/-! ## Outputs of an action

`spec.claims.Outputs` has what is proved of what is stored of an action's outputs, as properties in C. -/

/-! ## Input files that are kept

`spec.claims.Shared` has what is proved of the input files that are kept for the next actions, as properties in C. -/

/-! ## Devices for an action

`spec.claims.Devices` has what is proved of which devices of a worker an action gets, as properties in C. -/

/-! ## Which action runs next

`spec.claims.Schedule` has what is proved of the queue of one platform: which action starts next and where, which devices an action
that waits holds, and that younger ones do not get them. They are properties in C, like those of `spec/requirements/`: each is a
function that returns `true` for every argument.

The files about the actions and workers around it are named in the section "Actions and workers". -/

/-! ## Machines for an action that runs on several

`spec.claims.Machines` has what is proved of which machines such an action is given, and until when it has them, and `spec.claims.Waiting`
of which actions wait for machines, as properties in C. -/

/-! ## One action on its machines, and what it ended with

`spec.claims.Group` has what is proved of when an action begins on its machines, is stopped, and has its answer, and
`spec.claims.Combine` of what it ended with, from how it ended on each machine. They are written as properties in C, like those of
`spec/requirements/`: each is a function that returns `true` for every argument. -/

/-! ## What a client is told before the answer

`spec.claims.Progress` has what is proved of what whoever asked for an action is told while it waits and runs, as properties in C.
When the queue is heard to say that an action waits is in `spec.claims.Actions`. -/

/-! ## What a client reads if no worker runs its action

`spec.claims.WhyNoWorker` has what is proved of these words, as properties in C. -/

/-! ## Actions and workers

What is proved of the actions and workers of one platform, as `impl.Pool` has them, is in four files, as properties in C:

- `spec.claims.Queued`: how they are in the queue of the platform, and what is not proved of how the server takes the steps.
- `spec.claims.Actions`: an action from when it comes to when it is answered.
- `spec.claims.Lines`: the workers and their lines.
- `spec.claims.Admitted`: which actions are let in to wait, and for how long they wait for a worker that went. -/

/-! ## Words that others wrote, where people read them

`spec.claims.Plain` has what is proved of them, as properties in C. -/

end Claims
