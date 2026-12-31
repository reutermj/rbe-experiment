module

public import impl.Store
public import impl.Bytes.Proofs
public import impl.Sha256.Proofs
public import model.service.Cas.Proofs
import all model.service.Sha256
import all model.service.Digest
import all model.service.BlobMap
import all model.service.Cas
import all model.service.ByteStream
import Std.Tactic.Do

/-! Proof that the server's store does what the model does. `Store.model` is the model's store that
one of ours stands for; for each call, the theorem says that running it on ours gives the model's
answer, and a store that stands for the one the model's call leaves. So the two agree after any
number of calls. -/

open Std.Do
set_option linter.deprecated.syntax false

@[expose] public section

theorem toBlob_size (data : ByteArray) (h : data.size < 2 ^ 64) :
    (toBlob data).size.toNat = data.size := by
  simp [toBlob, Nat.mod_eq_of_lt h]

theorem blob_ext' (a b : blob) (hd : a.data = b.data) (hs : a.size = b.size) : a = b := by
  cases a; cases b; simp_all

theorem get_data (b : ByteArray) (k : Nat) : CArray.get b k = b.data[k]! := by cases b; rfl

/-- Joining blobs joins their bytes. -/
theorem blob_append_toBlob (a b : ByteArray) (h : a.size + b.size < 2 ^ 64) :
    blob_append (toBlob a) (toBlob b) = toBlob (a ++ b) := by
  obtain ⟨h1, h2, h3⟩ := blob_append_spec' (toBlob a) (toBlob b)
  have ha := toBlob_size a (by omega)
  have hb := toBlob_size b (by omega)
  have hab : (toBlob a).size + (toBlob b).size = (a ++ b).size.toUInt64 := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_add, ha, hb]
    simp [ByteArray.size_append]
  have hn : ((toBlob a).size + (toBlob b).size).toNat = a.size + b.size := by
    rw [UInt64.toNat_add, ha, hb, Nat.mod_eq_of_lt h]
  refine blob_ext' _ _ (bytes_ext _ _ (by rw [h2, hn]; simp [toBlob, ByteArray.size_append])
    fun i hi => ?_) (by rw [h1, hab]; rfl)
  rw [h2, hn] at hi
  have hi' : i.toUInt64.toNat = i := by simp; omega
  have := h3 i.toUInt64 (UInt64.lt_iff_toNat_lt.mpr (by rw [hn, hi']; exact hi))
  rw [hi'] at this
  rw [this]
  have ha' : a.data.size = a.size := rfl
  have hb' : b.data.size = b.size := rfl
  have hs (h : ¬i < a.size) : (i.toUInt64 - (toBlob a).size).toNat = i - a.size := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), ha, hi']
  simp only [UInt64.lt_iff_toNat_lt, ha, hi']
  split
  · next h =>
    simp only [get_data, toBlob, ByteArray.data_append]
    rw [getElem!_pos a.data i h, getElem!_pos _ i (by simp; exact Nat.lt_add_right _ h),
      Array.getElem_append_left h]
  · next h =>
    rw [hs h]
    simp only [get_data, toBlob, ByteArray.data_append]
    rw [getElem!_pos b.data _ (by omega), getElem!_pos _ i (by simp; omega),
      Array.getElem_append_right (by omega)]
    simp only [ha']

/-- Dropping bytes keeps the rest. -/
theorem blob_drop_toBlob (a : ByteArray) (o : UInt64) (h : a.size < 2 ^ 64) (ho : o.toNat ≤ a.size) :
    blob_drop (toBlob a) o = toBlob (a.extract o.toNat a.size) := by
  obtain ⟨h1, h2, h3⟩ := blob_drop_spec' (toBlob a) o
  have ha := toBlob_size a h
  have hn : ((toBlob a).size - o).toNat = a.size - o.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), ha]
  have hs : (a.extract o.toNat a.size).size = a.size - o.toNat := by simp
  refine blob_ext' _ _ (bytes_ext _ _ (by rw [h2, hn]; simp [toBlob]) fun i hi => ?_) ?_
  · rw [h2, hn] at hi
    have hi' : i.toUInt64.toNat = i := by simp; omega
    have := h3 i.toUInt64 (UInt64.lt_iff_toNat_lt.mpr (by rw [hn, hi']; exact hi))
    rw [hi'] at this
    have hoi : (o + i.toUInt64).toNat = o.toNat + i := by
      rw [UInt64.toNat_add, hi']; omega
    have ha' : a.data.size = a.size := rfl
    rw [this, hoi, get_data, get_data]
    simp only [toBlob, ByteArray.data_extract]
    rw [getElem!_pos a.data _ (by omega), getElem!_pos _ i (by simp; omega), Array.getElem_extract]
  · rw [h1]
    apply UInt64.toNat_inj.mp
    rw [hn]
    simp [toBlob]
    omega

namespace Store

/-- The model's store that `s` stands for. -/
def model (s : Store) : blob_map := ⟨fun d => s.blobs[d]?.map toBlob⟩

/-- No blob is too large for the model's 64-bit sizes. `write` keeps it so. -/
def Ok (s : Store) : Prop := ∀ (d : Digest) (data : ByteArray), s.blobs[d]? = some data → data.size < 2 ^ 63

theorem model_new : ({} : Store).model = cas_new := by
  simp [model, cas_new, blob_map_empty, default]

theorem ok_new : ({} : Store).Ok := fun d data h => by simp at h

theorem toBlob_empty : toBlob .empty = empty_blob := rfl

theorem emptyDigest_eq : emptyDigest = digest_of empty_blob := by
  rw [← toBlob_empty]
  simp only [emptyDigest, digest_of]
  rw [show Sha256.hash .empty = sha256 (toBlob .empty) from Sha256.hash_eq (toBlob .empty) rfl]
  rfl

theorem get?_eq (s : Store) (d : Digest) : stored s.model d = (s.get? d).map toBlob := by
  simp only [stored, get?, emptyDigest_eq, model]
  split <;> simp [toBlob_empty]

theorem has_eq (s : Store) (d : Digest) : s.has d = cas_has s.model d := by
  rw [cas_has_eq, get?_eq]
  simp only [has, get?]
  split <;> simp_all [Std.HashMap.isSome_getElem?_eq_contains]

theorem get?_size {s : Store} (h : s.Ok) {d : Digest} {data : ByteArray}
    (hd : s.get? d = some data) : data.size < 2 ^ 63 := by
  simp only [get?] at hd
  split at hd
  · rw [← Option.some.inj hd]; simp
  · exact h d data hd

/-- `read` is the model's `Read`. -/
theorem read_eq (s : Store) (h : s.Ok) (q : ReadRequest) (out : ReadResponse) :
    Read s.model q out = ((s.read q).1,
      if (s.read q).1 = RPC_OK then { data := toBlob (s.read q).2 } else out) := by
  rw [Read_eq, get?_eq]
  simp only [read, readFrom]
  by_cases hl : q.read_limit = 0
  · cases hd : s.get? q.resource with
    | none => simp [hl, RPC_NOT_FOUND, RPC_OK]
    | some data =>
      have hs := get?_size h hd
      by_cases ho : q.read_offset < 0 ∨ (toBlob data).size < q.read_offset.toUInt64
      · have ho' : q.read_offset < 0 ∨ data.size.toUInt64 < q.read_offset.toUInt64 := ho
        simp [hl, ho, ho', RPC_OUT_OF_RANGE, RPC_OK]
      · have ho' : ¬(q.read_offset < 0 ∨ data.size.toUInt64 < q.read_offset.toUInt64) := ho
        have hle : q.read_offset.toUInt64.toNat ≤ data.size := by
          have := UInt64.not_lt.mp (not_or.mp ho).2
          have := UInt64.le_iff_toNat_le.mp this
          rwa [toBlob_size data (by omega)] at this
        simp only [hl, ne_eq, not_true_eq_false, ite_false, Option.map_some, ho,
          blob_drop_toBlob data _ (by omega) hle]
        by_cases h0 : q.read_offset = 0
        · have hz : Int64.toUInt64 0 = 0 := rfl
          have hall : data.extract 0 data.size = data := by simp
          rw [h0] at ho'
          simp [h0, hz, hall]
        · simp [ho', h0]
  · simp [hl, RPC_UNIMPLEMENTED, RPC_OK]

/-- That a response lists `l`, in an array with room for `n`. -/
def Lists (n : Nat) (r : FindMissingBlobsResponse) (l : List Digest) : Prop :=
  r.missing_blob_digests.size = n ∧ r.n_missing_blob_digests.toNat = l.length ∧
    r.missing_blob_digests.toList.take l.length = l

theorem Lists.push {n : Nat} {r : FindMissingBlobsResponse} {l : List Digest} (h : Lists n r l)
    (hl : l.length < n) (hn : n < 2 ^ 32) (d : Digest) :
    Lists n ((r.modify_missing_blob_digests fun ds =>
      ds.modify r.n_missing_blob_digests.toNat fun _ => d).modify_n_missing_blob_digests (· + 1))
      (l ++ [d]) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by simpa using h1, ?_, ?_⟩
  · simp only [response_n_n, response_digests_n, UInt32.toNat_add, h2, List.length_append,
      List.length_cons, List.length_nil]
    simp
    omega
  · simp only [response_n_digests, response_digests_digests, h2]
    apply List.ext_getElem
    · simp
      omega
    · intro i hi hi'
      simp only [List.length_append, List.length_cons, List.length_nil] at hi'
      simp only [List.getElem_take, Array.getElem_toList, Array.getElem_modify, List.getElem_append]
      by_cases hil : i < l.length
      · have h4 : (r.missing_blob_digests.toList.take l.length)[i]'(by simp; omega) = l[i] := by
          simp only [h3]
        simp only [List.getElem_take, Array.getElem_toList] at h4
        simp [hil, show ¬l.length = i by omega, h4]
      · simp [show l.length = i by omega]

theorem missing_succ (p : Digest → Bool) (ds : Array Digest) (k : Nat) (hk : k < ds.size) :
    (ds.toList.take (k + 1)).filter p = (ds.toList.take k).filter p ++ if p ds[k]! then [ds[k]!] else [] := by
  rw [List.take_succ_eq_append_getElem (by simpa using hk), List.filter_append, getElem!_pos ds k hk]
  simp [List.filter_cons]

/-- The model's `FindMissingBlobs` lists the digests its store lacks, in order. -/
theorem FindMissingBlobs_lists (cas : blob_map) (has : Digest → Bool) (hhas : ∀ d, has d = cas_has cas d)
    (ds : Array Digest) (hn : ds.size < 2 ^ 32) :
    Lists ds.size
      (FindMissingBlobs cas { blob_digests := ds, n_blob_digests := ds.size.toUInt32 })
      (ds.filter (!has ·)).toList := by
  have hds : ds.size.toUInt32.toNat = ds.size := by simp; omega
  -- What the loop has listed after `k` digests.
  let missing (k : Nat) : List Digest := (ds.toList.take k).filter (!has ·)
  have hlen (k : Nat) : (missing k).length ≤ k :=
    Nat.le_trans (List.length_filter_le _ _) (by simp)
  have hall : (ds.filter (!has ·)).toList = missing ds.size := by
    simp only [missing, Array.toList_filter]
    rw [List.take_of_length_le (by simp)]
  rw [hall]
  generalize h : FindMissingBlobs cas _ = r
  apply Id.of_wp_run_eq h
  mvcgen
  invariants
  | inv1 => fun st => ULift.up (ds.size - st.2.2.toNat)
  | inv2 => ⇓ r => match r with
    | .inl st => ⌜st.1 = cas ∧ st.2.2.toNat ≤ ds.size ∧
        Lists ds.size st.2.1 (missing st.2.2.toNat)⌝
    | .inr st => ⌜Lists ds.size st.2.1 (missing ds.size)⌝
  all_goals (try simp only [WhileVariant.eval] at *)
  case vc1 | vc2 =>
    rename_i st _ cas' _ resp i hi _ _ _ _ hc hinv
    simp +zetaDelta only [decide_eq_true_eq] at hi
    obtain ⟨hv, hcas, hle, h⟩ := hinv
    obtain ⟨hsum, -⟩ := succ_u32 hi
    have hi' : st.2.2.toNat < ds.size := by
      have := UInt32.lt_iff_toNat_lt.mp hi
      rwa [hds] at this
    refine ⟨_, rfl, ?_, hcas, ?_, ?_⟩
    · simp +zetaDelta only [hsum, SVal.evalsTo] at hv ⊢
      simp at hv
      omega
    · simp +zetaDelta only [hsum]; omega
    · simp +zetaDelta only [hcas, ← hhas] at hc
      have hstep := missing_succ (!has ·) ds _ hi'
      simp +zetaDelta only [hsum] at h ⊢
      rw [hstep]
      first
      | rw [ite_eq_left (by simpa [CStyle.CCond.isTrue] using hc)]
        exact h.push (Nat.lt_of_le_of_lt (hlen _) hi') hn _
      | rw [ite_eq_right (by simpa [CStyle.CCond.isTrue] using hc), List.append_nil]
        exact h
  case vc5 =>
    rename_i st _ _ _ _ i hi hinv
    simp +zetaDelta only [decide_eq_true_eq, UInt32.not_lt] at hi
    have := UInt32.le_iff_toNat_le.mp hi
    rw [hds] at this
    rw [show ds.size = st.2.2.toNat from Nat.le_antisymm this hinv.2.2.1]
    have h := hinv.2.2.2
    rwa [show ds.size = st.2.2.toNat from Nat.le_antisymm this hinv.2.2.1] at h
  case vc6 =>
    refine ⟨trivial, by simp, ?_, ?_, ?_⟩
    · simp [hds, CHeapArray.zeros]
    · simp [missing]
      rfl
    · simp [missing]

/-- `findMissing` lists what the model's `FindMissingBlobs` does, in the same order. -/
theorem findMissing_eq (s : Store) (ds : Array Digest) (hn : ds.size < 2 ^ 32) :
    Lists ds.size
      (FindMissingBlobs s.model { blob_digests := ds, n_blob_digests := ds.size.toUInt32 })
      (s.findMissing ds).toList :=
  FindMissingBlobs_lists s.model s.has s.has_eq ds hn

/-! ## Uploads -/

/-- What the decoder ensures of each message: that its size is that of its data. -/
def SizesOk (rs : Array WriteRequest) : Prop := ∀ r ∈ rs, r.data = toBlob r.data.data

/-- `add`, for a message with its data in it, as the model has them. -/
def Upload.addRequest (u : Upload) (r : WriteRequest) : Upload := u.add r (.ofByteArray r.data.data)

theorem withRoom_eq (data : ByteArray) (room : Nat) : withRoom data room = data := by
  rw [withRoom, ByteArray.copySlice_eq_append]
  apply ByteArray.ext
  simp [ByteArray.emptyWithCapacity]
  exact Nat.zero_le _

/-- The data `add` puts together, wherever there is room for it. -/
theorem data_add (bytes : Bytes) (data : ByteArray) (enough : Prop) [Decidable enough] (room : Nat) :
    bytes.appendTo (if enough then data else withRoom data room) = data ++ bytes.toByteArray := by
  rw [withRoom_eq, ite_self, Bytes.appendTo_eq]

/-- The server decodes a message `r` apart from its data, `bytes`: adding both is adding the message
that has them. -/
theorem Upload.add_eq (u : Upload) (r : WriteRequest) (bytes : Bytes) :
    u.add r bytes = u.addRequest { r with data := toBlob bytes.toByteArray } := by
  have h : (Bytes.ofByteArray bytes.toByteArray).size = bytes.size := by
    rw [← Bytes.size_eq, Bytes.toByteArray_ofByteArray, Bytes.size_eq]
  simp only [addRequest, add, accepts, data_add, toBlob, h, Bytes.toByteArray_ofByteArray]

/-- The hash that `done` finishes is that of the bytes. -/
theorem finishAll_toBlob {s : Sha256.State} {data : ByteArray} (h : s.Of data.data.toList)
    (hs : data.size < 2 ^ 64) : Sha256.finishAll s data = sha256 (toBlob data) :=
  Sha256.State.Of.finishAll_eq (b := toBlob data) h (toBlob_size _ hs)

/-- The bytes of the first `k` messages. -/
def bytesAfter (rs : Array WriteRequest) : Nat → ByteArray
  | 0 => .empty
  | k + 1 => bytesAfter rs k ++ rs[k]!.data.data

theorem bytesAfter_mono (rs : Array WriteRequest) {j k : Nat} (h : j ≤ k) :
    (bytesAfter rs j).size ≤ (bytesAfter rs k).size := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (by simp [bytesAfter, ByteArray.size_append])

theorem getU_ofNat (rs : Array WriteRequest) (k : Nat) (hk : k < rs.size) (hn : rs.size < 2 ^ 32) :
    CArray.getU rs (UInt32.toUSize (UInt32.ofNat k)) = rs[k]! := by
  rw [getU_u32]
  congr 1
  simp
  omega

theorem data_after_eq (rs : Array WriteRequest) (hok : SizesOk rs) (hn : rs.size < 2 ^ 32)
    (k : Nat) (hk : k ≤ rs.size) (hs : (bytesAfter rs k).size < 2 ^ 64) :
    data_after rs k = toBlob (bytesAfter rs k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hm : rs[k]!.data = toBlob rs[k]!.data.data := by
      rw [getElem!_pos rs k (by omega)]
      exact hok _ (Array.getElem_mem _)
    simp only [bytesAfter, ByteArray.size_append] at hs ⊢
    rw [data_after, ih (by omega) (by omega), getU_ofNat rs k (by omega) hn, hm,
      blob_append_toBlob _ _ hs]
    rfl

/-- That message `i` keeps to the rules, for one that others may follow. -/
def Follows (rs : Array WriteRequest) (i : Nat) : Prop :=
  (rs[i]!.has_resource = true → rs[i]!.resource = rs[0]!.resource) ∧
    rs[i]!.write_offset.toUInt64 = (bytesAfter rs i).size.toUInt64

/-- That the first `k` messages can be the start of a whole upload. -/
def Starts (rs : Array WriteRequest) (k : Nat) : Prop :=
  (∀ i, i < k → Follows rs i) ∧ (∀ i, i + 1 < k → rs[i]!.finish_write = false) ∧
    (0 < k → (0 : Int64) ≤ rs[0]!.resource.size_bytes ∧
      (bytesAfter rs k).size ≤ rs[0]!.resource.size_bytes.toUInt64.toNat)

/-- That `hash` is what the first `n` bytes of `data` compress to, all whole blocks. -/
structure Hashed (hash : Task Sha256.State) (n : Nat) (data : ByteArray) : Prop where
  le : n ≤ data.size
  blocks : n % 64 = 0
  state : hash.get.Of (data.data.toList.take n)

theorem Hashed.append {hash : Task Sha256.State} {n : Nat} {data : ByteArray} (h : Hashed hash n data)
    (more : ByteArray) : Hashed hash n (data ++ more) := by
  have hle : n ≤ data.data.toList.length := h.le
  refine ⟨by rw [ByteArray.size_append]; have := h.le; omega, h.blocks, ?_⟩
  rw [ByteArray.data_append, Array.toList_append, List.take_append_of_le_length hle]
  exact h.state

/-- Hashing the blocks from `n` up to `m`. -/
theorem Hashed.hashPiece {hash : Task Sha256.State} {n m : Nat} {data : ByteArray}
    (h : Hashed hash n data) (hn : n ≤ m) (hm : m ≤ data.size) (hb : m % 64 = 0) :
    Hashed (hashPiece hash (data.extract n m)) m data := by
  have hle : m ≤ data.data.toList.length := hm
  have h64 := h.blocks
  refine ⟨hm, hb, ?_⟩
  have hs := h.state
  unfold Sha256.State.Of at hs ⊢
  have hget : (Store.hashPiece hash (data.extract n m)).get =
      Sha256.blocksAll (data.extract n m) hash.get := rfl
  have hlist : (data.extract n m).data.toList = (data.data.toList.take m).drop n := by
    simp [ByteArray.data_extract, List.extract_eq_take_drop, List.drop_take]
  have hsize : (data.extract n m).size = m - n := by
    rw [ByteArray.size_extract]; omega
  have hsplit : data.data.toList.take m = data.data.toList.take n ++ (data.data.toList.take m).drop n := by
    conv => lhs; rw [← List.take_append_drop n (data.data.toList.take m)]
    rw [List.take_take, Nat.min_eq_left hn]
  rw [hget, Sha256.blocksAll_eq, hlist, hsize, hs]
  have l1 : (data.data.toList.take n).length = n := by rw [List.length_take]; omega
  have l2 : (data.data.toList.take m).length = m := by rw [List.length_take]; omega
  rw [l1, l2]
  conv => rhs; rw [hsplit, show m / 64 = n / 64 + (m - n) / 64 by omega]
  rw [Sha256.listBlocks_append _ _ _ _ _ (by rw [l1]; omega)]

/-- What `done` makes of it is the hash of all the bytes. -/
theorem Hashed.finish {hash : Task Sha256.State} {n : Nat} {data : ByteArray} (h : Hashed hash n data)
    (hs : data.size < 2 ^ 64) :
    Sha256.finishAll (Sha256.advance hash.get data n) data = sha256 (toBlob data) := by
  have hle := h.le
  have hsplit : data = data.extract 0 n ++ data.extract n data.size := by
    rw [ByteArray.extract_append_extract, Nat.min_eq_left (Nat.zero_le n), Nat.max_eq_right hle,
      ByteArray.extract_zero_size]
  have hsize : (data.extract 0 n).size = n := by rw [ByteArray.size_extract]; omega
  have hold : hash.get.Of (data.extract 0 n).data.toList := by
    have := h.state
    simpa [ByteArray.data_extract, List.extract_eq_take_drop] using this
  have := hold.advance (new := data.extract n data.size)
  rw [← hsplit, hsize] at this
  exact finishAll_toBlob this hs

/-- What an upload holds after the first `k` messages. -/
structure Upload.After (u : Upload) (rs : Array WriteRequest) (k : Nat) : Prop where
  started : u.started = decide (0 < k)
  named : 0 < k → u.has_resource = rs[0]!.has_resource ∧ u.resource = rs[0]!.resource
  unnamed : k = 0 → u.has_resource = false
  whole : u.whole = true ↔ Starts rs k
  finished : u.finished = (decide (0 < k) && rs[k - 1]!.finish_write)
  data : u.whole = true → u.data = bytesAfter rs k ∧ Hashed u.hash u.hashed (bytesAfter rs k)

theorem Upload.After.empty (rs : Array WriteRequest) : ({} : Upload).After rs 0 where
  started := rfl
  named h := absurd h (by simp)
  unnamed _ := rfl
  whole := by simp [Starts]
  finished := rfl
  data _ := ⟨rfl, Nat.le_refl 0, rfl, .empty⟩

theorem Starts.succ (rs : Array WriteRequest) (k : Nat) :
    Starts rs (k + 1) ↔ Starts rs k ∧ (0 < k → rs[k - 1]!.finish_write = false) ∧ Follows rs k ∧
      (0 : Int64) ≤ rs[0]!.resource.size_bytes ∧
      (bytesAfter rs (k + 1)).size ≤ rs[0]!.resource.size_bytes.toUInt64.toNat := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    obtain ⟨h4, h5⟩ := h3 (by omega)
    refine ⟨⟨fun i hi => h1 i (by omega), fun i hi => h2 i (by omega), fun _ => ⟨h4, ?_⟩⟩,
      fun hk => h2 (k - 1) (by omega), h1 k (by omega), h4, h5⟩
    exact Nat.le_trans (bytesAfter_mono rs (Nat.le_succ k)) h5
  · rintro ⟨⟨h1, h2, -⟩, h4, h5, h6, h7⟩
    refine ⟨fun i hi => ?_, fun i hi => ?_, fun _ => ⟨h6, h7⟩⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
      · exact h1 i h
      · exact h ▸ h5
    · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
      · exact h2 i h
      · have := h4 (by omega)
        rwa [show k - 1 = i by omega] at this

theorem Upload.After.add {u : Upload} {rs : Array WriteRequest} {k : Nat} (h : u.After rs k) : (u.addRequest rs[k]!).After rs (k + 1) := by
  have hres : (if u.started then u.resource else rs[k]!.resource) = rs[0]!.resource := by
    rw [h.started]
    by_cases h0 : 0 < k
    · simp [h0, (h.named h0).2]
    · simp [show k = 0 by omega]
  have hhas : (if u.started then u.has_resource else rs[k]!.has_resource) = rs[0]!.has_resource := by
    rw [h.started]
    by_cases h0 : 0 < k
    · simp [h0, (h.named h0).1]
    · simp [show k = 0 by omega]
  have hacc : u.accepts rs[0]!.resource rs[k]! rs[k]!.data.data.size = true ↔ Starts rs (k + 1) := by
    rw [Starts.succ, ← h.whole]
    by_cases hw : u.whole = true
    · have hf : u.finished = false ↔ (0 < k → rs[k - 1]!.finish_write = false) := by
        rw [h.finished]; by_cases h0 : 0 < k <;> simp [h0]
      rw [← hf]
      simp only [Upload.accepts, hw, (h.data hw).1, Follows, bytesAfter, ByteArray.size_append,
        Bool.and_eq_true, Bool.true_and, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq,
        beq_iff_eq, true_and, and_assoc]
      cases rs[k]!.has_resource <;> simp
    · simp [Upload.accepts, hw]
  have hsize : (Bytes.ofByteArray rs[k]!.data.data).size = rs[k]!.data.data.size := rfl
  have hadd (ha : u.accepts rs[0]!.resource rs[k]! rs[k]!.data.data.size = true) :
      ∃ room hash hashed, u.addRequest rs[k]! =
        { started := true, has_resource := rs[0]!.has_resource, resource := rs[0]!.resource
          whole := true, finished := rs[k]!.finish_write
          data := u.data ++ rs[k]!.data.data, room, hash, hashed } ∧
        (Hashed u.hash u.hashed u.data → Hashed hash hashed (u.data ++ rs[k]!.data.data)) := by
    simp only [Upload.addRequest, Upload.add, hres, hhas, hsize, data_add,
      Bytes.toByteArray_ofByteArray, ite_eq_left ha]
    split
    · next hp =>
      unfold pieceSize at hp
      refine ⟨_, _, _, rfl, fun hh => ?_⟩
      have hh := hh.append rs[k]!.data.data
      have := hh.blocks
      exact hh.hashPiece (by omega) (by rw [ByteArray.size_append]; omega) (by omega)
    · exact ⟨_, _, _, rfl, fun hh => hh.append _⟩
  by_cases ha : u.accepts rs[0]!.resource rs[k]! rs[k]!.data.data.size = true
  · have hw : u.whole = true := by
      simp only [Upload.accepts, Bool.and_eq_true] at ha
      exact ha.1.1.1.1.1
    obtain ⟨hd1, hd2⟩ := h.data hw
    obtain ⟨room, hash, hashed, hadd, hh⟩ := hadd ha
    rw [hadd]
    exact ⟨by simp, fun _ => ⟨rfl, rfl⟩, by simp, by simp [hacc.mp ha], by simp,
      fun _ => ⟨by rw [hd1]; rfl, by rw [bytesAfter, ← hd1]; exact hh (hd1 ▸ hd2)⟩⟩
  · have hadd : u.addRequest rs[k]! =
        { started := true, has_resource := rs[0]!.has_resource, resource := rs[0]!.resource
          whole := false, finished := rs[k]!.finish_write } := by
      simp only [Upload.addRequest, Upload.add, hres, hhas, hsize, ite_eq_right ha]
    rw [hadd]
    exact ⟨by simp, fun _ => ⟨rfl, rfl⟩, by simp, by simp [← hacc, ha], by simp, by simp⟩

theorem Upload.after_all (rs : Array WriteRequest) :
    (rs.foldl Upload.addRequest {}).After rs rs.size := by
  refine Array.foldl_induction (motive := fun k (u : Upload) => u.After rs k) (.empty rs)
    fun i u h => ?_
  have := h.add
  rwa [getElem!_pos rs i.val i.isLt] at this

/-- The model takes an upload for whole when all its messages can start one, and the last finishes. -/
theorem size_toInt64 {n : Nat} (h : n < 2 ^ 63) :
    (0 : Int64) ≤ n.toUInt64.toInt64 ∧ n.toUInt64.toInt64.toUInt64.toNat = n := by
  constructor
  · rw [Int64.le_iff_toInt_le]
    have : n.toUInt64.toInt64.toInt = n := by
      have hn : n.toUInt64.toBitVec.toNat = n := by
        show n.toUInt64.toNat = n
        simp; omega
      show n.toUInt64.toBitVec.toInt = n
      rw [BitVec.toInt_eq_toNat_cond, hn]
      omega
    rw [this]
    simp
  · simp
    omega

theorem write_is_whole_eq (rs : Array WriteRequest) (hok : SizesOk rs) (hn : rs.size < 2 ^ 32)
    (hs : (bytesAfter rs rs.size).size < 2 ^ 63)
    (hd : rs[0]!.resource.size_bytes = (bytesAfter rs rs.size).size.toUInt64.toInt64) :
    write_is_whole rs rs.size.toUInt32 = true ↔
      0 < rs.size ∧ rs[0]!.has_resource = true ∧ Starts rs rs.size ∧
        rs[rs.size - 1]!.finish_write = true := by
  have hnn : rs.size.toUInt32.toNat = rs.size := by simp; omega
  have h0 : CArray.get rs 0 = rs[0]! := rfl
  have hoff (i : Nat) (hi : i < rs.size) :
      (data_after rs i).size = (bytesAfter rs i).size.toUInt64 := by
    have := bytesAfter_mono rs (Nat.le_of_lt hi)
    rw [data_after_eq rs hok hn i (by omega) (by omega)]
    rfl
  have hfin (i : Nat) (hi : i < rs.size) :
      (UInt32.ofNat i == rs.size.toUInt32 - 1) = decide (i = rs.size - 1) := by
    have h1 : (rs.size.toUInt32 - 1).toNat = rs.size - 1 := by
      rw [UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr (by rw [hnn]; simp; omega)), hnn]
      rfl
    rw [Bool.eq_iff_iff, beq_iff_eq, ← UInt32.toNat_inj, h1, decide_eq_true_iff]
    simp
    omega
  have hmsg (i : Nat) (hi : i < rs.size) : message_ok rs rs.size.toUInt32 (UInt32.ofNat i) ↔
      Follows rs i ∧ rs[i]!.finish_write = decide (i = rs.size - 1) := by
    have hin : (UInt32.ofNat i).toNat = i := by simp; omega
    simp only [message_ok, getU_ofNat rs i hi hn, h0, hin, hoff i hi, hfin i hi, Follows, and_assoc]
  have hall : (∀ i, i < rs.size.toUInt32 → message_ok rs rs.size.toUInt32 i) ↔
      ∀ i, i < rs.size → Follows rs i ∧ rs[i]!.finish_write = decide (i = rs.size - 1) := by
    constructor
    · intro h i hi
      exact (hmsg i hi).mp (h _ (UInt32.lt_iff_toNat_lt.mpr (by rw [hnn]; simp; omega)))
    · intro h i hi
      have hi' := UInt32.lt_iff_toNat_lt.mp hi
      rw [hnn] at hi'
      have := (hmsg i.toNat hi').mpr (h _ hi')
      simpa using this
  have hnames : write_names_blob rs rs.size.toUInt32 = true ↔
      0 < rs.size ∧ rs[0]!.has_resource = true := by
    have : (0 : UInt32) < rs.size.toUInt32 ↔ 0 < rs.size := by
      rw [UInt32.lt_iff_toNat_lt, hnn]; rfl
    simp [write_names_blob, ← this]
  rw [write_is_whole_iff, hnames, hall, and_assoc]
  refine and_congr_right fun hpos => and_congr_right fun _ => ?_
  obtain ⟨hsz1, hsz2⟩ := size_toInt64 hs
  constructor
  · intro h
    refine ⟨⟨fun i hi => (h i hi).1, fun i hi => ?_, fun _ => ?_⟩, ?_⟩
    · rw [(h i (by omega)).2]; simp; omega
    · rw [hd]; exact ⟨hsz1, Nat.le_of_eq hsz2.symm⟩
    · rw [(h _ (by omega)).2]; simp
  · rintro ⟨⟨h1, h2, -⟩, h3⟩ i hi
    refine ⟨h1 i hi, ?_⟩
    by_cases he : i = rs.size - 1
    · simp [he, h3]
    · rw [h2 i (by omega)]; simp [he]

theorem model_insert (s : Store) (d : Digest) (data : ByteArray) :
    ({ s with blobs := s.blobs.insert d data } : Store).model =
      blob_map_put s.model d (toBlob data) := by
  simp only [model, blob_map_put, blob_map.mk.injEq]
  funext x
  rw [Std.HashMap.getElem?_insert]
  by_cases h : d = x
  · simp [h]
  · simp [h, Ne.symm h]

/-- `write`, given a complete upload, is the model's `Write`, given all of its messages. The model
counts in 64 bits, so the messages may not hold more bytes than that, and in 32 bits how many. -/
theorem write_eq (s : Store) (rs : Array WriteRequest) (out : WriteResponse) (hok : SizesOk rs)
    (hn : rs.size < 2 ^ 32) (hs : (bytesAfter rs rs.size).size < 2 ^ 63) :
    let r := s.write (rs.foldl Upload.addRequest {}).done
    Write s.model rs rs.size.toUInt32 out = (r.1, r.2.model,
      if r.1 = RPC_OK then out.modify_committed_size fun _ => rs[0]!.resource.size_bytes
      else out) := by
  have hu := Upload.after_all rs
  generalize rs.foldl Upload.addRequest {} = u at hu
  have hnn : rs.size.toUInt32.toNat = rs.size := by simp; omega
  have h0 : CArray.get rs 0 = rs[0]! := rfl
  have hdata : write_data rs rs.size.toUInt32 = toBlob (bytesAfter rs rs.size) := by
    rw [write_data_eq, hnn, data_after_eq rs hok hn _ (Nat.le_refl _) (by omega)]
  have hdig : digest_of (toBlob (bytesAfter rs rs.size)) =
      { hash := sha256 (toBlob (bytesAfter rs rs.size))
        size_bytes := (bytesAfter rs rs.size).size.toUInt64.toInt64 } := rfl
  have hnames : write_names_blob rs rs.size.toUInt32 = u.has_resource := by
    have : (0 : UInt32) < rs.size.toUInt32 ↔ 0 < rs.size := by
      rw [UInt32.lt_iff_toNat_lt, hnn]; rfl
    by_cases hpos : 0 < rs.size
    · simp [write_names_blob, this.mpr hpos, (hu.named hpos).1]
    · simp [write_names_blob, this, hpos, hu.unnamed (by omega)]
  -- Whether the bytes are a whole upload of the blob named.
  have hdone (hh : u.has_resource = true) : u.done.data =
      if write_is_whole rs rs.size.toUInt32 = true ∧
        rs[0]!.resource = digest_of (toBlob (bytesAfter rs rs.size))
      then some (bytesAfter rs rs.size) else none := by
    have hpos : 0 < rs.size := Nat.pos_of_ne_zero fun h => by simp [hu.unnamed h] at hh
    obtain ⟨hn1, hn2⟩ := hu.named hpos
    simp only [Upload.done, Upload.doneWith]
    by_cases hw : u.whole = true
    · obtain ⟨hd1, hd2⟩ := hu.data hw
      have hhash : Sha256.finishAll (Sha256.advance u.hash.get (bytesAfter rs rs.size) u.hashed)
          (bytesAfter rs rs.size) = sha256 (toBlob (bytesAfter rs rs.size)) := hd2.finish (by omega)
      rw [hw, hu.finished, hn2, hd1, hhash, ← hdig]
      by_cases hr : rs[0]!.resource = digest_of (toBlob (bytesAfter rs rs.size))
      · have := write_is_whole_eq rs hok hn hs (by rw [hr, hdig])
        by_cases hf : rs[rs.size - 1]!.finish_write = true
        · have hw' := this.mpr ⟨hpos, hn1 ▸ hh, hu.whole.mp hw, hf⟩
          rw [hr, hf, hw']
          simp [hpos]
        · simp [hpos, hf, this]
      · simp [hr]
    · by_cases hr : rs[0]!.resource = digest_of (toBlob (bytesAfter rs rs.size))
      · have := write_is_whole_eq rs hok hn hs (by rw [hr, hdig])
        simp [hw, this, ← hu.whole]
      · simp [hw, hr]
  rw [Write_eq, hnames, h0, hdata]
  simp only [write]
  have e1 : u.done.has_resource = u.has_resource := rfl
  have e2 : u.done.resource = u.resource := rfl
  simp only [e1, e2]
  by_cases hh : u.has_resource = true
  · have hpos : 0 < rs.size := Nat.pos_of_ne_zero fun h => by simp [hu.unnamed h] at hh
    rw [hdone hh, (hu.named hpos).2, has_eq, cas_has_eq]
    by_cases hst : (stored s.model rs[0]!.resource).isSome = true
    · simp [hh, hst]
    · by_cases hz : MAX_CAS_BLOB_SIZE_BYTES < rs[0]!.resource.size_bytes
      · simp [hh, hst, hz, RPC_INVALID_ARGUMENT, RPC_OK]
      simp only [ite_eq_right hz]
      by_cases hc : write_is_whole rs rs.size.toUInt32 = true ∧
          rs[0]!.resource = digest_of (toBlob (bytesAfter rs rs.size))
      · simp only [ite_eq_left hc]
        simp [hh, hst, model_insert]
      · simp only [ite_eq_right hc]
        simp [hh, hst, RPC_INVALID_ARGUMENT, RPC_OK]
  · simp [hh, RPC_INVALID_ARGUMENT, RPC_OK]

/-- A complete upload keeps the store's sizes within bounds, whatever its messages are. -/
theorem write_ok (s : Store) (h : s.Ok) (rs : Array WriteRequest) :
    (s.write (rs.foldl Upload.addRequest {}).done).2.Ok := by
  have hu := Upload.after_all rs
  generalize rs.foldl Upload.addRequest {} = u at hu
  simp only [write]
  split
  · exact h
  split
  · exact h
  split
  · exact h
  split
  · exact h
  · rename_i data hdata
    intro d x hx
    rw [Std.HashMap.getElem?_insert] at hx
    split at hx
    · rw [← Option.some.inj hx]
      simp only [Upload.done, Upload.doneWith, Option.ite_none_right_eq_some, Bool.and_eq_true] at hdata
      obtain ⟨⟨⟨hw, -⟩, -⟩, he⟩ := hdata
      rw [← Option.some.inj he, (hu.data hw).1]
      by_cases hpos : 0 < rs.size
      · obtain ⟨h1, h2⟩ := (hu.whole.mp hw).2.2 hpos
        have : rs[0]!.resource.size_bytes.toUInt64.toNat < 2 ^ 63 := by
          have h : (0 : Int) ≤ rs[0]!.resource.size_bytes.toBitVec.toInt :=
            Int64.le_iff_toInt_le.mp h1
          have h' := rs[0]!.resource.size_bytes.toBitVec.isLt
          rw [BitVec.toInt_eq_toNat_cond] at h
          show rs[0]!.resource.size_bytes.toBitVec.toNat < 2 ^ 63
          omega
        omega
      · rw [show rs.size = 0 by omega]; simp [bytesAfter]
    · exact h d x hx

/-! ## A store in parts

The server keeps many stores, and asks the one that a digest belongs to. Whatever rule `part` says
which that is, together they answer as the model's one store does. -/

section Parts

variable {ι : Type} (part : Digest → ι) (stores : ι → Store)

/-- The model's store that `stores` stand for together. -/
def whole : blob_map := ⟨fun d => (stores (part d)).model.find d⟩

theorem whole_new : whole part (fun _ => {}) = cas_new := by
  simp only [whole, model_new]

theorem stored_whole (d : Digest) :
    stored (whole part stores) d = stored (stores (part d)).model d := rfl

theorem whole_has_eq (d : Digest) : (stores (part d)).has d = cas_has (whole part stores) d := by
  rw [has_eq, cas_has_eq, cas_has_eq, stored_whole]

/-- Asking for each digest's blob in its part finds what the model's `FindMissingBlobs` does. -/
theorem whole_findMissing_eq (ds : Array Digest) (hn : ds.size < 2 ^ 32) :
    Lists ds.size
      (FindMissingBlobs (whole part stores) { blob_digests := ds, n_blob_digests := ds.size.toUInt32 })
      (ds.filter fun d => !(stores (part d)).has d).toList :=
  FindMissingBlobs_lists _ (fun d => (stores (part d)).has d) (whole_has_eq part stores) ds hn

/-- `read` in the blob's part is the model's `Read`. -/
theorem whole_read_eq (q : ReadRequest) (h : (stores (part q.resource)).Ok) (out : ReadResponse) :
    let r := (stores (part q.resource)).read q
    Read (whole part stores) q out =
      (r.1, if r.1 = RPC_OK then { data := toBlob r.2 } else out) := by
  intro r
  rw [← read_eq _ h q out, Read_eq, Read_eq, stored_whole]

/-- `write` in the blob's part is the model's `Write`, and the other parts stay as they are. -/
theorem whole_write_eq [DecidableEq ι] (rs : Array WriteRequest) (out : WriteResponse)
    (hok : SizesOk rs) (hn : rs.size < 2 ^ 32) (hs : (bytesAfter rs rs.size).size < 2 ^ 63) :
    let i := part rs[0]!.resource
    let r := (stores i).write (rs.foldl Upload.addRequest {}).done
    Write (whole part stores) rs rs.size.toUInt32 out =
      (r.1, whole part (fun j => if j = i then r.2 else stores j),
        if r.1 = RPC_OK then out.modify_committed_size fun _ => rs[0]!.resource.size_bytes
        else out) := by
  intro i r
  have h := write_eq (stores i) rs out hok hn hs
  simp only [] at h
  have h0 : CArray.get rs 0 = rs[0]! := rfl
  have same (t : Store) (ht : t.model = (stores i).model) :
      whole part (fun j => if j = i then t else stores j) = whole part stores := by
    simp only [whole, blob_map.mk.injEq]
    funext d
    split
    · next hd => rw [ht, hd]
    · rfl
  have put (t : Store) (b : blob) (ht : t.model = blob_map_put (stores i).model rs[0]!.resource b) :
      whole part (fun j => if j = i then t else stores j) =
        blob_map_put (whole part stores) rs[0]!.resource b := by
    simp only [whole, blob_map_put, blob_map.mk.injEq]
    funext d
    by_cases hd : part d = i
    · rw [ite_eq_left hd, ht, hd]; rfl
    · rw [ite_eq_right hd, ite_eq_right (fun e : d = rs[0]!.resource => hd (by rw [e]))]
  rw [Write_eq, h0] at h ⊢
  rw [stored_whole]
  split at h
  · next h1 =>
    simp only [Prod.mk.injEq] at h
    rw [ite_eq_left h1, same _ h.2.1.symm, ← h.2.2, ← h.1]
  · next h1 =>
    rw [ite_eq_right h1]
    split at h
    · next h2 =>
      simp only [Prod.mk.injEq] at h
      rw [ite_eq_left h2, same _ h.2.1.symm, ← h.2.2, ← h.1]
    · next h2 =>
      rw [ite_eq_right h2]
      split at h
      · next h3 =>
        simp only [Prod.mk.injEq] at h
        rw [ite_eq_left h3, same _ h.2.1.symm, ← h.2.2, ← h.1]
      · next h3 =>
        rw [ite_eq_right h3]
        split at h
        · next h4 =>
          simp only [Prod.mk.injEq] at h
          rw [ite_eq_left h4, put _ _ h.2.1.symm, ← h.2.2, ← h.1]
        · next h4 =>
          simp only [Prod.mk.injEq] at h
          rw [ite_eq_right h4, same _ h.2.1.symm, ← h.2.2, ← h.1]

end Parts

end Store
