module

public import CStyle
public import spec.model.service.Cas.Server
public import spec.external.fips.Sha256
public import impl.proofs.spec.Shared
import Std.Tactic.Do
public import spec.external.reapi.Cas
public import spec.requirements.Cas

/-! Proof helpers: lemmas about the CAS that the properties' proofs use. Nobody reviewing the model or its properties has to read them: the
build checks them. -/

open Std.Do
-- `mvcgen` is being renamed `vcgen`; Lean v4.36's `vcgen` is still experimental.
set_option linter.deprecated.syntax false

@[expose] public section

/-! Our store as a server: its calls are those of the model. -/

@[simp] theorem cas_server_new : (cas_server.new : blob_map) = Cas.new := rfl
@[simp] theorem cas_server_evict (cas : blob_map) (d : Digest) : cas_server.evict cas d = Cas.evict cas d := rfl
@[simp] theorem cas_server_Read (cas : blob_map) (q : ReadRequest) (out : ReadResponse) : cas_server.Read cas q out = Read cas q out := rfl
@[simp] theorem cas_server_Write {S : Type} [CArray S WriteRequest] (cas : blob_map) (rs : S) (n : uint32_t) (out : WriteResponse) :
    cas_server.Write cas rs n out = Write cas rs n out := rfl
@[simp] theorem cas_server_FindMissingBlobs (cas : blob_map) (r : FindMissingBlobsRequest) :
    cas_server.FindMissingBlobs cas r = FindMissingBlobs cas r := rfl

/-- Digests with the same hash, byte by byte, and size are the same. -/
theorem digest_ext {a b : Digest} (hs : a.size_bytes = b.size_bytes)
    (hd : ∀ i : UInt32, i < 32 → a.hash.bytes[i.toNat]! = b.hash.bytes[i.toNat]!) : a = b := by
  refine Digest.ext _ _ (sha256_hash.ext _ _ (Array.ext (by simp) fun k hk _ => ?_)) hs
  simp at hk
  have := hd k.toUInt32 (by simp [UInt32.lt_iff_toNat_lt]; omega)
  have hkk : k.toUInt32.toNat = k := by simp; omega
  rw [hkk] at this
  simpa [getElem!_pos, hk] using this

theorem is_same_digest_iff (a b : Digest) : Digest.is_same a b = true ↔ a = b := by
  generalize h : Digest.is_same a b = r
  apply Id.of_wp_run_eq h
  mvcgen
  invariants
  | inv1 => fun s => ULift.up (32 - s.2.toNat)
  | inv2 => ⇓ r => match r with
    | .inl s => ⌜s.1 = none ∧ ∀ j : UInt32, j < s.2 → j < 32 →
        a.hash.bytes[j.toNat]! = b.hash.bytes[j.toNat]!⌝
    | .inr s => ⌜(s.1 = some false ∧ a ≠ b) ∨ (s.1 = none ∧ ∀ j : UInt32, j < 32 →
        a.hash.bytes[j.toNat]! = b.hash.bytes[j.toNat]!)⌝
  all_goals (try simp only [WhileVariant.eval] at *)
  case vc1 =>
    rename_i b _ i _ hi _ hne hinv
    refine .inl ⟨trivial, fun hab => ?_⟩
    simp [hab] at hne
  case vc2 =>
    rename_i s _ i _ hi _ heq hinv
    simp +zetaDelta only [CStyle.CIndex.toNat_uint32, decide_eq_true_eq] at hi heq
    have hi' := UInt32.lt_iff_toNat_lt.mp hi
    simp at hi'
    have hsum : (s.2 + 1).toNat = s.2.toNat + 1 := by rw [UInt32.toNat_add]; simp; omega
    refine ⟨_, rfl, ?_, trivial, fun j hj hj8 => ?_⟩
    · have := hinv.1
      simp +zetaDelta [hsum] at this ⊢
      omega
    · rcases lt_succ_u32 hi hj with h | h
      · exact hinv.2.2 j h hj8
      · subst h
        simpa [hi'] using heq
  case vc5 =>
    rename_i hge hinv
    refine .inr ⟨trivial, fun j hj => hinv.2.2 j ?_ hj⟩
    simp +zetaDelta only [decide_eq_true_eq, UInt32.not_lt] at hge
    exact UInt32.lt_of_lt_of_le hj hge
  case vc6 => exact ⟨trivial, fun j hj => absurd hj (by simp)⟩
  case vc7 =>
    rename_i x hx hinv
    rcases hinv with ⟨h1, h2⟩ | ⟨h1, -⟩
    · rw [h1] at hx
      simp [← Option.some.inj hx, h2]
    · simp [h1] at hx
  case vc8 =>
    rename_i hx hinv
    rcases hinv with ⟨h1, -⟩ | ⟨-, h2⟩
    · simp [h1] at hx
    · exact ⟨fun h => digest_ext (by simpa using h) h2, fun h => by simp [h]⟩

theorem is_same_digest_eq (a b : Digest) : Digest.is_same a b = decide (a = b) := by
  rw [Bool.eq_iff_iff, is_same_digest_iff, decide_eq_true_iff]

theorem is_digest_of_eq (d : Digest) (b : Blob) :
    Digest.is_of d b = decide (d = Digest.of b) := by
  simp [Digest.is_of, is_same_digest_eq]

/-! Comparing blobs. -/

theorem is_same_blob_of (a b : Blob) (hs : a.size = b.size)
    (hd : ∀ i : UInt64, i < a.size → CArray.get a.data i.toNat = CArray.get b.data i.toNat) :
    Blob.is_same a b = true := by
  generalize h : Blob.is_same a b = r
  apply Id.of_wp_run_eq h
  mvcgen
  invariants
  | inv1 => fun s => ULift.up (a.size.toNat - s.2.toNat)
  | inv2 => ⇓ r => match r with
    | .inl s => ⌜s.1 = none⌝
    | .inr s => ⌜s.1 = none⌝
  all_goals (try simp only [WhileVariant.eval] at *)
  case vc1 => simp_all
  case vc2 =>
    rename_i i _ hi _ hne _
    simp +zetaDelta only [decide_eq_true_eq] at hi hne
    exact absurd (hd _ hi) (by simpa using hne)
  case vc3 =>
    rename_i s _ i _ hi _ _ hinv
    simp +zetaDelta only [decide_eq_true_eq] at hi
    have hi' := UInt64.lt_iff_toNat_lt.mp hi
    have hn := UInt64.toNat_lt a.size
    have hsum : (s.2 + 1).toNat = s.2.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
    refine ⟨_, rfl, ?_⟩
    have := hinv.1
    simp +zetaDelta [hsum] at this ⊢
    omega
  case vc8 => simp_all

theorem is_same_blob_self (b : Blob) : Blob.is_same b b = true :=
  is_same_blob_of b b rfl fun _ _ => rfl

theorem empty_blob_size : Blob.empty.size = 0 := rfl

/-! What setting a member of a `lean struct` changes. -/

@[simp] theorem blob_data_data (b : Blob) (f) : (b.modify_data f).data = f b.data := rfl
@[simp] theorem blob_data_size (b : Blob) (f) : (b.modify_data f).size = b.size := rfl
@[simp] theorem blob_size_data (b : Blob) (f) : (b.modify_size f).data = b.data := rfl
@[simp] theorem blob_size_size (b : Blob) (f) : (b.modify_size f).size = f b.size := rfl

@[simp] theorem response_digests_digests (r : FindMissingBlobsResponse) (f) :
    (r.modify_missing_blob_digests f).missing_blob_digests = f r.missing_blob_digests := rfl
@[simp] theorem response_digests_n (r : FindMissingBlobsResponse) (f) :
    (r.modify_missing_blob_digests f).n_missing_blob_digests = r.n_missing_blob_digests := rfl
@[simp] theorem response_n_digests (r : FindMissingBlobsResponse) (f) :
    (r.modify_n_missing_blob_digests f).missing_blob_digests = r.missing_blob_digests := rfl
@[simp] theorem response_n_n (r : FindMissingBlobsResponse) (f) :
    (r.modify_n_missing_blob_digests f).n_missing_blob_digests = f r.n_missing_blob_digests := rfl

theorem rest_of_blob_spec' (b : Blob) (o : uint64_t) :
    (Blob.rest b o).size = b.size - o ∧ (Blob.rest b o).data.size = (b.size - o).toNat ∧
      ∀ i : UInt64, i < b.size - o →
        CArray.get (Blob.rest b o).data i.toNat = CArray.get b.data (o + i).toNat := by
  generalize h : Blob.rest b o = r
  apply Id.of_wp_run_eq h
  mvcgen
  invariants
  | inv1 => fun s => ULift.up ((b.size - o).toNat - s.2.toNat)
  | inv2 => ⇓ r => match r with
    | .inl s => ⌜s.1.size = b.size - o ∧ s.1.data.size = (b.size - o).toNat ∧ s.2 ≤ b.size - o ∧
        ∀ i : UInt64, i < s.2 → CArray.get s.1.data i.toNat = CArray.get b.data (o + i).toNat⌝
    | .inr s => ⌜s.1.size = b.size - o ∧ s.1.data.size = (b.size - o).toNat ∧
        ∀ i : UInt64, i < b.size - o → CArray.get s.1.data i.toNat = CArray.get b.data (o + i).toNat⌝
  all_goals (try simp only [WhileVariant.eval] at *)
  case vc1 =>
    rename_i s _ _ i hi _ _ hinv
    simp +zetaDelta only [decide_eq_true_eq] at hi
    obtain ⟨hv, hsz, hds, hle, hget⟩ := hinv
    rw [hsz] at hi
    obtain ⟨hsum, hle'⟩ := succ_u64 hi
    have hi' := UInt64.lt_iff_toNat_lt.mp hi
    refine ⟨_, rfl, ?_, ?_, ?_, hle', fun j hj => ?_⟩
    · simp +zetaDelta [hsum] at hv ⊢
      omega
    · simpa +zetaDelta using hsz
    · simpa +zetaDelta [bytes_size_modify] using hds
    · have hj' : j.toNat < s.1.data.size := by
        have := UInt64.lt_iff_toNat_lt.mp hj
        rw [hsum] at this
        omega
      simp +zetaDelta only [blob_data_data]
      rw [bytes_get_modify _ _ _ _ hj']
      rcases lt_succ_u64 hi hj with h | h
      · have := UInt64.lt_iff_toNat_lt.mp h
        rw [ite_eq_right (by simp; omega)]
        exact hget j h
      · subst h
        simp
  case vc4 =>
    rename_i s _ _ i hi hinv
    simp +zetaDelta only [decide_eq_true_eq] at hi
    obtain ⟨hv, hsz, hds, hle, hget⟩ := hinv
    rw [hsz, UInt64.not_lt] at hi
    exact ⟨hsz, hds, fun j hj => hget j (UInt64.lt_of_lt_of_le hj hi)⟩
  case vc5 =>
    refine ⟨by simp +zetaDelta, by simp +zetaDelta only [blob_data_data, blob_size_size]; exact bytes_size_zeros _,
      by simp [UInt64.le_iff_toNat_le],
      fun j hj => absurd hj (by simp)⟩

theorem rest_of_blob_spec (b : Blob) (o : uint64_t) :
    (Blob.rest b o).size = b.size - o ∧ ∀ i : UInt64, i < b.size - o →
      CArray.get (Blob.rest b o).data i.toNat = CArray.get b.data (o + i).toNat :=
  ⟨(rest_of_blob_spec' b o).1, (rest_of_blob_spec' b o).2.2⟩

theorem has_digest_iff {S : Type} [CArray S Digest] (ds : S) (n : uint32_t) (d : Digest) :
    Digest.is_among ds n d = true ↔
      ∃ i : uint32_t, i < n ∧ CArray.getU ds (UInt32.toUSize i) = d := by
  generalize h : Digest.is_among ds n d = r
  apply Id.of_wp_run_eq h
  mvcgen
  invariants
  | inv1 => fun s => ULift.up (n.toNat - s.2.toNat)
  | inv2 => ⇓ r => match r with
    | .inl s => ⌜s.1 = none ∧ ∀ i : uint32_t, i < s.2 → CArray.getU ds (UInt32.toUSize i) ≠ d⌝
    | .inr s => ⌜(s.1 = some true ∧ ∃ i : uint32_t, i < n ∧ CArray.getU ds (UInt32.toUSize i) = d) ∨
        (s.1 = none ∧ ∀ i : uint32_t, i < n → CArray.getU ds (UInt32.toUSize i) ≠ d)⌝
  all_goals (try simp only [WhileVariant.eval] at *)
  case vc1 =>
    rename_i s _ i hi _ _ he hinv
    exact .inl ⟨trivial, i, by simpa using hi, by simpa [is_same_digest_eq] using he⟩
  case vc2 =>
    rename_i s _ i hi _ _ he hinv
    simp +zetaDelta only [decide_eq_true_eq] at hi
    obtain ⟨hsum, -⟩ := succ_u32 hi
    have hi' := UInt32.lt_iff_toNat_lt.mp hi
    refine ⟨_, rfl, ?_, trivial, fun j hj => ?_⟩
    · have := hinv.1
      simp +zetaDelta [hsum] at this ⊢
      omega
    · rcases lt_succ_u32 hi hj with h | h
      · exact hinv.2.2 j h
      · subst h
        simpa [is_same_digest_eq] using he
  case vc5 =>
    rename_i s _ i hi hinv
    simp only [decide_eq_true_eq, UInt32.not_lt] at hi
    exact .inr ⟨trivial, fun j hj => hinv.2.2 j (UInt32.lt_of_lt_of_le hj hi)⟩
  case vc6 => exact ⟨trivial, fun j hj => absurd hj (by simp)⟩
  case vc7 =>
    rename_i x hx hinv
    rcases hinv with ⟨h1, h2⟩ | ⟨h1, -⟩ <;> rw [h1] at hx
    · simp [← Option.some.inj hx, h2]
    · simp at hx
  case vc8 =>
    rename_i hx hinv
    rcases hinv with ⟨h1, -⟩ | ⟨-, h2⟩
    · simp [h1] at hx
    · simpa using h2

/-- The same for an array in a message, by plain indices. -/
theorem has_digest_array (ds : Array Digest) (n : uint32_t) (d : Digest) :
    Digest.is_among ds n d = true ↔ ∃ i : Nat, i < n.toNat ∧ ds[i]! = d := by
  have hg (i : uint32_t) : CArray.getU ds (UInt32.toUSize i) = ds[i.toNat]! := by
    simp [CArray.getU]
  rw [has_digest_iff]
  constructor
  · rintro ⟨i, hi, h⟩
    exact ⟨i.toNat, UInt32.lt_iff_toNat_lt.mp hi, by rw [← hg, h]⟩
  · rintro ⟨i, hi, h⟩
    have hn := UInt32.toNat_lt n
    have ht : (UInt32.ofNat i).toNat = i :=
      UInt32.toNat_ofNat_of_lt' (by have : UInt32.size = 4294967296 := rfl; omega)
    exact ⟨.ofNat i, UInt32.lt_iff_toNat_lt.mpr (by rw [ht]; exact hi), by rw [hg, ht, h]⟩

theorem exists_lt_succ {p : Nat → Prop} (n : Nat) :
    (∃ i, i < n + 1 ∧ p i) ↔ (∃ i, i < n ∧ p i) ∨ p n := by
  constructor
  · rintro ⟨i, hi, h⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h' | rfl
    · exact .inl ⟨i, h', h⟩
    · exact .inr h
  · rintro (⟨i, hi, h⟩ | h)
    · exact ⟨i, by omega, h⟩
    · exact ⟨n, by omega, h⟩

/-- Storing `x` after the first `k` elements adds `x` to them. -/
theorem exists_push {ds : Array Digest} {k : Nat} (hk : k < ds.size) (x d : Digest) :
    (∃ i, i < k + 1 ∧ (ds.modify k fun _ => x)[i]! = d) ↔ (∃ i, i < k ∧ ds[i]! = d) ∨ x = d := by
  rw [exists_lt_succ]
  have h1 : (ds.modify k fun _ => x)[k]! = x := by simp [hk, Array.getElem_modify]
  have h2 : ∀ i, i < k → (ds.modify k fun _ => x)[i]! = ds[i]! := fun i hi => by
    have : i < ds.size := by omega
    simp [this, Array.getElem_modify, Nat.ne_of_gt hi]
  rw [h1]
  refine or_congr ⟨?_, ?_⟩ .rfl <;> rintro ⟨i, hi, h⟩
  · exact ⟨i, hi, h2 i hi ▸ h⟩
  · exact ⟨i, hi, (h2 i hi).trans h⟩

/-- One round of a loop that lists the missing blobs. -/
theorem missing_step {found asked has : Prop} {x d : Digest} {hx : Prop}
    (h : found ↔ asked ∧ ¬has) (hd : x = d → (hx ↔ has)) :
    (¬hx → (found ∨ x = d ↔ (asked ∨ x = d) ∧ ¬has)) ∧
      (hx → (found ↔ (asked ∨ x = d) ∧ ¬has)) := by
  by_cases hxd : x = d
  · have := hd hxd
    constructor <;> intro h' <;> simp_all
  · simp [hxd, h]

/-- After looking at the first `i` blobs of a request, the answer lists `d` if it is one of them and missing. -/
def lists_missing (has : Digest → Bool) (r : FindMissingBlobsRequest) (d : Digest)
    (out : FindMissingBlobsResponse) (i : uint32_t) : Prop :=
  out.n_missing_blob_digests.toNat ≤ i.toNat ∧
  out.missing_blob_digests.size = r.n_blob_digests.toNat ∧
  ((∃ j, j < out.n_missing_blob_digests.toNat ∧ out.missing_blob_digests[j]! = d) ↔
    (∃ j, j < i.toNat ∧ r.blob_digests[j]! = d) ∧ ¬has d = true)

section
variable {has : Digest → Bool} {r : FindMissingBlobsRequest} {d : Digest}
  {out : FindMissingBlobsResponse} {i : uint32_t}

theorem lists_missing_start : lists_missing has r d
    ((default : FindMissingBlobsResponse).modify_missing_blob_digests fun _ =>
      CHeapArray.zeros r.n_blob_digests.toNat) 0 := by
  have h0 : (default : FindMissingBlobsResponse).n_missing_blob_digests = 0 := rfl
  refine ⟨by simp [h0], ?_, by simp [h0]⟩
  show (Array.replicate r.n_blob_digests.toNat (default : Digest)).size = _
  simp

theorem lists_missing_skip (hi : i < r.n_blob_digests)
    (hc : has r.blob_digests[i.toNat]! = true) (h : lists_missing has r d out i) :
    lists_missing has r d out (i + 1) := by
  obtain ⟨hk, hsz, hiff⟩ := h
  obtain ⟨hsum, -⟩ := succ_u32 hi
  refine ⟨by omega, hsz, ?_⟩
  rw [hsum, exists_lt_succ]
  exact (missing_step (hx := has r.blob_digests[i.toNat]! = true) hiff (by rintro rfl; rfl)).2 hc

theorem lists_missing_push (hi : i < r.n_blob_digests)
    (hc : ¬has r.blob_digests[i.toNat]! = true) (h : lists_missing has r d out i) :
    lists_missing has r d
      ((out.modify_missing_blob_digests fun ds =>
        ds.modify out.n_missing_blob_digests.toNat fun _ => r.blob_digests[i.toNat]!)
        |>.modify_n_missing_blob_digests fun n => n + 1) (i + 1) := by
  obtain ⟨hk, hsz, hiff⟩ := h
  obtain ⟨hsum, -⟩ := succ_u32 hi
  have hi' := UInt32.lt_iff_toNat_lt.mp hi
  have hn := UInt32.toNat_lt r.n_blob_digests
  have hk1 : (out.n_missing_blob_digests + 1).toNat = out.n_missing_blob_digests.toNat + 1 := by
    rw [UInt32.toNat_add]; simp; omega
  refine ⟨?_, by simpa using hsz, ?_⟩
  · simp only [response_n_n, response_digests_n, hk1, hsum]
    omega
  · simp only [response_n_n, response_digests_n, response_n_digests, response_digests_digests, hk1]
    rw [hsum, exists_push (by omega), exists_lt_succ]
    exact (missing_step (hx := has r.blob_digests[i.toNat]! = true) hiff (by rintro rfl; rfl)).1 hc

theorem lists_missing_end (h : lists_missing has r d out r.n_blob_digests) :
    Digest.is_among out.missing_blob_digests out.n_missing_blob_digests d =
      (Digest.is_among r.blob_digests r.n_blob_digests d && !has d) := by
  rw [Bool.eq_iff_iff, Bool.and_eq_true, has_digest_array, has_digest_array, h.2.2]
  simp

end

theorem FindMissingBlobs_contain (cas : blob_map) (r : FindMissingBlobsRequest) (d : Digest) :
    Digest.is_among (FindMissingBlobs cas r).missing_blob_digests
      (FindMissingBlobs cas r).n_missing_blob_digests d =
    (Digest.is_among r.blob_digests r.n_blob_digests d && !Cas.has cas d) := by
  apply lists_missing_end
  generalize h : FindMissingBlobs cas r = out
  apply Id.of_wp_run_eq h
  mvcgen
  invariants
  | inv1 => fun s => ULift.up (r.n_blob_digests.toNat - s.2.2.toNat)
  | inv2 => ⇓ x => match x with
    | .inl s => ⌜s.1 = cas ∧ s.2.2 ≤ r.n_blob_digests ∧ lists_missing (Cas.has cas) r d s.2.1 s.2.2⌝
    | .inr s => ⌜lists_missing (Cas.has cas) r d s.2.1 r.n_blob_digests⌝
  all_goals (try simp only [WhileVariant.eval] at *)
  case vc1 | vc2 =>
    rename_i s _ cas' _ resp i hi _ _ _ _ hc hinv
    simp +zetaDelta only [decide_eq_true_eq] at hi
    obtain ⟨hv, hcas, hle, h⟩ := hinv
    obtain ⟨hsum, hle'⟩ := succ_u32 hi
    have hi' := UInt32.lt_iff_toNat_lt.mp hi
    refine ⟨_, rfl, ?_, hcas, hle', ?_⟩
    · simp +zetaDelta [hsum] at hv ⊢
      omega
    · simp +zetaDelta only [hcas] at hc
      first
      | exact lists_missing_push hi (by simpa using hc) h
      | exact lists_missing_skip hi (by simpa using hc) h
  case vc5 =>
    rename_i s _ _ _ _ i hi hinv
    simp +zetaDelta only [decide_eq_true_eq, UInt32.not_lt] at hi
    rw [← UInt32.le_antisymm hinv.2.2.1 hi]
    exact hinv.2.2.2
  case vc6 => exact ⟨trivial, by simp [UInt32.le_iff_toNat_le], lists_missing_start⟩

/-! What each call does, in terms of the map. -/

/-- The blob `Read` finds for `d`. -/
def stored (cas : blob_map) (d : Digest) : Option Blob :=
  if d = Digest.of Blob.empty then some Blob.empty else cas.find d

theorem cas_has_eq (cas : blob_map) (d : Digest) : Cas.has cas d = (stored cas d).isSome := by
  by_cases h : d = Digest.of Blob.empty
  · simp [Cas.has, stored, is_digest_of_eq, ← h]
  · cases hf : cas.find d <;> simp [Cas.has, stored, is_digest_of_eq, h, blob_map_has, hf]

theorem int64_zero : (⟨0⟩ : Int64) = 0 := rfl

theorem cas_get_eq (cas : blob_map) (d : Digest) (b : Blob) (hs : stored cas d = some b) : Cas.get cas d = b := by
  unfold stored at hs
  by_cases h : d = Digest.of Blob.empty
  · simpa [Cas.get, is_digest_of_eq, ← h] using hs
  · simp only [h, ite_false] at hs
    simp [Cas.get, is_digest_of_eq, h, blob_map_get, hs]

theorem Read_eq (cas : blob_map) (q : ReadRequest) (out : ReadResponse) :
    Read cas q out =
      if q.read_limit ≠ 0 then (RPC_UNIMPLEMENTED, out) else
      match stored cas q.resource with
      | none => (RPC_NOT_FOUND, out)
      | some b =>
        if q.read_offset < 0 ∨ b.size < q.read_offset.toUInt64 then (RPC_OUT_OF_RANGE, out)
        else (RPC_OK, { data := Blob.rest b q.read_offset.toUInt64 }) := by
  by_cases hl : q.read_limit = 0
  · cases hs : stored cas q.resource with
    | none => simp [Read, hl, cas_has_eq, hs, int64_zero]
    | some b =>
      have hb := cas_get_eq cas q.resource b hs
      by_cases h1 : q.read_offset < 0
      · simp [Read, Blob.can_start_at, hl, cas_has_eq, hs, h1, hb, int64_zero]
      · by_cases h2 : b.size < q.read_offset.toUInt64 <;>
          simp [Read, Blob.can_start_at, hl, cas_has_eq, hs, h1, h2, hb, int64_zero, CStyle.CCast.cast]
        rfl
  · simp [Read, hl, int64_zero]

theorem read_whole_eq (cas : blob_map) (d : Digest) (x : Blob) :
    Cas.read_whole cas d x = match stored cas d with
      | none => (RPC_NOT_FOUND, default)
      | some b => (RPC_OK, Blob.rest b 0) := by
  have h1 : (default : ReadRequest).read_limit = 0 := by decide
  have h2 : (default : ReadRequest).read_offset = 0 := by decide
  have h3 : (0 : Int64).toUInt64 = 0 := rfl
  cases hs : stored cas d
  · simp [Cas.read_whole, Read_eq, hs, h1]
    rfl
  · simp [Cas.read_whole, Read_eq, hs, h1, h2, h3]

theorem Write_eq {S : Type} [CArray S WriteRequest] (cas : blob_map) (rs : S) (n : uint32_t)
    (out : WriteResponse) :
    Write cas rs n out =
      if Upload.names_blob rs n = false then (RPC_INVALID_ARGUMENT, cas, out) else
      if (stored cas (CArray.get rs 0).resource).isSome then
        (RPC_OK, cas, out.modify_committed_size fun _ => (CArray.get rs 0).resource.size_bytes) else
      if MAX_CAS_BLOB_SIZE_BYTES < (CArray.get rs 0).resource.size_bytes then
        (RPC_INVALID_ARGUMENT, cas, out) else
      if Upload.is_whole rs n = true ∧ (CArray.get rs 0).resource = Digest.of (Upload.data rs n) then
        (RPC_OK, blob_map_put cas (CArray.get rs 0).resource (Upload.data rs n),
          out.modify_committed_size fun _ => (CArray.get rs 0).resource.size_bytes)
      else (RPC_INVALID_ARGUMENT, cas, out) := by
  have hl : (MAX_CAS_BLOB_SIZE_BYTES == (⟨0⟩ : Int64)) = false := by decide
  by_cases h0 : Upload.names_blob rs n = false
  · simp [Write, h0]
  · by_cases h1 : (stored cas (CArray.get rs 0).resource).isSome = true
    · simp [Write, h0, h1, cas_has_eq]
    · by_cases hm : MAX_CAS_BLOB_SIZE_BYTES < (CArray.get rs 0).resource.size_bytes <;>
        by_cases h3 : (CArray.get rs 0).resource = Digest.of (Upload.data rs n) <;>
        by_cases h2 : Upload.is_whole rs n = true <;>
        simp_all [Write, Upload.is_good, Upload.is_within_limit, cas_has_eq, is_digest_of_eq]
      exact fun h => absurd h (Int64.not_lt.mpr hm)

theorem can_be_read_eq (cas : blob_map) (d : Digest) : Cas.can_be_read cas d = (stored cas d).isSome := by
  cases hs : stored cas d <;> simp [Cas.can_be_read, read_whole_eq, hs, RPC_OK, RPC_NOT_FOUND]

theorem is_missing_eq (cas : blob_map) (d : Digest) : Cas.is_missing cas d = (stored cas d).isNone := by
  cases hs : stored cas d <;> simp [Cas.is_missing, read_whole_eq, hs, RPC_OK, RPC_NOT_FOUND]

theorem lists_as_missing_eq (cas : blob_map) (r : FindMissingBlobsRequest) (d : Digest) :
    Cas.lists_as_missing cas r d = (Cas.asks_about r d && (stored cas d).isNone) := by
  simp only [Cas.lists_as_missing, Cas.asks_about, cas_server_FindMissingBlobs, FindMissingBlobs_contain, cas_has_eq]
  cases stored cas d <;> simp

theorem names_missing_blob_eq {S : Type} [CArray S WriteRequest] (cas : blob_map) (rs : S) (n : uint32_t) :
    Cas.names_missing_blob cas rs n = (Upload.names_blob rs n && (stored cas (CArray.get rs 0).resource).isNone) := by
  by_cases h : Upload.names_blob rs n = true <;> simp [Cas.names_missing_blob, is_missing_eq, h]

theorem names_present_blob_eq {S : Type} [CArray S WriteRequest] (cas : blob_map) (rs : S) (n : uint32_t) :
    Cas.names_present_blob cas rs n = (Upload.names_blob rs n && (stored cas (CArray.get rs 0).resource).isSome) := by
  by_cases h : Upload.names_blob rs n = true <;> simp [Cas.names_present_blob, can_be_read_eq, h]

theorem stored_put (cas : blob_map) (d x : Digest) (b : Blob) (h : stored cas d = none) :
    stored (blob_map_put cas d b) x = if x = d then some b else stored cas x := by
  have hd : d ≠ Digest.of Blob.empty := by
    intro hd
    simp [stored, hd] at h
  by_cases hx : x = d
  · simp [stored, blob_map_put, hx, hd]
  · simp [stored, blob_map_put, hx]

/-! Reading a whole blob gives the blob. -/

theorem rest_of_blob_zero (b : Blob) : (Blob.rest b 0).size = b.size ∧ ∀ i : UInt64, i < b.size →
    CArray.get (Blob.rest b 0).data i.toNat = CArray.get b.data i.toNat := by
  simpa using rest_of_blob_spec b 0

theorem is_same_rest_of_blob (b : Blob) : Blob.is_same (Blob.rest b 0) b = true := by
  obtain ⟨hs, hd⟩ := rest_of_blob_zero b
  exact is_same_blob_of _ _ hs fun i hi => hd i (hs ▸ hi)

/-- A digest depends on nothing but the bytes of the blob. -/
theorem digest_of_congr {a b : Blob} (hs : a.size = b.size)
    (hd : ∀ i : UInt64, i < a.size → CArray.get a.data i.toNat = CArray.get b.data i.toNat) :
    Digest.of a = Digest.of b := by
  have hb : blob_bytes a = blob_bytes b := by
    unfold blob_bytes
    rw [← hs]
    refine List.map_congr_left fun i hi => ?_
    have hi' := List.mem_range.mp hi
    have hn := UInt64.toNat_lt a.size
    have hi64 : (UInt64.ofNat i).toNat = i := UInt64.toNat_ofNat_of_lt' (by
      have : UInt64.size = 18446744073709551616 := rfl
      omega)
    have := hd (UInt64.ofNat i) (UInt64.lt_iff_toNat_lt.mpr (by omega))
    rw [hi64] at this
    rw [this]
  have hh : sha256 a = sha256 b := by unfold sha256; rw [hb]
  simp [Digest.of, hh, hs]

theorem digest_of_drop (b : Blob) : Digest.of (Blob.rest b 0) = Digest.of b := by
  obtain ⟨hs, hd⟩ := rest_of_blob_zero b
  exact digest_of_congr hs fun i hi => hd i (hs ▸ hi)

/-! Uploads. -/

theorem joined_blobs_spec' (a b : Blob) : (Blob.joined a b).size = a.size + b.size ∧
    (Blob.joined a b).data.size = (a.size + b.size).toNat ∧
    ∀ i : UInt64, i < a.size + b.size → CArray.get (Blob.joined a b).data i.toNat =
      if i < a.size then CArray.get a.data i.toNat else CArray.get b.data (i - a.size).toNat := by
  generalize h : Blob.joined a b = r
  apply Id.of_wp_run_eq h
  mvcgen
  invariants
  | inv1 => fun s => ULift.up ((a.size + b.size).toNat - s.2.toNat)
  | inv2 => ⇓ r => match r with
    | .inl s => ⌜s.1.size = a.size + b.size ∧ s.1.data.size = (a.size + b.size).toNat ∧
        s.2 ≤ a.size + b.size ∧ ∀ i : UInt64, i < s.2 → CArray.get s.1.data i.toNat =
          if i < a.size then CArray.get a.data i.toNat else CArray.get b.data (i - a.size).toNat⌝
    | .inr s => ⌜s.1.size = a.size + b.size ∧ s.1.data.size = (a.size + b.size).toNat ∧
        ∀ i : UInt64, i < a.size + b.size → CArray.get s.1.data i.toNat =
          if i < a.size then CArray.get a.data i.toNat else CArray.get b.data (i - a.size).toNat⌝
  all_goals (try simp only [WhileVariant.eval] at *)
  case vc1 =>
    rename_i s _ _ i hi _ _ hinv
    simp +zetaDelta only [decide_eq_true_eq] at hi
    obtain ⟨hv, hsz, hds, hle, hget⟩ := hinv
    rw [hsz] at hi
    obtain ⟨hsum, hle'⟩ := succ_u64 hi
    have hi' := UInt64.lt_iff_toNat_lt.mp hi
    refine ⟨_, rfl, ?_, ?_, ?_, hle', fun j hj => ?_⟩
    · simp +zetaDelta [hsum, -UInt64.toNat_add] at hv ⊢
      omega
    · simpa +zetaDelta using hsz
    · simpa +zetaDelta [bytes_size_modify] using hds
    · have hj' : j.toNat < s.1.data.size := by
        have := UInt64.lt_iff_toNat_lt.mp hj
        rw [hsum] at this
        omega
      simp +zetaDelta only [blob_data_data]
      rw [bytes_get_modify _ _ _ _ hj']
      rcases lt_succ_u64 hi hj with h | h
      · have := UInt64.lt_iff_toNat_lt.mp h
        rw [ite_eq_right (by simp; omega)]
        exact hget j h
      · subst h
        simp
  case vc4 =>
    rename_i s _ _ i hi hinv
    simp +zetaDelta only [decide_eq_true_eq] at hi
    obtain ⟨hv, hsz, hds, hle, hget⟩ := hinv
    rw [hsz, UInt64.not_lt] at hi
    exact ⟨hsz, hds, fun j hj => hget j (UInt64.lt_of_lt_of_le hj hi)⟩
  case vc5 =>
    exact ⟨by simp +zetaDelta, by simp +zetaDelta only [blob_data_data, blob_size_size]; exact bytes_size_zeros _,
      by simp [UInt64.le_iff_toNat_le], fun j hj => absurd hj (by simp)⟩

theorem joined_blobs_spec (a b : Blob) : (Blob.joined a b).size = a.size + b.size ∧
    ∀ i : UInt64, i < a.size + b.size → CArray.get (Blob.joined a b).data i.toNat =
      if i < a.size then CArray.get a.data i.toNat else CArray.get b.data (i - a.size).toNat :=
  ⟨(joined_blobs_spec' a b).1, (joined_blobs_spec' a b).2.2⟩

theorem joined_blobs_size (a b : Blob) : (Blob.joined a b).size = a.size + b.size :=
  (joined_blobs_spec a b).1

/-- The pieces of the first `k` messages. -/
def data_after {S : Type} [CArray S WriteRequest] (rs : S) : Nat → Blob
  | 0 => default
  | k + 1 => Blob.joined (data_after rs k) (CArray.getU rs (UInt32.toUSize (UInt32.ofNat k))).data

theorem uploaded_data_eq {S : Type} [CArray S WriteRequest] (rs : S) (n : uint32_t) :
    Upload.data rs n = data_after rs n.toNat := by
  generalize h : Upload.data rs n = r
  apply Id.of_wp_run_eq h
  mvcgen
  invariants
  | inv1 => fun s => ULift.up (n.toNat - s.2.2.toNat)
  | inv2 => ⇓ r => match r with
    | .inl s => ⌜s.1 = rs ∧ s.2.1 = data_after rs s.2.2.toNat ∧ s.2.2 ≤ n⌝
    | .inr s => ⌜s.2.1 = data_after rs n.toNat⌝
  all_goals (try simp only [WhileVariant.eval] at *)
  case vc1 =>
    rename_i s _ _ _ _ i hi _ _ hinv
    simp +zetaDelta only [decide_eq_true_eq] at hi
    obtain ⟨hv, hrs, hb, -⟩ := hinv
    obtain ⟨hsum, hle⟩ := succ_u32 hi
    have hi' := UInt32.lt_iff_toNat_lt.mp hi
    refine ⟨_, rfl, ?_, hrs, ?_, hle⟩
    · simp +zetaDelta [hsum] at hv ⊢
      omega
    · simp +zetaDelta only [hsum, data_after, hrs, hb, UInt32.ofNat_toNat]
  case vc4 =>
    rename_i s _ _ _ _ i hi hinv
    simp +zetaDelta only [decide_eq_true_eq, UInt32.not_lt] at hi
    rw [← UInt32.le_antisymm hinv.2.2.2 hi]
    exact hinv.2.2.1
  case vc5 => exact ⟨trivial, rfl, by simp [UInt32.le_iff_toNat_le]⟩

/-- What message `i` of a complete upload of `n` messages looks like. -/
def piece_ok {S : Type} [CArray S WriteRequest] (rs : S) (n i : uint32_t) : Prop :=
  let r := CArray.getU rs (UInt32.toUSize i)
  (r.has_resource = true → r.resource = (CArray.get rs 0).resource) ∧
    r.write_offset.toUInt64 = (CArray.get rs 0).write_offset.toUInt64 + (data_after rs i.toNat).size ∧ r.finish_write = (i == n - 1)

theorem piece_ok_iff {S : Type} [CArray S WriteRequest] (rs : S) (n i : uint32_t) :
    piece_ok rs n i ↔ Upload.names_no_other_blob rs i = true ∧ Upload.starts_where_others_ended rs i = true ∧
      Upload.is_right_about_end rs n i = true := by
  simp only [Upload.names_no_other_blob, Upload.starts_where_others_ended, Upload.is_right_about_end, piece_ok, is_same_digest_eq,
    uploaded_data_eq,
    CStyle.CCast.cast]
  cases (CArray.getU rs (UInt32.toUSize i)).has_resource <;> simp

theorem is_complete_upload_iff {S : Type} [CArray S WriteRequest] (rs : S) (n : uint32_t) :
    Upload.is_complete rs n = true ↔ Upload.names_blob rs n = true ∧ ∀ i, i < n → piece_ok rs n i := by
  generalize h : Upload.is_complete rs n = r
  apply Id.of_wp_run_eq h
  mvcgen
  invariants
  | inv1 => fun s => ULift.up (n.toNat - s.2.2.toNat)
  | inv2 => ⇓ r => match r with
    | .inl s => ⌜s.1 = none ∧ s.2.1 = rs ∧ ∀ i, i < s.2.2 → piece_ok rs n i⌝
    | .inr s => ⌜(s.1 = some false ∧ ∃ i, i < n ∧ ¬piece_ok rs n i) ∨
        (s.1 = none ∧ ∀ i, i < n → piece_ok rs n i)⌝
  all_goals (try simp only [WhileVariant.eval] at *)
  case vc1 =>
    rename_i hn
    have hn' : Upload.names_blob rs n = false := by simpa using hn
    simp [hn']
  -- A piece that breaks one of the three rules.
  case vc2 =>
    rename_i i _ hi _ hp hinv
    obtain ⟨-, -, hrs, -⟩ := hinv
    refine .inl ⟨trivial, i, by simpa using hi, fun hm => ?_⟩
    obtain ⟨h1, h2, h3⟩ := (piece_ok_iff rs n i).mp hm
    simp_all +zetaDelta
  case vc3 =>
    rename_i i _ hi _ _ _ hp hinv
    obtain ⟨-, -, hrs, -⟩ := hinv
    refine .inl ⟨trivial, i, by simpa using hi, fun hm => ?_⟩
    obtain ⟨h1, h2, h3⟩ := (piece_ok_iff rs n i).mp hm
    simp_all +zetaDelta
  case vc4 =>
    rename_i i _ hi _ _ _ _ _ hp hinv
    obtain ⟨-, -, hrs, -⟩ := hinv
    refine .inl ⟨trivial, i, by simpa using hi, fun hm => ?_⟩
    obtain ⟨h1, h2, h3⟩ := (piece_ok_iff rs n i).mp hm
    simp_all +zetaDelta
  case vc5 =>
    rename_i s _ _ _ i hi _ _ hp1 _ hp2 _ hp3 hinv
    simp +zetaDelta only [decide_eq_true_eq] at hi
    obtain ⟨hv, -, hrs, hall⟩ := hinv
    obtain ⟨hsum, -⟩ := succ_u32 hi
    have hi' := UInt32.lt_iff_toNat_lt.mp hi
    refine ⟨_, rfl, ?_, trivial, hrs, fun j hj => ?_⟩
    · simp +zetaDelta [hsum] at hv ⊢
      omega
    · rcases lt_succ_u32 hi hj with h | h
      · exact hall j h
      · subst h
        refine (piece_ok_iff _ _ _).mpr ?_
        rw [← hrs]
        exact ⟨by simpa +zetaDelta using hp1, by simpa +zetaDelta using hp2, by simpa +zetaDelta using hp3⟩
  case vc7 =>
    rename_i hi hinv
    simp +zetaDelta only [decide_eq_true_eq, UInt32.not_lt] at hi
    exact .inr ⟨trivial, fun j hj => hinv.2.2.2 j (UInt32.lt_of_lt_of_le hj hi)⟩
  case vc8 => exact ⟨trivial, trivial, fun j hj => absurd hj (by simp)⟩
  case vc9 =>
    rename_i x hx hinv
    rcases hinv with ⟨h1, i, hi, hm⟩ | ⟨h1, -⟩ <;> rw [h1] at hx <;> simp at hx
    exact iff_of_false (by simp [← hx]) fun ⟨_, h⟩ => hm (h i hi)
  case vc10 =>
    rename_i hn _ hx hinv
    rcases hinv with ⟨h1, -⟩ | ⟨-, h2⟩
    · simp [h1] at hx
    · exact iff_of_true trivial ⟨by simpa +zetaDelta using hn, h2⟩

/-- What message `i` of an upload of a whole blob in `n` messages looks like. -/
def message_ok {S : Type} [CArray S WriteRequest] (rs : S) (n i : uint32_t) : Prop :=
  let r := CArray.getU rs (UInt32.toUSize i)
  (r.has_resource = true → r.resource = (CArray.get rs 0).resource) ∧
    r.write_offset.toUInt64 = (data_after rs i.toNat).size ∧ r.finish_write = (i == n - 1)

theorem is_whole_upload_iff {S : Type} [CArray S WriteRequest] (rs : S) (n : uint32_t) :
    Upload.is_whole rs n = true ↔ Upload.names_blob rs n = true ∧ (CArray.get rs 0).write_offset = 0 ∧
      ∀ i, i < n → message_ok rs n i := by
  have hz : Upload.is_whole rs n = true ↔ Upload.is_complete rs n = true ∧ (CArray.get rs 0).write_offset = 0 := by
    by_cases h : Upload.is_complete rs n = true <;> simp [Upload.is_whole, h, int64_zero]
  rw [hz, is_complete_upload_iff, and_assoc, and_congr_right_iff]
  intro _
  rw [and_comm, and_congr_right_iff]
  intro h0
  simp [piece_ok, message_ok, h0, show Int64.toUInt64 0 = 0 from rfl]

theorem is_whole_upload_ok {S : Type} [CArray S WriteRequest] (rs : S) (n : uint32_t) (h : Upload.is_whole rs n = true) :
    Upload.names_blob rs n = true ∧ (CArray.get rs 0).write_offset = 0 ∧ 0 < n ∧ ∀ i, i < n → message_ok rs n i := by
  obtain ⟨h1, h2, h3⟩ := (is_whole_upload_iff rs n).mp h
  refine ⟨h1, h2, ?_, h3⟩
  by_cases h : 0 < n
  · exact h
  · simp [Upload.names_blob, h] at h1

theorem getU_u32 (rs : Array WriteRequest) (i : UInt32) :
    CArray.getU rs (UInt32.toUSize i) = rs[i.toNat]! := by simp

/-- In an array, the first message says by itself that it begins at 0. -/
theorem is_whole_array_iff (rs : Array WriteRequest) (n : uint32_t) :
    Upload.is_whole rs n = true ↔ Upload.names_blob rs n = true ∧ ∀ i, i < n → message_ok rs n i := by
  rw [is_whole_upload_iff, and_congr_right_iff]
  intro h1
  refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
  have hn : 0 < n := by
    by_cases h : 0 < n
    · exact h
    · simp [Upload.names_blob, h] at h1
  have h0 := (h 0 hn).2.1
  simpa using congrArg UInt64.toInt64 (h0.trans (show (data_after rs 0).size = 0 from rfl))

/-! Histories. -/

/-- What one event does. -/
def cas_step {Server : Type} [cas_server Server] (cas : Server) (e : cas_event) : Server :=
  if e.kind == CAS_WRITE then (cas_server.Write cas e.requests e.n_requests default).2.1
  else if e.kind == CAS_EVICT then (cas_server.evict cas e.evicted).2
  else cas

/-- The server after the first `k` events. -/
def cas_after {Server : Type} [cas_server Server] {S : Type} [CArray S cas_event] (cas : Server) (events : S) : Nat → Server
  | 0 => cas
  | k + 1 => cas_step (cas_after cas events k)
      (CArray.getU events (UInt32.toUSize (UInt32.ofNat k)))

theorem cas_run_eq {Server : Type} [cas_server Server] {S : Type} [CArray S cas_event] (cas : Server) (events : S) (n : uint32_t) :
    (Cas.run cas events n).2 = cas_after cas events n.toNat := by
  generalize h : Cas.run cas events n = r
  apply Id.of_wp_run_eq h
  mvcgen
  invariants
  | inv1 => fun s => ULift.up (n.toNat - s.2.2.toNat)
  | inv2 => ⇓ r => match r with
    | .inl s => ⌜s.1 = cas_after cas events s.2.2.toNat ∧ s.2.1 = events ∧ s.2.2 ≤ n⌝
    | .inr s => ⌜s.1 = cas_after cas events n.toNat⌝
  all_goals (try simp only [WhileVariant.eval] at *)
  case vc1 =>
    rename_i s _ _ _ _ i hi _ _ _ hk hinv
    simp +zetaDelta only [decide_eq_true_eq] at hi hk
    obtain ⟨hsum, hle⟩ := succ_u32 hi
    have hi' := UInt32.lt_iff_toNat_lt.mp hi
    refine ⟨_, rfl, ?_, ?_, hinv.2.2.1, hle⟩
    · have := hinv.1
      simp +zetaDelta [hsum] at this ⊢
      omega
    · rw [hinv.2.2.1] at hk
      simp +zetaDelta [hsum, cas_after, hinv.2.1, hinv.2.2.1, cas_step, hk]
  case vc2 | vc3 =>
    rename_i s _ _ _ _ i hi _ _ _ hw hk hinv
    simp +zetaDelta only [decide_eq_true_eq] at hi hw hk
    obtain ⟨hsum, hle⟩ := succ_u32 hi
    have hi' := UInt32.lt_iff_toNat_lt.mp hi
    refine ⟨_, rfl, ?_, ?_, hinv.2.2.1, hle⟩
    · have := hinv.1
      simp +zetaDelta [hsum] at this ⊢
      omega
    · rw [hinv.2.2.1] at hw hk
      simp +zetaDelta [hsum, cas_after, hinv.2.1, hinv.2.2.1, cas_step, hw, hk]
  case vc6 =>
    rename_i s _ _ _ _ i hge hinv
    simp +zetaDelta only [decide_eq_true_eq, UInt32.not_lt] at hge
    rw [← UInt32.le_antisymm hinv.2.2.2 hge]
    exact hinv.2.1
  case vc7 => exact ⟨rfl, trivial, by simp [UInt32.le_iff_toNat_le]⟩

/-- What holds of a store, and is kept by each event, holds after any history. -/
theorem cas_run_induct {S : Type} [CArray S cas_event] (P : blob_map → Prop) (cas : blob_map)
    (events : S) (n : uint32_t) (h0 : P cas)
    (hstep : ∀ s, ∀ i : uint32_t, i < n → P s →
      P (cas_step s (CArray.getU events (UInt32.toUSize i)))) :
    P (Cas.run cas events n).2 := by
  rw [cas_run_eq]
  suffices h : ∀ k, k ≤ n.toNat → P (cas_after cas events k) from h _ (Nat.le_refl _)
  intro k hk
  induction k with
  | zero => exact h0
  | succ k ih =>
    have := UInt32.toNat_lt n
    refine hstep _ _ (UInt32.lt_iff_toNat_lt.mpr ?_) (ih (by omega))
    rw [UInt32.toNat_ofNat_of_lt' (by have : UInt32.size = 4294967296 := rfl; omega)]
    omega

theorem cas_run_succ {S : Type} [CArray S cas_event] (cas : blob_map) (events : S) (n : uint32_t)
    (hn : n ≠ 4294967295) : (Cas.run cas events (n + 1)).2 =
      cas_step (Cas.run cas events n).2 (CArray.getU events (UInt32.toUSize n)) := by
  have h : (n + 1).toNat = n.toNat + 1 := by
    have h1 := UInt32.toNat_lt n
    have h2 : n.toNat ≠ 4294967295 := fun h => hn (UInt32.toNat_inj.mp h)
    rw [UInt32.toNat_add]
    simp
    omega
  rw [cas_run_eq, cas_run_eq, h, cas_after, UInt32.ofNat_toNat]

theorem cas_events_evict_iff {S : Type} [CArray S cas_event] (events : S) (n : uint32_t)
    (d : Digest) : Cas.events_evict events n d = true ↔ ∃ i : uint32_t, i < n ∧
      (CArray.getU events (UInt32.toUSize i)).kind = CAS_EVICT ∧
        (CArray.getU events (UInt32.toUSize i)).evicted = d := by
  unfold Cas.events_evict
  refine (Bool.eq_iff_iff.mp (search_loop events n (fun events i => (CArray.getU events (UInt32.toUSize i)).kind ==
    CAS_EVICT && Digest.is_same (CArray.getU events (UInt32.toUSize i)).evicted d) true (fun s => ?_)
    fun s => ?_)).trans ?_
  · by_cases hi : s.2.2 < n <;> by_cases h : (CArray.getU s.2.1 (UInt32.toUSize s.2.2)).kind = CAS_EVICT <;>
      cases hd : Digest.is_same (CArray.getU s.2.1 (UInt32.toUSize s.2.2)).evicted d <;> simp [searching, hi, h, hd]
  · cases s.1 <;> rfl
  · simp [is_same_digest_eq]

theorem cas_events_evict_eq_false {S : Type} [CArray S cas_event] (events : S) (n : uint32_t)
    (d : Digest) (h : Cas.events_evict events n d = false) (i : uint32_t) (hi : i < n)
    (hk : (CArray.getU events (UInt32.toUSize i)).kind = CAS_EVICT) :
    (CArray.getU events (UInt32.toUSize i)).evicted ≠ d := fun he =>
  Bool.eq_false_iff.mp h ((cas_events_evict_iff events n d).mpr ⟨i, hi, hk, he⟩)

/-! What holds of the store after any history. -/

/-- Every blob a store holds matches its digest. -/
def cas_matches (cas : blob_map) : Prop := ∀ d b, cas.find d = some b → d = Digest.of b

/-- `Write` leaves the store alone, or adds a blob that was not there under its own digest. -/
theorem Write_store {S : Type} [CArray S WriteRequest] (cas : blob_map) (rs : S) (n : uint32_t)
    (out : WriteResponse) :
    (Write cas rs n out).2.1 = cas ∨ ∃ b, stored cas (Digest.of b) = none ∧
      (Write cas rs n out).2.1 = blob_map_put cas (Digest.of b) b := by
  rw [Write_eq]
  split
  · exact .inl rfl
  split
  · exact .inl rfl
  split
  · exact .inl rfl
  split
  · rename_i h1 _ h2
    refine .inr ⟨Upload.data rs n, ?_, by simp [← h2.2]⟩
    simpa [← h2.2] using h1
  · exact .inl rfl

theorem cas_step_matches (cas : blob_map) (e : cas_event) (h : cas_matches cas) :
    cas_matches (cas_step cas e) := by
  intro d b hb
  unfold cas_step at hb
  simp only [cas_server_Write, cas_server_evict] at hb
  split at hb
  · rcases Write_store cas e.requests e.n_requests default with hw | ⟨b', -, hw⟩ <;> rw [hw] at hb
    · exact h d b hb
    · simp only [blob_map_put] at hb
      split at hb
      · rename_i hd
        rw [hd, ← Option.some.inj hb]
      · exact h d b hb
  · split at hb
    · simp only [Cas.evict, blob_map_remove, Id.run_pure] at hb
      split at hb
      · simp at hb
      · exact h d b hb
    · exact h d b hb

theorem cas_run_new_matches {S : Type} [CArray S cas_event] (events : S) (n : uint32_t) :
    cas_matches (Cas.run Cas.new events n).2 :=
  cas_run_induct _ _ _ _ (fun d b h => by simp [Cas.new, blob_map_empty, default] at h)
    fun s _ _ hs => cas_step_matches s _ hs

/-- What is read from a store whose blobs match their digests matches the digest. -/
theorem read_whole_matches (cas : blob_map) (hm : cas_matches cas) (d : Digest) :
    ((Cas.read_whole cas d default).1 != RPC_OK || Digest.is_of d (Cas.read_whole cas d default).2) = true := by
  simp only [is_digest_of_eq, read_whole_eq]
  cases hs : stored cas d with
  | none => simp [RPC_OK, RPC_NOT_FOUND]
  | some b =>
    have : d = Digest.of b := by
      unfold stored at hs
      split at hs
      · rename_i h
        rw [h, ← Option.some.inj hs]
      · exact hm d b hs
    simp [digest_of_drop, ← this]

/-- A blob in the store stays the same after any event but its eviction. -/
theorem cas_step_stored (cas : blob_map) (e : cas_event) (d : Digest) (b : Blob)
    (h : e.kind = CAS_EVICT → e.evicted ≠ d) (hs : stored cas d = some b) :
    stored (cas_step cas e) d = some b := by
  unfold cas_step
  simp only [cas_server_Write, cas_server_evict]
  split
  · rcases Write_store cas e.requests e.n_requests default with hw | ⟨b', hn, hw⟩ <;> rw [hw]
    · exact hs
    · rw [stored_put _ _ _ _ hn, ite_eq_right (by rintro rfl; simp [hn] at hs), hs]
  · split
    · rename_i hk
      have hne : d ≠ e.evicted := fun h' => h (by simpa using hk) h'.symm
      simpa [stored, Cas.evict, blob_map_remove, hne] using hs
    · exact hs

theorem cas_run_stored {S : Type} [CArray S cas_event] (cas : blob_map) (events : S) (n : uint32_t)
    (d : Digest) (b : Blob) (h : Cas.events_evict events n d = false)
    (hs : stored cas d = some b) : stored (Cas.run cas events n).2 d = some b :=
  cas_run_induct (fun s => stored s d = some b) _ _ _ hs fun s i hi h' =>
    cas_step_stored s _ d b (cas_events_evict_eq_false events n d h i hi) h'

/-! What a check of each element of a list is pinned by. -/

theorem has_digest_zero {S : Type} [CArray S Digest] (ds : S) (d : Digest) :
    Digest.is_among ds 0 d = false := by
  rw [Bool.eq_false_iff, Ne, has_digest_iff]
  rintro ⟨i, hi, -⟩
  simp at hi
