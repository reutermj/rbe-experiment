module

public import CStyle
public import model.service.Cas.History
public import model.service.Sha256
public import model.Proofs
import Std.Tactic.Do

/-! Proof helpers: lemmas about the CAS that the properties' proofs use. Nobody reviewing the model
or its properties has to read them: the build checks them. -/

open Std.Do
-- `mvcgen` is being renamed `vcgen`; Lean v4.36's `vcgen` is still experimental.
set_option linter.deprecated.syntax false

@[expose] public section

/-- Digests with the same hash, byte by byte, and size are the same. -/
theorem digest_ext {a b : Digest} (hs : a.size_bytes = b.size_bytes)
    (hd : ∀ i : UInt32, i < 32 → a.hash.bytes[i.toNat]! = b.hash.bytes[i.toNat]!) : a = b := by
  refine Digest.ext _ _ (sha256_hash.ext _ _ (Array.ext (by simp) fun k hk _ => ?_)) hs
  simp at hk
  have := hd k.toUInt32 (by simp [UInt32.lt_iff_toNat_lt]; omega)
  have hkk : k.toUInt32.toNat = k := by simp; omega
  rw [hkk] at this
  simpa [getElem!_pos, hk] using this

theorem digest_equal_iff (a b : Digest) : digest_equal a b = true ↔ a = b := by
  generalize h : digest_equal a b = r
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

theorem digest_equal_eq (a b : Digest) : digest_equal a b = decide (a = b) := by
  rw [Bool.eq_iff_iff, digest_equal_iff, decide_eq_true_iff]

theorem digest_matches_eq (d : Digest) (b : blob) :
    digest_matches d b = decide (d = digest_of b) := by
  simp [digest_matches, digest_equal_eq]

/-! Comparing blobs. -/

theorem blob_equal_of (a b : blob) (hs : a.size = b.size)
    (hd : ∀ i : UInt64, i < a.size → CArray.get a.data i.toNat = CArray.get b.data i.toNat) :
    blob_equal a b = true := by
  generalize h : blob_equal a b = r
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

/-- Blobs found equal have the same size and bytes. -/
theorem blob_equal_spec (a b : blob) : blob_equal a b = true →
    a.size = b.size ∧ ∀ i : UInt64, i < a.size →
      CArray.get a.data i.toNat = CArray.get b.data i.toNat := by
  generalize h : blob_equal a b = r
  apply Id.of_wp_run_eq h
  mvcgen
  invariants
  | inv1 => fun s => ULift.up (a.size.toNat - s.2.toNat)
  | inv2 => ⇓ r => match r with
    | .inl s => ⌜s.1 = none ∧ ∀ i : UInt64, i < s.2 →
        CArray.get a.data i.toNat = CArray.get b.data i.toNat⌝
    | .inr s => ⌜s.1 = some false ∨ (s.1 = none ∧ ∀ i : UInt64, i < a.size →
        CArray.get a.data i.toNat = CArray.get b.data i.toNat)⌝
  all_goals (try simp only [WhileVariant.eval] at *)
  case vc1 => simp
  case vc2 => exact .inl trivial
  case vc3 =>
    rename_i s _ i _ hi _ he hinv
    simp +zetaDelta only [decide_eq_true_eq] at hi
    have hi' := UInt64.lt_iff_toNat_lt.mp hi
    have hn := UInt64.toNat_lt a.size
    have hsum : (s.2 + 1).toNat = s.2.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
    refine ⟨_, rfl, ?_, trivial, fun j hj => ?_⟩
    · have := hinv.1
      simp +zetaDelta [hsum] at this ⊢
      omega
    · rcases lt_succ_u64 hi hj with h | h
      · exact hinv.2.2 j h
      · subst h
        simpa +zetaDelta using he
  case vc6 =>
    rename_i hi hinv
    simp +zetaDelta only [decide_eq_true_eq, UInt64.not_lt] at hi
    exact .inr ⟨trivial, fun j hj => hinv.2.2 j (UInt64.lt_of_lt_of_le hj hi)⟩
  case vc7 => exact ⟨trivial, fun j hj => absurd hj (by simp)⟩
  case vc8 =>
    rename_i hx hinv
    rcases hinv with h1 | ⟨h1, -⟩ <;> rw [h1] at hx <;> cases hx
    simp
  case vc9 =>
    rename_i hs _ hx hinv
    rcases hinv with h1 | ⟨-, h2⟩
    · simp [h1] at hx
    · exact ⟨by simpa using hs, h2⟩

theorem blob_equal_self (b : blob) : blob_equal b b = true :=
  blob_equal_of b b rfl fun _ _ => rfl

theorem empty_blob_size : empty_blob.size = 0 := rfl

/-- A blob with the empty blob's digest is empty, since a digest holds the size. -/
theorem blob_equal_empty (b : blob) (h : digest_of b = digest_of empty_blob) :
    blob_equal empty_blob b = true := by
  have h' : b.size.toInt64 = empty_blob.size.toInt64 := by
    simpa [digest_of, CStyle.CCast.cast] using congrArg Digest.size_bytes h
  have hs : b.size = empty_blob.size := by simpa using congrArg Int64.toUInt64 h'
  refine blob_equal_of _ _ hs.symm fun i hi => ?_
  simp [empty_blob_size] at hi

/-! What setting a member of a `lean struct` changes. -/

@[simp] theorem blob_data_data (b : blob) (f) : (b.modify_data f).data = f b.data := rfl
@[simp] theorem blob_data_size (b : blob) (f) : (b.modify_data f).size = b.size := rfl
@[simp] theorem blob_size_data (b : blob) (f) : (b.modify_size f).data = b.data := rfl
@[simp] theorem blob_size_size (b : blob) (f) : (b.modify_size f).size = f b.size := rfl

@[simp] theorem response_digests_digests (r : FindMissingBlobsResponse) (f) :
    (r.modify_missing_blob_digests f).missing_blob_digests = f r.missing_blob_digests := rfl
@[simp] theorem response_digests_n (r : FindMissingBlobsResponse) (f) :
    (r.modify_missing_blob_digests f).n_missing_blob_digests = r.n_missing_blob_digests := rfl
@[simp] theorem response_n_digests (r : FindMissingBlobsResponse) (f) :
    (r.modify_n_missing_blob_digests f).missing_blob_digests = r.missing_blob_digests := rfl
@[simp] theorem response_n_n (r : FindMissingBlobsResponse) (f) :
    (r.modify_n_missing_blob_digests f).n_missing_blob_digests = f r.n_missing_blob_digests := rfl

theorem blob_drop_spec' (b : blob) (o : uint64_t) :
    (blob_drop b o).size = b.size - o ∧ (blob_drop b o).data.size = (b.size - o).toNat ∧
      ∀ i : UInt64, i < b.size - o →
        CArray.get (blob_drop b o).data i.toNat = CArray.get b.data (o + i).toNat := by
  generalize h : blob_drop b o = r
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

theorem blob_drop_spec (b : blob) (o : uint64_t) :
    (blob_drop b o).size = b.size - o ∧ ∀ i : UInt64, i < b.size - o →
      CArray.get (blob_drop b o).data i.toNat = CArray.get b.data (o + i).toNat :=
  ⟨(blob_drop_spec' b o).1, (blob_drop_spec' b o).2.2⟩

theorem digests_contain_iff {S : Type} [CArray S Digest] (ds : S) (n : uint32_t) (d : Digest) :
    digests_contain ds n d = true ↔
      ∃ i : uint32_t, i < n ∧ CArray.getU ds (UInt32.toUSize i) = d := by
  generalize h : digests_contain ds n d = r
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
    exact .inl ⟨trivial, i, by simpa using hi, by simpa [digest_equal_eq] using he⟩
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
        simpa [digest_equal_eq] using he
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
theorem digests_contain_array (ds : Array Digest) (n : uint32_t) (d : Digest) :
    digests_contain ds n d = true ↔ ∃ i : Nat, i < n.toNat ∧ ds[i]! = d := by
  have hg (i : uint32_t) : CArray.getU ds (UInt32.toUSize i) = ds[i.toNat]! := by
    simp [CArray.getU]
  rw [digests_contain_iff]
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

/-- After looking at the first `i` blobs of a request, the answer lists `d` if it is one of them and
missing. -/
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
    digests_contain out.missing_blob_digests out.n_missing_blob_digests d =
      (digests_contain r.blob_digests r.n_blob_digests d && !has d) := by
  rw [Bool.eq_iff_iff, Bool.and_eq_true, digests_contain_array, digests_contain_array, h.2.2]
  simp

end

theorem FindMissingBlobs_contain (cas : blob_map) (r : FindMissingBlobsRequest) (d : Digest) :
    digests_contain (FindMissingBlobs cas r).missing_blob_digests
      (FindMissingBlobs cas r).n_missing_blob_digests d =
    (digests_contain r.blob_digests r.n_blob_digests d && !cas_has cas d) := by
  apply lists_missing_end
  generalize h : FindMissingBlobs cas r = out
  apply Id.of_wp_run_eq h
  mvcgen
  invariants
  | inv1 => fun s => ULift.up (r.n_blob_digests.toNat - s.2.2.toNat)
  | inv2 => ⇓ x => match x with
    | .inl s => ⌜s.1 = cas ∧ s.2.2 ≤ r.n_blob_digests ∧ lists_missing (cas_has cas) r d s.2.1 s.2.2⌝
    | .inr s => ⌜lists_missing (cas_has cas) r d s.2.1 r.n_blob_digests⌝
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
def stored (cas : blob_map) (d : Digest) : Option blob :=
  if d = digest_of empty_blob then some empty_blob else cas.find d

theorem cas_has_eq (cas : blob_map) (d : Digest) : cas_has cas d = (stored cas d).isSome := by
  by_cases h : d = digest_of empty_blob
  · simp [cas_has, stored, digest_matches_eq, ← h]
  · cases hf : cas.find d <;> simp [cas_has, stored, digest_matches_eq, h, blob_map_has, hf]

theorem int64_zero : (⟨0⟩ : Int64) = 0 := rfl

theorem Read_eq (cas : blob_map) (q : ReadRequest) (out : ReadResponse) :
    Read cas q out =
      if q.read_limit ≠ 0 then (RPC_UNIMPLEMENTED, out) else
      match stored cas q.resource with
      | none => (RPC_NOT_FOUND, out)
      | some b =>
        if q.read_offset < 0 ∨ b.size < q.read_offset.toUInt64 then (RPC_OUT_OF_RANGE, out)
        else (RPC_OK, { data := blob_drop b q.read_offset.toUInt64 }) := by
  by_cases hl : q.read_limit = 0
  · cases hs : stored cas q.resource with
    | none => simp [Read, hl, cas_has_eq, hs, int64_zero]
    | some b =>
      have hb : (if digest_matches q.resource empty_blob then empty_blob
          else blob_map_get cas q.resource) = b := by
        unfold stored at hs
        by_cases h : q.resource = digest_of empty_blob
        · simpa [digest_matches_eq, ← h] using hs
        · simp only [h, if_false] at hs
          simp [digest_matches_eq, h, blob_map_get, hs]
      by_cases h1 : q.read_offset < 0
      · simp [Read, hl, cas_has_eq, hs, h1, int64_zero]
      · by_cases h2 : b.size < q.read_offset.toUInt64 <;>
          simp [Read, hl, cas_has_eq, hs, h1, h2, hb, int64_zero, CStyle.CCast.cast]
        rfl
  · simp [Read, hl, int64_zero]

theorem read_whole_eq (cas : blob_map) (d : Digest) (x : blob) :
    read_whole cas d x = match stored cas d with
      | none => (RPC_NOT_FOUND, default)
      | some b => (RPC_OK, blob_drop b 0) := by
  have h1 : (default : ReadRequest).read_limit = 0 := by decide
  have h2 : (default : ReadRequest).read_offset = 0 := by decide
  have h3 : (0 : Int64).toUInt64 = 0 := rfl
  cases hs : stored cas d
  · simp [read_whole, Read_eq, hs, h1]
    rfl
  · simp [read_whole, Read_eq, hs, h1, h2, h3]

theorem Write_eq {S : Type} [CArray S WriteRequest] (cas : blob_map) (rs : S) (n : uint32_t)
    (out : WriteResponse) :
    Write cas rs n out =
      if write_names_blob rs n = false then (RPC_INVALID_ARGUMENT, cas, out) else
      if (stored cas (CArray.get rs 0).resource).isSome then
        (RPC_OK, cas, out.modify_committed_size fun _ => (CArray.get rs 0).resource.size_bytes) else
      if MAX_CAS_BLOB_SIZE_BYTES < (CArray.get rs 0).resource.size_bytes then
        (RPC_INVALID_ARGUMENT, cas, out) else
      if write_is_whole rs n = true ∧ (CArray.get rs 0).resource = digest_of (write_data rs n) then
        (RPC_OK, blob_map_put cas (CArray.get rs 0).resource (write_data rs n),
          out.modify_committed_size fun _ => (CArray.get rs 0).resource.size_bytes)
      else (RPC_INVALID_ARGUMENT, cas, out) := by
  by_cases h0 : write_names_blob rs n = false
  · simp [Write, h0]
  · by_cases h1 : (stored cas (CArray.get rs 0).resource).isSome = true
    · simp [Write, h0, h1, cas_has_eq]
    · by_cases hm : MAX_CAS_BLOB_SIZE_BYTES < (CArray.get rs 0).resource.size_bytes
      · simp [Write, h0, h1, hm, cas_has_eq]
      · by_cases h3 : (CArray.get rs 0).resource = digest_of (write_data rs n)
        · rw [h3] at h1 hm
          by_cases h2 : write_is_whole rs n = true <;>
            simp [Write, h0, h1, h2, h3, eq_false hm, cas_has_eq, digest_matches_eq]
        · by_cases h2 : write_is_whole rs n = true <;>
            simp [Write, h0, h1, h2, h3, eq_false hm, cas_has_eq, digest_matches_eq]

theorem stored_put (cas : blob_map) (d x : Digest) (b : blob) (h : stored cas d = none) :
    stored (blob_map_put cas d b) x = if x = d then some b else stored cas x := by
  have hd : d ≠ digest_of empty_blob := by
    intro hd
    simp [stored, hd] at h
  by_cases hx : x = d
  · simp [stored, blob_map_put, hx, hd]
  · simp [stored, blob_map_put, hx]

/-! Reading a whole blob gives the blob. -/

theorem blob_drop_zero (b : blob) : (blob_drop b 0).size = b.size ∧ ∀ i : UInt64, i < b.size →
    CArray.get (blob_drop b 0).data i.toNat = CArray.get b.data i.toNat := by
  simpa using blob_drop_spec b 0

theorem blob_equal_drop (b : blob) : blob_equal (blob_drop b 0) b = true := by
  obtain ⟨hs, hd⟩ := blob_drop_zero b
  exact blob_equal_of _ _ hs fun i hi => hd i (hs ▸ hi)

/-- A digest depends on nothing but the bytes of the blob. -/
theorem digest_of_congr {a b : blob} (hs : a.size = b.size)
    (hd : ∀ i : UInt64, i < a.size → CArray.get a.data i.toNat = CArray.get b.data i.toNat) :
    digest_of a = digest_of b := by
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
  simp [digest_of, hh, hs]

theorem digest_of_drop (b : blob) : digest_of (blob_drop b 0) = digest_of b := by
  obtain ⟨hs, hd⟩ := blob_drop_zero b
  exact digest_of_congr hs fun i hi => hd i (hs ▸ hi)

/-! Uploads. -/

theorem blob_append_spec' (a b : blob) : (blob_append a b).size = a.size + b.size ∧
    (blob_append a b).data.size = (a.size + b.size).toNat ∧
    ∀ i : UInt64, i < a.size + b.size → CArray.get (blob_append a b).data i.toNat =
      if i < a.size then CArray.get a.data i.toNat else CArray.get b.data (i - a.size).toNat := by
  generalize h : blob_append a b = r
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

theorem blob_append_spec (a b : blob) : (blob_append a b).size = a.size + b.size ∧
    ∀ i : UInt64, i < a.size + b.size → CArray.get (blob_append a b).data i.toNat =
      if i < a.size then CArray.get a.data i.toNat else CArray.get b.data (i - a.size).toNat :=
  ⟨(blob_append_spec' a b).1, (blob_append_spec' a b).2.2⟩

theorem blob_append_size (a b : blob) : (blob_append a b).size = a.size + b.size :=
  (blob_append_spec a b).1

/-- The pieces of the first `k` messages. -/
def data_after {S : Type} [CArray S WriteRequest] (rs : S) : Nat → blob
  | 0 => default
  | k + 1 => blob_append (data_after rs k) (CArray.getU rs (UInt32.toUSize (UInt32.ofNat k))).data

theorem write_data_eq {S : Type} [CArray S WriteRequest] (rs : S) (n : uint32_t) :
    write_data rs n = data_after rs n.toNat := by
  generalize h : write_data rs n = r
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

/-- What message `i` of a whole upload of `n` messages looks like. -/
def message_ok {S : Type} [CArray S WriteRequest] (rs : S) (n i : uint32_t) : Prop :=
  let r := CArray.getU rs (UInt32.toUSize i)
  (r.has_resource = true → r.resource = (CArray.get rs 0).resource) ∧
    r.write_offset.toUInt64 = (data_after rs i.toNat).size ∧ r.finish_write = (i == n - 1)

theorem write_is_whole_iff {S : Type} [CArray S WriteRequest] (rs : S) (n : uint32_t) :
    write_is_whole rs n = true ↔ write_names_blob rs n = true ∧ ∀ i, i < n → message_ok rs n i := by
  generalize h : write_is_whole rs n = r
  apply Id.of_wp_run_eq h
  mvcgen
  invariants
  | inv1 => fun s => ULift.up (n.toNat - s.2.2.2.toNat)
  | inv2 => ⇓ r => match r with
    | .inl s => ⌜s.1 = none ∧ s.2.1 = rs ∧ s.2.2.1 = (data_after rs s.2.2.2.toNat).size ∧
        ∀ i, i < s.2.2.2 → message_ok rs n i⌝
    | .inr s => ⌜(s.1 = some false ∧ ∃ i, i < n ∧ ¬message_ok rs n i) ∨
        (s.1 = none ∧ ∀ i, i < n → message_ok rs n i)⌝
  all_goals (try simp only [WhileVariant.eval] at *)
  case vc1 =>
    rename_i hn
    have hn' : write_names_blob rs n = false := by simpa using hn
    simp [hn']
  case vc5 | vc9 =>
    rename_i s _ _ _ _ _ i hi _ _ _ _ hname hoff hfin hinv
    simp +zetaDelta only [decide_eq_true_eq] at hi
    obtain ⟨hv, -, hrs, ho, hall⟩ := hinv
    obtain ⟨hsum, -⟩ := succ_u32 hi
    have hi' := UInt32.lt_iff_toNat_lt.mp hi
    refine ⟨_, rfl, ?_, trivial, hrs, ?_, fun j hj => ?_⟩
    · simp +zetaDelta [hsum] at hv ⊢
      omega
    · simp +zetaDelta only [hsum, data_after, hrs, ho, UInt32.ofNat_toNat, blob_append_size]
    · rcases lt_succ_u32 hi hj with h | h
      · exact hall j h
      · subst h
        refine ⟨?_, ?_, ?_⟩ <;> rw [← hrs] <;>
          simp_all +zetaDelta [digest_equal_eq, CStyle.CCast.cast]
  case vc12 =>
    rename_i hi hinv
    simp +zetaDelta only [decide_eq_true_eq, UInt32.not_lt] at hi
    exact .inr ⟨trivial, fun j hj => hinv.2.2.2.2 j (UInt32.lt_of_lt_of_le hj hi)⟩
  case vc13 => exact ⟨trivial, trivial, rfl, fun j hj => absurd hj (by simp)⟩
  case vc14 =>
    rename_i x hx hinv
    rcases hinv with ⟨h1, i, hi, hm⟩ | ⟨h1, -⟩ <;> rw [h1] at hx <;> simp at hx
    exact iff_of_false (by simp [← hx]) fun ⟨_, h⟩ => hm (h i hi)
  case vc15 =>
    rename_i hn _ hx hinv
    rcases hinv with ⟨h1, -⟩ | ⟨-, h2⟩
    · simp [h1] at hx
    · exact iff_of_true trivial ⟨by simpa +zetaDelta using hn, h2⟩
  -- What is left are the messages that break a rule.
  case vc2 =>
    rename_i i _ hi _ _ _ hname hd hinv
    refine .inl ⟨trivial, i, by simpa using hi, fun ⟨m1, m2, m3⟩ => ?_⟩
    obtain ⟨-, -, hrs, ho, -⟩ := hinv
    simp_all +zetaDelta [digest_equal_eq]
  case vc3 | vc7 =>
    rename_i i _ hi _ _ _ _ _ _ hinv
    refine .inl ⟨trivial, i, by simpa using hi, fun ⟨m1, m2, m3⟩ => ?_⟩
    obtain ⟨-, -, hrs, ho, -⟩ := hinv
    simp_all +zetaDelta [CStyle.CCast.cast]
  case vc4 | vc8 =>
    rename_i i _ hi _ _ _ _ _ _ _ hinv
    refine .inl ⟨trivial, i, by simpa using hi, fun ⟨m1, m2, m3⟩ => ?_⟩
    obtain ⟨-, -, hrs, ho, -⟩ := hinv
    simp_all +zetaDelta [CStyle.CCast.cast]

theorem write_is_whole_ok {S : Type} [CArray S WriteRequest] (rs : S) (n : uint32_t)
    (h : write_is_whole rs n = true) :
    write_names_blob rs n = true ∧ ∀ i, i < n → message_ok rs n i :=
  (write_is_whole_iff rs n).mp h

theorem getU_u32 (rs : Array WriteRequest) (i : UInt32) :
    CArray.getU rs (UInt32.toUSize i) = rs[i.toNat]! := by simp

theorem write_is_whole_one (rs : Array WriteRequest) :
    write_is_whole rs 1 = (rs[0]!.has_resource && rs[0]!.write_offset == 0 &&
      rs[0]!.finish_write) := by
  rw [Bool.eq_iff_iff, write_is_whole_iff]
  have h0 : ∀ i : UInt32, i < 1 ↔ i = 0 := fun i => by
    rw [UInt32.lt_iff_toNat_lt, ← UInt32.toNat_inj]
    simp
  have hd : (data_after rs 0).size = 0 := rfl
  have hz (x : Int64) : x.toUInt64 = 0 ↔ x = 0 :=
    ⟨fun h => by simpa using congrArg UInt64.toInt64 h, fun h => by rw [h]; rfl⟩
  simp [h0, message_ok, getU_u32, hd, hz, write_names_blob, and_assoc, -CArray.getU_array]

/-- Finishing a message does not change the data sent. -/
theorem data_after_finish (rs : Array WriteRequest) (k : Nat) : ∀ j,
    data_after (rs.modify k fun r => r.modify_finish_write fun _ => true) j = data_after rs j := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [data_after, data_after, ih, getU_u32, getU_u32]
    congr 1
    generalize (UInt32.ofNat j).toNat = m
    by_cases hm : m < rs.size
    · simp only [getElem!_pos, hm, Array.size_modify, Array.getElem_modify]
      split <;> rfl
    · simp [hm]

/-- An upload does not end with a message that does not finish. -/
theorem write_is_whole_ends (rs : Array WriteRequest) (n : uint32_t) (hmax : n ≠ 4294967295)
    (h : rs[n.toNat]!.finish_write = false) : write_is_whole rs (n + 1) = false := by
  rw [Bool.eq_false_iff]
  intro hw
  have hlt : n < n + 1 := by
    have h1 := UInt32.toNat_lt n
    have h2 : n.toNat ≠ 4294967295 := fun h => hmax (UInt32.toNat_inj.mp h)
    rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_add]
    simp
    omega
  have := (((write_is_whole_iff _ _).mp hw).2 n hlt).2.2
  rw [getU_u32, h] at this
  simp at this

/-- One more message, after `n` that would be whole had the last of them finished. -/
theorem write_is_whole_more (rs : Array WriteRequest) (n : uint32_t) (h0 : n ≠ 0)
    (hmax : n ≠ 4294967295) (hsize : n.toNat < rs.size) :
    write_is_whole rs (n + 1) = true ↔
      (rs[n.toNat]!.finish_write = true ∧ rs[(n - 1).toNat]!.finish_write = false ∧
        rs[n.toNat]!.write_offset.toUInt64 = (data_after rs n.toNat).size ∧
        (rs[n.toNat]!.has_resource = true → rs[n.toNat]!.resource = rs[0]!.resource)) ∧
      write_is_whole (rs.modify (n - 1).toNat fun r => r.modify_finish_write fun _ => true) n
        = true := by
  have hn0 : 0 < n.toNat := Nat.pos_of_ne_zero fun h => h0 (UInt32.toNat_inj.mp h)
  have hn1 : (n - 1).toNat = n.toNat - 1 :=
    UInt32.toNat_sub_of_le _ _ (UInt32.le_iff_toNat_le.mpr hn0)
  have hlt : n < 4294967295 := by
    have h1 := UInt32.toNat_lt n
    have h2 : n.toNat ≠ 4294967295 := fun h => hmax (UInt32.toNat_inj.mp h)
    rw [UInt32.lt_iff_toNat_lt]
    simp
    omega
  obtain ⟨hs, -⟩ := succ_u32 hlt
  have hback : n + 1 - 1 = n := by simp
  -- Message `i` after the change: it finishes if it is the last, and is otherwise the same.
  have hmod (i : Nat) (hi : i < n.toNat) :
      (rs.modify (n - 1).toNat fun r => r.modify_finish_write fun _ => true)[i]! =
        if n.toNat - 1 = i then rs[i]!.modify_finish_write fun _ => true else rs[i]! := by
    have hi' : i < rs.size := by omega
    simp only [getElem!_pos, hi', Array.size_modify, Array.getElem_modify, hn1]
  have hres (i : Nat) (hi : i < n.toNat) :
      (rs.modify (n - 1).toNat fun r => r.modify_finish_write fun _ => true)[i]!.resource =
        rs[i]!.resource := by
    rw [hmod i hi]; split <;> rfl
  have hnames : write_names_blob (rs.modify (n - 1).toNat fun r =>
      r.modify_finish_write fun _ => true) n = write_names_blob rs (n + 1) := by
    have a1 : 0 < n := UInt32.lt_iff_toNat_lt.mpr hn0
    have a2 : 0 < n + 1 := UInt32.lt_iff_toNat_lt.mpr (by rw [hs]; simp)
    have a3 := hmod 0 hn0
    simp only [write_names_blob]
    simp [a1, a2, a3]
    split <;> rfl
  rw [write_is_whole_iff, write_is_whole_iff, hnames]
  -- One message at a time.
  have hold (i : uint32_t) (hi : i < n) : (message_ok rs (n + 1) i ↔
      (i = n - 1 → rs[(n - 1).toNat]!.finish_write = false) ∧
      message_ok (rs.modify (n - 1).toNat fun r => r.modify_finish_write fun _ => true) n i) := by
    have hi' := UInt32.lt_iff_toNat_lt.mp hi
    have hne : (i == n) = false := by simpa using UInt32.ne_of_lt hi
    simp only [message_ok, getU_u32, data_after_finish, hback, hne, CArray.get_array, hres 0 hn0]
    rw [hmod i.toNat hi']
    by_cases hl : i = n - 1
    · subst hl
      simp [hn1]
      exact ⟨fun ⟨a, b, c⟩ => ⟨c, a, b, rfl⟩, fun ⟨c, a, b, _⟩ => ⟨a, b, c⟩⟩
    · have : ¬n.toNat - 1 = i.toNat := fun h => hl (UInt32.toNat_inj.mp (by rw [hn1, h]))
      have hb : (i == n - 1) = false := by simpa using hl
      simp [this, hl, hb]
  have hnew : message_ok rs (n + 1) n ↔ (rs[n.toNat]!.finish_write = true ∧
        rs[n.toNat]!.write_offset.toUInt64 = (data_after rs n.toNat).size ∧
        (rs[n.toNat]!.has_resource = true → rs[n.toNat]!.resource = rs[0]!.resource)) := by
    simp only [message_ok, getU_u32, hback, CArray.get_array]
    simp
    grind
  have hlast : n - 1 < n := UInt32.lt_iff_toNat_lt.mpr (by omega)
  constructor
  · rintro ⟨h1, h2⟩
    have e1 := hnew.mp (h2 n (UInt32.lt_iff_toNat_lt.mpr (by omega)))
    have e2 (i : uint32_t) (hi : i < n) := (hold i hi).mp
      (h2 i (UInt32.lt_iff_toNat_lt.mpr (by have := UInt32.lt_iff_toNat_lt.mp hi; omega)))
    exact ⟨⟨e1.1, (e2 _ hlast).1 rfl, e1.2⟩, h1, fun i hi => (e2 i hi).2⟩
  · rintro ⟨⟨h1, h2, h3⟩, h4, h5⟩
    refine ⟨h4, fun i hi => ?_⟩
    rcases lt_succ_u32 hlt hi with h | h
    · exact (hold i h).mpr ⟨fun _ => h2, h5 i h⟩
    · subst h
      exact hnew.mpr ⟨h1, h3⟩

/-! Histories. -/

/-- What one event does. -/
def cas_step (cas : blob_map) (e : cas_event) : blob_map :=
  if e.kind == CAS_WRITE then (Write cas e.requests e.n_requests default).2.1
  else if e.kind == CAS_EVICT then (cas_evict cas e.evicted).2
  else cas

/-- The store after the first `k` events. -/
def cas_after {S : Type} [CArray S cas_event] (cas : blob_map) (events : S) : Nat → blob_map
  | 0 => cas
  | k + 1 => cas_step (cas_after cas events k)
      (CArray.getU events (UInt32.toUSize (UInt32.ofNat k)))

theorem cas_run_eq {S : Type} [CArray S cas_event] (cas : blob_map) (events : S) (n : uint32_t) :
    (cas_run cas events n).2 = cas_after cas events n.toNat := by
  generalize h : cas_run cas events n = r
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
    P (cas_run cas events n).2 := by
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
    (hn : n ≠ 4294967295) : (cas_run cas events (n + 1)).2 =
      cas_step (cas_run cas events n).2 (CArray.getU events (UInt32.toUSize n)) := by
  have h : (n + 1).toNat = n.toNat + 1 := by
    have h1 := UInt32.toNat_lt n
    have h2 : n.toNat ≠ 4294967295 := fun h => hn (UInt32.toNat_inj.mp h)
    rw [UInt32.toNat_add]
    simp
    omega
  rw [cas_run_eq, cas_run_eq, h, cas_after, UInt32.ofNat_toNat]

theorem cas_events_evict_iff {S : Type} [CArray S cas_event] (events : S) (n : uint32_t)
    (d : Digest) : cas_events_evict events n d = true ↔ ∃ i : uint32_t, i < n ∧
      (CArray.getU events (UInt32.toUSize i)).kind = CAS_EVICT ∧
        (CArray.getU events (UInt32.toUSize i)).evicted = d := by
  generalize h : cas_events_evict events n d = r
  apply Id.of_wp_run_eq h
  mvcgen
  invariants
  | inv1 => fun s => ULift.up (n.toNat - s.2.2.toNat)
  | inv2 => ⇓ r => match r with
    | .inl s => ⌜s.1 = none ∧ s.2.1 = events ∧ ∀ i : uint32_t, i < s.2.2 →
        (CArray.getU events (UInt32.toUSize i)).kind = CAS_EVICT →
        (CArray.getU events (UInt32.toUSize i)).evicted ≠ d⌝
    | .inr s => ⌜(s.1 = some true ∧ ∃ i : uint32_t, i < n ∧
        (CArray.getU events (UInt32.toUSize i)).kind = CAS_EVICT ∧
        (CArray.getU events (UInt32.toUSize i)).evicted = d) ∨ (s.1 = none ∧ ∀ i : uint32_t, i < n →
        (CArray.getU events (UInt32.toUSize i)).kind = CAS_EVICT →
        (CArray.getU events (UInt32.toUSize i)).evicted ≠ d)⌝
  all_goals (try simp only [WhileVariant.eval] at *)
  case vc1 =>
    rename_i s _ _ _ i hi _ _ _ _ hk he hinv
    simp +zetaDelta only [decide_eq_true_eq] at hi
    refine .inl ⟨trivial, i, hi, ?_⟩
    rw [← hinv.2.2.1]
    exact ⟨by simpa +zetaDelta using hk, by simpa +zetaDelta [digest_equal_eq] using he⟩
  case vc2 | vc4 =>
    rename_i s _ _ _ i hi _ _ _ _ hc hne hinv
    simp +zetaDelta only [decide_eq_true_eq] at hi
    have hi' := UInt32.lt_iff_toNat_lt.mp hi
    obtain ⟨hsum, -⟩ := succ_u32 hi
    refine ⟨_, rfl, ?_, trivial, hinv.2.2.1, fun j hj hk => ?_⟩
    · have := hinv.1
      simp +zetaDelta [hsum] at this ⊢
      omega
    · rcases lt_succ_u32 hi hj with h | h
      · exact hinv.2.2.2 j h hk
      · subst h
        rw [← hinv.2.2.1] at hk ⊢
        first
        | simpa +zetaDelta [digest_equal_eq] using hne
        | exact absurd hk (by simpa +zetaDelta using hc)
  case vc7 =>
    rename_i hge hinv
    refine .inr ⟨trivial, fun j hj => hinv.2.2.2 j ?_⟩
    simp +zetaDelta only [decide_eq_true_eq, UInt32.not_lt] at hge
    exact UInt32.lt_of_lt_of_le hj hge
  case vc8 => exact ⟨trivial, trivial, fun j hj => absurd hj (by simp)⟩
  case vc9 =>
    rename_i x hx hinv
    rcases hinv with ⟨h1, h2⟩ | ⟨h1, -⟩ <;> rw [h1] at hx
    · simp only [← Option.some.inj hx, true_iff]; exact h2
    · simp at hx
  case vc10 =>
    rename_i hx hinv
    rcases hinv with ⟨h1, -⟩ | ⟨-, h2⟩
    · simp [h1] at hx
    · simpa using h2

theorem cas_events_evict_eq_false {S : Type} [CArray S cas_event] (events : S) (n : uint32_t)
    (d : Digest) (h : cas_events_evict events n d = false) (i : uint32_t) (hi : i < n)
    (hk : (CArray.getU events (UInt32.toUSize i)).kind = CAS_EVICT) :
    (CArray.getU events (UInt32.toUSize i)).evicted ≠ d := fun he =>
  Bool.eq_false_iff.mp h ((cas_events_evict_iff events n d).mpr ⟨i, hi, hk, he⟩)

/-! What holds of the store after any history. -/

/-- Every blob a store holds matches its digest. -/
def cas_matches (cas : blob_map) : Prop := ∀ d b, cas.find d = some b → d = digest_of b

/-- `Write` leaves the store alone, or adds a blob that was not there under its own digest. -/
theorem Write_store {S : Type} [CArray S WriteRequest] (cas : blob_map) (rs : S) (n : uint32_t)
    (out : WriteResponse) :
    (Write cas rs n out).2.1 = cas ∨ ∃ b, stored cas (digest_of b) = none ∧
      (Write cas rs n out).2.1 = blob_map_put cas (digest_of b) b := by
  rw [Write_eq]
  split
  · exact .inl rfl
  split
  · exact .inl rfl
  split
  · exact .inl rfl
  split
  · rename_i h1 _ h2
    refine .inr ⟨write_data rs n, ?_, by simp [← h2.2]⟩
    simpa [← h2.2] using h1
  · exact .inl rfl

theorem cas_step_matches (cas : blob_map) (e : cas_event) (h : cas_matches cas) :
    cas_matches (cas_step cas e) := by
  intro d b hb
  unfold cas_step at hb
  split at hb
  · rcases Write_store cas e.requests e.n_requests default with hw | ⟨b', -, hw⟩ <;> rw [hw] at hb
    · exact h d b hb
    · simp only [blob_map_put] at hb
      split at hb
      · rename_i hd
        rw [hd, ← Option.some.inj hb]
      · exact h d b hb
  · split at hb
    · simp only [cas_evict, blob_map_remove, Id.run_pure] at hb
      split at hb
      · simp at hb
      · exact h d b hb
    · exact h d b hb

theorem cas_run_new_matches {S : Type} [CArray S cas_event] (events : S) (n : uint32_t) :
    cas_matches (cas_run cas_new events n).2 :=
  cas_run_induct _ _ _ _ (fun d b h => by simp [cas_new, blob_map_empty, default] at h)
    fun s _ _ hs => cas_step_matches s _ hs

/-- A blob in the store stays the same after any event but its eviction. -/
theorem cas_step_stored (cas : blob_map) (e : cas_event) (d : Digest) (b : blob)
    (h : e.kind = CAS_EVICT → e.evicted ≠ d) (hs : stored cas d = some b) :
    stored (cas_step cas e) d = some b := by
  unfold cas_step
  split
  · rcases Write_store cas e.requests e.n_requests default with hw | ⟨b', hn, hw⟩ <;> rw [hw]
    · exact hs
    · rw [stored_put _ _ _ _ hn, ite_eq_right (by rintro rfl; simp [hn] at hs), hs]
  · split
    · rename_i hk
      have hne : d ≠ e.evicted := fun h' => h (by simpa using hk) h'.symm
      simpa [stored, cas_evict, blob_map_remove, hne] using hs
    · exact hs

theorem cas_run_stored {S : Type} [CArray S cas_event] (cas : blob_map) (events : S) (n : uint32_t)
    (d : Digest) (b : blob) (h : cas_events_evict events n d = false)
    (hs : stored cas d = some b) : stored (cas_run cas events n).2 d = some b :=
  cas_run_induct (fun s => stored s d = some b) _ _ _ hs fun s i hi h' =>
    cas_step_stored s _ d b (cas_events_evict_eq_false events n d h i hi) h'

/-! What a check of each element of a list is pinned by. -/

/-- A function that says of no elements and of one more what `f` does, says what `f` does. -/
theorem same_checks {f g : uint32_t → Bool} {p : uint32_t → Bool} (f0 : f 0 = true) (g0 : g 0 = true)
    (fs : ∀ n, n ≠ 4294967295 → f (n + 1) = (f n && p n))
    (gs : ∀ n, n ≠ 4294967295 → g (n + 1) = (g n && p n)) (n : uint32_t) : g n = f n := by
  suffices h : ∀ k : Nat, k < 2 ^ 32 → g (UInt32.ofNat k) = f (UInt32.ofNat k) by
    simpa using h n.toNat (UInt32.toNat_lt n)
  intro k
  induction k with
  | zero => intro _; exact g0.trans f0.symm
  | succ k ih =>
    intro hk
    have hn : UInt32.ofNat k ≠ 4294967295 := fun h => by
      have := congrArg UInt32.toNat h
      rw [UInt32.toNat_ofNat_of_lt' (by have : UInt32.size = 4294967296 := rfl; omega)] at this
      simp at this
      omega
    have h1 : UInt32.ofNat (k + 1) = UInt32.ofNat k + 1 := by simp [UInt32.ofNat_add]
    rw [h1, fs _ hn, gs _ hn, ih (by omega)]

theorem digests_contain_zero {S : Type} [CArray S Digest] (ds : S) (d : Digest) :
    digests_contain ds 0 d = false := by
  rw [Bool.eq_false_iff, Ne, digests_contain_iff]
  rintro ⟨i, hi, -⟩
  simp at hi

/-- Something is among one more if it is among the rest, or it is the last. -/
theorem exists_lt_next {p : uint32_t → Prop} {n : uint32_t} (hn : n ≠ 4294967295) :
    (∃ i, i < n + 1 ∧ p i) ↔ (∃ i, i < n ∧ p i) ∨ p n := by
  have h1 := UInt32.toNat_lt n
  have h2 : n.toNat ≠ 4294967295 := fun h => hn (UInt32.toNat_inj.mp h)
  have hs : (n + 1).toNat = n.toNat + 1 := by rw [UInt32.toNat_add]; simp; omega
  constructor
  · rintro ⟨i, hi, h⟩
    by_cases he : i = n
    · exact .inr (he ▸ h)
    · refine .inl ⟨i, UInt32.lt_iff_toNat_lt.mpr ?_, h⟩
      have := UInt32.lt_iff_toNat_lt.mp hi
      have : i.toNat ≠ n.toNat := fun e => he (UInt32.toNat_inj.mp e)
      omega
  · rintro (⟨i, hi, h⟩ | h)
    · have := UInt32.lt_iff_toNat_lt.mp hi
      exact ⟨i, UInt32.lt_iff_toNat_lt.mpr (by omega), h⟩
    · exact ⟨n, UInt32.lt_iff_toNat_lt.mpr (by omega), h⟩

theorem digests_contain_succ {S : Type} [CArray S Digest] (ds : S) (d : Digest) (n : uint32_t)
    (hn : n ≠ 4294967295) : digests_contain ds (n + 1) d =
      (digests_contain ds n d || decide (CArray.getU ds (UInt32.toUSize n) = d)) := by
  rw [Bool.eq_iff_iff, digests_contain_iff, exists_lt_next hn]
  simp [digests_contain_iff]

theorem cas_events_evict_zero {S : Type} [CArray S cas_event] (events : S) (d : Digest) :
    cas_events_evict events 0 d = false := by
  rw [Bool.eq_false_iff, Ne, cas_events_evict_iff]
  rintro ⟨i, hi, -⟩
  simp at hi

theorem cas_events_evict_succ {S : Type} [CArray S cas_event] (events : S) (d : Digest)
    (n : uint32_t) (hn : n ≠ 4294967295) : cas_events_evict events (n + 1) d =
      (cas_events_evict events n d ||
        (decide ((CArray.getU events (UInt32.toUSize n)).kind = CAS_EVICT) &&
          decide ((CArray.getU events (UInt32.toUSize n)).evicted = d))) := by
  rw [Bool.eq_iff_iff, cas_events_evict_iff, exists_lt_next hn]
  simp [cas_events_evict_iff]

/-- Blobs with some bytes are equal if the last is, and the blobs without it are. -/
theorem blob_equal_last (a b : blob) (hs : a.size = b.size) (h0 : a.size ≠ 0) :
    blob_equal a b = (blob_equal (a.modify_size (· - 1)) (b.modify_size (· - 1)) &&
      CArray.get a.data (a.size - 1).toNat == CArray.get b.data (b.size - 1).toNat) := by
  have h1 : (a.size - 1).toNat = a.size.toNat - 1 := by
    have : a.size.toNat ≠ 0 := fun e => h0 (UInt64.toNat_inj.mp e)
    exact UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by simp; omega))
  have h2 : a.size.toNat ≠ 0 := fun e => h0 (UInt64.toNat_inj.mp e)
  rw [Bool.eq_iff_iff, Bool.and_eq_true, beq_iff_eq]
  constructor
  · intro h
    obtain ⟨-, hd⟩ := blob_equal_spec a b h
    refine ⟨blob_equal_of _ _ (by simp [hs]) fun i hi => hd i ?_, ?_⟩
    · have hi : i < a.size - 1 := hi
      rw [UInt64.lt_iff_toNat_lt] at hi ⊢
      omega
    · rw [← hs]
      exact hd _ (UInt64.lt_iff_toNat_lt.mpr (by omega))
  · rintro ⟨h, hl⟩
    obtain ⟨-, hd⟩ := blob_equal_spec _ _ h
    refine blob_equal_of a b hs fun i hi => ?_
    by_cases he : i = a.size - 1
    · rw [he]; rw [← hs] at hl; exact hl
    · refine hd i (show i < a.size - 1 from ?_)
      rw [UInt64.lt_iff_toNat_lt] at hi ⊢
      have : i.toNat ≠ (a.size - 1).toNat := fun e => he (UInt64.toNat_inj.mp e)
      omega

/-- The same of a search, which finds nothing among no elements. -/
theorem same_searches {f g : uint32_t → Bool} {p : uint32_t → Bool} (f0 : f 0 = false)
    (g0 : g 0 = false) (fs : ∀ n, n ≠ 4294967295 → f (n + 1) = (f n || p n))
    (gs : ∀ n, n ≠ 4294967295 → g (n + 1) = (g n || p n)) (n : uint32_t) : g n = f n := by
  have := same_checks (f := fun n => !f n) (g := fun n => !g n) (p := fun n => !p n)
    (by simp [f0]) (by simp [g0]) (fun n hn => by simp [fs n hn]) (fun n hn => by simp [gs n hn]) n
  simpa using this

theorem blob_equal_symm {a b : blob} (h : blob_equal a b = true) : blob_equal b a = true := by
  obtain ⟨hs, hd⟩ := blob_equal_spec a b h
  exact blob_equal_of b a hs.symm fun i hi => (hd i (hs ▸ hi)).symm

theorem blob_equal_trans {a b c : blob} (h1 : blob_equal a b = true) (h2 : blob_equal b c = true) :
    blob_equal a c = true := by
  obtain ⟨hs1, hd1⟩ := blob_equal_spec a b h1
  obtain ⟨hs2, hd2⟩ := blob_equal_spec b c h2
  exact blob_equal_of a c (hs1.trans hs2) fun i hi => (hd1 i hi).trans (hd2 i (hs1 ▸ hi))

theorem blob_equal_append {a b : blob} (c : blob) (h : blob_equal a b = true) :
    blob_equal (blob_append a c) (blob_append b c) = true := by
  obtain ⟨hs, hd⟩ := blob_equal_spec a b h
  obtain ⟨f1, f2⟩ := blob_append_spec a c
  obtain ⟨g1, g2⟩ := blob_append_spec b c
  refine blob_equal_of _ _ (by rw [f1, g1, hs]) fun i hi => ?_
  rw [f1] at hi
  rw [f2 i hi, g2 i (hs ▸ hi)]
  by_cases ha : i < a.size
  · simp [ha, hs ▸ ha, hd i ha]
  · simp [ha, hs ▸ ha, hs]
