module

public import CStyle
public import spec.external.reapi.Cas
public import impl.proofs.Rules
public meta import impl.proofs.Rules
import impl.proofs.spec.model.service.Cas
import Std.Tactic.Do

/-! Proves the properties of `spec.external.reapi.Cas`. The build checks these proofs: review the properties. -/

open CStyle.Ext.Api Std.Do
-- `mvcgen` is being renamed `vcgen`, which is still experimental.
set_option linter.deprecated.syntax false

public section

attribute [local simp] names_missing_blob_eq can_be_read_eq is_missing_eq Cas.status_of_Write Cas.status_of_Read

#property prop_FindMissingBlobs_lists_only_what_was_asked_about of blob_map by
  intro cas request d
  cases hs : stored cas d <;> cases ha : Cas.asks_about request d <;>
    simp [prop_FindMissingBlobs_lists_only_what_was_asked_about, lists_as_missing_eq, hs, ha]

#property prop_FindMissingBlobs_lists_no_blob_that_can_be_read of blob_map by
  intro cas request d
  cases hs : stored cas d <;> cases ha : Cas.asks_about request d <;>
    simp [prop_FindMissingBlobs_lists_no_blob_that_can_be_read, lists_as_missing_eq, hs, ha]

#property prop_FindMissingBlobs_lists_every_missing_blob of blob_map by
  intro cas request d
  cases hs : stored cas d <;> cases ha : Cas.asks_about request d <;>
    simp [prop_FindMissingBlobs_lists_every_missing_blob, lists_as_missing_eq, hs, ha]

#property prop_Write_rejects_wrong_data of blob_map by
  intro cas S _ requests n
  cases hs : stored cas (CArray.get requests 0).resource <;>
    by_cases hw : Upload.is_whole requests n = true <;>
    by_cases hd : (CArray.get requests 0).resource = Digest.of (Upload.data requests n) <;>
    by_cases hn : Upload.names_blob requests n = true <;>
    simp [prop_Write_rejects_wrong_data, Write_eq, is_digest_of_eq, hs, hw, hd, hn, RPC_OK, RPC_INVALID_ARGUMENT]

/-- An upload of a new blob that is not of a whole blob is refused, and changes nothing. -/
private theorem Write_of_part {S : Type} [CArray S WriteRequest] (cas : blob_map) (rs : S) (n : uint32_t) (out : WriteResponse)
    (hs : stored cas (CArray.get rs 0).resource = none) (hw : Upload.is_whole rs n ≠ true) :
    Write cas rs n out = (RPC_INVALID_ARGUMENT, cas, out) := by
  rw [Write_eq]
  repeat' split
  all_goals simp_all

private theorem pred_u32 {n : uint32_t} (h : 0 < n) : n - 1 < n := by
  have h : 0 < n.toNat := UInt32.lt_iff_toNat_lt.mp h
  have h1 : (1 : uint32_t) ≤ n := UInt32.le_iff_toNat_le.mpr h
  rw [UInt32.lt_iff_toNat_lt, UInt32.toNat_sub_of_le _ _ h1]
  exact Nat.sub_lt h Nat.one_pos

private theorem refused_ne_ok : (RPC_INVALID_ARGUMENT != RPC_OK) = true := by decide

#property prop_Write_rejects_a_wrong_offset of blob_map by
  intro cas S _ requests n i
  cases hs : stored cas (CArray.get requests 0).resource with
  | some b => simp [prop_Write_rejects_a_wrong_offset, hs]
  | none =>
    by_cases hw : Upload.is_whole requests n = true
    · by_cases hi : i < n
      · obtain ⟨-, h0, -, h⟩ := is_whole_upload_ok requests n hw
        have h1 : Upload.starts_where_others_ended requests i = true :=
          ((piece_ok_iff requests n i).mp (by simpa [piece_ok, message_ok, h0, show Int64.toUInt64 0 = 0 from rfl] using h i hi)).2.1
        simp [prop_Write_rejects_a_wrong_offset, hs, h0, h1, int64_zero]
      · simp [prop_Write_rejects_a_wrong_offset, hs, UInt32.not_lt.mp hi]
    · have h := Write_of_part cas requests n default hs hw
      by_cases h0 : 0 ≤ (CArray.get requests 0).write_offset <;>
        simp [prop_Write_rejects_a_wrong_offset, hs, h, h0, int64_zero, refused_ne_ok]

#property prop_Write_rejects_pieces_after_the_last of blob_map by
  intro cas S _ requests n i
  cases hs : stored cas (CArray.get requests 0).resource with
  | some b => simp [prop_Write_rejects_pieces_after_the_last, hs]
  | none =>
    by_cases hw : Upload.is_whole requests n = true
    · by_cases h2 : n < 2
      · simp [prop_Write_rejects_pieces_after_the_last, hs, h2]
      by_cases hi : i < n - 1
      · obtain ⟨-, -, hn, h⟩ := is_whole_upload_ok requests n hw
        have h := h i (UInt32.lt_trans hi (pred_u32 hn))
        have : (i == n - 1) = false := by simpa using UInt32.ne_of_lt hi
        have hf := h.2.2
        rw [this] at hf
        simp [prop_Write_rejects_pieces_after_the_last, hs, hf]
      · simp [prop_Write_rejects_pieces_after_the_last, hs, UInt32.not_lt.mp hi]
    · simp [prop_Write_rejects_pieces_after_the_last, hs, Write_of_part cas requests n _ hs hw, refused_ne_ok]

private theorem is_finished_of {S : Type} [CArray S WriteRequest] (rs : S) (n i : uint32_t) (hi : i < n)
    (hf : (CArray.getU rs (UInt32.toUSize i)).finish_write = true) : Upload.is_finished rs n = true := by
  generalize h : Upload.is_finished rs n = r
  apply Id.of_wp_run_eq h
  mvcgen
  invariants
  | inv1 => fun s => ULift.up (n.toNat - s.2.toNat)
  | inv2 => ⇓ r => match r with
    | .inl s => ⌜s.1 = none ∧ s.2 ≤ i⌝
    | .inr s => ⌜s.1 = some true⌝
  all_goals (try simp only [WhileVariant.eval] at *)
  case vc2 =>
    rename_i b _ j _ hj _ hf' hinv
    simp +zetaDelta only [decide_eq_true_eq, CStyle.CCond.isTrue, id_eq] at hj hf'
    obtain ⟨hsum, -⟩ := succ_u32 hj
    have hj' := UInt32.lt_iff_toNat_lt.mp hj
    have hne : b.2.toNat ≠ i.toNat := fun h => hf' (by rw [UInt32.toNat_inj.mp h]; exact hf)
    have hle := UInt32.le_iff_toNat_le.mp hinv.2.2
    refine ⟨_, rfl, ?_, trivial, UInt32.le_iff_toNat_le.mpr ?_⟩
    · have := hinv.1
      simp +zetaDelta [hsum] at this ⊢
      omega
    · simp +zetaDelta only [hsum]
      omega
  case vc5 =>
    rename_i hge hinv
    simp +zetaDelta only [decide_eq_true_eq] at hge
    exact absurd (UInt32.lt_of_le_of_lt hinv.2.2 hi) hge
  all_goals simp_all

#property prop_Write_without_an_end_stores_no_blob of blob_map by
  intro cas S _ requests n
  cases hs : stored cas (CArray.get requests 0).resource with
  | some b => simp [prop_Write_without_an_end_stores_no_blob, hs]
  | none =>
    by_cases hw : Upload.is_whole requests n = true
    · obtain ⟨-, -, hn, h⟩ := is_whole_upload_ok requests n hw
      have : Upload.is_finished requests n = true := is_finished_of requests n (n - 1) (pred_u32 hn) (by
        rw [(h (n - 1) (pred_u32 hn)).2.2]; simp)
      by_cases hb : Upload.names_blob requests n = true <;> simp [prop_Write_without_an_end_stores_no_blob, hs, hb, this]
    · simp [prop_Write_without_an_end_stores_no_blob, hs, Write_of_part cas requests n _ hs hw]

#property prop_Write_stores_what_was_sent of blob_map by
  intro cas S _ requests n
  cases hs : stored cas (CArray.get requests 0).resource with
  | some b => simp [prop_Write_stores_what_was_sent, hs]
  | none =>
    by_cases hw : Upload.is_whole requests n = true
    · have hn := (is_whole_upload_ok requests n hw).1
      by_cases hz : MAX_CAS_BLOB_SIZE_BYTES < (CArray.get requests 0).resource.size_bytes
      · simp [prop_Write_stores_what_was_sent, Write_eq, hs, hw, hn, hz, RPC_OK, RPC_INVALID_ARGUMENT]
      by_cases hd : (CArray.get requests 0).resource = Digest.of (Upload.data requests n)
      · have hp := stored_put cas _ (CArray.get requests 0).resource (Upload.data requests n) hs
        have hc : (CArray.get requests 0).resource.size_bytes =
          (Upload.data requests n).size.toInt64 := by rw [hd]; rfl
        simp only [prop_Write_stores_what_was_sent, cas_server_Write, Write_eq, eq_false hz]
        simp [read_whole_eq, hs, hw, ← hd, hn, hp, hc, is_same_rest_of_blob, RPC_OK, CStyle.CCast.cast]
      · simp [prop_Write_stores_what_was_sent, Write_eq, hs, hw, hn, hz, hd, RPC_OK, RPC_INVALID_ARGUMENT]
    · by_cases hb : Upload.names_blob requests n = true <;> simp [prop_Write_stores_what_was_sent, hs, hb, hw]

#property prop_Write_of_a_present_blob_succeeds of blob_map by
  intro cas S _ requests n
  cases hs : stored cas (CArray.get requests 0).resource <;> by_cases hn : Upload.names_blob requests n = true <;>
    simp [prop_Write_of_a_present_blob_succeeds, Write_eq, hs, hn]

#property prop_Read_data_matches_the_digest of blob_map by
  intro S _ events n d
  have h := read_whole_matches _ (cas_run_new_matches events n) d
  by_cases h1 : (Cas.read_whole (Cas.run Cas.new events n).2 d default).1 = RPC_OK <;>
    simp_all [prop_Read_data_matches_the_digest]

#property prop_Read_of_a_missing_blob_fails of blob_map by
  intro cas request
  have hu : (RPC_UNIMPLEMENTED != RPC_OK) = true := by decide
  have hn : (RPC_NOT_FOUND != RPC_OK) = true := by decide
  have ho : (RPC_OK == RPC_NOT_FOUND) = false := by decide
  by_cases hl : request.read_limit = 0 <;> cases hs : stored cas request.resource <;>
    simp_all [prop_Read_of_a_missing_blob_fails, read_whole_eq, Read_eq]

#property prop_Read_starts_at_the_offset of blob_map by
  intro cas d offset i
  cases hs : stored cas d with
  | none => simp [prop_Read_starts_at_the_offset, read_whole_eq, hs, RPC_OK, RPC_NOT_FOUND]
  | some b =>
    have hl : (default : ReadRequest).read_limit = 0 := by decide
    have ho : ¬ RPC_OUT_OF_RANGE = RPC_OK := by decide
    obtain ⟨hz, hzd⟩ := rest_of_blob_zero b
    obtain ⟨hr, hrd⟩ := rest_of_blob_spec b offset.toUInt64
    by_cases h1 : offset < 0
    · simp [prop_Read_starts_at_the_offset, read_whole_eq, Read_eq, hs, hl, h1, ho, int64_zero]
    · by_cases h2 : b.size < offset.toUInt64
      · simp [prop_Read_starts_at_the_offset, read_whole_eq, Read_eq, hs, hl, h1, h2, ho, int64_zero,
          hz, CStyle.CCast.cast]
      · by_cases h3 : i < b.size - offset.toUInt64
        · simp [prop_Read_starts_at_the_offset, read_whole_eq, Read_eq, hs, hl, h1, h2, int64_zero,
            hz, hr, CStyle.CCast.cast, hrd i h3]
          have hlt : offset.toUInt64 + i < b.size := by
            have h2' := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp h2)
            have h3' := UInt64.lt_iff_toNat_lt.mp h3
            rw [UInt64.toNat_sub_of_le _ _ (UInt64.not_lt.mp h2)] at h3'
            have := UInt64.toNat_lt b.size
            rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_add]
            omega
          exact .inr (by simpa [UInt64.toNat_add] using (hzd _ hlt).symm)
        · simp [prop_Read_starts_at_the_offset, read_whole_eq, Read_eq, hs, hl, h1, h2, int64_zero,
            hz, hr, CStyle.CCast.cast, UInt64.not_lt.mp h3]

#property prop_Read_rejects_an_offset_outside_the_blob of blob_map by
  intro cas d offset
  cases hs : stored cas d with
  | none => simp [prop_Read_rejects_an_offset_outside_the_blob, read_whole_eq, hs, RPC_OK, RPC_NOT_FOUND]
  | some b =>
    have hl : (default : ReadRequest).read_limit = 0 := by decide
    have hz := (rest_of_blob_zero b).1
    by_cases h1 : offset < 0 <;> by_cases h2 : b.size < offset.toUInt64 <;>
      simp_all [prop_Read_rejects_an_offset_outside_the_blob, read_whole_eq, Read_eq, int64_zero, CStyle.CCast.cast]

#property prop_empty_blob_is_always_available of blob_map by
  intro cas
  have := (rest_of_blob_zero Blob.empty).1
  simp [prop_empty_blob_is_always_available, read_whole_eq, stored, this, empty_blob_size]

#property prop_Read_rejects_a_negative_limit of blob_map by
  intro cas request
  have hu : (RPC_UNIMPLEMENTED != RPC_OK) = true := by decide
  by_cases h : request.read_limit = 0 <;>
    simp [prop_Read_rejects_a_negative_limit, Read_eq, h, int64_zero, hu]
