module

public import CStyle
public import protobuf.Encoding
import model.wire.Protobuf.Proofs

/-! Proves the properties of `protobuf.Encoding`. The build checks these proofs: review the
properties. -/

open CStyle.Ext.Api

public section

#property prop_varint_bytes_mean_what_the_guide_says by
  intro S _ data n start value i
  rcases varint_decode_ok data n start value with h | ⟨e, v, h, hv⟩
  · simp [prop_varint_bytes_mean_what_the_guide_says, h]
  · obtain ⟨a1, a2, a3, -, -, a6⟩ := varint_at_spec _ _ _ _ hv
    have hes : (e - start).toNat = e.toNat - start.toNat :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
    have hn := UInt64.toNat_lt n
    by_cases hi : i.toNat < e.toNat - start.toNat
    · have hsi : (start + i).toNat = start.toNat + i.toNat := by
        rw [UInt64.toNat_add]
        omega
      have hsi1 : (start + i + 1).toNat = start.toNat + i.toNat + 1 := by
        rw [UInt64.toNat_add, hsi]
        simp
        omega
      have hle : ¬(e - start ≤ i) := by
        rw [UInt64.le_iff_toNat_le]
        omega
      obtain ⟨b1, b2⟩ := a6 i.toNat (by omega)
      have hbyte : CStyle.CIndex.toNat (start + i) = start.toNat + i.toNat := hsi
      have c1 : decide (start + i + 1 < e) =
          decide (128 ≤ (CArray.get data (start.toNat + i.toNat)).toNat) := by
        rw [decide_eq_decide, UInt64.lt_iff_toNat_lt, hsi1]
        exact b1.symm
      have c2 : (v >>> (7 * i)) &&& 127 = CStyle.CCast.cast
          ((CStyle.CCast.cast (CArray.get data (start.toNat + i.toNat)) : Int32) &&& ⟨127⟩) := by
        apply UInt64.toNat_inj.mp
        rw [and_127, shift_7_mul _ _ (by omega), b2]
        exact (payload_eq _).symm
      simp only [prop_varint_bytes_mean_what_the_guide_says, h, hbyte]
      have c3 : ((CStyle.CCast.cast (CArray.get data (start.toNat + i.toNat)) : Int32) &&& ⟨128⟩ !=
          ⟨0⟩) = decide (128 ≤ (CArray.get data (start.toNat + i.toNat)).toNat) := continues_eq _
      rw [c1, c2, c3]
      simp [hle]
    · have hle : e - start ≤ i := by
        rw [UInt64.le_iff_toNat_le]
        omega
      simp [prop_varint_bytes_mean_what_the_guide_says, h, hle]

#property prop_varint_has_no_other_bits by
  intro S _ data n start value
  rcases varint_decode_ok data n start value with h | ⟨e, v, h, hv⟩
  · simp [prop_varint_has_no_other_bits, h]
  · obtain ⟨a1, -, a3, -, a5, -⟩ := varint_at_spec _ _ _ _ hv
    have hes : (e - start).toNat = e.toNat - start.toNat :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
    by_cases h10 : e - start = 10
    · simp [prop_varint_has_no_other_bits, h, h10]
    · have h10' : (e - start).toNat ≠ 10 := fun h => h10 (UInt64.toNat_inj.mp h)
      have : v >>> (7 * (e - start)) = 0 := by
        apply UInt64.toNat_inj.mp
        rw [shift_7_mul _ _ (by omega), hes]
        exact Nat.div_eq_of_lt a5
      simp [prop_varint_has_no_other_bits, h, this]

#property prop_varint_decoding_stays_in_the_data by
  intro S _ data n start value
  rcases varint_decode_ok data n start value with h | ⟨e, v, h, hv⟩
  · simp [prop_varint_decoding_stays_in_the_data, h]
  · obtain ⟨a1, a2, a3, -, -, -⟩ := varint_at_spec _ _ _ _ hv
    have hes : (e - start).toNat = e.toNat - start.toNat :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
    have h1 : start < e := UInt64.lt_iff_toNat_lt.mpr a1
    have h2 : e ≤ n := UInt64.le_iff_toNat_le.mpr a2
    have h3 : e - start ≤ 10 := by
      rw [UInt64.le_iff_toNat_le, hes]
      simp
      omega
    simp [prop_varint_decoding_stays_in_the_data, h, h1, h2, h3]

#property prop_varints_are_accepted by
  intro S _ data n start value i
  by_cases hs : start < n
  · by_cases hi : i < n - start
    · by_cases h10 : i < 10
      · have hs' := UInt64.lt_iff_toNat_lt.mp hs
        have hi' := UInt64.lt_iff_toNat_lt.mp hi
        have h10' : i.toNat < 10 := UInt64.lt_iff_toNat_lt.mp h10
        rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt hs)] at hi'
        have hn := UInt64.toNat_lt n
        have hsi : CStyle.CIndex.toNat (start + i) = start.toNat + i.toNat := by
          show (start + i).toNat = _
          rw [UInt64.toNat_add]
          omega
        simp only [prop_varints_are_accepted, varint_decode_eq, hsi]
        have hacc := varint_at_accepts (byte := CArray.get data) (n := n.toNat) 10 start.toNat
          i.toNat h10' (by omega)
        generalize varint_at (CArray.get data) n.toNat 10 start.toNat = r at hacc ⊢
        generalize CArray.get data (start.toNat + i.toNat) = b at hacc ⊢
        by_cases hb : b < 128
        · by_cases h9 : i = 9 ∧ 1 < b
          · simp [h9]
          · have h9' : i.toNat + 1 = 10 → b.toNat ≤ 1 := fun h => by
              have : i = 9 := UInt64.toNat_inj.mp (by simp; omega)
              have := fun h' => h9 ⟨this, h'⟩
              rw [UInt8.lt_iff_toNat_lt] at this
              exact Nat.le_of_not_lt this
            obtain ⟨x, rfl⟩ := Option.isSome_iff_exists.mp
              (hacc (UInt8.lt_iff_toNat_lt.mp hb) h9')
            simp [varint_result]
        · simp [UInt8.not_lt.mp hb]
      · simp [prop_varints_are_accepted, UInt64.not_lt.mp h10]
    · simp [prop_varints_are_accepted, UInt64.not_lt.mp hi]
  · simp [prop_varints_are_accepted, UInt64.not_lt.mp hs]

#property prop_varints_round_trip by
  intro value n start j b
  have hs := varint_size_eq value
  have hN := UInt64.toNat_lt n
  by_cases h1 : n < start
  · simp [prop_varints_round_trip, h1]
  by_cases h2 : n - start < varint_size value
  · simp [prop_varints_round_trip, h2]
  have h1' := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp h1)
  have h2' := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp h2)
  rw [UInt64.toNat_sub_of_le _ _ (UInt64.not_lt.mp h1)] at h2'
  -- Whatever the buffer holds, `value` is written, read back, and nothing else changes.
  have key : ∀ out : ByteArray, out.size = n.toNat →
      (varint_encode out start value).2.2 = start + varint_size value ∧
      varint_decode (varint_encode out start value).2.1 n start 0 =
        (true, start + varint_size value, value) ∧
      ∀ j : Nat, j < n.toNat → (j < start.toNat ∨ start.toNat + (varint_size value).toNat ≤ j) →
        CArray.get (varint_encode out start value).2.1 j = CArray.get out j := by
    intro out ho
    obtain ⟨hp, hw⟩ := varint_encode_spec out start value (by omega) (by omega)
    have he : (varint_encode out start value).2.2 = start + varint_size value := by
      apply UInt64.toNat_inj.mp
      rw [hp, UInt64.toNat_add]
      omega
    refine ⟨he, ?_, fun j hj hout => hw.2.2 j (by omega) (by omega)⟩
    rw [varint_decode_written (n := n) 0 hw (by omega), ← hp, UInt64.ofNat_toNat, he]
  have hz : (CHeapArray.zeros (CStyle.CIndex.toNat n) : ByteArray).size = n.toNat :=
    bytes_size_zeros _
  have hc (x : UInt64) : CStyle.CIndex.toNat x = x.toNat := rfl
  simp only [prop_varints_round_trip]
  by_cases hout : (decide (j < start) || decide (j - start ≥ varint_size value) && decide (j < n)) =
      true
  · obtain ⟨k1, k2, k3⟩ := key (CArray.modify (CHeapArray.zeros (CStyle.CIndex.toNat n))
      (CStyle.CIndex.toNat j) fun _ => b) (by rw [bytes_size_modify, hz])
    have hj : j.toNat < n.toNat ∧
        (j.toNat < start.toNat ∨ start.toNat + (varint_size value).toNat ≤ j.toNat) := by
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ge_iff_le,
        UInt64.lt_iff_toNat_lt, UInt64.le_iff_toNat_le] at hout
      by_cases hjs : j.toNat < start.toNat
      · omega
      · rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))] at hout
        omega
    have k4 := k3 j.toNat hj.1 hj.2
    rw [bytes_get_modify _ _ _ _ (by rw [hz]; exact hj.1),
      if_pos (show CStyle.CIndex.toNat j = j.toNat from rfl)] at k4
    have k4 : CArray.get (varint_encode (CArray.modify (CHeapArray.zeros (CStyle.CIndex.toNat n) :
      ByteArray) (CStyle.CIndex.toNat j) fun _ => b) start value).2.1 (CStyle.CIndex.toNat j) = b := k4
    simp only [hc] at k1 k2 k4 ⊢
    simp [h1, h2, hout, k1, k2, k4]
  · obtain ⟨k1, k2, -⟩ := key (CHeapArray.zeros (CStyle.CIndex.toNat n)) hz
    simp only [hc] at k1 k2 ⊢
    simp [h1, h2, hout, k1, k2]

#property prop_varints_are_short by
  intro value
  have hlen := varint_bytes_length_u64 value
  have hs := varint_size_eq value
  by_cases h1 : varint_size value = 1
  · simp [prop_varints_are_short, h1]
  · have h1' : (varint_size value).toNat ≠ 1 := fun h => h1 (UInt64.toNat_inj.mp h)
    have hsub : (varint_size value - 1).toNat = (varint_bytes value.toNat).length - 1 := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [hs]; exact hlen.1)), hs]
      rfl
    have h2 : value >>> (7 * (varint_size value - 1)) ≠ 0 := fun h => by
      have h := congrArg UInt64.toNat h
      rw [shift_7_mul _ _ (by omega), hsub] at h
      exact (varint_bytes_short value.toNat).elim (by omega) fun h' => h' h
    simp [prop_varints_are_short, h1, h2]

#property prop_fields_start_with_a_tag by
  intro S _ data n start before
  rcases varint_decode_ok data n start 0 with h | ⟨p, t, h, hv⟩
  · simp [prop_fields_start_with_a_tag, field_decode, h]
  · by_cases h0 : t >>> 3 = 0
    · simp [prop_fields_start_with_a_tag, field_decode, h, h0]
    by_cases h1 : FIELD_NUMBER_MAX < t >>> 3
    · simp [prop_fields_start_with_a_tag, field_decode, h, h0, h1]
    have r1 : (1 : UInt64) ≤ t >>> 3 := UInt64.le_iff_toNat_le.mpr (Nat.pos_of_ne_zero fun h =>
      h0 (UInt64.toNat_inj.mp h))
    have r2 : t >>> 3 ≤ (536870911 : UInt64) := UInt64.not_lt.mp h1
    rcases varint_decode_ok data n p 0 with h' | ⟨q, v, h', hv'⟩
    · rcases tag_type t with hw | hw | hw | hw | hw | hw | hw | hw <;>
        by_cases h8 : n - p < 8 <;> by_cases h4 : n - p < 4 <;>
        simp [prop_fields_start_with_a_tag, field_decode, h, h0, h1, h', hw, wire_types,
          field_default, h8, h4, r1, r2]
    · have e2 := payload_fits hv hv'
      rcases tag_type t with hw | hw | hw | hw | hw | hw | hw | hw <;>
        by_cases h8 : n - p < 8 <;> by_cases h4 : n - p < 4 <;> by_cases h2 : n - q < v <;>
        by_cases h3 : FIELD_SIZE_MAX < v <;>
        simp [prop_fields_start_with_a_tag, field_decode, h, h0, h1, h', hw, wire_types,
          field_default, h8, h4, h2, h3, e2, r1, r2]

#property prop_fields_have_the_payload_of_their_type by
  intro S _ data n start
  rcases varint_decode_ok data n start 0 with h | ⟨p, t, h, hv⟩
  · simp [prop_fields_have_the_payload_of_their_type, field_decode, h]
  · have hp := UInt64.not_lt.mpr (le_of_varint hv)
    by_cases h0 : t >>> 3 = 0
    · simp [prop_fields_have_the_payload_of_their_type, field_decode, h, h0]
    by_cases h1 : FIELD_NUMBER_MAX < t >>> 3
    · simp [prop_fields_have_the_payload_of_their_type, field_decode, h, h0, h1]
    rcases varint_decode_ok data n p 0 with h' | ⟨q, v, h', hv'⟩
    · rcases tag_type t with hw | hw | hw | hw | hw | hw | hw | hw <;>
        by_cases h8 : n - p < 8 <;> by_cases h4 : n - p < 4 <;>
        simp [prop_fields_have_the_payload_of_their_type, field_decode, h, h0, h1, h', hw,
          wire_types, field_default, h8, h4, hp]
    · have hq := UInt64.not_lt.mpr (le_of_varint hv')
      have e1 : p + (q - p) = q := by rw [UInt64.add_comm]; exact UInt64.sub_add_cancel q p
      have e2 := payload_fits hv hv'
      rcases tag_type t with hw | hw | hw | hw | hw | hw | hw | hw <;>
        by_cases h8 : n - p < 8 <;> by_cases h4 : n - p < 4 <;> by_cases h2 : n - q < v <;>
        by_cases h3 : FIELD_SIZE_MAX < v <;>
        simp [prop_fields_have_the_payload_of_their_type, field_decode, h, h0, h1, h', hw,
          wire_types, field_default, h8, h4, h2, h3, hp, hq, e1, e2]

#property prop_fields_are_accepted by
  intro S _ data n start field
  rcases varint_decode_ok data n start 0 with h | ⟨p, t, h, hv⟩
  · simp [prop_fields_are_accepted, h]
  · have hm : FIELD_NUMBER_MAX = 536870911 := rfl
    have hz : FIELD_SIZE_MAX = 2147483647 := rfl
    by_cases h0 : t >>> 3 = 0
    · simp [prop_fields_are_accepted, h, h0]
    by_cases h1 : (536870911 : UInt64) < t >>> 3
    · simp [prop_fields_are_accepted, h, h1]
    rcases varint_decode_ok data n p 0 with h' | ⟨q, v, h', hv'⟩
    · rcases tag_type t with hw | hw | hw | hw | hw | hw | hw | hw <;>
        by_cases h8 : n - p < 8 <;> by_cases h4 : n - p < 4 <;>
        simp [prop_fields_are_accepted, field_decode, h, h0, h1, h', hw, wire_types,
          h8, h4, hm]
    · have e2 := payload_fits hv hv'
      rcases tag_type t with hw | hw | hw | hw | hw | hw | hw | hw <;>
        by_cases h8 : n - p < 8 <;> by_cases h4 : n - p < 4 <;> by_cases h2 : n - q < v <;>
        by_cases h3 : (2147483647 : UInt64) < v <;>
        simp [prop_fields_are_accepted, field_decode, h, h0, h1, h', hw, wire_types,
          field_default, h8, h4, h2, h3, e2, hm, hz]

#witness witness_varint_150

#witness witness_two_fields
