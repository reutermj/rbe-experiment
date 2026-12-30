module

public import CStyle
public import protobuf.Encoding
import model.wire.Protobuf.Proofs

/-! Proves the properties of `protobuf.Encoding`. The build checks these proofs: review the
properties. -/

open CStyle.Ext.Api

public section

#property prop_varint_bytes_mean_what_the_guide_says by
  intro S _ data n start i
  rcases varint_decode_ok data n start 0 with h | ⟨e, v, h, hv⟩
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
  intro S _ data n start
  rcases varint_decode_ok data n start 0 with h | ⟨e, v, h, hv⟩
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
  intro S _ data n start
  rcases varint_decode_ok data n start 0 with h | ⟨e, v, h, hv⟩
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
  intro S _ data n start i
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
  intro value
  have hs := varint_size_eq value
  have hlen := varint_bytes_length_u64 value
  have hz : (CHeapArray.zeros (varint_size value).toNat : ByteArray).size =
    (varint_size value).toNat := bytes_size_zeros _
  obtain ⟨hp, hw⟩ := varint_encode_spec (CHeapArray.zeros (varint_size value).toNat) 0 value
    (by rw [hz, hs]; simp) (by rw [hz]; omega)
  have hd := varint_decode_written (n := varint_size value) 0 hw (by rw [hs]; simp)
  have hp' : (varint_encode (CHeapArray.zeros (varint_size value).toNat : ByteArray) 0 value).2.2 =
      varint_size value := UInt64.toNat_inj.mp (by rw [hp, hs]; simp)
  have hd' : UInt64.ofNat ((0 : UInt64).toNat + (varint_bytes value.toNat).length) =
    varint_size value := by rw [← hs]; simp
  rw [hd'] at hd
  show (_ : Bool) = true
  simp only [prop_varints_round_trip]
  have hc : CStyle.CIndex.toNat (varint_size value) = (varint_size value).toNat := rfl
  rw [hc]
  simp [hd, hp']

#property prop_fields_mean_what_the_guide_says by
  intro S _ data n start
  rcases varint_decode_ok data n start 0 with h | ⟨p, t, h, hv⟩
  · simp [prop_fields_mean_what_the_guide_says, field_decode, h]
  · have hp := UInt64.not_lt.mpr (le_of_varint hv)
    have t1 := (tag_parts t).1
    by_cases h0 : t >>> 3 = 0
    · simp [prop_fields_mean_what_the_guide_says, field_decode, h, h0]
    by_cases h1 : FIELD_NUMBER_MAX < t >>> 3
    · simp [prop_fields_mean_what_the_guide_says, field_decode, h, h0, h1]
    rcases varint_decode_ok data n p 0 with h' | ⟨q, v, h', hv'⟩
    · rcases tag_type t with hw | hw | hw | hw | hw | hw | hw | hw <;> rw [hw] at t1 <;>
        by_cases h8 : n - p < 8 <;> by_cases h4 : n - p < 4 <;>
        simp [prop_fields_mean_what_the_guide_says, field_decode, h, h0, h1, h', hw, t1, wire_types,
          field_default, h8, h4, hp]
    · have hq := UInt64.not_lt.mpr (le_of_varint hv')
      have hpq : p ≤ q := UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt (varint_at_spec _ _ _ _ hv').1)
      have e1 : p + (q - p) = q := by rw [UInt64.add_comm]; exact UInt64.sub_add_cancel q p
      have e2 : ¬n - p < q - p := by
        rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le _ _ hpq,
          UInt64.toNat_sub_of_le _ _ (UInt64.not_lt.mp hp)]
        have := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hq)
        omega
      rcases tag_type t with hw | hw | hw | hw | hw | hw | hw | hw <;> rw [hw] at t1 <;>
        by_cases h8 : n - p < 8 <;> by_cases h4 : n - p < 4 <;> by_cases h2 : n - q < v <;>
        simp [prop_fields_mean_what_the_guide_says, field_decode, h, h0, h1, h', hw, t1, wire_types,
          field_default, h8, h4, h2, hp, hq, e1, e2]

#property prop_fields_are_accepted by
  intro S _ data n start
  rcases varint_decode_ok data n start 0 with h | ⟨p, t, h, hv⟩
  · simp [prop_fields_are_accepted, h]
  · by_cases h0 : t >>> 3 = 0
    · simp [prop_fields_are_accepted, h, h0]
    by_cases h1 : FIELD_NUMBER_MAX < t >>> 3
    · simp [prop_fields_are_accepted, h, h0, h1]
    rcases varint_decode_ok data n p 0 with h' | ⟨q, v, h', hv'⟩
    · rcases tag_type t with hw | hw | hw | hw | hw | hw | hw | hw <;>
        by_cases h8 : n - p < 8 <;> by_cases h4 : n - p < 4 <;>
        simp [prop_fields_are_accepted, field_decode, h, h0, h1, h', hw, wire_types,
          field_default, h8, h4]
    · have hpq : p ≤ q := UInt64.le_iff_toNat_le.mpr (Nat.le_of_lt (varint_at_spec _ _ _ _ hv').1)
      have e2 : ¬n - p < q - p := by
        have h1 := UInt64.le_iff_toNat_le.mp (le_of_varint hv')
        have h2 := UInt64.le_iff_toNat_le.mp (le_of_varint hv)
        rw [UInt64.lt_iff_toNat_lt, UInt64.toNat_sub_of_le _ _ hpq,
          UInt64.toNat_sub_of_le _ _ (le_of_varint hv)]
        omega
      rcases tag_type t with hw | hw | hw | hw | hw | hw | hw | hw <;>
        by_cases h8 : n - p < 8 <;> by_cases h4 : n - p < 4 <;> by_cases h2 : n - q < v <;>
        simp [prop_fields_are_accepted, field_decode, h, h0, h1, h', hw, wire_types,
          field_default, h8, h4, h2, e2]

#witness witness_varint_150

#witness witness_two_fields
