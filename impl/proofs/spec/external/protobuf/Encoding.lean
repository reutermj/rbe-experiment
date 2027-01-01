module

public import CStyle
public import spec.external.protobuf.Encoding
public import spec.model.wire.Protobuf.Coder
import impl.proofs.spec.model.wire.Protobuf
import impl.proofs.spec.model.wire.Protobuf.Coder

/-! Proves the properties of `spec.external.protobuf.Encoding`. The build checks these proofs: review the properties. -/

open CStyle.Ext.Api

public section

#property prop_varint_bytes_mean_what_the_guide_says of our_coder by
  intro coder S _ data n start value i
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
      have c2 : ∀ bits : UInt64, bits = 127 ∨ bits = 1 → (v >>> (7 * i)) &&& bits =
          (CStyle.CCast.cast (CArray.get data (start.toNat + i.toNat)) : UInt64) &&& bits := by
        have hb : (CStyle.CCast.cast (CArray.get data (start.toNat + i.toNat)) : UInt64).toNat =
            (CArray.get data (start.toNat + i.toNat)).toNat := rfl
        rintro _ (rfl | rfl) <;> apply UInt64.toNat_inj.mp
        · rw [and_127, and_127, shift_7_mul _ _ (by omega), hb]
          exact b2
        · have and_1 (x : UInt64) : (x &&& 1).toNat = x.toNat % 2 := by
            rw [UInt64.toNat_and]
            exact Nat.and_two_pow_sub_one_eq_mod x.toNat 1
          rw [and_1, and_1, shift_7_mul _ _ (by omega), hb]
          omega
      simp only [prop_varint_bytes_mean_what_the_guide_says, our_coder.provides.wire_coder.varint_decode, our_varint_decode, h, hbyte]
      have c3 : ((CStyle.CCast.cast (CArray.get data (start.toNat + i.toNat)) : Int32) &&& ⟨128⟩ !=
          ⟨0⟩) = decide (128 ≤ (CArray.get data (start.toNat + i.toNat)).toNat) := continues_eq _
      rw [c1, c2 _ (by split <;> simp), c3]
      simp [hle]
    · have hle : e - start ≤ i := by
        rw [UInt64.le_iff_toNat_le]
        omega
      simp [prop_varint_bytes_mean_what_the_guide_says, h, hle]

#property prop_varint_has_no_other_bits of our_coder by
  intro coder S _ data n start value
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

#property prop_varint_decoding_stays_in_the_data of our_coder by
  intro coder S _ data n start value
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

#property prop_varints_are_accepted of our_coder by
  intro coder S _ data n start value i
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
        simp only [prop_varints_are_accepted, our_coder.provides.wire_coder.varint_decode, our_varint_decode, varint_decode_eq, hsi]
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

private theorem buffer_size_bytes (out : ByteArray) (h : out.size < 2 ^ 64) :
    (Buffer.size out).toNat = out.size := by
  have hs : CArray.size out = out.size := rfl
  simp only [Buffer.size, hs, h, ite_true]
  exact UInt64.toNat_ofNat_of_lt' h

/-- What `Varint.has_room` means. -/
private theorem fits_room {out : ByteArray} {pos value : UInt64} (h : Varint.has_room our_coder.mk out pos value = true) :
    out.size < 2 ^ 64 ∧ pos.toNat + (varint_bytes value.toNat).length ≤ out.size := by
  have hs := varint_size_eq value
  have hl := (varint_bytes_length_u64 value).1
  have h1 : pos ≤ Buffer.size out := by
    by_cases h1 : pos ≤ Buffer.size out
    · exact h1
    · simp [Varint.has_room, h1] at h
  simp [Varint.has_room, h1] at h
  have h2 := UInt64.le_iff_toNat_le.mp h
  rw [UInt64.toNat_sub_of_le _ _ h1] at h2
  have h1 := UInt64.le_iff_toNat_le.mp h1
  by_cases hb : out.size < 2 ^ 64
  · rw [buffer_size_bytes out hb] at h1 h2
    omega
  · have hz : (Buffer.size out).toNat = 0 := by
      have hs : CArray.size out = out.size := rfl
      simp only [Buffer.size, hs, hb, ite_false]
      rfl
    omega

/-- What `Protobuf.varint_encode` does where there is room, in the terms of the properties. -/
private theorem encode_fits (out : ByteArray) (pos value : UInt64) (h : Varint.has_room our_coder.mk out pos value = true) :
    (Protobuf.varint_encode out pos value).2.2 = pos + Protobuf.varint_size value ∧
    Buffer.size (Protobuf.varint_encode out pos value).2.1 = Buffer.size out ∧
    Protobuf.varint_decode (Protobuf.varint_encode out pos value).2.1 (Buffer.size out) pos 0 =
      (true, pos + Protobuf.varint_size value, value) ∧
    ∀ j : UInt64, j < Buffer.size out → (j < pos ∨ Protobuf.varint_size value ≤ j - pos) →
      CArray.get (Protobuf.varint_encode out pos value).2.1 j.toNat = CArray.get out j.toNat := by
  obtain ⟨hn, hr⟩ := fits_room h
  have hs := varint_size_eq value
  have hb := buffer_size_bytes out hn
  obtain ⟨hp, hw⟩ := varint_encode_spec out pos value hr hn
  have he : (Protobuf.varint_encode out pos value).2.2 = pos + Protobuf.varint_size value := by
    apply UInt64.toNat_inj.mp
    rw [hp, UInt64.toNat_add]
    omega
  refine ⟨he, ?_, ?_, fun j hj hout => hw.2.2 j.toNat ?_ ?_⟩
  · apply UInt64.toNat_inj.mp
    rw [buffer_size_bytes _ (by rw [hw.1]; exact hn), hw.1, hb]
  · rw [varint_decode_written (n := Buffer.size out) 0 hw (by omega), ← hp, UInt64.ofNat_toNat, he]
  · have := UInt64.lt_iff_toNat_lt.mp hj
    omega
  · by_cases hjp : j < pos
    · exact .inl (UInt64.lt_iff_toNat_lt.mp hjp)
    · have hout := UInt64.le_iff_toNat_le.mp (hout.resolve_left hjp)
      have hjp := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hjp)
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hjp)] at hout
      omega

#property prop_varints_round_trip of our_coder by
  intro coder out value start
  by_cases h : Varint.has_room our_coder.mk out.data start value = true
  · obtain ⟨k1, k2, k3, -⟩ := encode_fits out.data start value h
    have hm (f f') : ((out.modify_data f).modify_data f').data = f' (f out.data) := rfl
    have hm' (f) : (out.modify_data f).data = f out.data := rfl
    simp [prop_varints_round_trip, hm, hm', h, k1, k2, k3]
  · simp [prop_varints_round_trip, h]

#property prop_varint_encode_changes_no_other_byte of our_coder by
  intro coder out value start j
  by_cases h : Varint.has_room our_coder.mk out.data start value = true
  · obtain ⟨-, k2, -, k4⟩ := encode_fits out.data start value h
    have hm (f f') : ((out.modify_data f).modify_data f').data = f' (f out.data) := rfl
    have hm' (f) : (out.modify_data f).data = f out.data := rfl
    have hc (x : UInt64) : CStyle.CIndex.toNat x = x.toNat := rfl
    have k4 := k4 j
    rw [← UInt64.not_le, ← UInt64.not_le, ← UInt64.not_lt] at k4
    simp only [prop_varint_encode_changes_no_other_byte, our_coder.provides.wire_coder.varint_encode, our_varint_encode,
        our_coder.provides.wire_coder.varint_size, our_varint_size, hm, hm', hc, k2]
    by_cases c1 : Buffer.size out.data ≤ j <;> by_cases c2 : start ≤ j <;> by_cases c3 : j - start < Protobuf.varint_size value <;>
      simp [c1, c2, c3] at k4 <;> simp [h, c1, c2, c3, k4] <;> exact k4 (UInt64.not_lt.mp c3)
  · simp [prop_varint_encode_changes_no_other_byte, h]

#property prop_varint_size_is_the_least of our_coder by
  intro coder value
  have hlen := varint_bytes_length_u64 value
  have hs := varint_size_eq value
  have h1 : ¬Protobuf.varint_size value < 1 := by
    rw [UInt64.lt_iff_toNat_lt, hs]
    show ¬_ < 1
    omega
  have h2 : ¬10 < Protobuf.varint_size value := by
    rw [UInt64.lt_iff_toNat_lt, hs]
    show ¬10 < _
    omega
  have h3 : Protobuf.varint_size value < 10 → value >>> (7 * Protobuf.varint_size value) = 0 := fun h => by
    have h := UInt64.lt_iff_toNat_lt.mp h
    apply UInt64.toNat_inj.mp
    rw [shift_7_mul _ _ h, hs]
    exact Nat.div_eq_of_lt (varint_bytes_enough _)
  have h4 : Protobuf.varint_size value ≠ 1 → value >>> (7 * (Protobuf.varint_size value - 1)) ≠ 0 := fun h1' h => by
    have h1' : (Protobuf.varint_size value).toNat ≠ 1 := fun h => h1' (UInt64.toNat_inj.mp h)
    have hsub : (Protobuf.varint_size value - 1).toNat = (varint_bytes value.toNat).length - 1 := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [hs]; exact hlen.1)), hs]
      rfl
    have h := congrArg UInt64.toNat h
    rw [shift_7_mul _ _ (by omega), hsub] at h
    exact (varint_bytes_short value.toNat).elim (by omega) fun h' => h' h
  by_cases c1 : Protobuf.varint_size value < 10 <;> by_cases c2 : Protobuf.varint_size value = 1
  · simp [prop_varint_size_is_the_least, c2] at h3 ⊢
    simp [h3]
  · simp [prop_varint_size_is_the_least, h1, h2, c1, c2, h3 c1, h4 c2]
  · simp [c2] at c1
  · simp [prop_varint_size_is_the_least, h1, h2, c1, c2, h4 c2]

#property prop_fields_start_with_a_tag of our_coder by
  intro coder S _ data n start before
  rcases varint_decode_ok data n start 0 with h | ⟨p, t, h, hv⟩
  · simp [prop_fields_start_with_a_tag, Protobuf.field_decode, h]
  · by_cases h0 : t >>> 3 = 0
    · simp [prop_fields_start_with_a_tag, Protobuf.field_decode, h, h0]
    by_cases h1 : FIELD_NUMBER_MAX < t >>> 3
    · simp [prop_fields_start_with_a_tag, Protobuf.field_decode, h, h1]
    have h1' : ¬(536870911 : UInt64) < t >>> 3 := h1
    have r1 : (1 : UInt64) ≤ t >>> 3 := UInt64.le_iff_toNat_le.mpr (Nat.pos_of_ne_zero fun h =>
      h0 (UInt64.toNat_inj.mp h))
    have r2 : t >>> 3 ≤ (536870911 : UInt64) := UInt64.not_lt.mp h1
    rcases varint_decode_ok data n p 0 with h' | ⟨q, v, h', hv'⟩
    · rcases tag_type t with hw | hw | hw | hw | hw | hw | hw | hw <;>
        by_cases h8 : n - p < 8 <;> by_cases h4 : n - p < 4 <;>
        simp [prop_fields_start_with_a_tag, Protobuf.field_decode, h, h0, h1, h1', h', hw, wire_types,
          field_default, h8, h4, r1, r2]
    · have e2 := payload_fits hv hv'
      rcases tag_type t with hw | hw | hw | hw | hw | hw | hw | hw <;>
        by_cases h8 : n - p < 8 <;> by_cases h4 : n - p < 4 <;> by_cases h2 : n - q < v <;>
        by_cases h3 : FIELD_SIZE_MAX < v <;>
        simp [prop_fields_start_with_a_tag, Protobuf.field_decode, h, h0, h1, h1', h', hw, wire_types,
          field_default, h8, h4, h2, h3, e2, r1, r2]

#property prop_fields_have_the_payload_of_their_type of our_coder by
  intro coder S _ data n start field
  rcases varint_decode_ok data n start 0 with h | ⟨p, t, h, hv⟩
  · simp [prop_fields_have_the_payload_of_their_type, Protobuf.field_decode, h]
  · have hp := UInt64.not_lt.mpr (le_of_varint hv)
    by_cases h0 : t >>> 3 = 0
    · simp [prop_fields_have_the_payload_of_their_type, Protobuf.field_decode, h, h0]
    by_cases h1 : FIELD_NUMBER_MAX < t >>> 3
    · simp [prop_fields_have_the_payload_of_their_type, Protobuf.field_decode, h, h1]
    have hz : FIELD_SIZE_MAX = 2147483647 := rfl
    rcases varint_decode_ok data n p 0 with h' | ⟨q, v, h', hv'⟩
    · rcases tag_type t with hw | hw | hw | hw | hw | hw | hw | hw <;>
        by_cases h8 : n - p < 8 <;> by_cases h4 : n - p < 4 <;>
        simp [prop_fields_have_the_payload_of_their_type, Protobuf.field_decode, h, h0, h1, h', hw,
          wire_types, field_default, h8, h4, hp]
    · have hq := UInt64.not_lt.mpr (le_of_varint hv')
      have e1 : p + (q - p) = q := by rw [UInt64.add_comm]; exact UInt64.sub_add_cancel q p
      have e2 := payload_fits hv hv'
      rcases tag_type t with hw | hw | hw | hw | hw | hw | hw | hw <;>
        by_cases h8 : n - p < 8 <;> by_cases h4 : n - p < 4 <;> by_cases h2 : n - q < v <;>
        by_cases h3 : (2147483647 : UInt64) < v <;>
        simp [prop_fields_have_the_payload_of_their_type, Protobuf.field_decode, h, h0, h1, h', hw,
          wire_types, field_default, h8, h4, h2, h3, hz, hp, hq, e1, e2] <;>
        exact UInt64.not_lt.mp h3

#property prop_field_decoding_stays_in_the_data of our_coder by
  intro coder S _ data n start field
  rcases varint_decode_ok data n start 0 with h | ⟨p, t, h, hv⟩
  · simp [prop_field_decoding_stays_in_the_data, Protobuf.field_decode, h]
  · have hp := UInt64.not_lt.mpr (le_of_varint hv)
    by_cases h0 : t >>> 3 = 0
    · simp [prop_field_decoding_stays_in_the_data, Protobuf.field_decode, h, h0]
    by_cases h1 : FIELD_NUMBER_MAX < t >>> 3
    · simp [prop_field_decoding_stays_in_the_data, Protobuf.field_decode, h, h1]
    have hz : FIELD_SIZE_MAX = 2147483647 := rfl
    rcases varint_decode_ok data n p 0 with h' | ⟨q, v, h', hv'⟩
    · rcases tag_type t with hw | hw | hw | hw | hw | hw | hw | hw <;>
        by_cases h8 : n - p < 8 <;> by_cases h4 : n - p < 4 <;>
        simp [prop_field_decoding_stays_in_the_data, Protobuf.field_decode, h, h0, h1, h', hw,
          wire_types, field_default, h8, h4, hp] <;>
        simp only [← UInt64.not_lt, hp, h8, h4, not_false_eq_true, and_self]
    · have hq := UInt64.not_lt.mpr (le_of_varint hv')
      have e1 : p + (q - p) = q := by rw [UInt64.add_comm]; exact UInt64.sub_add_cancel q p
      have e2 := payload_fits hv hv'
      rcases tag_type t with hw | hw | hw | hw | hw | hw | hw | hw <;>
        by_cases h8 : n - p < 8 <;> by_cases h4 : n - p < 4 <;> by_cases h2 : n - q < v <;>
        by_cases h3 : (2147483647 : UInt64) < v <;>
        simp [prop_field_decoding_stays_in_the_data, Protobuf.field_decode, h, h0, h1, h', hw,
          wire_types, field_default, h8, h4, h2, h3, hz, hp, hq, e1, e2] <;>
        simp only [← UInt64.not_lt, hp, hq, e2, h8, h4, h2, not_false_eq_true, and_self]

/-- `Protobuf.field_decode` accepts every field whose length is not too large, however many bytes its tag and its length take. -/
theorem field_decode_accepts {S : Type} [CArray S uint8_t] (data : S) (n start width longest : uint64_t) (field : pb_field)
    (hl : longest ≤ 2147483647) (h : Field.is_there our_coder.mk data n start width longest = true) :
    (Protobuf.field_decode data n start field).1 = true := by
  rcases varint_decode_ok data n start 0 with h1 | ⟨p, t, h1, hv⟩
  · simp [Field.is_there, h1] at h
  have hm : FIELD_NUMBER_MAX = 536870911 := rfl
  have hz : FIELD_SIZE_MAX = 2147483647 := rfl
  by_cases hw : width < p - start
  · simp [Field.is_there, h1, hw] at h
  by_cases h0 : t >>> 3 = 0
  · simp [Field.is_there, h1, h0] at h
  by_cases h2 : (536870911 : UInt64) < t >>> 3
  · simp [Field.is_there, h1, h2] at h
  have g8 : 8 ≤ n - p ↔ ¬n - p < 8 := UInt64.not_lt.symm
  have g4 : 4 ≤ n - p ↔ ¬n - p < 4 := UInt64.not_lt.symm
  rcases varint_decode_ok data n p 0 with h' | ⟨q, v, h', hv'⟩
  · rcases tag_type t with ht | ht | ht | ht | ht | ht | ht | ht <;>
      by_cases h8 : n - p < 8 <;> by_cases h4 : n - p < 4 <;>
      simp [Field.is_there, h1, hw, h0, h2, h', ht, g8, g4, h8, h4] at h <;>
      simp [Protobuf.field_decode, h1, h0, h2, h', ht, wire_types, h8, h4, hm]
  · have e2 := payload_fits hv hv'
    have g3 : v ≤ n - q ↔ ¬n - q < v := UInt64.not_lt.symm
    have h6 : v ≤ longest → ¬(2147483647 : UInt64) < v := fun h => UInt64.not_lt.mpr (UInt64.le_trans h hl)
    rcases tag_type t with ht | ht | ht | ht | ht | ht | ht | ht <;>
      by_cases h8 : n - p < 8 <;> by_cases h4 : n - p < 4 <;> by_cases h3 : n - q < v <;> by_cases h5 : v ≤ longest <;>
      simp [Field.is_there, h1, hw, h0, h2, h', ht, g8, g4, g3, h8, h4, h3, h5] at h <;>
      simp [Protobuf.field_decode, h1, h0, h2, h', ht, wire_types, field_default, h8, h4, h3, h5, h6, e2, hm, hz]

#property prop_fields_are_accepted of our_coder by
  intro coder S _ data n start field
  by_cases h : Field.is_there our_coder.mk data n start 5 2147483631 = true
  · simp [prop_fields_are_accepted, field_decode_accepts _ _ _ _ _ _ (by decide) h]
  · simp [prop_fields_are_accepted, h]

#property prop_150_is_encoded_as_in_the_guide of our_coder by
  intro coder
  simp only [prop_150_is_encoded_as_in_the_guide, our_coder.provides.wire_coder.varint_encode, our_varint_encode]
  c_eval

#property prop_the_fields_of_the_guide_are_read of our_coder by
  intro coder
  simp only [prop_the_fields_of_the_guide_are_read, our_coder.provides.wire_coder.field_decode, our_field_decode]
  c_eval
