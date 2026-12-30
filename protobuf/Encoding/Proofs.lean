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

private theorem buffer_size_bytes (out : ByteArray) (h : out.size < 2 ^ 64) :
    (buffer_size out).toNat = out.size := by
  have hs : CArray.size out = out.size := rfl
  simp only [buffer_size, hs, h, ite_true]
  exact UInt64.toNat_ofNat_of_lt' h

/-- What `varint_fits` means. -/
private theorem fits_room {out : ByteArray} {pos value : UInt64} (h : varint_fits out pos value = true) :
    out.size < 2 ^ 64 ∧ pos.toNat + (varint_bytes value.toNat).length ≤ out.size := by
  have hs := varint_size_eq value
  have hl := (varint_bytes_length_u64 value).1
  simp [varint_fits] at h
  obtain ⟨h1, h2⟩ := h
  have h2 := UInt64.le_iff_toNat_le.mp h2
  rw [UInt64.toNat_sub_of_le _ _ h1] at h2
  have h1 := UInt64.le_iff_toNat_le.mp h1
  by_cases hb : out.size < 2 ^ 64
  · rw [buffer_size_bytes out hb] at h1 h2
    omega
  · have hz : (buffer_size out).toNat = 0 := by
      have hs : CArray.size out = out.size := rfl
      simp only [buffer_size, hs, hb, ite_false]
      rfl
    omega

/-- What `varint_encode` does where there is room, in the terms of the properties. -/
private theorem encode_fits (out : ByteArray) (pos value : UInt64) (h : varint_fits out pos value = true) :
    (varint_encode out pos value).2.2 = pos + varint_size value ∧
    buffer_size (varint_encode out pos value).2.1 = buffer_size out ∧
    varint_decode (varint_encode out pos value).2.1 (buffer_size out) pos 0 =
      (true, pos + varint_size value, value) ∧
    ∀ j : UInt64, j < buffer_size out → (j < pos ∨ varint_size value ≤ j - pos) →
      CArray.get (varint_encode out pos value).2.1 j.toNat = CArray.get out j.toNat := by
  obtain ⟨hn, hr⟩ := fits_room h
  have hs := varint_size_eq value
  have hb := buffer_size_bytes out hn
  obtain ⟨hp, hw⟩ := varint_encode_spec out pos value hr hn
  have he : (varint_encode out pos value).2.2 = pos + varint_size value := by
    apply UInt64.toNat_inj.mp
    rw [hp, UInt64.toNat_add]
    omega
  refine ⟨he, ?_, ?_, fun j hj hout => hw.2.2 j.toNat ?_ ?_⟩
  · apply UInt64.toNat_inj.mp
    rw [buffer_size_bytes _ (by rw [hw.1]; exact hn), hw.1, hb]
  · rw [varint_decode_written (n := buffer_size out) 0 hw (by omega), ← hp, UInt64.ofNat_toNat, he]
  · have := UInt64.lt_iff_toNat_lt.mp hj
    omega
  · by_cases hjp : j < pos
    · exact .inl (UInt64.lt_iff_toNat_lt.mp hjp)
    · have hout := UInt64.le_iff_toNat_le.mp (hout.resolve_left hjp)
      have hjp := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp hjp)
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr hjp)] at hout
      omega

#property prop_varints_round_trip by
  intro out value start j
  by_cases h : varint_fits out.data start value = true
  · obtain ⟨k1, k2, k3, k4⟩ := encode_fits out.data start value h
    have hm (f f') : ((out.modify_data f).modify_data f').data = f' (f out.data) := rfl
    have hc (x : UInt64) : CStyle.CIndex.toNat x = x.toNat := rfl
    have k4 := k4 j
    simp only [prop_varints_round_trip, hm, hc, k1, k2, k3]
    by_cases c1 : j < buffer_size out.data <;>
      by_cases c2 : j < start <;> by_cases c3 : varint_size value ≤ j - start <;>
      simp [c1, c2, c3] at k4 <;> simp [h, c1, c2, c3, k4]
  · simp [prop_varints_round_trip, h]

#property prop_varint_size_is_the_least by
  intro value
  have hlen := varint_bytes_length_u64 value
  have hs := varint_size_eq value
  have h1 : ¬varint_size value < 1 := by
    rw [UInt64.lt_iff_toNat_lt, hs]
    show ¬_ < 1
    omega
  have h2 : ¬10 < varint_size value := by
    rw [UInt64.lt_iff_toNat_lt, hs]
    show ¬10 < _
    omega
  have h3 : varint_size value < 10 → value >>> (7 * varint_size value) = 0 := fun h => by
    have h := UInt64.lt_iff_toNat_lt.mp h
    apply UInt64.toNat_inj.mp
    rw [shift_7_mul _ _ h, hs]
    exact Nat.div_eq_of_lt (varint_bytes_enough _)
  have h4 : varint_size value ≠ 1 → value >>> (7 * (varint_size value - 1)) ≠ 0 := fun h1' h => by
    have h1' : (varint_size value).toNat ≠ 1 := fun h => h1' (UInt64.toNat_inj.mp h)
    have hsub : (varint_size value - 1).toNat = (varint_bytes value.toNat).length - 1 := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by rw [hs]; exact hlen.1)), hs]
      rfl
    have h := congrArg UInt64.toNat h
    rw [shift_7_mul _ _ (by omega), hsub] at h
    exact (varint_bytes_short value.toNat).elim (by omega) fun h' => h' h
  by_cases c1 : varint_size value < 10 <;> by_cases c2 : varint_size value = 1
  · simp [prop_varint_size_is_the_least, c2] at h3 ⊢
    simp [h3]
  · simp [prop_varint_size_is_the_least, h1, h2, c1, c2, h3 c1, h4 c2]
  · simp [prop_varint_size_is_the_least, c2] at c1
  · simp [prop_varint_size_is_the_least, h1, h2, c1, c2, h4 c2]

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
  intro S _ data n start field
  rcases varint_decode_ok data n start 0 with h | ⟨p, t, h, hv⟩
  · simp [prop_fields_have_the_payload_of_their_type, field_decode, h]
  · have hp := UInt64.not_lt.mpr (le_of_varint hv)
    by_cases h0 : t >>> 3 = 0
    · simp [prop_fields_have_the_payload_of_their_type, field_decode, h, h0]
    by_cases h1 : FIELD_NUMBER_MAX < t >>> 3
    · simp [prop_fields_have_the_payload_of_their_type, field_decode, h, h0, h1]
    have hz : FIELD_SIZE_MAX = 2147483647 := rfl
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
        by_cases h3 : (2147483647 : UInt64) < v <;>
        simp [prop_fields_have_the_payload_of_their_type, field_decode, h, h0, h1, h', hw,
          wire_types, field_default, h8, h4, h2, h3, hz, hp, hq, e1, e2] <;>
        exact UInt64.not_lt.mp h3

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

/-! That the properties say enough: no other function satisfies them. -/

#pins varint_decode from prop_varint_bytes_mean_what_the_guide_says, prop_varint_has_no_other_bits,
    prop_varint_decoding_stays_in_the_data, prop_varints_are_accepted by
  intro g h1 h2 h3 h4 data n pos value
  suffices h : ∀ {S : Type} [CArray S UInt8] (data : S), g data n pos value = varint_decode data n pos value from
    h data
  intro S _ data
  rw [varint_decode_eq]
  have h1 := h1 data n pos value
  have h2 := h2 data n pos value
  have h3 := h3 data n pos value
  have h4 := h4 data n pos value
  rcases hr : g data n pos value with ⟨ok, e, v⟩
  cases ok with
  | false =>
    -- Refused: then no varint is there, as one would have to be accepted.
    simp [hr] at h3
    obtain ⟨rfl, rfl⟩ := h3
    cases hv : varint_at (CArray.get data) n.toNat 10 e.toNat with
    | none => rfl
    | some r =>
      obtain ⟨w, f⟩ := r
      exfalso
      obtain ⟨a1, a2, a3, a4, a5, a6⟩ := varint_at_spec _ _ _ _ hv
      have hn := UInt64.toNat_lt n
      obtain ⟨b1, b2⟩ := a6 (f - 1 - e.toNat) (by omega)
      have hi : (UInt64.ofNat (f - 1 - e.toNat)).toNat = f - 1 - e.toNat :=
        UInt64.toNat_ofNat_of_lt' (by have : UInt64.size = 18446744073709551616 := rfl; omega)
      have h4 := h4 (.ofNat (f - 1 - e.toNat))
      have c0 : CStyle.CIndex.toNat (e + .ofNat (f - 1 - e.toNat)) = e.toNat + (f - 1 - e.toNat) := by
        show (e + .ofNat (f - 1 - e.toNat)).toNat = _
        rw [UInt64.toNat_add, hi]
        omega
      have c1 : ¬n ≤ e := by rw [UInt64.le_iff_toNat_le]; omega
      have c2 : ¬n - e ≤ .ofNat (f - 1 - e.toNat) := by
        rw [UInt64.le_iff_toNat_le, hi, UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]
        omega
      have c3 : ¬10 ≤ UInt64.ofNat (f - 1 - e.toNat) := by
        rw [UInt64.le_iff_toNat_le, hi]; simp; omega
      have c4 : ¬128 ≤ CArray.get data (e.toNat + (f - 1 - e.toNat)) := by
        rw [UInt8.le_iff_toNat_le]; exact fun h => by have := b1.mp h; omega
      have c5 : UInt64.ofNat (f - 1 - e.toNat) = 9 →
          ¬1 < CArray.get data (e.toNat + (f - 1 - e.toNat)) := fun h h' => by
        have h := congrArg UInt64.toNat h
        rw [hi] at h
        have h : f - 1 - e.toNat = 9 := h
        rw [h] at b2 h' c4
        have := UInt8.lt_iff_toNat_lt.mp h'
        rw [UInt8.le_iff_toNat_le] at c4
        simp at this c4
        have : w / 128 ^ 9 < 2 := Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using a4)
        omega
      simp only [c0] at h4
      simp [c1, c2, c3, c4, hr] at h4
      rw [ite_eq_right fun h => c5 h.1 h.2] at h4
      exact absurd h4 (by decide)
  | true =>
    simp [hr] at h3
    obtain ⟨⟨l1, l2⟩, l3⟩ := h3
    have l1' := UInt64.lt_iff_toNat_lt.mp l1
    have l2' := UInt64.le_iff_toNat_le.mp l2
    have hs : (e - pos).toNat = e.toNat - pos.toNat :=
      UInt64.toNat_sub_of_le _ _ (UInt64.le_of_lt l1)
    have l3' := UInt64.le_iff_toNat_le.mp l3
    rw [hs] at l3'
    have l3' : e.toNat - pos.toNat ≤ 10 := l3'
    have hn := UInt64.toNat_lt n
    have hv := UInt64.toNat_lt v
    have hdig (i : Nat) (hi : pos.toNat + i < e.toNat) :
        (128 ≤ (CArray.get data (pos.toNat + i)).toNat ↔ pos.toNat + i + 1 < e.toNat) ∧
          v.toNat / 128 ^ i % 128 = (CArray.get data (pos.toNat + i)).toNat % 128 := by
      have hi' : (UInt64.ofNat i).toNat = i :=
        UInt64.toNat_ofNat_of_lt' (by have : UInt64.size = 18446744073709551616 := rfl; omega)
      have h1 := h1 (.ofNat i)
      have k0 : CStyle.CIndex.toNat (pos + .ofNat i) = pos.toNat + i := by
        show (pos + .ofNat i).toNat = _
        rw [UInt64.toNat_add, hi']
        omega
      have k1 : ¬e - pos ≤ .ofNat i := by rw [UInt64.le_iff_toNat_le, hi', hs]; omega
      have k2 : (pos + .ofNat i + 1).toNat = pos.toNat + i + 1 := by
        rw [UInt64.toNat_add, UInt64.toNat_add, hi']
        simp
        omega
      have k3 := continues_eq (CArray.get data (pos.toNat + i))
      have k4 := payload_eq (CArray.get data (pos.toNat + i))
      have k5 := shift_7_mul v (.ofNat i) (by omega)
      have k6 := and_127 (v >>> (7 * .ofNat i))
      rw [k5, hi'] at k6
      simp only [k0, hr] at h1
      rw [show (CStyle.CCast.cast (CArray.get data (pos.toNat + i)) &&& (⟨128⟩ : Int32) != ⟨0⟩) = _
        from k3] at h1
      by_cases hc : decide (128 ≤ (CArray.get data (pos.toNat + i)).toNat) =
          decide (pos + .ofNat i + 1 < e)
      · rw [hc] at h1
        simp [k1] at h1
        rw [decide_eq_decide, UInt64.lt_iff_toNat_lt, k2] at hc
        refine ⟨hc, ?_⟩
        rw [← k6, ← k4]
        exact congrArg UInt64.toNat h1
      · simp [k1, hc] at h1
    have hbits : v.toNat < 128 ^ (e.toNat - pos.toNat) := by
      simp [hr] at h2
      rcases h2 with h2 | h2
      · have h2 := congrArg UInt64.toNat h2
        rw [hs] at h2
        have h2 : e.toNat - pos.toNat = 10 := h2
        rw [h2]
        omega
      · by_cases h10 : e.toNat - pos.toNat = 10
        · rw [h10]; omega
        · have h2 := congrArg UInt64.toNat h2
          rw [shift_7_mul _ _ (by omega), hs] at h2
          exact (Nat.div_eq_zero_iff_lt (Nat.pow_pos (by omega))).mp h2
    rw [varint_at_unique 10 pos.toNat v.toNat e.toNat l1' l2' (by omega) hbits (fun h => ?_) hdig]
    · simp [varint_result]
    · obtain ⟨d1, d2⟩ := hdig 9 (by omega)
      rw [show e.toNat - 1 = pos.toNat + 9 by omega]
      have : v.toNat / 128 ^ 9 < 2 := Nat.div_lt_of_lt_mul (by omega)
      omega

private theorem size_le {v s s' : UInt64} (h2 : s ≤ 10) (h2' : s' ≤ 10)
    (h3 : s < 10 → v >>> (7 * s) = 0) (h4 : s' = 1 ∨ v >>> (7 * (s' - 1)) ≠ 0) (h1 : 1 ≤ s)
    (h1' : 1 ≤ s') : s' ≤ s := by
  rw [UInt64.le_iff_toNat_le] at *
  have h1 : 1 ≤ s.toNat := h1
  have h1' : 1 ≤ s'.toNat := h1'
  have h2 : s.toNat ≤ 10 := h2
  have h2' : s'.toNat ≤ 10 := h2'
  refine Decidable.byContradiction fun h => ?_
  have h3 := congrArg UInt64.toNat (h3 (UInt64.lt_iff_toNat_lt.mpr (show s.toNat < 10 by omega)))
  rw [shift_7_mul _ _ (by omega)] at h3
  have h3 := (Nat.div_eq_zero_iff_lt (Nat.pow_pos (by omega))).mp h3
  have hs : (s' - 1).toNat = s'.toNat - 1 :=
    UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr h1')
  rcases h4 with h4 | h4
  · have h4 : s'.toNat = 1 := congrArg UInt64.toNat h4
    omega
  · refine h4 (UInt64.toNat_inj.mp ?_)
    rw [shift_7_mul _ _ (by omega), hs]
    have : 128 ^ s.toNat ≤ 128 ^ (s'.toNat - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    exact Nat.div_eq_of_lt (by omega)

#pins varint_size from prop_varint_size_is_the_least by
  have key (s v : UInt64) (h : (if (decide (s < 1) || decide (s > 10)) = true then false else
      if (decide (s < 10) && v >>> (7 * s) != 0) = true then false else
        s == 1 || v >>> (7 * (s - 1)) != 0) = true) :
      1 ≤ s ∧ s ≤ 10 ∧ (s < 10 → v >>> (7 * s) = 0) ∧ (s = 1 ∨ v >>> (7 * (s - 1)) ≠ 0) := by
    split at h
    · simp at h
    · split at h
      · simp at h
      · rename_i h1 h2
        simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, UInt64.not_lt, gt_iff_lt] at h1
        refine ⟨h1.1, h1.2, fun h10 => ?_, by simpa using h⟩
        simpa [h10] using h2
  intro g h v
  obtain ⟨a1, a2, a3, a4⟩ := key _ v (h v)
  obtain ⟨b1, b2, b3, b4⟩ := key _ v (prop_varint_size_is_the_least.holds v)
  exact UInt64.le_antisymm (size_le b2 a2 b3 a4 b1 a1) (size_le a2 b2 a3 b4 a1 b1)

/-- Bytes that hold a varint are the only ones that do. -/
private theorem same_bytes {byte byte' : Nat → UInt8} {n p v e : Nat}
    (h : varint_at byte n 10 p = some (v, e)) (h' : varint_at byte' n 10 p = some (v, e)) (i : Nat)
    (hi : p + i < e) : byte (p + i) = byte' (p + i) := by
  obtain ⟨a1, a2⟩ := (varint_at_spec _ _ _ _ h).2.2.2.2.2 i hi
  obtain ⟨b1, b2⟩ := (varint_at_spec _ _ _ _ h').2.2.2.2.2 i hi
  have h1 := UInt8.toNat_lt (byte (p + i))
  have h2 := UInt8.toNat_lt (byte' (p + i))
  apply UInt8.toNat_inj.mp
  omega

#pins varint_encode when varint_fits from prop_varints_round_trip by
  intro g h out pos value hfit
  obtain ⟨k1, k2, k3, k4⟩ := encode_fits out pos value hfit
  obtain ⟨hn, hr⟩ := fits_room hfit
  have hb := buffer_size_bytes out hn
  replace h := h ⟨out⟩ value pos
  rcases hg : g out pos value with ⟨u, out', pos'⟩
  rcases hf : varint_encode out pos value with ⟨u', out'', pos''⟩
  rw [hf] at k1 k2 k3 k4
  simp only at k1 k2 k3 k4
  have hm (o : buffer) (f f') : ((o.modify_data f).modify_data f').data = f' (f o.data) := rfl
  have hc (x : UInt64) : CStyle.CIndex.toNat x = x.toNat := rfl
  simp [hfit, hg, hm, hc] at h
  have h0 := h 0
  have s1 : pos' = pos + varint_size value := Decidable.byContradiction fun c => by simp [c] at h0
  have s2 : buffer_size out' = buffer_size out :=
    Decidable.byContradiction fun c => by simp [c, s1] at h0
  simp only [s1, s2, ite_true] at h h0
  have s3 : varint_decode out' (buffer_size out) pos 0 = (true, pos + varint_size value, value) := by
    rcases hd : varint_decode out' (buffer_size out) pos 0 with ⟨o, e, v⟩
    simp only [hd] at h0
    split at h0
    · simp at h0
    · cases o <;> simp at h0
      simp [h0]
  have s4 (j : UInt64) (hj : j < buffer_size out) (hout : j < pos ∨ varint_size value ≤ j - pos) :
      CArray.get out' j.toNat = CArray.get out j.toNat := Decidable.byContradiction fun c => by
    have := h j
    simp [hj, hout, c] at this
  have hl := (varint_bytes_length_u64 value).1
  have hsize (o : ByteArray) (ho : buffer_size o = buffer_size out) : o.size = out.size := by
    by_cases c : o.size < 2 ^ 64
    · rw [← buffer_size_bytes o c, ho, hb]
    · have : (buffer_size o).toNat = 0 := by
        have hs : CArray.size o = o.size := rfl
        simp only [buffer_size, hs, c, ite_false]
        rfl
      rw [ho] at this
      omega
  -- Both hold the same bytes, inside the varint and outside.
  have hbytes : out' = out'' := by
    refine bytes_ext _ _ ((hsize _ s2).trans (hsize _ k2).symm) fun i hi => ?_
    rw [hsize _ s2] at hi
    have hi' : (UInt64.ofNat i).toNat = i := UInt64.toNat_ofNat_of_lt' (by
      have : UInt64.size = 18446744073709551616 := rfl; omega)
    have d3 := varint_decode_found s3
    have d3' := varint_decode_found k3
    by_cases hin : pos.toNat ≤ i ∧ i < (pos + varint_size value).toNat
    · have := same_bytes d3 d3' (i - pos.toNat) (by omega)
      rwa [show pos.toNat + (i - pos.toNat) = i by omega] at this
    · have hs := varint_size_eq value
      have he : (pos + varint_size value).toNat = pos.toNat + (varint_size value).toNat := by
        rw [UInt64.toNat_add]
        omega
      have hj : UInt64.ofNat i < buffer_size out := UInt64.lt_iff_toNat_lt.mpr (by omega)
      have hout : UInt64.ofNat i < pos ∨ varint_size value ≤ UInt64.ofNat i - pos := by
        by_cases c : i < pos.toNat
        · exact .inl (UInt64.lt_iff_toNat_lt.mpr (by omega))
        · refine .inr (UInt64.le_iff_toNat_le.mpr ?_)
          rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))]
          omega
      have := (s4 _ hj hout).trans (k4 _ hj hout).symm
      rwa [hi'] at this
  rw [hbytes, s1, k1]

#pins field_decode from prop_fields_start_with_a_tag, prop_fields_have_the_payload_of_their_type,
    prop_fields_are_accepted by
  intro g h1 h2 h3 data n pos field
  suffices h : ∀ {S : Type} [CArray S UInt8] (data : S), g data n pos field =
      field_decode data n pos field from h data
  intro S _ data
  replace h1 := h1 data n pos field
  replace h2 := h2 data n pos field
  replace h3 := h3 data n pos field
  have f1 := prop_fields_start_with_a_tag.holds data n pos field
  have f2 := prop_fields_have_the_payload_of_their_type.holds data n pos field
  have f3 := prop_fields_are_accepted.holds data n pos field
  rcases hg : g data n pos field with ⟨ok, e, r⟩
  rcases hf : field_decode data n pos field with ⟨ok', e', r'⟩
  have ext : ∀ a b : pb_field, a.number = b.number → a.wire_type = b.wire_type → a.start = b.start →
      a.size = b.size → a.value = b.value → a = b := by
    intro a b
    cases a
    cases b
    simp_all
  -- What the properties say of a result, whoever's it is.
  let says (ok : Bool) (e : UInt64) (r : pb_field) : Prop :=
    if ok then ∃ p t, varint_decode data n pos 0 = (true, p, t) ∧ r.number = t >>> 3 ∧
      r.wire_type = t &&& 7 ∧ (1 : UInt64) ≤ t >>> 3 ∧ t >>> 3 ≤ (536870911 : UInt64) ∧ r.start ≤ n ∧
      r.size ≤ n - r.start ∧ e = r.start + r.size ∧
      (r.wire_type = 1 ∧ r.start = p ∧ r.size = 8 ∧ r.value = 0 ∨
       r.wire_type = 5 ∧ r.start = p ∧ r.size = 4 ∧ r.value = 0 ∨
       r.wire_type = 0 ∧ r.start = p ∧ varint_decode data n p 0 = (true, e, r.value) ∨
       r.wire_type = 2 ∧ varint_decode data n p 0 = (true, r.start, r.size) ∧ r.size ≤ 2147483647 ∧
         r.value = 0)
    else e = pos ∧ r = field
  simp only [prop_fields_start_with_a_tag, prop_fields_have_the_payload_of_their_type,
    prop_fields_are_accepted] at f1 f2 f3
  -- Whatever makes a field acceptable, `r` being one shows it, and then the other is accepted too.
  have hsays : says ok e r ∧ says ok' e' r' := by
    apply And.intro
    rotate_left
    clear hg h1 h2 h3 f3 ok e r
    revert hf f1 f2
    revert ok' e' r'
    intro ok e r hg h1 h2
    all_goals
      simp only [hg] at h1 h2
      cases ok
      · simp at h1
        simp [says, h1]
        apply ext <;> simp [h1]
      · simp at h1
        rcases ht : varint_decode data n pos 0 with ⟨o, p, t⟩
        simp only [ht] at h1 h2
        cases o
        · simp at h1
        rcases hv : varint_decode data n p 0 with ⟨o', q, v⟩
        simp [hv] at h1 h2
        by_cases c1 : ¬r.number = t >>> 3 ∨ ¬r.wire_type = t &&& 7
        · simp [c1] at h1
        simp only [c1, ite_false] at h1
        simp only [not_or, Decidable.not_not] at c1
        rw [c1.1] at h1
        simp at h1
        by_cases c2 : (n < r.start ∨ n - r.start < r.size) ∨ ¬e = r.start + r.size
        · simp [c2] at h2
        simp only [c2, ite_false] at h2
        simp only [not_or, Decidable.not_not, UInt64.not_lt] at c2
        refine ⟨p, t, ht, c1.1, c1.2, h1.1, h1.2, c2.1.1, c2.1.2, c2.2, ?_⟩
        simp only [hv]
        by_cases d0 : r.wire_type = 0
        · cases o' <;> simp [d0] at h2
          exact .inr (.inr (.inl (by simp [d0, h2])))
        by_cases d1 : r.wire_type = 1
        · by_cases dv : r.value = 0 <;> simp [d1, dv] at h2
          exact .inl (by simp [d1, dv, h2])
        by_cases d5 : r.wire_type = 5
        · by_cases dv : r.value = 0 <;> simp [d5, dv] at h2
          exact .inr (.inl (by simp [d5, dv, h2]))
        by_cases dv : r.value = 0 <;> cases o' <;> simp [d0, d1, d5, dv] at h2
        exact .inr (.inr (.inr (by simp [dv, h2])))
  obtain ⟨sg, sf⟩ := hsays
  cases ok <;> cases ok'
  · simp only [says, Bool.false_eq_true, ite_false] at sg sf
    rw [sg.1, sg.2, sf.1, sf.2]
  · exfalso
    obtain ⟨p, t, k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ := sf
    have n4 := UInt64.not_lt.mpr k4
    have n5 := UInt64.not_lt.mpr k5
    rcases k9 with ⟨w, a, b, c⟩ | ⟨w, a, b, c⟩ | ⟨w, a, b⟩ | ⟨w, a, b, c⟩ <;> rw [k3] at w
    · rw [a, b] at k7
      simp [k1, n4, n5, w, UInt64.not_lt.mpr k7, hg] at h3
    · rw [a, b] at k7
      simp [k1, n4, n5, w, UInt64.not_lt.mpr k7, hg] at h3
    · simp [k1, n4, n5, w, b, hg] at h3
    · simp [k1, n4, n5, w, a, UInt64.not_lt.mpr k7, UInt64.not_lt.mpr b, hg] at h3
  · exfalso
    obtain ⟨p, t, k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ := sg
    have n4 := UInt64.not_lt.mpr k4
    have n5 := UInt64.not_lt.mpr k5
    rcases k9 with ⟨w, a, b, c⟩ | ⟨w, a, b, c⟩ | ⟨w, a, b⟩ | ⟨w, a, b, c⟩ <;> rw [k3] at w
    · rw [a, b] at k7
      simp [k1, n4, n5, w, UInt64.not_lt.mpr k7, hf] at f3
    · rw [a, b] at k7
      simp [k1, n4, n5, w, UInt64.not_lt.mpr k7, hf] at f3
    · simp [k1, n4, n5, w, b, hf] at f3
    · simp [k1, n4, n5, w, a, UInt64.not_lt.mpr k7, UInt64.not_lt.mpr b, hf] at f3
  · obtain ⟨p, t, k1, k2, k3, k4, k5, k6, k7, k8, k9⟩ := sf
    obtain ⟨p', t', l1, l2, l3, l4, l5, l6, l7, l8, l9⟩ := sg
    rw [k1] at l1
    simp only [Prod.mk.injEq, true_and] at l1
    obtain ⟨rfl, rfl⟩ := l1
    have hw : r.wire_type = r'.wire_type := by rw [l3, k3]
    have hr : r = r' := by
      rcases k9 with ⟨w, a, b, c⟩ | ⟨w, a, b, c⟩ | ⟨w, a, b⟩ | ⟨w, a, b, c⟩ <;>
        rcases l9 with ⟨w', a', b', c'⟩ | ⟨w', a', b', c'⟩ | ⟨w', a', b'⟩ | ⟨w', a', b', c'⟩ <;>
        first
        | (rw [hw, w] at w'; exact absurd w' (by decide))
        | (exact ext _ _ (l2.trans k2.symm) hw (a'.trans a.symm) (b'.trans b.symm) (c'.trans c.symm))
        | (rw [b] at b'
           simp only [Prod.mk.injEq, true_and] at b'
           refine ext _ _ (l2.trans k2.symm) hw (a'.trans a.symm) ?_ b'.2.symm
           have h := b'.1
           rw [k8, l8, a, a'] at h
           exact (UInt64.add_right_inj _).mp h.symm)
        | (rw [a] at a'
           simp only [Prod.mk.injEq, true_and] at a'
           exact ext _ _ (l2.trans k2.symm) hw a'.1.symm a'.2.symm (c'.trans c.symm))
    rw [hr, k8, l8, hr]
