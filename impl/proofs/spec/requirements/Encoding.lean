module

public import CStyle
public import spec.requirements.Encoding
public import spec.model.wire.Protobuf.Coder
import impl.proofs.spec.external.protobuf.Encoding
import impl.proofs.spec.model.wire.Protobuf
import impl.proofs.spec.model.wire.Protobuf.Coder

/-! Proves that our functions follow `spec.requirements.Encoding`. The build checks these proofs: review the rules. -/

open CStyle.Ext.Api

public section

#property prop_refused_varints_change_nothing of our_coder by
  intro coder S _ data n start value
  rcases varint_decode_ok data n start value with h | ⟨e, v, h, -⟩ <;> simp [prop_refused_varints_change_nothing, h]

/-- What `Protobuf.field_decode` does where it refuses, and that it never finds a group. -/
theorem field_decode_cases {S : Type} [CArray S uint8_t] (data : S) (n start : uint64_t) (field : pb_field) :
    Protobuf.field_decode data n start field = (false, start, field) ∨
      (Protobuf.field_decode data n start field).1 = true ∧ (Protobuf.field_decode data n start field).2.2.wire_type ≠ 3 ∧
        (Protobuf.field_decode data n start field).2.2.wire_type ≠ 4 := by
  rcases varint_decode_ok data n start 0 with h | ⟨p, t, h, hv⟩
  · simp [Protobuf.field_decode, h]
  · by_cases h0 : t >>> 3 = 0
    · simp [Protobuf.field_decode, h, h0]
    by_cases h1 : FIELD_NUMBER_MAX < t >>> 3
    · simp [Protobuf.field_decode, h, h1]
    rcases varint_decode_ok data n p 0 with h' | ⟨q, v, h', hv'⟩
    · rcases tag_type t with hw | hw | hw | hw | hw | hw | hw | hw <;>
        by_cases h8 : n - p < 8 <;> by_cases h4 : n - p < 4 <;>
        simp [Protobuf.field_decode, h, h0, h1, h', hw, wire_types, field_default, h8, h4]
    · have e2 := payload_fits hv hv'
      rcases tag_type t with hw | hw | hw | hw | hw | hw | hw | hw <;>
        by_cases h8 : n - p < 8 <;> by_cases h4 : n - p < 4 <;> by_cases h2 : n - q < v <;>
        by_cases h3 : FIELD_SIZE_MAX < v <;>
        simp [Protobuf.field_decode, h, h0, h1, h', hw, wire_types, field_default, h8, h4, h2, h3, e2]

#property prop_refused_fields_change_nothing of our_coder by
  intro coder S _ data n start field
  rcases field_decode_cases data n start field with h | ⟨h, -⟩ <;> simp [prop_refused_fields_change_nothing, h]

#property prop_groups_are_refused of our_coder by
  intro coder S _ data n start field
  rcases field_decode_cases data n start field with h | ⟨h, h3, h4⟩
  · simp [prop_groups_are_refused, h]
  · have h3 : _ ≠ (CStyle.CCast.cast WIRE_SGROUP : uint64_t) := h3
    have h4 : _ ≠ (CStyle.CCast.cast WIRE_EGROUP : uint64_t) := h4
    simp [prop_groups_are_refused, h, h3, h4]

#property prop_varints_with_more_than_64_bits_are_refused of our_coder by
  intro coder S _ data n start value
  rcases varint_decode_ok data n start value with h | ⟨e, v, h, hv⟩
  · simp [prop_varints_with_more_than_64_bits_are_refused, h]
  by_cases h10 : e - start < 10
  · simp [prop_varints_with_more_than_64_bits_are_refused, h, h10]
  obtain ⟨a1, a2, a3, a4, -, a6⟩ := varint_at_spec _ _ _ _ hv
  have hn := UInt64.toNat_lt n
  have hes : (e - start).toNat = e.toNat - start.toNat := UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega))
  have h10' : ¬(e - start).toNat < 10 := fun h => h10 (UInt64.lt_iff_toNat_lt.mpr h)
  have h9 : CStyle.CIndex.toNat (start + 9) = start.toNat + 9 := by
    show (start + 9).toNat = _
    rw [UInt64.toNat_add]
    simp
    omega
  obtain ⟨b1, b2⟩ := a6 9 (by omega)
  have hb : CArray.get data (start.toNat + 9) ≤ 1 := by
    rw [UInt8.le_iff_toNat_le]
    show _ ≤ 1
    omega
  simp [prop_varints_with_more_than_64_bits_are_refused, h, h9, hb]

#property prop_tags_and_lengths_that_are_too_large_are_refused of our_coder by
  intro coder S _ data n start field
  rcases varint_decode_ok data n start 0 with h | ⟨p, t, h, hv⟩
  · simp [prop_tags_and_lengths_that_are_too_large_are_refused, Protobuf.field_decode, h]
  by_cases h0 : t >>> 3 = 0
  · simp [prop_tags_and_lengths_that_are_too_large_are_refused, Protobuf.field_decode, h, h0]
  by_cases h1 : FIELD_NUMBER_MAX < t >>> 3
  · simp [prop_tags_and_lengths_that_are_too_large_are_refused, Protobuf.field_decode, h, h1]
  have ht : ¬(4294967295 : UInt64) < t := fun ht => h1 (by
    have ht : 4294967295 < t.toNat := UInt64.lt_iff_toNat_lt.mp ht
    have hs : (t >>> 3).toNat = t.toNat / 8 := by simp [UInt64.toNat_shiftRight, Nat.shiftRight_eq_div_pow]
    rw [UInt64.lt_iff_toNat_lt, hs]
    show 536870911 < _
    omega)
  have hz : FIELD_SIZE_MAX = 2147483647 := rfl
  rcases varint_decode_ok data n p 0 with h' | ⟨q, v, h', hv'⟩
  · rcases tag_type t with hw | hw | hw | hw | hw | hw | hw | hw <;>
      by_cases h8 : n - p < 8 <;> by_cases h4 : n - p < 4 <;>
      simp [prop_tags_and_lengths_that_are_too_large_are_refused, Protobuf.field_decode, h, h0, h1, ht, h', hw, wire_types, field_default,
          h8, h4]
  · have e2 := payload_fits hv hv'
    have g3 : v ≤ 2147483647 ↔ ¬(2147483647 : UInt64) < v := UInt64.not_lt.symm
    rcases tag_type t with hw | hw | hw | hw | hw | hw | hw | hw <;>
      by_cases h8 : n - p < 8 <;> by_cases h4 : n - p < 4 <;> by_cases h2 : n - q < v <;>
      by_cases h3 : (2147483647 : UInt64) < v <;>
      simp [prop_tags_and_lengths_that_are_too_large_are_refused, Protobuf.field_decode, h, h0, h1, ht, h', hw, wire_types, field_default,
          h8, h4,
        h2, g3, h3, e2, hz]

#property prop_fields_with_long_tags_and_lengths_are_accepted of our_coder by
  intro coder S _ data n start field
  by_cases h : Field.is_there our_coder.mk data n start 10 2147483647 = true
  · simp [prop_fields_with_long_tags_and_lengths_are_accepted, field_decode_accepts _ _ _ _ _ _ (by decide) h]
  · simp [prop_fields_with_long_tags_and_lengths_are_accepted, h]
