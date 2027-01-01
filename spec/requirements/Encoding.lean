module

public import CStyle
public import spec.external.protobuf.Encoding

/-! # Our rules for the wire format

What we require of what reads messages, beyond protobuf's own rules in `spec.external.protobuf.Encoding`. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

-- Bytes that are refused leave the caller's variables as they were. `before` is what they held.
--
-- Why: our choice. The caller may go on with what it had, and cannot use half of something by mistake.

-- 1. For varints.
bool prop_refused_varints_change_nothing(wire_coder coder, const uint8_t data[], uint64_t n, uint64_t start, uint64_t before) {
  uint64_t end = start;
  uint64_t value = before;
  return varint_decode(&coder, data, n, &end, &value) || (end == start && value == before);
}

-- 2. For fields.
bool prop_refused_fields_change_nothing(wire_coder coder, const uint8_t data[], uint64_t n, uint64_t start, pb_field before) {
  uint64_t end = start;
  pb_field field = before;
  if (field_decode(&coder, data, n, &end, &field)) return true;
  return end == start && field.number == before.number && field.wire_type == before.wire_type && field.start == before.start
    && field.size == before.size && field.value == before.value;
}

-- Groups are refused.
--
-- Why: our choice. "Groups are a deprecated feature that should not be used" (https://protobuf.dev/programming-guides/encoding, Groups),
-- and no message of REAPI or gRPC has one.
bool prop_groups_are_refused(wire_coder coder, const uint8_t data[], uint64_t n, uint64_t start, pb_field field) {
  uint64_t end = start;
  return !field_decode(&coder, data, n, &end, &field) || (field.wire_type != WIRE_SGROUP && field.wire_type != WIRE_EGROUP);
}

-- Numbers that have more bits than their type are refused, and no bits are dropped.
--
-- Why: our choice. If one program drops bits and another refuses them, or reads them, the same bytes are two different messages.

-- 1. A varint of more than 64 bits: its tenth byte is above 1.
bool prop_varints_with_more_than_64_bits_are_refused(wire_coder coder, const uint8_t data[], uint64_t n, uint64_t start, uint64_t value) {
  uint64_t end = start;
  return !varint_decode(&coder, data, n, &end, &value) || end - start < 10 || data[start + 9] <= 1;
}

-- 2. A tag of more than 32 bits, and a length above 2^31 - 1, which is the largest int32.
bool prop_tags_and_lengths_that_are_too_large_are_refused(wire_coder coder, const uint8_t data[], uint64_t n, uint64_t start,
    pb_field field) {
  uint64_t end = start;
  if (!field_decode(&coder, data, n, &end, &field)) return true;
  uint64_t p = start;
  uint64_t tag = 0;
  if (!varint_decode(&coder, data, n, &p, &tag) || tag > 4294967295) return false;
  if (field.wire_type != WIRE_LEN) return true;
  uint64_t size = 0;
  return varint_decode(&coder, data, n, &p, &size) && size <= 2147483647;
}

-- All other fields are accepted, also if a tag or a length is written with more bytes than it has to be, up to the ten of any varint.
--
-- Why: our choice. They are varints as any other, and `prop_fields_are_accepted` leaves open only what some parsers refuse.
bool prop_fields_with_long_tags_and_lengths_are_accepted(wire_coder coder, const uint8_t data[], uint64_t n, uint64_t start,
    pb_field field) {
  if (!Field.is_there(&coder, data, n, start, 10, 2147483647)) return true;
  uint64_t end = start;
  return field_decode(&coder, data, n, &end, &field);
}
