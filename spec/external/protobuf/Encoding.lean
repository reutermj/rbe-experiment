module

public import CStyle
public import spec.model.wire.Protobuf

/-! What protobuf's encoding guide requires of the wire format. Quotes are from
https://protobuf.dev/programming-guides/encoding. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

/-! ## Varints -/

-- "Each byte in the varint has a *continuation bit* that indicates if the byte that follows it is
-- part of the varint. This is the *most significant bit* (MSB) of the byte [...]. The lower 7 bits
-- are a payload" and "These 7-bit payloads are in little-endian order."
-- `i` is any byte of the varint. `value` is what the caller's variable held, which must not matter.
bool prop_varint_bytes_mean_what_the_guide_says(const uint8_t data[], uint64_t n, uint64_t start,
    uint64_t value, uint64_t i) {
  uint64_t end = start;
  if (!varint_decode(data, n, &end, &value) || i >= end - start) return true;
  bool continues = (data[start + i] & 128) != 0;
  if (continues != (start + i + 1 < end)) return false;
  return ((value >> (7 * i)) & 127) == (uint64_t)(data[start + i] & 127);
}

-- And nothing else is in the value: its bits after those of the last byte are zero.
bool prop_varint_has_no_other_bits(const uint8_t data[], uint64_t n, uint64_t start,
    uint64_t value) {
  uint64_t end = start;
  if (!varint_decode(data, n, &end, &value)) return true;
  return end - start == 10 || value >> (7 * (end - start)) == 0;
}

-- "Variable-width integers, or *varints*, are at the core of the wire format. They allow encoding
-- unsigned 64-bit integers using anywhere between one and ten bytes"
-- A decoded varint is that long and inside the data. Refused bytes leave `*pos` and `*value`
-- as they were.
bool prop_varint_decoding_stays_in_the_data(const uint8_t data[], uint64_t n, uint64_t start,
    uint64_t before) {
  uint64_t end = start;
  uint64_t value = before;
  if (!varint_decode(data, n, &end, &value)) return end == start && value == before;
  return start < end && end <= n && end - start <= 10;
}

-- A varint that ends within ten bytes, and within the data, is accepted, even one longer than it
-- has to be. `i` is a byte that ends it, if none before does. A tenth byte above 1 has bits a
-- 64-bit integer has no room for.
bool prop_varints_are_accepted(const uint8_t data[], uint64_t n, uint64_t start, uint64_t value,
    uint64_t i) {
  if (start >= n || i >= n - start || i >= 10) return true;
  if (data[start + i] >= 128 || (i == 9 && data[start + i] > 1)) return true;
  uint64_t end = start;
  return varint_decode(data, n, &end, &value);
}

-- How many bytes `out` holds. C code cannot ask, so this is Lean; an array C cannot index holds
-- none.
@[expose] def buffer_size {S : Type} [CArray S uint8_t] (out : S) : uint64_t :=
  if CArray.size out < 2 ^ 64 then (CArray.size out).toUInt64 else 0

-- What a caller of `varint_encode` has to see to: that the bytes `varint_size` announces have room.
bool varint_fits(const uint8_t out[], uint64_t pos, uint64_t value) {
  uint64_t n = buffer_size(out);
  return pos <= n && varint_size(value) <= n - pos;
}

typedef lean struct {
  uint8_t data[];
} buffer;

-- Every value survives being encoded and decoded, wherever in a buffer it is written and whatever
-- that held, in the number of bytes `varint_size` announces. No other byte changes: `j` is any of
-- them.
bool prop_varints_round_trip(buffer out, uint64_t value, uint64_t start, uint64_t j) {
  if (!varint_fits(out.data, start, value)) return true;
  uint64_t n = buffer_size(out.data);
  uint64_t size = varint_size(value);
  uint8_t before = out.data[j];

  uint64_t written = start;
  varint_encode(out.data, &written, value);
  if (written != start + size || buffer_size(out.data) != n) return false;
  if (j < n && (j < start || j - start >= size) && out.data[j] != before) return false;

  uint64_t read = start;
  uint64_t got = 0;
  if (!varint_decode(out.data, n, &read, &got)) return false;
  return got == value && read == written;
}

-- "between one and ten bytes, with small values using fewer bytes": enough bytes for all of the
-- value's bits, 7 to a byte, and no byte more.
bool prop_varint_size_is_the_least(uint64_t value) {
  uint64_t size = varint_size(value);
  if (size < 1 || size > 10) return false;
  if (size < 10 && value >> (7 * size) != 0) return false;
  return size == 1 || value >> (7 * (size - 1)) != 0;
}

-- "here is 150, encoded as `9601`"
bool witness_varint_150(void) {
  uint8_t *out = malloc(sizeof(uint8_t) * 2);
  uint64_t pos = 0;
  varint_encode(out, &pos, 150);
  return pos == 2 && out[0] == 0x96 && out[1] == 0x01;
}

/-! ## Fields

The numbers below are the guide's, and not the model's constants, so that a wrong constant shows. -/

-- "The "tag" of a record is encoded as a varint formed from the field number and the wire type via
-- the formula `(field_number << 3) | wire_type`. In other words, after decoding the varint
-- representing a field, the low 3 bits tell us the wire type, and the rest of the integer tells us
-- the field number."
-- Field numbers go from 1 to 2^29 - 1. Refused bytes leave `*pos` and `*field` as they were.
bool prop_fields_start_with_a_tag(const uint8_t data[], uint64_t n, uint64_t start,
    pb_field before) {
  uint64_t end = start;
  pb_field field = before;
  if (!field_decode(data, n, &end, &field)) {
    return end == start && field.number == before.number && field.wire_type == before.wire_type
      && field.start == before.start && field.size == before.size && field.value == before.value;
  }
  uint64_t p = start;
  uint64_t tag = 0;
  if (!varint_decode(data, n, &p, &tag)) return false;
  if (field.number != tag >> 3 || field.wire_type != (tag & 7)) return false;
  return field.number >= 1 && field.number <= 536870911;
}

-- The guide's table of wire types: 0 is a varint, 1 is 8 bytes, 5 is 4 bytes, and 2 is a length and
-- as many bytes, at most 2^31 - 1: "The `LEN` wire type has a dynamic length, specified by a varint
-- immediately after the tag, which is followed by the payload as usual."
-- The payload is inside the data, and the next field starts right after it, so a field the message
-- does not know is skipped correctly. 3 and 4 are groups, which are deprecated. `value` is 0 where
-- the payload is no varint. `field` held anything before.
bool prop_fields_have_the_payload_of_their_type(const uint8_t data[], uint64_t n, uint64_t start,
    pb_field field) {
  uint64_t end = start;
  if (!field_decode(data, n, &end, &field)) return true;
  if (field.start > n || field.size > n - field.start
      || end != field.start + field.size) return false;

  uint64_t p = start;
  uint64_t tag = 0;
  if (!varint_decode(data, n, &p, &tag)) return false;
  if (field.wire_type != 0 && field.value != 0) return false;
  if (field.wire_type == 1) return field.start == p && field.size == 8;
  if (field.wire_type == 5) return field.start == p && field.size == 4;
  uint64_t q = p;
  uint64_t value = 0;
  if (!varint_decode(data, n, &q, &value)) return false;
  if (field.wire_type == 0) return field.start == p && end == q && field.value == value;
  return field.wire_type == 2 && field.start == q && field.size == value && value <= 2147483647;
}

-- A field is refused only for a reason: a number out of range, a group, data that ends early, or a
-- length over 2^31 - 1, as the guide has "size encoded as int32 varint".
bool prop_fields_are_accepted(const uint8_t data[], uint64_t n, uint64_t start, pb_field field) {
  uint64_t p = start;
  uint64_t tag = 0;
  if (!varint_decode(data, n, &p, &tag)) return true;
  if (tag >> 3 < 1 || tag >> 3 > 536870911) return true;
  uint64_t type = tag & 7;
  if (type == 1) {
    if (n - p < 8) return true;
  } else if (type == 5) {
    if (n - p < 4) return true;
  } else {
    uint64_t value = 0;
    if (type != 0 && type != 2) return true;
    if (!varint_decode(data, n, &p, &value)) return true;
    if (type == 2 && (value > n - p || value > 2147483647)) return true;
  }
  uint64_t end = start;
  return field_decode(data, n, &end, &field);
}

-- "1:VARINT 150", then a `LEN` field 2 that holds "testing", as in the guide, one after the other.
bool witness_two_fields(void) {
  uint8_t data[12] = {0x08, 0x96, 0x01, 0x12, 0x07, 0x74, 0x65, 0x73, 0x74, 0x69, 0x6e, 0x67};
  uint64_t pos = 0;
  pb_field first = {};
  pb_field second = {};
  if (!field_decode(data, 12, &pos, &first) || !field_decode(data, 12, &pos, &second)) return false;
  if (first.number != 1 || first.wire_type != WIRE_VARINT || first.value != 150) return false;
  return second.number == 2 && second.wire_type == WIRE_LEN && second.start == 5 && second.size == 7
    && pos == 12;
}
