module

public import CStyle
public import model.wire.Protobuf

/-! What protobuf's encoding guide requires of the wire format. Quotes are from
https://protobuf.dev/programming-guides/encoding. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

/-! ## Varints -/

-- "Each byte in the varint has a *continuation bit* that indicates if the byte that follows it is part
-- of the varint. This is the *most significant bit* (MSB) of the byte [...]. The lower 7 bits are a
-- payload" and "These 7-bit payloads are in little-endian order."
-- `i` is any byte of the varint.
bool prop_varint_bytes_mean_what_the_guide_says(const uint8_t data[], uint64_t n, uint64_t start, uint64_t i) {
  uint64_t end = start;
  uint64_t value = 0;
  if (!varint_decode(data, n, &end, &value) || i >= end - start) return true;
  bool continues = (data[start + i] & 128) != 0;
  if (continues != (start + i + 1 < end)) return false;
  return ((value >> (7 * i)) & 127) == (uint64_t)(data[start + i] & 127);
}

-- And nothing else is in the value: its bits after those of the last byte are zero.
bool prop_varint_has_no_other_bits(const uint8_t data[], uint64_t n, uint64_t start) {
  uint64_t end = start;
  uint64_t value = 0;
  if (!varint_decode(data, n, &end, &value)) return true;
  return end - start == 10 || value >> (7 * (end - start)) == 0;
}

-- "Variable-width integers, or *varints*, are at the core of the wire format. They allow encoding
-- unsigned 64-bit integers using anywhere between one and ten bytes"
-- A decoded varint is that long and inside the data. Refused bytes leave everything as it was.
bool prop_varint_decoding_stays_in_the_data(const uint8_t data[], uint64_t n, uint64_t start) {
  uint64_t end = start;
  uint64_t value = 0;
  if (!varint_decode(data, n, &end, &value)) return end == start && value == 0;
  return start < end && end <= n && end - start <= 10;
}

-- A varint that ends within ten bytes, and within the data, is accepted, even one longer than it has
-- to be. `i` is a byte that ends it, if none before does. A tenth byte above 1 has bits a 64-bit integer has no room for.
bool prop_varints_are_accepted(const uint8_t data[], uint64_t n, uint64_t start, uint64_t i) {
  if (start >= n || i >= n - start || i >= 10) return true;
  if (data[start + i] >= 128 || (i == 9 && data[start + i] > 1)) return true;
  uint64_t end = start;
  uint64_t value = 0;
  return varint_decode(data, n, &end, &value);
}

-- Every value survives being encoded and decoded, in the number of bytes `varint_size` announces.
bool prop_varints_round_trip(uint64_t value) {
  uint64_t size = varint_size(value);
  uint8_t *out = malloc(sizeof(uint8_t) * size);
  uint64_t written = 0;
  varint_encode(out, &written, value);
  uint64_t read = 0;
  uint64_t got = 0;
  return varint_decode(out, size, &read, &got) && got == value && written == size && read == size;
}

-- "here is 150, encoded as `9601`"
bool witness_varint_150(void) {
  uint8_t *out = malloc(sizeof(uint8_t) * 2);
  uint64_t pos = 0;
  varint_encode(out, &pos, 150);
  return pos == 2 && out[0] == 0x96 && out[1] == 0x01;
}

/-! ## Fields -/

-- "When a message is encoded, each key-value pair is turned into a *record* consisting of the field
-- number, a wire type and a payload." and "The "tag" of a record is encoded as a varint formed from
-- the field number and the wire type via the formula `(field_number << 3) | wire_type`."
-- After the tag, `VARINT` has a varint, `LEN` a varint length and as many bytes, `I64` 8 bytes and
-- `I32` 4. The payload is inside the data, and the next field starts right after it, so a field the
-- message does not know is skipped correctly.
bool prop_fields_mean_what_the_guide_says(const uint8_t data[], uint64_t n, uint64_t start) {
  uint64_t end = start;
  pb_field field = {};
  if (!field_decode(data, n, &end, &field)) return end == start;

  uint64_t p = start;
  uint64_t tag = 0;
  if (!varint_decode(data, n, &p, &tag)) return false;
  if (((field.number << 3) | field.wire_type) != tag || field.wire_type > 7) return false;
  if (field.start > n || field.size > n - field.start || end != field.start + field.size) return false;

  if (field.wire_type == WIRE_I64) return field.start == p && field.size == 8;
  if (field.wire_type == WIRE_I32) return field.start == p && field.size == 4;
  uint64_t q = p;
  uint64_t value = 0;
  if (!varint_decode(data, n, &q, &value)) return false;
  if (field.wire_type == WIRE_VARINT) return field.start == p && end == q && field.value == value;
  return field.wire_type == WIRE_LEN && field.start == q && field.size == value;
}

-- A field is refused only for a reason: a number out of range, a group, or data that ends early.
bool prop_fields_are_accepted(const uint8_t data[], uint64_t n, uint64_t start) {
  uint64_t p = start;
  uint64_t tag = 0;
  if (!varint_decode(data, n, &p, &tag)) return true;
  if (tag >> 3 == 0 || tag >> 3 > FIELD_NUMBER_MAX) return true;
  uint64_t type = tag & 7;
  if (type == WIRE_I64) {
    if (n - p < 8) return true;
  } else if (type == WIRE_I32) {
    if (n - p < 4) return true;
  } else {
    uint64_t value = 0;
    if (type != WIRE_VARINT && type != WIRE_LEN) return true;
    if (!varint_decode(data, n, &p, &value)) return true;
    if (type == WIRE_LEN && value > n - p) return true;
  }
  uint64_t end = start;
  pb_field field = {};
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
