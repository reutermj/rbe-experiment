module

public import CStyle
public import spec.external.protobuf.Coder

/-! # Protobuf's rules for the wire format

What protobuf's encoding guide requires of every program that reads or writes messages. What such a program is, is in `Coder.lean`. The
guide does not say what becomes of a varint with more than 64 bits, or of a tag or a length with more than 32: some programs refuse them,
and some drop the bits that are too many. What ours does then, and with groups, and what it leaves as it was when it refuses something, is
in `spec.requirements.Encoding`.

Quotes are from https://protobuf.dev/programming-guides/encoding.

In all that follows, `data` is any `n` bytes, and something is read from `start` on. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

/-! ## Reading varints

`value` is what the caller's variable holds before, which does not matter. -/

-- The next two are what a varint says.
--
-- "Each byte in the varint has a *continuation bit* that indicates if the byte that follows it is part of the varint. This is the *most
-- significant bit* (MSB) of the byte [...]. The lower 7 bits are a payload; the resulting integer is built by appending together the 7-bit
-- payloads of its constituent bytes." And: "These 7-bit payloads are in little-endian order."

-- 1. Each byte of a varint but the last has its highest bit set, and its other bits are seven bits of the value, the lowest first. `i` is
--    any byte of the varint. Of a tenth byte, the value has room for one bit.
--
--    Not covered: the other six bits of a tenth byte.
bool prop_varint_bytes_mean_what_the_guide_says(wire_coder coder, const uint8_t data[], uint64_t n, uint64_t start, uint64_t value,
    uint64_t i) {
  uint64_t end = start;
  if (!varint_decode(&coder, data, n, &end, &value) || i >= end - start) return true;
  bool continues = (data[start + i] & 128) != 0;
  if (continues != (start + i + 1 < end)) return false;
  uint64_t bits = i < 9 ? 127 : 1;
  return ((value >> (7 * i)) & bits) == ((uint64_t)data[start + i] & bits);
}

-- 2. Nothing else is in the value: its bits after those of the last byte are zero.
bool prop_varint_has_no_other_bits(wire_coder coder, const uint8_t data[], uint64_t n, uint64_t start, uint64_t value) {
  uint64_t end = start;
  if (!varint_decode(&coder, data, n, &end, &value)) return true;
  return end - start == 10 || value >> (7 * (end - start)) == 0;
}

-- A varint that was read has one to ten bytes, all of them inside the data.
--
-- "They allow encoding unsigned 64-bit integers using anywhere between one and ten bytes".
bool prop_varint_decoding_stays_in_the_data(wire_coder coder, const uint8_t data[], uint64_t n, uint64_t start, uint64_t value) {
  uint64_t end = start;
  if (!varint_decode(&coder, data, n, &end, &value)) return true;
  return start < end && end <= n && end - start <= 10;
}

-- A varint that ends within ten bytes, and within the data, is accepted, even one that is longer than it has to be. `i` is a byte that ends
-- it, if none before does.
--
-- Why: as above. That a shorter one would do is no reason to refuse it: "with small values using fewer bytes" says what a writer does.
--
-- Not covered: a tenth byte above 1, which has bits that a 64-bit integer has no room for.
bool prop_varints_are_accepted(wire_coder coder, const uint8_t data[], uint64_t n, uint64_t start, uint64_t value, uint64_t i) {
  if (start >= n || i >= n - start || i >= 10) return true;
  if (data[start + i] >= 128 || (i == 9 && data[start + i] > 1)) return true;
  uint64_t end = start;
  return varint_decode(&coder, data, n, &end, &value);
}

/-! ## Writing varints -/

-- How many bytes `out` holds. C code cannot ask, so this is Lean. An array that is too long for C to index holds none.
@[expose] def Buffer.size {S : Type} [CArray S uint8_t] (out : S) : uint64_t :=
  if CArray.size out < 2 ^ 64 then (CArray.size out).toUInt64 else 0

-- What a caller of `varint_encode` has to see to: that there is room for as many bytes as `varint_size` says.
bool Varint.has_room(const wire_coder *coder, const uint8_t out[], uint64_t pos, uint64_t value) {
  uint64_t n = Buffer.size(out);
  return pos <= n && varint_size(coder, value) <= n - pos;
}

typedef lean struct {
  uint8_t data[];
} buffer;

-- What is written can be read again: the same value, which ends at the same place. That is so wherever in a buffer it is written, and
-- whatever that held. It takes as many bytes as `varint_size` says.
--
-- Why: what is written is a varint of that value, by the rules above.
bool prop_varints_round_trip(wire_coder coder, buffer out, uint64_t value, uint64_t start) {
  if (!Varint.has_room(&coder, out.data, start, value)) return true;
  uint64_t size = varint_size(&coder, value);
  uint64_t written = start;
  varint_encode(&coder, out.data, &written, value);
  if (written != start + size) return false;

  uint64_t read = start;
  uint64_t got = 0;
  if (!varint_decode(&coder, out.data, Buffer.size(out.data), &read, &got)) return false;
  return got == value && read == written;
}

-- Writing a varint changes no other byte of the buffer, nor how long it is. `j` is any byte outside the varint.
--
-- Why: the rest of the message is there.
bool prop_varint_encode_changes_no_other_byte(wire_coder coder, buffer out, uint64_t value, uint64_t start, uint64_t j) {
  if (!Varint.has_room(&coder, out.data, start, value)) return true;
  uint64_t n = Buffer.size(out.data);
  uint8_t before = out.data[j];
  uint64_t end = start;
  varint_encode(&coder, out.data, &end, value);
  if (Buffer.size(out.data) != n) return false;
  if (j >= n || (j >= start && j - start < varint_size(&coder, value))) return true;
  return out.data[j] == before;
}

-- A varint is written in as few bytes as it takes: enough for all bits of the value, seven to a byte, and no byte more.
--
-- "between one and ten bytes, with small values using fewer bytes."
bool prop_varint_size_is_the_least(wire_coder coder, uint64_t value) {
  uint64_t size = varint_size(&coder, value);
  if (size < 1 || size > 10) return false;
  if (size < 10 && value >> (7 * size) != 0) return false;
  return size == 1 || value >> (7 * (size - 1)) != 0;
}

-- The guide's own example is written as it says.
--
-- "And here is 150, encoded as `9601`".
bool prop_150_is_encoded_as_in_the_guide(wire_coder coder) {
  uint8_t *out = malloc(sizeof(uint8_t) * 2);
  uint64_t pos = 0;
  varint_encode(&coder, out, &pos, 150);
  return pos == 2 && out[0] == 0x96 && out[1] == 0x01;
}

/-! ## Reading fields

The numbers below are the guide's, and not the constants of `Field.lean`, so that a wrong constant shows. `field` is what the caller's
variable holds before, which does not matter. -/

-- A field begins with a tag: a varint with the wire type in its lowest three bits, and the field number above them. The number is from 1 to
-- 2^29 - 1.
--
-- Not covered: what number and type are read from a tag with more than 32 bits. The guide calls the tag "encoded as uint32 varint".
--
-- "The "tag" of a record is encoded as a varint formed from the field number and the wire type via the formula `(field_number << 3) |
-- wire_type`. In other words, after decoding the varint representing a field, the low 3 bits tell us the wire type, and the rest of the
-- integer tells us the field number." And the guide to proto3, Assigning Field Numbers: "You must give each field in your message
-- definition a number between `1` and `536,870,911`".
bool prop_fields_start_with_a_tag(wire_coder coder, const uint8_t data[], uint64_t n, uint64_t start, pb_field field) {
  uint64_t end = start;
  if (!field_decode(&coder, data, n, &end, &field)) return true;
  uint64_t p = start;
  uint64_t tag = 0;
  if (!varint_decode(&coder, data, n, &p, &tag)) return false;
  if (field.number < 1 || field.number > 536870911) return false;
  return tag > 4294967295 || (field.number == tag >> 3 && field.wire_type == (tag & 7));
}

-- The payload of a field is inside the data, and the next field starts right after it. So a field that the message does not know can be
-- skipped.
--
-- "The wire type tells the parser how big the payload after it is. This allows old parsers to skip over new fields they don't understand."
bool prop_field_decoding_stays_in_the_data(wire_coder coder, const uint8_t data[], uint64_t n, uint64_t start, pb_field field) {
  uint64_t end = start;
  if (!field_decode(&coder, data, n, &end, &field)) return true;
  return field.start <= n && field.size <= n - field.start && end == field.start + field.size;
}

-- What follows the tag depends on the wire type, by the guide's table:
--
-- - 0 is a varint.
-- - 1 is 8 bytes.
-- - 2 is a length, and then as many bytes, at most 2^31 - 1: "The `LEN` wire type has a dynamic length, specified by a varint immediately
--   after the tag, which is followed by the payload as usual." And that is a "size encoded as int32 varint".
-- - 5 is 4 bytes.
--
-- There is no 6 or 7.
--
-- Not covered: 3 and 4, which are groups, and what is read from a length with more than 32 bits.
bool prop_fields_have_the_payload_of_their_type(wire_coder coder, const uint8_t data[], uint64_t n, uint64_t start, pb_field field) {
  uint64_t end = start;
  if (!field_decode(&coder, data, n, &end, &field)) return true;
  if (field.wire_type == 3 || field.wire_type == 4) return true;
  uint64_t p = start;
  uint64_t tag = 0;
  if (!varint_decode(&coder, data, n, &p, &tag)) return false;
  if (field.wire_type != 0 && field.value != 0) return false;
  if (field.wire_type == 1) return field.start == p && field.size == 8;
  if (field.wire_type == 5) return field.start == p && field.size == 4;
  uint64_t q = p;
  uint64_t value = 0;
  if (!varint_decode(&coder, data, n, &q, &value)) return false;
  if (field.wire_type == 0) return field.start == p && end == q && field.value == value;
  if (field.wire_type != 2 || field.start != q || field.size > 2147483647) return false;
  return value > 4294967295 || field.size == value;
}

-- Whether a field begins at `start`: its number is in range, its wire type is one of those above, and all of it is in the data. Its tag
-- and its length take at most `width` bytes each, and the length is at most `longest`.
bool Field.is_there(const wire_coder *coder, const uint8_t data[], uint64_t n, uint64_t start, uint64_t width, uint64_t longest) {
  uint64_t p = start;
  uint64_t tag = 0;
  if (!varint_decode(coder, data, n, &p, &tag) || p - start > width) return false;
  if (tag >> 3 < 1 || tag >> 3 > 536870911) return false;
  uint64_t type = tag & 7;
  if (type == 1) return n - p >= 8;
  if (type == 5) return n - p >= 4;
  uint64_t q = p;
  uint64_t value = 0;
  if (!varint_decode(coder, data, n, &q, &value)) return false;
  return type == 0 || (type == 2 && q - p <= width && value <= longest && value <= n - q);
}

-- Every field is accepted whose tag and length take at most five bytes, which is as many as 32 bits need.
--
-- Why: all of these are fields, by the rules above.
--
-- Not covered: tags and lengths that are written with more bytes than that, and the sixteen largest lengths, up to 2^31 - 1. Protobuf's own
-- parser for C++ refuses them.
bool prop_fields_are_accepted(wire_coder coder, const uint8_t data[], uint64_t n, uint64_t start, pb_field field) {
  if (!Field.is_there(&coder, data, n, start, 5, 2147483631)) return true;
  uint64_t end = start;
  return field_decode(&coder, data, n, &end, &field);
}

-- Two of the guide's examples are read as it says, one after the other: field 1 with the varint 150, and field 2 with the text "testing".
--
-- "If you were able to examine the encoded message, you'd see three bytes:" `08 96 01`. And: "we encoded as a `LEN` record with field
-- number 2 containing the ASCII string `"testing"`. The result is `120774657374696e67`."
bool prop_the_fields_of_the_guide_are_read(wire_coder coder) {
  uint8_t data[12] = {0x08, 0x96, 0x01, 0x12, 0x07, 0x74, 0x65, 0x73, 0x74, 0x69, 0x6e, 0x67};
  uint64_t pos = 0;
  pb_field first = {};
  pb_field second = {};
  if (!field_decode(&coder, data, 12, &pos, &first) || !field_decode(&coder, data, 12, &pos, &second)) return false;
  if (first.number != 1 || first.wire_type != WIRE_VARINT || first.value != 150) return false;
  return second.number == 2 && second.wire_type == WIRE_LEN && second.start == 5 && second.size == 7 && pos == 12;
}
