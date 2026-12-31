module

public import CStyle

/-! Protobuf's wire format: varints, and the fields a message is made of. Messages build on these.

`n` is the length of `data`, which the caller has to get right. A decoder reads `data` from `*pos`
on, and moves `*pos` past what it read. It returns `false` for bytes that are not valid, and then
changes nothing. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

-- The most bytes a varint has: 64 bits, 7 to a byte.
const uint32_t VARINT_MAX_SIZE = 10;

bool varint_decode(const uint8_t data[], uint64_t n, uint64_t *pos, uint64_t *value) {
  uint64_t p = *pos;
  uint64_t v = 0;
  for (uint32_t i = 0; i < VARINT_MAX_SIZE; i += 1) {
    if (p >= n) return false;
    uint8_t b = data[p];
    if (i == 9 && b > 1) return false; -- more than 64 bits
    v += (uint64_t)(b & 127) << (7 * i);
    p += 1;
    if (b < 128) {
      *pos = p;
      *value = v;
      return true;
    }
  }
  return false;
}

-- The bytes `varint_encode` writes for `value`.
uint64_t varint_size(uint64_t value) {
  uint64_t size = 1;
  while (value >= 128) {
    value >>= 7;
    size += 1;
  }
  return size;
}

-- Writes `value` at `*pos`, in as few bytes as it takes. `out` must have room for them.
void varint_encode(uint8_t out[], uint64_t *pos, uint64_t value) {
  while (value >= 128) {
    out[*pos] = (uint8_t)(value & 127) | 128;
    *pos += 1;
    value >>= 7;
  }
  out[*pos] = (uint8_t)value;
  *pos += 1;
}

enum wire_type {
  WIRE_VARINT = 0,
  WIRE_I64 = 1,
  WIRE_LEN = 2,
  WIRE_SGROUP = 3,
  WIRE_EGROUP = 4,
  WIRE_I32 = 5
};

-- One field of a message, which protobuf calls a record.
typedef struct {
  uint64_t number;
  uint64_t wire_type;
  uint64_t start; -- where its payload starts in `data`; for `WIRE_LEN`, after the length
  uint64_t size;  -- the payload's bytes
  uint64_t value; -- for `WIRE_VARINT`, the payload decoded
} pb_field;

-- The largest field number, 2^29 - 1.
const uint64_t FIELD_NUMBER_MAX = 536870911;

-- The longest payload a length may announce, 2^31 - 1.
const uint64_t FIELD_SIZE_MAX = 2147483647;

-- Reads the next field, whether or not the message knows it. Groups, which are deprecated and which
-- no message here has, are refused.
bool field_decode(const uint8_t data[], uint64_t n, uint64_t *pos, pb_field *field) {
  uint64_t p = *pos;
  uint64_t tag = 0;
  if (!varint_decode(data, n, &p, &tag)) return false;
  pb_field f = { .number = tag >> 3, .wire_type = tag & 7, .start = p };
  if (f.number == 0 || f.number > FIELD_NUMBER_MAX) return false;
  if (f.wire_type == WIRE_VARINT) {
    if (!varint_decode(data, n, &p, &f.value)) return false;
    f.size = p - f.start;
  } else if (f.wire_type == WIRE_LEN) {
    if (!varint_decode(data, n, &p, &f.size)) return false;
    if (f.size > FIELD_SIZE_MAX) return false;
    f.start = p;
  } else if (f.wire_type == WIRE_I64) {
    f.size = 8;
  } else if (f.wire_type == WIRE_I32) {
    f.size = 4;
  } else {
    return false;
  }
  if (f.size > n - f.start) return false;
  *pos = f.start + f.size;
  *field = f;
  return true;
}
