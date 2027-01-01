module

public import CStyle
public import spec.external.protobuf.Field

/-! # What a coder is

Protobuf's rules hold for every correct program that reads and writes its wire format, so they are about any and not about ours. The rules
are in `spec.external.protobuf.Encoding`.

Below is a C header. A coder is anything that has these calls. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

#header wire_coder {
  -- What a program knows besides the arguments of its calls. That may be nothing.
  typedef struct wire_coder wire_coder;

  -- Reads a varint from `*pos` on, and moves `*pos` past it. `n` is the length of `data`. False if there is nothing valid there.
  bool varint_decode(const wire_coder *coder, const uint8_t data[], uint64_t n, uint64_t *pos, uint64_t *value);

  -- How many bytes `varint_encode` writes for `value`.
  uint64_t varint_size(const wire_coder *coder, uint64_t value);

  -- Writes a varint at `*pos`, and moves `*pos` past it. The caller sees to it that `out` has room.
  void varint_encode(const wire_coder *coder, uint8_t out[], uint64_t *pos, uint64_t value);

  -- Reads a field, whether or not the message knows it, as `varint_decode` reads a varint.
  bool field_decode(const wire_coder *coder, const uint8_t data[], uint64_t n, uint64_t *pos, pb_field *field);
}
