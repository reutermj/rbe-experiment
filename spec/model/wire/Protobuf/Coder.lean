module

public import CStyle
public import spec.external.protobuf.Coder
public import spec.model.wire.Protobuf

/-! Our functions for the wire format are a coder. It follows every rule about one in `spec/external/` and `spec/requirements/`: see
`#check_api` in `tests/checks/Checks.lean`. -/

open CStyle.Ext.Api CStyle.Ext.Lean

@[expose] public section

-- They know nothing but their arguments.
typedef lean struct {
} our_coder;

namespace our_coder

bool varint_decode(const our_coder *coder, const uint8_t data[], uint64_t n, uint64_t *pos, uint64_t *value) {
  return Protobuf.varint_decode(data, n, pos, value);
}

uint64_t varint_size(const our_coder *coder, uint64_t value) {
  return Protobuf.varint_size(value);
}

void varint_encode(const our_coder *coder, uint8_t out[], uint64_t *pos, uint64_t value) {
  Protobuf.varint_encode(out, pos, value);
}

bool field_decode(const our_coder *coder, const uint8_t data[], uint64_t n, uint64_t *pos, pb_field *field) {
  return Protobuf.field_decode(data, n, pos, field);
}

end our_coder

#provide wire_coder with our_coder
