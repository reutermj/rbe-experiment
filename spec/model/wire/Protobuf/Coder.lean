module

public import CStyle
public import spec.external.protobuf.Coder
public import spec.model.wire.Protobuf

/-! Our functions for the wire format are a coder, so that protobuf's rules can be proved of them. -/

@[expose] public section

instance our_coder : wire_coder where
  varint_decode := varint_decode
  varint_size := varint_size
  varint_encode := varint_encode
  field_decode := field_decode
