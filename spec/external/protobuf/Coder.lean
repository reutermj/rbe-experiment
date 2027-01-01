module

public import CStyle
public import spec.external.protobuf.Field

/-! # What a coder is

Protobuf's rules hold for every correct program that reads and writes its wire format, so they are about any and not about ours. The rules
are in `spec.external.protobuf.Encoding`. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

/-- A coder is anything that has these four. In C:

```
bool varint_decode(const uint8_t data[], uint64_t n, uint64_t *pos, uint64_t *value);
uint64_t varint_size(uint64_t value);
void varint_encode(uint8_t out[], uint64_t *pos, uint64_t value);
bool field_decode(const uint8_t data[], uint64_t n, uint64_t *pos, pb_field *field);
```

- `varint_decode` reads a varint, and `field_decode` a field, whether or not the message knows it. They read from `*pos` on, and move `*pos`
  past what they read. `n` is the length of `data`. The answer is `false` if there is nothing valid there.
- `varint_encode` writes a varint at `*pos`, and moves `*pos` past it. `varint_size` is how many bytes it writes, and the caller sees to it
  that `out` has room for them.

It is Lean because C has no word for "any program with these functions". `S` is how the bytes are stored, and what a pointer points to is
handed in and comes out again. -/
class wire_coder where
  varint_decode : {S : Type} → [CArray S uint8_t] → S → uint64_t → uint64_t → uint64_t → Bool × uint64_t × uint64_t
  varint_size : uint64_t → uint64_t
  varint_encode : {S : Type} → [CArray S uint8_t] → S → uint64_t → uint64_t → void × S × uint64_t
  field_decode : {S : Type} → [CArray S uint8_t] → S → uint64_t → uint64_t → pb_field → Bool × uint64_t × pb_field

/-! So that C can call them: which arguments are pointers that the function writes through, counted from 0. With a wrong number, nothing
that calls it compiles. -/

@[expose] def wire_coder.varint_decode.cRefs := "2,3"
@[expose] def wire_coder.varint_encode.cRefs := "0,1"
@[expose] def wire_coder.field_decode.cRefs := "2,3"
