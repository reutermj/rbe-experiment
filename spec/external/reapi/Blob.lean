module

public import CStyle

/-! # Blobs

A blob is some bytes: a file, or a message that was encoded. It is REAPI's word for what the CAS stores, "which addresses blobs by their own
content". REAPI has no message for it, as it sends the bytes of a blob in others, such as a `WriteRequest`. -/

open CStyle.Ext.Api CStyle.Ext.Lean

@[expose] public section

-- `size` bytes of data.
typedef lean struct {
  uint8_t data[];
  uint64_t size;
} Blob;

namespace Blob

-- The blob without any bytes.
Blob empty(void) {
  Blob b = { .size = 0 };
  return b;
}

-- Two blobs are the same if they have the same bytes.
bool is_same(Blob a, Blob b) {
  if (a.size != b.size) return false;
  for (uint64_t i = 0; i < a.size; i += 1) {
    if (a.data[i] != b.data[i]) return false;
  }
  return true;
}

-- The bytes of `a`, and then those of `b`.
Blob joined(Blob a, Blob b) {
  Blob r = { .size = a.size + b.size };
  r.data = malloc(sizeof(uint8_t) * r.size);
  for (uint64_t i = 0; i < r.size; i += 1) {
    r.data[i] = i < a.size ? a.data[i] : b.data[i - a.size];
  }
  return r;
}

-- What is left of `b` after its first `offset` bytes. `offset` may not be larger than the size of `b`.
Blob rest(Blob b, uint64_t offset) {
  Blob r = { .size = b.size - offset };
  r.data = malloc(sizeof(uint8_t) * r.size);
  for (uint64_t i = 0; i < r.size; i += 1) {
    r.data[i] = b.data[offset + i];
  }
  return r;
}

end Blob
