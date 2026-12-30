module

public import CStyle
public import model.service.Sha256

/-! Digests: the names of blobs. -/

public section

-- REAPI's `Digest`, for the digest function SHA256. REAPI writes the hash as a lowercase
-- hexadecimal string; decoding messages, not modelled yet, will turn it into these bytes.
typedef struct {
  sha256_hash hash;
  int64_t size_bytes;
} digest;

digest digest_of(blob b) {
  digest d = { .hash = sha256(b), .size_bytes = (int64_t)b.size };
  return d;
}

-- REAPI: "The size is considered to be an integral part of the digest and cannot be separated."
bool digest_equal(digest a, digest b) {
  for (uint32_t i = 0; i < 32; i += 1) {
    if (a.hash.bytes[i] != b.hash.bytes[i]) return false;
  }
  return a.size_bytes == b.size_bytes;
}

bool digest_matches(digest d, blob b) {
  return digest_equal(d, digest_of(b));
}

-- Whether two blobs hold the same bytes.
bool blob_equal(blob a, blob b) {
  if (a.size != b.size) return false;
  for (uint64_t i = 0; i < a.size; i += 1) {
    if (a.data[i] != b.data[i]) return false;
  }
  return true;
}
