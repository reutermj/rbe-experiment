module

public import CStyle
public import spec.external.fips.Sha256

/-! # Digests

A digest is the name of a blob: the SHA-256 of its bytes, and how many there are. -/

public section

-- The name of a blob: REAPI's `Digest`, with the digest function SHA256.
--
-- REAPI writes the hash as text, in lowercase hexadecimal digits. Here it is the bytes that the text stands for.
typedef struct {
  sha256_hash hash;
  int64_t size_bytes;
} Digest;

namespace Digest

-- The digest of a blob: its hash and its size.
--
-- REAPI, Digest: "A digest for a given blob consists of the size of the blob and its hash. The hash algorithm to use is defined by the
-- server." Ours is SHA-256.
Digest of(Blob b) {
  Digest d = { .hash = sha256(b), .size_bytes = (int64_t)b.size };
  return d;
}

-- Two digests are the same if they have the same hash and the same size.
--
-- REAPI: "The size is considered to be an integral part of the digest and cannot be separated."
bool is_same(Digest a, Digest b) {
  for (uint32_t i = 0; i < 32; i += 1) {
    if (a.hash.bytes[i] != b.hash.bytes[i]) return false;
  }
  return a.size_bytes == b.size_bytes;
}

-- Whether a list of `n` digests has the digest `d`.
bool is_among(const Digest digests[], uint32_t n, Digest d) {
  for (uint32_t i = 0; i < n; i += 1) {
    if (is_same(digests[i], d)) return true;
  }
  return false;
}

-- Two lists are the same if they have the same digests, in the same order.
bool are_same(const Digest as[], uint32_t n, const Digest bs[], uint32_t m) {
  if (n != m) return false;
  for (uint32_t i = 0; i < n; i += 1) {
    if (!is_same(as[i], bs[i])) return false;
  }
  return true;
}

-- Whether `d` is the digest of `b`: it has the hash of `b`, and its size. An upload for which this is not so is refused.
bool is_of(Digest d, Blob b) {
  return is_same(d, of(b));
}

end Digest
