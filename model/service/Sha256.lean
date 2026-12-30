module

public import CStyle

/-! Blobs, and SHA-256 written as FIPS 180-4 describes it, with no attention to speed. This is the
spec a fast version, such as assembly, has to be proved equal to. -/

open CStyle.Ext.Lean

public section

-- `size` bytes of data.
typedef lean struct {
  uint8_t data[];
  uint64_t size;
} blob;

typedef struct {
  uint32_t words[8];
} sha256_hash;

-- FIPS 180-4, 4.2.2: the first 32 bits of the fractional parts of the cube roots of the first 64
-- primes.
uint32_t round_constant(uint32_t t) {
  uint32_t k[64] = {
    0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2
  };
  return k[t];
}

-- 4.1.2: the functions SHA-256 mixes words with.
uint32_t rotr(uint32_t x, uint32_t n) {
  return (x >> n) | (x << (32 - n));
}

uint32_t ch(uint32_t x, uint32_t y, uint32_t z) {
  return (x & y) ^ (~x & z);
}

uint32_t maj(uint32_t x, uint32_t y, uint32_t z) {
  return (x & y) ^ (x & z) ^ (y & z);
}

uint32_t big_sigma0(uint32_t x) {
  return rotr(x, 2) ^ rotr(x, 13) ^ rotr(x, 22);
}

uint32_t big_sigma1(uint32_t x) {
  return rotr(x, 6) ^ rotr(x, 11) ^ rotr(x, 25);
}

uint32_t small_sigma0(uint32_t x) {
  return rotr(x, 7) ^ rotr(x, 18) ^ (x >> 3);
}

uint32_t small_sigma1(uint32_t x) {
  return rotr(x, 17) ^ rotr(x, 19) ^ (x >> 10);
}

-- 5.1.1: the padded message is the data, a 1 bit, zeros, and the data's length in bits as 8
-- big-endian bytes, filling whole blocks of 64 bytes. SHA-256 is defined for data below 2^61 bytes.
uint64_t padded_blocks(uint64_t size) {
  return (size + 8) / 64 + 1;
}

uint8_t padded_byte(blob b, uint64_t i) {
  uint64_t end = padded_blocks(b.size) * 64;
  if (i < b.size) return b.data[i];
  if (i == b.size) return 0x80;
  if (i < end - 8) return 0;
  return (uint8_t)((b.size * 8) >> (8 * (end - 1 - i)));
}

-- 6.2.2: mixes the 64 bytes of block `n` into `h`.
void sha256_block(sha256_hash *h, blob b, uint64_t n) {
  uint32_t w[64] = {0};
  for (uint32_t t = 0; t < 16; t += 1) {
    for (uint32_t k = 0; k < 4; k += 1) {
      w[t] = (w[t] << 8) | (uint32_t)padded_byte(b, n * 64 + (uint64_t)(t * 4 + k));
    }
  }
  for (uint32_t t = 16; t < 64; t += 1) {
    w[t] = small_sigma1(w[t - 2]) + w[t - 7] + small_sigma0(w[t - 15]) + w[t - 16];
  }

  sha256_hash v = *h;
  for (uint32_t t = 0; t < 64; t += 1) {
    uint32_t t1 = v.words[7] + big_sigma1(v.words[4]) + ch(v.words[4], v.words[5], v.words[6])
      + round_constant(t) + w[t];
    uint32_t t2 = big_sigma0(v.words[0]) + maj(v.words[0], v.words[1], v.words[2]);
    v.words[7] = v.words[6];
    v.words[6] = v.words[5];
    v.words[5] = v.words[4];
    v.words[4] = v.words[3] + t1;
    v.words[3] = v.words[2];
    v.words[2] = v.words[1];
    v.words[1] = v.words[0];
    v.words[0] = t1 + t2;
  }
  for (uint32_t i = 0; i < 8; i += 1) {
    h->words[i] += v.words[i];
  }
}

sha256_hash sha256(blob b) {
  -- 5.3.3: the first 32 bits of the fractional parts of the square roots of the first 8 primes.
  sha256_hash h = {};
  h.words[0] = 0x6a09e667;
  h.words[1] = 0xbb67ae85;
  h.words[2] = 0x3c6ef372;
  h.words[3] = 0xa54ff53a;
  h.words[4] = 0x510e527f;
  h.words[5] = 0x9b05688c;
  h.words[6] = 0x1f83d9ab;
  h.words[7] = 0x5be0cd19;
  for (uint64_t n = 0; n < padded_blocks(b.size); n += 1) {
    sha256_block(&h, b, n);
  }
  return h;
}
