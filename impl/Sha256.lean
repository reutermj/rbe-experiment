module

public import model.service.Sha256

/-! SHA-256 on 32-bit words, taking the message in pieces. `impl.Sha256.Proofs` proves that it is
`sha256`, cslib-frontier's spec. -/

@[expose] public section

namespace Sha256

/-- The hash's working variables. -/
structure State where
  (a b c d e f g h : UInt32)
deriving Inhabited

/-- Sixteen words: a block, or a part of the message schedule. -/
structure Words where
  (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 w13 w14 w15 : UInt32)

def initial : State :=
  ⟨0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19⟩

@[inline] def k0 : Words :=
  ⟨0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
   0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174⟩
@[inline] def k1 : Words :=
  ⟨0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
   0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967⟩
@[inline] def k2 : Words :=
  ⟨0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
   0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070⟩
@[inline] def k3 : Words :=
  ⟨0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
   0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2⟩

/-- `x` rotated right by `n` bits, where `m` is `32 - n`. -/
@[inline] def rotr (x n m : UInt32) : UInt32 := x >>> n ||| x <<< m

/-- One of the 64 rounds. -/
@[inline] def round (s : State) (k w : UInt32) : State :=
  let s1 := rotr s.e 6 26 ^^^ rotr s.e 11 21 ^^^ rotr s.e 25 7
  let ch := (s.e &&& s.f) ^^^ ((s.e ^^^ 0xffffffff) &&& s.g)
  let t1 := s.h + s1 + ch + k + w
  let s0 := rotr s.a 2 30 ^^^ rotr s.a 13 19 ^^^ rotr s.a 22 10
  let maj := (s.a &&& s.b) ^^^ (s.a &&& s.c) ^^^ (s.b &&& s.c)
  ⟨t1 + (s0 + maj), s.a, s.b, s.c, s.d + t1, s.e, s.f, s.g⟩

@[inline] def rounds (s : State) (k w : Words) : State :=
  let s := round s k.w0 w.w0
  let s := round s k.w1 w.w1
  let s := round s k.w2 w.w2
  let s := round s k.w3 w.w3
  let s := round s k.w4 w.w4
  let s := round s k.w5 w.w5
  let s := round s k.w6 w.w6
  let s := round s k.w7 w.w7
  let s := round s k.w8 w.w8
  let s := round s k.w9 w.w9
  let s := round s k.w10 w.w10
  let s := round s k.w11 w.w11
  let s := round s k.w12 w.w12
  let s := round s k.w13 w.w13
  let s := round s k.w14 w.w14
  let s := round s k.w15 w.w15
  s

/-- The word of the message schedule that comes 16 after `w0`. -/
@[inline] def nextWord (w0 w1 w9 w14 : UInt32) : UInt32 :=
  let s0 := rotr w1 7 25 ^^^ rotr w1 18 14 ^^^ w1 >>> 3
  let s1 := rotr w14 17 15 ^^^ rotr w14 19 13 ^^^ w14 >>> 10
  s1 + w9 + s0 + w0

/-- The next 16 words of the message schedule. -/
@[inline] def nextWords (w : Words) : Words :=
  let x0 := nextWord w.w0 w.w1 w.w9 w.w14
  let x1 := nextWord w.w1 w.w2 w.w10 w.w15
  let x2 := nextWord w.w2 w.w3 w.w11 x0
  let x3 := nextWord w.w3 w.w4 w.w12 x1
  let x4 := nextWord w.w4 w.w5 w.w13 x2
  let x5 := nextWord w.w5 w.w6 w.w14 x3
  let x6 := nextWord w.w6 w.w7 w.w15 x4
  let x7 := nextWord w.w7 w.w8 x0 x5
  let x8 := nextWord w.w8 w.w9 x1 x6
  let x9 := nextWord w.w9 w.w10 x2 x7
  let x10 := nextWord w.w10 w.w11 x3 x8
  let x11 := nextWord w.w11 w.w12 x4 x9
  let x12 := nextWord w.w12 w.w13 x5 x10
  let x13 := nextWord w.w13 w.w14 x6 x11
  let x14 := nextWord w.w14 w.w15 x7 x12
  let x15 := nextWord w.w15 x0 x8 x13
  ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15⟩

@[inline] def compress (s : State) (w : Words) : State :=
  let t := rounds s k0 w
  let w := nextWords w
  let t := rounds t k1 w
  let w := nextWords w
  let t := rounds t k2 w
  let w := nextWords w
  let t := rounds t k3 w
  ⟨s.a + t.a, s.b + t.b, s.c + t.c, s.d + t.d, s.e + t.e, s.f + t.f, s.g + t.g, s.h + t.h⟩

/-- Four bytes, big-endian. -/
@[inline] def word (b0 b1 b2 b3 : UInt8) : UInt32 :=
  b0.toUInt32 <<< 24 ||| b1.toUInt32 <<< 16 ||| b2.toUInt32 <<< 8 ||| b3.toUInt32

/-- The block at `i`. -/
def load (data : ByteArray) (i : Nat) : Words :=
  let at' (k : Nat) : UInt8 := data.data[i + k]?.getD 0
  ⟨word (at' 0) (at' 1) (at' 2) (at' 3), word (at' 4) (at' 5) (at' 6) (at' 7),
    word (at' 8) (at' 9) (at' 10) (at' 11), word (at' 12) (at' 13) (at' 14) (at' 15),
    word (at' 16) (at' 17) (at' 18) (at' 19), word (at' 20) (at' 21) (at' 22) (at' 23),
    word (at' 24) (at' 25) (at' 26) (at' 27), word (at' 28) (at' 29) (at' 30) (at' 31),
    word (at' 32) (at' 33) (at' 34) (at' 35), word (at' 36) (at' 37) (at' 38) (at' 39),
    word (at' 40) (at' 41) (at' 42) (at' 43), word (at' 44) (at' 45) (at' 46) (at' 47),
    word (at' 48) (at' 49) (at' 50) (at' 51), word (at' 52) (at' 53) (at' 54) (at' 55),
    word (at' 56) (at' 57) (at' 58) (at' 59), word (at' 60) (at' 61) (at' 62) (at' 63)⟩

/-- Byte `k` of the block at `i`, without checking as it runs that it is within `data`. -/
@[inline] def byteAt (data : ByteArray) (i : USize) (h : i.toNat + 64 ≤ data.size)
    (hs : data.size < USize.size) (k : USize) (hk : k.toNat < 64) : UInt8 :=
  data.uget (i + k) (by
    rw [USize.toNat_add, Nat.mod_eq_of_lt (by unfold USize.size at hs; omega)]; omega)

/-- `load`, with `byteAt`. -/
@[inline] def loadFast (data : ByteArray) (i : USize) (h : i.toNat + 64 ≤ data.size)
    (hs : data.size < USize.size) : Words :=
  let at' (k : USize) (hk : k.toNat < 64) : UInt8 := byteAt data i h hs k hk
  ⟨word (at' 0 (by simp)) (at' 1 (by simp)) (at' 2 (by simp)) (at' 3 (by simp)),
    word (at' 4 (by simp)) (at' 5 (by simp)) (at' 6 (by simp)) (at' 7 (by simp)),
    word (at' 8 (by simp)) (at' 9 (by simp)) (at' 10 (by simp)) (at' 11 (by simp)),
    word (at' 12 (by simp)) (at' 13 (by simp)) (at' 14 (by simp)) (at' 15 (by simp)),
    word (at' 16 (by simp)) (at' 17 (by simp)) (at' 18 (by simp)) (at' 19 (by simp)),
    word (at' 20 (by simp)) (at' 21 (by simp)) (at' 22 (by simp)) (at' 23 (by simp)),
    word (at' 24 (by simp)) (at' 25 (by simp)) (at' 26 (by simp)) (at' 27 (by simp)),
    word (at' 28 (by simp)) (at' 29 (by simp)) (at' 30 (by simp)) (at' 31 (by simp)),
    word (at' 32 (by simp)) (at' 33 (by simp)) (at' 34 (by simp)) (at' 35 (by simp)),
    word (at' 36 (by simp)) (at' 37 (by simp)) (at' 38 (by simp)) (at' 39 (by simp)),
    word (at' 40 (by simp)) (at' 41 (by simp)) (at' 42 (by simp)) (at' 43 (by simp)),
    word (at' 44 (by simp)) (at' 45 (by simp)) (at' 46 (by simp)) (at' 47 (by simp)),
    word (at' 48 (by simp)) (at' 49 (by simp)) (at' 50 (by simp)) (at' 51 (by simp)),
    word (at' 52 (by simp)) (at' 53 (by simp)) (at' 54 (by simp)) (at' 55 (by simp)),
    word (at' 56 (by simp)) (at' 57 (by simp)) (at' 58 (by simp)) (at' 59 (by simp)),
    word (at' 60 (by simp)) (at' 61 (by simp)) (at' 62 (by simp)) (at' 63 (by simp))⟩

/-- Compresses the `n` blocks from `i` on. -/
def blocks (data : ByteArray) : Nat → Nat → State → State
  | 0, _, s => s
  | n + 1, i, s => blocks data n (i + 64) (compress s (load data i))

/-- `blocks`, for data that fits the address space. -/
def blocksFast (data : ByteArray) (hs : data.size < USize.size) :
    (n : Nat) → (i : USize) → i.toNat + 64 * n ≤ data.size → State → State
  | 0, _, _, s => s
  | n + 1, i, h, s =>
    blocksFast data hs n (i + 64)
      (by
        have h64 : (64 : USize).toNat = 64 := by simp
        rw [USize.toNat_add, h64, Nat.mod_eq_of_lt (by unfold USize.size at hs; omega)]; omega)
      (compress s (loadFast data i (by omega) hs))

/-- A hash in progress. -/
structure Stream where
  /-- What the blocks so far were compressed to. -/
  state : State := initial
  /-- The bytes after them, fewer than a block. -/
  rest : ByteArray := .empty
  /-- How many bytes there were in all. -/
  size : Nat := 0
deriving Inhabited

/-- Compresses all blocks of `data`, whatever its size. -/
def blocksAll (data : ByteArray) (s : State) : State :=
  if hs : data.size < USize.size then
    blocksFast data hs (data.size / 64) 0 (by simp; omega) s
  else blocks data (data.size / 64) 0 s

/-- Takes in more of the message. -/
def Stream.update (s : Stream) (data : ByteArray) : Stream :=
  let all := s.rest ++ data
  { state := blocksAll all s.state
    rest := all.extract (64 * (all.size / 64)) all.size
    size := s.size + data.size }

/-- The bytes of a word, big-endian. -/
def wordBytes (w : UInt32) : List UInt8 :=
  [(w >>> 24).toUInt8, (w >>> 16).toUInt8, (w >>> 8).toUInt8, w.toUInt8]

/-- What follows a message of `size` bytes: a one bit, zeros, and its length in bits. -/
def padding (size : Nat) : ByteArray :=
  let bits := 8 * size
  ⟨((0x80 : UInt8) :: (List.replicate ((120 - (size + 1) % 64) % 64) (0 : UInt8) ++
    [(bits >>> 56).toUInt8, (bits >>> 48).toUInt8, (bits >>> 40).toUInt8, (bits >>> 32).toUInt8,
     (bits >>> 24).toUInt8, (bits >>> 16).toUInt8, (bits >>> 8).toUInt8, bits.toUInt8])).toArray⟩

/-- The hash of all of the message. -/
def Stream.finish (s : Stream) : sha256_hash :=
  let t := blocksAll (s.rest ++ padding s.size) s.state
  sha256_hash.modify_bytes default fun _ =>
    ([t.a, t.b, t.c, t.d, t.e, t.f, t.g, t.h].flatMap wordBytes).toArray

/-- The SHA-256 of `data`. -/
def hash (data : ByteArray) : sha256_hash := (({} : Stream).update data).finish

end Sha256
