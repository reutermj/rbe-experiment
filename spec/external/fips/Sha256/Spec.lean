/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE beside this one.
Authors: Samuel Schlesinger
-/
module

public import Init

/-! SHA-256 as cslib-frontier has it (`Cslib.Crypto.SHA2`), copied, so that what needs it does not need
the thousand modules of Mathlib that cslib-frontier does. `spec.external.fips.Sha256.Standard` proves that it
is the same: read cslib-frontier's, and not this. -/

@[expose] public section

namespace Sha2

/-- A byte, as a number. -/
abbrev Byte := Fin (2 ^ 8)

/-- Truncate a natural number to its low 8 bits as a `Byte`. -/
def toByte (n : Nat) : Byte :=
  ⟨n &&& 0xff, by have := Nat.and_le_right (n := n) (m := 0xff); omega⟩

/-- Accumulator loop encoding the low `8 * k` bits of `v` in big-endian byte order. -/
def natBytesBEAux : Nat → Nat → List Byte → List Byte
  | 0, _, acc => acc
  | k + 1, v, acc => natBytesBEAux k (v >>> 8) (toByte v :: acc)

/-- Encode the low `8 * n` bits of `value` as `n` big-endian bytes. -/
def natBytesBE (n value : Nat) : List Byte :=
  natBytesBEAux n value []

/-- The 64 SHA-256 round constants (FIPS 180-4, Section 4.2.2) as raw 32-bit naturals. -/
def sha256KNat : List Nat :=
  [0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5,
    0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
    0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3,
    0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
    0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc,
    0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
    0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
    0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
    0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13,
    0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
    0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3,
    0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
    0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5,
    0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
    0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208,
    0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2]

/-- The SHA-256 initial hash words (FIPS 180-4, Section 5.3.3) as raw 32-bit naturals. -/
def sha256InitNat : List Nat :=
  [0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
    0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19]

/-- Expand a reversed 16-word SHA-256 block into the 64-word message schedule.
Precondition: every word in `rev` is a 32-bit natural (`< 2 ^ 32`), so the unmasked logical right
shifts `w15 >>> 3` and `w2 >>> 10` match 32-bit `BitVec` right shifts. -/
def sha256ScheduleRev : Nat → List Nat → List Nat
  | 0, rev => rev.reverse
  | n + 1, rev =>
    match rev with
    | w1 :: w2 :: w3 :: w4 :: w5 :: w6 :: w7 :: w8 ::
      w9 :: w10 :: w11 :: w12 :: w13 :: w14 :: w15 :: w16 :: rest =>
      let s0 := (((w15 >>> 7) ||| (w15 <<< 25)) &&& 0xffffffff) ^^^
        (((w15 >>> 18) ||| (w15 <<< 14)) &&& 0xffffffff) ^^^ (w15 >>> 3)
      let s1 := (((w2 >>> 17) ||| (w2 <<< 15)) &&& 0xffffffff) ^^^
        (((w2 >>> 19) ||| (w2 <<< 13)) &&& 0xffffffff) ^^^ (w2 >>> 10)
      let w := (s1 + w7 + s0 + w16) &&& 0xffffffff
      sha256ScheduleRev n
        (w :: w1 :: w2 :: w3 :: w4 :: w5 :: w6 :: w7 :: w8 ::
          w9 :: w10 :: w11 :: w12 :: w13 :: w14 :: w15 :: w16 :: rest)
    | _ => rev.reverse

/-- Run the SHA-256 compression rounds on eight 32-bit working variables.
Precondition: all working variables, constants, and schedule words are `< 2 ^ 32`. -/
def sha256Rounds : Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → List Nat → List Nat → List Nat
  | a, b, c, d, e, f, g, h, k :: ks, w :: ws =>
    let s1 := (((e >>> 6) ||| (e <<< 26)) &&& 0xffffffff) ^^^
      (((e >>> 11) ||| (e <<< 21)) &&& 0xffffffff) ^^^
      (((e >>> 25) ||| (e <<< 7)) &&& 0xffffffff)
    let ch := (e &&& f) ^^^ ((e ^^^ 0xffffffff) &&& g)
    let t1 := (h + s1 + ch + k + w) &&& 0xffffffff
    let s0 := (((a >>> 2) ||| (a <<< 30)) &&& 0xffffffff) ^^^
      (((a >>> 13) ||| (a <<< 19)) &&& 0xffffffff) ^^^
      (((a >>> 22) ||| (a <<< 10)) &&& 0xffffffff)
    let maj := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
    let t2 := (s0 + maj) &&& 0xffffffff
    sha256Rounds ((t1 + t2) &&& 0xffffffff) a b c ((d + t1) &&& 0xffffffff) e f g ks ws
  | a, b, c, d, e, f, g, h, _, _ => [a, b, c, d, e, f, g, h]

/-- One SHA-256 block compression on raw 32-bit state words and a reversed 16-word block. -/
def sha256CompressNat (st : List Nat) (w16rev : List Nat) : List Nat :=
  match st with
  | [a, b, c, d, e, f, g, h] =>
    let ws := sha256ScheduleRev 48 w16rev
    match sha256Rounds a b c d e f g h sha256KNat ws with
    | [a', b', c', d', e', f', g', h'] =>
      [(a + a') &&& 0xffffffff, (b + b') &&& 0xffffffff,
        (c + c') &&& 0xffffffff, (d + d') &&& 0xffffffff,
        (e + e') &&& 0xffffffff, (f + f') &&& 0xffffffff,
        (g + g') &&& 0xffffffff, (h + h') &&& 0xffffffff]
    | _ => st
  | _ => st

/-- Parse `n` big-endian 32-bit words from a byte list into a reversed accumulator. -/
def takeWords32Rev : Nat → List Byte → List Nat → List Nat × List Byte
  | 0, bs, acc => (acc, bs)
  | n + 1, b0 :: b1 :: b2 :: b3 :: rest, acc =>
    let w := (b0.val <<< 24) ||| (b1.val <<< 16) ||| (b2.val <<< 8) ||| b3.val
    takeWords32Rev n rest (w :: acc)
  | _, bs, acc => (acc, bs)

/-- Iterate SHA-256 block compression over `n` consecutive 64-byte blocks. -/
def sha256BlocksLoop : Nat → List Nat → List Byte → List Nat
  | 0, st, _ => st
  | n + 1, st, bs =>
    let (w16rev, rest) := takeWords32Rev 16 bs []
    sha256BlocksLoop n (sha256CompressNat st w16rev) rest

/-- Serialize one 32-bit word as four big-endian bytes. -/
def word32ToBytes (w : Nat) : List Byte :=
  [toByte (w >>> 24), toByte (w >>> 16), toByte (w >>> 8), toByte w]

/-- Byte-aligned SHA-256 padding from FIPS 180-4, Section 5.1.1. -/
def sha256Pad (input : List Byte) : List Byte :=
  let zeroBytes := (56 + 64 - (input.length + 1) % 64) % 64
  input ++ [0x80] ++ List.replicate zeroBytes 0 ++ natBytesBE 8 (8 * input.length)

/-- The 32 bytes of the SHA-256 digest as a list. Execution computes the hash state once. -/
def sha256Bytes (input : List Byte) : List Byte :=
  let padded := sha256Pad input
  (sha256BlocksLoop (padded.length / 64) sha256InitNat padded).flatMap
    word32ToBytes

end Sha2
