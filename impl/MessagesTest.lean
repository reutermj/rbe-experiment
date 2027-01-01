module

import impl.Messages
import impl.Store

/-! That the fast paths of decoding answer as the general decoder does, on messages as encoders write them, on others that mean the same,
and on damaged ones; and that digests survive encoding. -/

open Messages

def next (x : UInt64) : UInt64 := x * 6364136223846793005 + 1442695040888963407

/-- A digest that looks random, its size of up to 63 bits. -/
def digest (seed : UInt64) : Digest :=
  let a := next seed; let b := next a; let c := next b; let d := next c; let e := next d
  { hash := { storage := ⟨a ^^^ b >>> 32, b ^^^ c >>> 32, c ^^^ d >>> 32, d ^^^ e >>> 32⟩
              wf := ⟨rfl, fun _ hj h => (h ⟨Nat.zero_le _, hj⟩).elim⟩ }
    size_bytes := (if seed % 9 == 0 then 0 else e >>> (1 + seed % 63)).toInt64 }

def encode (d : Digest) : ByteArray := putDigest .empty d

public def main : IO UInt32 := do
  let mut failed : UInt32 := 0
  let mut accepted := 0
  -- SHA256; updates; absolute symlinks; blobs of up to 1 GiB; REAPI 2.0 to 2.1.
  let capabilities : ByteArray := ⟨#[0x0a, 15, 0x0a, 1, 1, 0x12, 2, 8, 1, 0x28, 2, 0x40, 128, 128, 128, 128, 4,
    0x22, 2, 8, 2, 0x2a, 4, 8, 2, 16, 1]⟩
  if encodeCapabilities (Capabilities.GetCapabilities false) != capabilities then
    IO.eprintln s!"other capabilities: {encodeCapabilities (Capabilities.GetCapabilities false)}"
    failed := 1
  for i in [0:3000] do
    let d := digest i.toUInt64
    let e := encode d
    if decodeDigest e != some d || decodeAnyDigest e != some d then
      IO.eprintln s!"digest {i} changed by encoding"
      failed := 1
    -- One byte changed, dropped or added, anywhere.
    let r := next (next i.toUInt64) >>> 33
    let k := (r % e.size.toUInt64).toNat
    for bad in [e.set! k (r >>> 8).toUInt8, e.set! k (e[k]! ^^^ 1), e.set! (k % 3) (r >>> 8).toUInt8,
        e.set! 66 (r >>> 8).toUInt8, e.extract 0 k, e.extract 0 k ++ e.extract (k + 1) e.size,
        e ++ ⟨#[(r >>> 8).toUInt8]⟩, e ++ e.extract 66 e.size, e.extract 66 e.size ++ e.extract 0 66] do
      if decodeDigest bad != decodeAnyDigest bad then
        IO.eprintln s!"digest {i}: decoders differ"
        failed := 1
      if (decodeDigest bad).isSome then accepted := accepted + 1
  if accepted < 1000 then
    IO.eprintln s!"only {accepted} changed digests were accepted: the test compares too little"
    failed := 1
  for i in [0:400] do
    let ds := ((List.range (i % 7)).map fun k => digest (100 * i + k).toUInt64).toArray
    let e := encodeDigests ds
    let sha256 : ByteArray := ⟨#[24, 1]⟩
    for request in [e, e ++ sha256] do
      if decodeFindMissingBlobs request != some ds then
        IO.eprintln s!"request {i}: wrong digests"
        failed := 1
      let missing (d : Digest) := (hash d >>> 7) % (1 + i.toUInt64 % 4) == 0
      if (← copyDigests request ds fun d => return missing d) != encodeDigests (ds.filter missing) then
        IO.eprintln s!"request {i}: wrong response"
        failed := 1
    let r := next (next i.toUInt64) >>> 33
    let k := if e.size = 0 then 0 else (r % e.size.toUInt64).toNat
    let damaged := if e.size = 0 then [] else
      [e.set! k (r >>> 8).toUInt8, e.set! 0 (r >>> 8).toUInt8, e.set! 1 (r >>> 8).toUInt8]
    for bad in [e.extract 0 k, sha256 ++ e, e ++ sha256 ++ e, e ++ ⟨#[24, 2]⟩, e ++ ⟨#[24]⟩,
        ⟨#[10, 0]⟩ ++ e, ⟨#[10, 1, 97]⟩ ++ e] ++ damaged do
      if decodeFindMissingBlobs bad != decodeAnyFindMissingBlobs bad then
        IO.eprintln s!"request {i}: decoders differ"
        failed := 1
  -- Every length of varint.
  for i in [0:64] do
    for v in [(1 : UInt64) <<< i.toUInt64, (1 : UInt64) <<< i.toUInt64 - 1] do
      let e := putVarint .empty v
      let (ok, stop, got) := Protobuf.varint_decode e e.size.toUInt64 0 0
      if !ok || got != v || stop != e.size.toUInt64 || Protobuf.varint_size v != stop then
        IO.eprintln s!"varint {v}: got {got}"
        failed := 1
  return failed
