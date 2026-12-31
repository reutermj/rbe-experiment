module

public import impl.Sha256

/-! Runs what proofs take on trust: that the processor does what `spec.assumptions.X86` says of its instructions, that the assembly is
printed right, and that `impl/asm/sha256.c` calls it as `impl.asm.Sha256.Call` says. -/

open Sha256

def hex (h : sha256_hash) : String :=
  let digits := "0123456789abcdef".toList.toArray
  String.join (h.bytes.toList.map fun b => s!"{digits[b.toNat / 16]!}{digits[b.toNat % 16]!}")

/-- Bytes that look random. -/
def bytes (n : Nat) (seed : UInt64) : ByteArray := Id.run do
  let mut x := seed
  let mut out := ByteArray.emptyWithCapacity n
  for _ in [0:n] do
    x := x * 6364136223846793005 + 1442695040888963407
    out := out.push (x >>> 56).toUInt8
  return out

public def main : IO UInt32 := do
  let mut failed := 0
  -- FIPS 180-4's examples, and the message of no bytes.
  for (message, want) in [
      ("", "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"),
      ("abc", "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"),
      ("abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq",
        "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1")] do
    if hex (hash message.toUTF8) != want then
      IO.eprintln s!"wrong hash of {message.quote}"
      failed := 1
  unless Asm.hasInstructions () do
    IO.println "no SHA instructions here: the assembly is not tested"
    return failed
  let data := bytes 5000 1
  for seed in [0:200] do
    let state := Asm.decode (bytes 32 seed.toUInt64)
    let encoded := Asm.encode state
    let i := seed * 7
    let n := seed % 50 + 1
    let got := Asm.blocksBytes encoded data i.toUSize n.toUSize
    if got != Asm.encode (blocks data n i state) then
      IO.eprintln s!"the assembly is wrong for {n} blocks at {i}"
      failed := 1
    -- The state was still in use.
    if encoded != Asm.encode state then
      IO.eprintln "the assembly changed a state it shares"
      failed := 1
  -- None of these are blocks of `data`.
  let state := bytes 32 7
  for (i, n) in [((0 : USize), (0 : USize)), (0, 79), (5000, 1), (4937, 1), (0 - 1, 1), (0, 0 - 1),
      (0, (1 : USize) <<< 58)] do
    if Asm.blocksBytes state data i n != state then
      IO.eprintln s!"compressed {n} blocks at {i}"
      failed := 1
  if Asm.blocksBytes (bytes 31 7) data 0 1 != bytes 31 7 then
    IO.eprintln "compressed into a state of 31 bytes"
    failed := 1
  return failed
