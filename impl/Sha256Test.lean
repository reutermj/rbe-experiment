module

public import impl.Sha256

/-! Runs what proofs take on trust: that the processor does what Kraken says of its instructions, that the assembly is printed and
assembled right, and that compiled Lean calls it with objects as `spec.assumptions.LeanObject` has them. -/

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

/-- `bytes`, as an object of its own: the compiler makes one of two that are the same and pure, and an object that is used twice is one that
the assembly does not write to. -/
@[noinline] def fresh (n : Nat) (seed : UInt64) : IO ByteArray := return bytes n seed

/-- A state whose object is made when the program starts, and has a reference count of 0. -/
def forGood : ByteArray := Asm.encode initial

public def main : IO UInt32 := do
  let mut failed : UInt32 := 0
  -- FIPS 180-4's examples, and the message of no bytes.
  for (message, want) in [
      ("", "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"),
      ("abc", "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"),
      ("abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq",
        "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1")] do
    if hex (hash message.toUTF8) != want then
      IO.eprintln s!"wrong hash of {message.quote}"
      failed := 1
  let data ← fresh 5000 1
  -- Blocks of `data` or not, and if not by one byte, or with a sum or a product that is too large for 64 bits.
  let calls : List (USize × USize) := [(0, 0), (0, 1), (0, 78), (0, 79), (8, 78), (9, 78), (4936, 1), (4937, 1), (5000, 0), (5000, 1),
    (5001, 0), (5001, 1), (0 - 1, 0), (0 - 1, 1), (0 - 64, 1), (0 - 128, 2), (0, 0 - 1), (64, 0 - 1), (0, (1 : USize) <<< 58),
    (0, ((1 : USize) <<< 58) + 1), (1, (1 : USize) <<< 57), ((1 : USize) <<< 63, 1)]
  -- None of these calls is for the assembly, which hands them on: others have the state too, in this thread or another or for good, or it
  -- has another size. Nor is a call for blocks that are not there.
  let wrong (what : String) (i n : USize) : IO Unit := IO.eprintln s!"{what}: wrong for {n} blocks at {i}"
  let shared ← fresh 32 7
  let threads ← fresh 32 7
  let (wait : IO.Promise Unit) ← IO.Promise.new
  let other ← IO.asTask do
    let _ ← IO.wait wait.result!
    return threads
  for (i, n) in calls do
    let want := Asm.blocksPlain (← fresh 32 7) data i n
    if Asm.blocksBytes shared data i n != want || shared != (← fresh 32 7) then
      wrong "a state that is still in use" i n
      failed := 1
    if Asm.blocksBytes threads data i n != want || threads != (← fresh 32 7) then
      wrong "a state that another thread has" i n
      failed := 1
    if Asm.blocksBytes forGood data i n != Asm.blocksPlain (Asm.encode initial) data i n || forGood != Asm.encode initial then
      wrong "a state that stays for good" i n
      failed := 1
    for size in [0, 1, 31, 33, 64, 5000] do
      if Asm.blocksBytes (← fresh size 7) data i n != (← fresh size 7) then
        wrong s!"a state of {size} bytes" i n
        failed := 1
    if want == (← fresh 32 7) && Asm.blocksBytes (← fresh 32 7) data i n != want then
      wrong "blocks that are not there" i n
      failed := 1
  wait.resolve ()
  if (← IO.ofExcept other.get) != (← fresh 32 7) then
    IO.eprintln "the assembly changed what another thread has"
    failed := 1
  -- The state and the data are one object.
  for size in [32, 64, 128] do
    let both ← fresh size 7
    if Asm.blocksBytes both both 0 1 != both || both != (← fresh size 7) then
      wrong s!"one object of {size} bytes" 0 1
      failed := 1
  unless Asm.hasInstructions do
    IO.println "no SHA instructions here: the assembly is only tested for calls that it hands on"
    return failed
  for (i, n) in calls do
    if Asm.blocksBytes (← fresh 32 7) data i n != Asm.blocksPlain (← fresh 32 7) data i n then
      wrong "a state of its own" i n
      failed := 1
  for seed in [0:200] do
    let i := seed * 7
    let n := seed % 50 + 1
    let want := Asm.encode (blocks data n i (Asm.decode (← fresh 32 seed.toUInt64)))
    -- Twice in a row, the second time on what the first gave.
    let once := Asm.blocksBytes (← fresh 32 seed.toUInt64) data i.toUSize n.toUSize
    if once != want then
      wrong "a state of its own" i.toUSize n.toUSize
      failed := 1
    if Asm.blocksBytes (Asm.blocksBytes (← fresh 32 seed.toUInt64) data i.toUSize n.toUSize) data 3 2 !=
        Asm.encode (blocks data 2 3 (Asm.decode want)) then
      wrong "a state that the assembly made" 3 2
      failed := 1
  -- Data of one block and no more, and that all of this left the data as it was.
  for size in [63, 64, 65, 127, 128] do
    for n in [(1 : USize), 2] do
      if Asm.blocksBytes (← fresh 32 7) (← fresh size 3) 0 n != Asm.blocksPlain (← fresh 32 7) (← fresh size 3) 0 n then
        wrong s!"data of {size} bytes" 0 n
        failed := 1
  if data != (← fresh 5000 1) then
    IO.eprintln "the assembly changed the data"
    failed := 1
  return failed
