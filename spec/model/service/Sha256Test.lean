module

import CStyle
import spec.model.service.Sha256

/-! `sha256` on known hashes: that blobs are converted right for cslib-frontier's SHA-256, and a check
of that spec itself, on lengths on both sides of where the padding needs another block. -/

/-- The hash in hexadecimal. -/
def hex (h : sha256_hash) : String :=
  String.join <| h.bytes.toList.map fun byte =>
    let digits := String.ofList (Nat.toDigits 16 byte.toNat)
    "".pushn '0' (2 - digits.length) ++ digits

def ofBytes (data : ByteArray) : blob := { data, size := data.size.toUInt64 }

/-- `n` times the letter a. -/
def as (n : Nat) : ByteArray := ("".pushn 'a' n).toUTF8

def cases : List (String × ByteArray × String) := [
  ("the empty message", "".toUTF8,
    "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"),
  ("abc", "abc".toUTF8,
    "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"),
  ("two blocks", "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq".toUTF8,
    "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"),
  -- Not from FIPS 180-4: computed with Python's hashlib.
  ("55 bytes", as 55, "9f4390f8d30c2dd92ec9f095b65e2b9ae9b0a925a5258e241c9f1e910f734318"),
  ("56 bytes", as 56, "b35439a4ac6f0948b6d6f9e3c6af0f5f590ce20f1bde7090ef7970686ec6738a"),
  ("64 bytes", as 64, "ffe054fe7ae0cb6dc65c3af9b61d5209f439851db43d0ba5997337df154668eb"),
  ("1000 bytes", as 1000, "41edece42d63e8d9bf515a9ba6932e1c20cbc9f5a5d134645adb5db1b9737ea3"),
  ("a million bytes", as 1000000, "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0")]

public def main : IO UInt32 := do
  let mut failed := 0
  for (name, data, want) in cases do
    let got := hex (sha256 (ofBytes data))
    if got != want then
      IO.eprintln s!"{name}: got {got}, want {want}"
      failed := 1
  return failed
