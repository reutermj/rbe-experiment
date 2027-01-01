module

public import CStyle
public import impl.Messages

/-! What is proved of reading a SHA-256 that is written as 64 hexadecimal digits, as it is in the digest of a message and in the
name of a blob: `Messages.hashAt` in `impl.Messages`, which reads eight digits at a time with the arithmetic of `impl.Hex`
where all 64 are there. Each property holds for every argument: any bytes, and any place in them.

Not proved: who is handed the bytes and the place. The rest of `impl.Messages`, which finds a hash in a message, is tested only,
and so is writing a hash as digits.

There is no witness: the first property says something of every case, and the second is about each hash that the first says
is read. `impl.MessagesTest` has examples. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

/-- Some bytes, as they come from a client. -/
abbrev text_bytes := ByteArray

namespace Hex

/-! ## The words of the properties -/

/-- The byte at a place, and 0 for a place after the last. The place is `start + k`. -/
def byte_at (hex : text_bytes) (start k : UInt64) : UInt8 := hex[start.toNat + k.toNat]!

/-- Whether a byte is a hexadecimal digit in lowercase: `0` to `9` are the bytes 48 to 57, and `a` to `f` are 97 to 102. Then
the number that such a digit stands for, from 0 to 15. -/
def is_digit_of_hash (c : UInt8) : Bool := (48 ≤ c && c ≤ 57) || (97 ≤ c && c ≤ 102)
def value_of_digit (c : UInt8) : UInt8 := if c ≤ 57 then c - 48 else c - 87

/-- The byte that two digits stand for, the first one for its higher half. -/
def byte_of_digits (first second : UInt8) : UInt8 := 16 * value_of_digit first + value_of_digit second

/-- Whether the 64 bytes from a place on are all digits. -/
def are_64_digits (hex : text_bytes) (start : UInt64) : Bool := (List.range 64).all fun k => is_digit_of_hash hex[start.toNat + k]!

/-! ## What the properties ask of the Lean code -/

/-- Whether a hash is read at a place, and the hash that is read there: any, if none is. -/
def hash_is_read (hex : text_bytes) (start : UInt64) : Bool := (Messages.hashAt hex start.toNat).isSome
def hash_read (hex : text_bytes) (start : UInt64) : sha256_hash := (Messages.hashAt hex start.toNat).getD default

end Hex

open Hex

/-! ## Reading a hash -/

-- If there are 64 digits at the place, a hash is read. If there are not, none is: an uppercase letter or any other byte among them is no
-- digit, and there are too few if the bytes end before the last of them.
bool prop_a_hash_is_read_if_there_are_64_digits(text_bytes hex, uint64_t start) {
  return hash_is_read(hex, start) == are_64_digits(hex, start);
}

-- Each byte of the hash that is read is what two digits stand for: byte `k` is the digits `2 * k` and `2 * k + 1`. For example, "3f" is the
-- byte 63.
bool prop_each_byte_of_the_hash_is_two_digits(text_bytes hex, uint64_t start, uint64_t k) {
  if (!hash_is_read(hex, start) || k >= 32) return true;
  return hash_read(hex, start).bytes[k] == byte_of_digits(byte_at(hex, start, 2 * k), byte_at(hex, start, 2 * k + 1));
}
