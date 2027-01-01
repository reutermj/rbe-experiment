module

public import Kraken.SeparationMem

/-! Where compiled Lean has the parts of a `ByteArray` in memory, on a processor of 64 bits with the lowest byte first.

An array of bytes is an object: a header with a reference count, then its size, then its capacity, which is how many bytes it has room
for, and then its bytes, one after the other. The assembly does not use the capacity. For an object at address 1000 whose count is 1 and
whose bytes are 7 and 8:

| Address | Bytes | What it is |
|---|---|---|
| 1000 | 1, 0, 0, 0 | the count |
| 1008 | 2, 0, 0, 0, 0, 0, 0, 0 | the size |
| 1016 | 8 bytes | the capacity, which the assembly does not use |
| 1024 | 7, 8 | the bytes |

Why: the assembly of `impl.asm.Sha256` reads and writes objects there, so what is proved of it holds as far as this is right. The source is
`lean.h` of Lean 4.37.0, and the line numbers are its. The build compares the three numbers and the sizes of the fields with that file:
`impl.asm.PrintLayout` makes static assertions of them for the C compiler.

Not covered: the build cannot compare what a count of 1 means. That is believed. -/

@[expose] public section

open Std.ExtHashMap

namespace LeanObject

/-- An object has its reference count in its first 4 bytes, as a signed number. If a function is handed an
object to own, and the count is 1, then:
1. The function has the only reference to the object that there is, in any thread.
2. So it may change the object.
3. And the object is no other argument of the same call.

This is only so of an object that the function owns. One that it borrows, as `blocksBytes` does `data`, may have a count of 1 while the
caller goes on using it, and may be passed twice. So the assembly never changes `data`, whatever its count is.

Why: it is `m_rc` of `lean_object` (lines 179 to 184), which an array of bytes begins with (line 233). `lean_is_exclusive` (lines 783 to
789) is what Lean itself asks before it changes an object in place.

Not covered: an object with another count may have one owner too. One that was marked for several threads counts below 0, and has -1 when
one owner is left, and one that stays for good has 0 (lines 151 to 153). Nothing here says that those may be changed. -/
def rcOffset : Nat := 0

/-- An array of bytes has its size at byte 8, in 8 bytes.

Why: it is `m_size` of `lean_sarray_object` (line 234). -/
def sizeOffset : Nat := 8

/-- The bytes of an array begin at byte 24.

Why: they are `m_data` of `lean_sarray_object` (line 236). -/
def dataOffset : Nat := 24

/-- The part of memory with the reference count of the object at `a`: these 4 bytes, and no others, and they say `count`.

Why: it is a part of its own because other threads may change the count of an object that they have too, and the rest stays. -/
def HasCount (a : BitVec 64) (count : Int32) : DataMem → Prop := Eq ((Int.toBytes 4 count.toInt).At (a + .ofNat 64 rcOffset))

/-- The part of memory with the size and the bytes of the array at `a`, which is `b`:
1. The size is one that 8 bytes can hold.
2. The 8 bytes of the size say how many bytes `b` has.
3. The bytes of `b` follow from byte 24 on.

Not covered: the rest of the header, which says what kind of object it is, and the room after the last byte. They are not in this part. -/
def HasBytes (a : BitVec 64) (b : ByteArray) : DataMem → Prop := fun m =>
  b.size < 2 ^ 64 ∧
    (Eq ((Int.toBytes 8 b.size).At (a + .ofNat 64 sizeOffset)) ⋆ Eq (b.data.toList.At (a + .ofNat 64 dataOffset))) m

end LeanObject
