module

public import Init

/-! Bytes that are part of a larger array, passed on without copying them. -/

@[expose] public section

/-- The bytes of `buffer` from `start` to `stop`. -/
structure Bytes where
  buffer : ByteArray
  start : Nat
  stop : Nat
  start_le : start ≤ stop
  stop_le : stop ≤ buffer.size

namespace Bytes

@[inline] def ofByteArray (b : ByteArray) : Bytes := ⟨b, 0, b.size, Nat.zero_le _, Nat.le_refl _⟩

instance : Inhabited Bytes := ⟨ofByteArray .empty⟩

@[inline] def size (b : Bytes) : Nat := b.stop - b.start

/-- A copy. -/
@[inline] def toByteArray (b : Bytes) : ByteArray := b.buffer.extract b.start b.stop

/-- The byte at `i`, or 0 past the end. -/
@[inline] def get (b : Bytes) (i : Nat) : UInt8 :=
  if h : b.start + i < b.stop then b.buffer[b.start + i]'(Nat.lt_of_lt_of_le h b.stop_le) else 0

/-- The bytes from `i` to `j`, as far as there are any. -/
@[inline] def slice (b : Bytes) (i j : Nat) : Bytes :=
  { buffer := b.buffer
    start := min (b.start + i) b.stop
    stop := max (min (b.start + i) b.stop) (min (b.start + j) b.stop)
    start_le := Nat.le_max_left _ _
    stop_le := by have := b.stop_le; omega }

/-- `out`, followed by these bytes. -/
@[inline] def appendTo (b : Bytes) (out : ByteArray) : ByteArray :=
  b.buffer.copySlice b.start out out.size (b.stop - b.start) false

end Bytes
