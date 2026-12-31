module

public import impl.Bytes

/-! What the operations of `Bytes` do, in terms of the copy that `toByteArray` makes. -/

public section

namespace Bytes

theorem size_eq (b : Bytes) : b.toByteArray.size = b.size := by
  have := b.stop_le
  simp only [toByteArray, ByteArray.size_extract, size]
  omega

theorem toByteArray_ofByteArray (b : ByteArray) : (ofByteArray b).toByteArray = b := by
  simp [toByteArray, ofByteArray]

theorem appendTo_eq (b : Bytes) (out : ByteArray) : b.appendTo out = out ++ b.toByteArray := by
  have h1 := b.stop_le
  have h2 := b.start_le
  rw [appendTo, ByteArray.copySlice_eq_append, show b.start + (b.stop - b.start) = b.stop by omega]
  apply ByteArray.ext
  simp [toByteArray]

end Bytes
