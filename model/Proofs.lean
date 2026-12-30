module

public import CStyle

/-! Facts about C integers and byte arrays that the proofs share. -/

@[expose] public section

theorem lt_succ_u32 {i j n : UInt32} (hi : i < n) (hj : j < i + 1) : j < i ∨ j = i := by
  have h1 := UInt32.lt_iff_toNat_lt.mp hi
  have h2 := UInt32.lt_iff_toNat_lt.mp hj
  have h3 := UInt32.toNat_lt n
  rw [UInt32.toNat_add] at h2
  simp at h2
  rcases (by omega : j.toNat < i.toNat ∨ j.toNat = i.toNat) with h | h
  · exact .inl (UInt32.lt_iff_toNat_lt.mpr h)
  · exact .inr (UInt32.toNat_inj.mp h)

theorem succ_u32 {i n : UInt32} (hi : i < n) : (i + 1).toNat = i.toNat + 1 ∧ i + 1 ≤ n := by
  have h1 := UInt32.lt_iff_toNat_lt.mp hi
  have h3 := UInt32.toNat_lt n
  have h : (i + 1).toNat = i.toNat + 1 := by rw [UInt32.toNat_add]; simp; omega
  exact ⟨h, UInt32.le_iff_toNat_le.mpr (by omega)⟩

theorem succ_u64 {i n : UInt64} (hi : i < n) : (i + 1).toNat = i.toNat + 1 ∧ i + 1 ≤ n := by
  have h1 := UInt64.lt_iff_toNat_lt.mp hi
  have h3 := UInt64.toNat_lt n
  have h : (i + 1).toNat = i.toNat + 1 := by rw [UInt64.toNat_add]; simp; omega
  exact ⟨h, UInt64.le_iff_toNat_le.mpr (by omega)⟩

theorem bytes_get_modify (a : ByteArray) (i j : Nat) (f : UInt8 → UInt8) (hj : j < a.size) :
    CArray.get (CArray.modify a i f) j = if i = j then f (CArray.get a j) else CArray.get a j := by
  have hd (b : ByteArray) (k : Nat) : b.get! k = b.data[k]! := by cases b; rfl
  have hs : (a.set! i (f (a.get! i))).data = a.data.set! i (f (a.get! i)) := by cases a; rfl
  have hj' : j < a.data.size := hj
  show (a.set! i (f (a.get! i))).get! j = if i = j then f (a.get! j) else a.get! j
  rw [hd, hs, Array.set!_eq_setIfInBounds, getElem!_pos _ j (by simpa using hj'),
    Array.getElem_setIfInBounds hj']
  split
  · next h => subst h; rfl
  · rw [hd, getElem!_pos _ j hj']

theorem bytes_size_modify (a : ByteArray) (i : Nat) (f : UInt8 → UInt8) :
    (CArray.modify a i f : ByteArray).size = a.size := ByteArray.size_set! ..

theorem bytes_size_zeros (n : Nat) : (CHeapArray.zeros n : ByteArray).size = n := by
  show (Array.replicate n (0 : UInt8)).size = n
  simp

theorem lt_succ_u64 {i j n : UInt64} (hi : i < n) (hj : j < i + 1) : j < i ∨ j = i := by
  have h1 := UInt64.lt_iff_toNat_lt.mp hj
  rw [(succ_u64 hi).1] at h1
  rcases (by omega : j.toNat < i.toNat ∨ j.toNat = i.toNat) with h | h
  · exact .inl (UInt64.lt_iff_toNat_lt.mpr h)
  · exact .inr (UInt64.toNat_inj.mp h)
