module

public import CStyle
public import model.service.Sha256

/-! The conversion around cslib-frontier's SHA-256 keeps every byte. -/

@[expose] public section

/-- The 32 bytes of `sha256 b` are the ones cslib-frontier computes, none dropped or added. -/
theorem sha256_bytes (b : blob) :
    (sha256 b).bytes.toList.map UInt8.toFin =
      (Cslib.Crypto.SHA2.sha256 (blob_bytes b)).toList := by
  rw [← Cslib.Crypto.SHA2.sha256Bytes_eq_toList, sha256, sha256_hash.bytes_modify_bytes _ _
    (by simp only [List.size_toArray, List.length_map]; exact Cslib.Crypto.SHA2.length_sha256Bytes _)]
  simp [Function.comp_def]
