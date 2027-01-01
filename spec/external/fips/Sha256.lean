module

public import CStyle
public import spec.external.reapi.Blob
public import spec.external.fips.Sha256.Spec

/-! # SHA-256

The hash of a blob. What SHA-256 is comes from cslib-frontier, `Cslib.Crypto.SHA2`, which takes and returns lists of bytes. The two
definitions in Lean here only convert between those lists and the C types, and `spec.external.fips.Sha256.Standard` proves that `sha256` is
the standard one. A fast SHA-256, such as assembly, has to be proved equal to it. -/

open CStyle.Ext.Lean

@[expose] public section

-- A SHA-256: 32 bytes.
typedef struct {
  uint8_t bytes[32];
} sha256_hash;

/-- The bytes of `b`: `data[0]` to `data[size - 1]`. -/
def blob_bytes (b : Blob) : List Sha2.Byte :=
  (List.range b.size.toNat).map fun i => (CArray.get b.data i).toFin

/-- The SHA-256 of `b`'s bytes. Irreducible, so that proofs do not try to compute hashes. -/
@[irreducible] def sha256 (b : Blob) : sha256_hash :=
  sha256_hash.modify_bytes default fun _ =>
    ((Sha2.sha256Bytes (blob_bytes b)).map UInt8.ofFin).toArray
