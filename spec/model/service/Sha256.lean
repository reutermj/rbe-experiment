module

public import CStyle
public import spec.model.service.Sha256.Spec

/-! Blobs, and their SHA-256. The spec of SHA-256 is cslib-frontier's, `Cslib.Crypto.SHA2`, which takes and returns lists of bytes:
`spec.model.service.Sha256.Standard` proves that `sha256` is that. The two Lean definitions here only convert between those and the C types.
A fast SHA-256, such as assembly, has to be proved equal to it. -/

open CStyle.Ext.Lean

@[expose] public section

-- `size` bytes of data.
typedef lean struct {
  uint8_t data[];
  uint64_t size;
} blob;

typedef struct {
  uint8_t bytes[32];
} sha256_hash;

/-- The bytes of `b`: `data[0]` to `data[size - 1]`. -/
def blob_bytes (b : blob) : List Sha2.Byte :=
  (List.range b.size.toNat).map fun i => (CArray.get b.data i).toFin

/-- The SHA-256 of `b`'s bytes. Irreducible, so that proofs do not try to compute hashes. -/
@[irreducible] def sha256 (b : blob) : sha256_hash :=
  sha256_hash.modify_bytes default fun _ =>
    ((Sha2.sha256Bytes (blob_bytes b)).map UInt8.ofFin).toArray
