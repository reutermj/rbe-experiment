module

public import spec.external.reapi.Digest

/-! A map from digests to blobs, which is not C. In C it would be a hash table, whose layout depends on the order of insertions. A function
has no layout, so two maps holding the same blobs are equal, however they came to hold them. -/

@[expose] public section

structure blob_map where
  find : Digest → Option Blob

instance : Inhabited blob_map := ⟨⟨fun _ => none⟩⟩

/-- A map holding no blobs. -/
def blob_map_empty : blob_map := default

/-- Whether `m` holds a blob for `d`. -/
def blob_map_has (m : blob_map) (d : Digest) : Bool := (m.find d).isSome

/-- The blob `m` holds for `d`, or an empty one. -/
def blob_map_get (m : blob_map) (d : Digest) : Blob := (m.find d).getD default

/-- `m`, holding `b` for `d`. -/
def blob_map_put (m : blob_map) (d : Digest) (b : Blob) : blob_map :=
  ⟨fun x => if x = d then some b else m.find x⟩

/-- `m`, holding nothing for `d`. -/
def blob_map_remove (m : blob_map) (d : Digest) : blob_map :=
  ⟨fun x => if x = d then none else m.find x⟩
