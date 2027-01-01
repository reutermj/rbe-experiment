module

public import CStyle
public import spec.model.service.Digest

/-! REAPI's `ActionResult`, and the two parts of the action cache's model that are not C: a map, as in `spec.model.service.BlobMap`, and
`tree_of`. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

-- The digests in it that name blobs, and everything else in it as `rest`, encoded: paths, the exit code, symlinks, output put into the
-- message itself, and what it says of the run that made it. The server only returns that.
--
-- `rest` may name one more blob, the `root_directory_digest` of an output directory, which the server does not check. Bazel neither sets
-- nor reads it.
typedef lean struct {
  Digest output_files[];       -- the `digest` of each
  uint32_t n_output_files;
  Digest output_directories[]; -- the `tree_digest` of each
  uint32_t n_output_directories;
  bool has_stdout_digest;
  Digest stdout_digest;
  bool has_stderr_digest;
  Digest stderr_digest;
  blob rest;
} ActionResult;

-- What a blob holding a REAPI `Tree` refers to: every file in the root and in its children. Not `valid` if the blob is no encoded `Tree`.
typedef lean struct {
  bool valid;
  Digest files[];
  uint32_t n_files;
} tree_files;

/-- What the blob says as an encoded `Tree`. Decoding trees is not modelled yet, so this is a function nothing is known of: what is proved
holds whichever function it is. -/
opaque tree_of (b : blob) : tree_files

/-- A map from the digests of actions to their results. -/
structure action_map where
  find : Digest → Option ActionResult

instance : Inhabited action_map := ⟨⟨fun _ => none⟩⟩

/-- A map holding no results. -/
@[expose] def action_map_empty : action_map := default

/-- Whether `m` holds a result for `d`. -/
@[expose] def action_map_has (m : action_map) (d : Digest) : Bool := (m.find d).isSome

/-- The result `m` holds for `d`, or an empty one. -/
@[expose] def action_map_get (m : action_map) (d : Digest) : ActionResult := (m.find d).getD default

/-- `m`, holding `r` for `d`. -/
@[expose] def action_map_put (m : action_map) (d : Digest) (r : ActionResult) : action_map :=
  ⟨fun x => if x = d then some r else m.find x⟩

/-- `m` without the result for `d`. -/
@[expose] def action_map_remove (m : action_map) (d : Digest) : action_map :=
  ⟨fun x => if x = d then none else m.find x⟩
