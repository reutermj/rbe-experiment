module

public import CStyle
public import spec.external.reapi.Tree

/-! # Action results

What came of an action: which files and directories it made, what it wrote, and its exit code. The files themselves are blobs of the CAS,
which the result names by their digests. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

-- REAPI's `ActionResult`. The digests in it that name blobs have fields. All else is in `rest`, encoded: paths, the exit code, symlinks,
-- output that is in the message itself, and what it says of the run that made it. A server only hands that on.
--
-- `rest` may name one more blob, the `root_directory_digest` of an output directory. Bazel neither sets nor reads it, and our server does
-- not check whether that blob is there.
typedef lean struct {
  Digest output_files[];       -- the `digest` of each
  uint32_t n_output_files;
  Digest output_directories[]; -- the `tree_digest` of each, which names a `Tree`
  uint32_t n_output_directories;
  bool has_stdout_digest;      -- whether the next field is set
  Digest stdout_digest;
  bool has_stderr_digest;      -- whether the next field is set
  Digest stderr_digest;
  Blob rest;
} ActionResult;

namespace ActionResult

-- Two results are the same if they say the same. A digest that is not set does not matter.
bool is_same(ActionResult a, ActionResult b) {
  if (a.has_stdout_digest != b.has_stdout_digest || a.has_stderr_digest != b.has_stderr_digest) return false;
  if (a.has_stdout_digest && !Digest.is_same(a.stdout_digest, b.stdout_digest)) return false;
  if (a.has_stderr_digest && !Digest.is_same(a.stderr_digest, b.stderr_digest)) return false;
  return Digest.are_same(a.output_files, a.n_output_files, b.output_files, b.n_output_files)
      && Digest.are_same(a.output_directories, a.n_output_directories, b.output_directories, b.n_output_directories)
      && Blob.is_same(a.rest, b.rest);
}

variable {Server : Type} [cas_server Server]

-- A result is complete on a server if every blob that it refers to can be read: stdout, stderr, the output files, and the output
-- directories with the files in them.
--
-- Example: after one of the output files was evicted, a result is not complete any more. It is again when somebody uploads that file.
bool is_complete<const Server *server>(ActionResult result) {
  if (result.has_stdout_digest && !Cas.can_be_read<server>(result.stdout_digest)) return false;
  if (result.has_stderr_digest && !Cas.can_be_read<server>(result.stderr_digest)) return false;
  return Cas.can_all_be_read<server>(result.output_files, result.n_output_files)
      && Tree.are_complete<server>(result.output_directories, result.n_output_directories);
}

end ActionResult
