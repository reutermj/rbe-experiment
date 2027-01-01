module

public import CStyle
public import spec.external.reapi.Cas

/-! # Trees

What an action leaves in an output directory is one blob, a `Tree`. It lists the directory and all that are in it, and the digests of the
files there. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

-- What a blob says as an encoded REAPI `Tree`: the digests of the files in all of its directories. Not `valid` if it is no encoded `Tree`.
--
-- Left out: names, symlinks, and which files can be executed.
typedef lean struct {
  bool valid;
  Digest files[];
  uint32_t n_files;
} tree_files;

/-- What the blob says as an encoded `Tree`. This does not say how a tree is encoded, so it is a function that nothing is known of: what is
proved holds whichever function it is. -/
opaque tree_of (b : Blob) : tree_files

open cas_server

variable {Server : Type} [cas_server Server]

namespace Cas

-- Whether all of `n` blobs can be read.
bool can_all_be_read<const Server *server>(const Digest digests[], uint32_t n) {
  for (uint32_t i = 0; i < n; i += 1) {
    if (!can_be_read<server>(digests[i])) return false;
  }
  return true;
}

end Cas

namespace Tree

-- A tree is complete on a server if it can be read, is an encoded `Tree`, and every file in it can be read.
bool is_complete<const Server *server>(Digest d) {
  Blob b = {};
  if (Cas.read_whole<server>(d, &b) != RPC_OK) return false;
  tree_files tree = tree_of(b);
  return tree.valid && Cas.can_all_be_read<server>(tree.files, tree.n_files);
}

-- Whether all of `n` trees are complete.
bool are_complete<const Server *server>(const Digest digests[], uint32_t n) {
  for (uint32_t i = 0; i < n; i += 1) {
    if (!is_complete<server>(digests[i])) return false;
  }
  return true;
}

end Tree
