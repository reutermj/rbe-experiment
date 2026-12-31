module

public import CStyle
public import reapi.Execution

/-! What the helpers mean that `reapi.Execution` and other properties are written with. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

-- `cas_has` says whether a blob can be read.
bool prop_cas_has_says_if_it_can_be_read(blob_map cas, Digest d) {
  blob b = {};
  return cas_has<&cas>(d) == (read_whole<&cas>(d, &b) == RPC_OK);
}

-- `directory_below` stays at the root for no steps, and for `n + 1` goes where `n` lead and then
-- one more. If there is no such directory, what was `before` in its last argument stays.
bool prop_directory_below_takes_every_step(blob_map cas, Digest root, const uint32_t path[],
    uint32_t n, Digest before) {
  Digest at = before;
  if (!directory_below<&cas>(root, path, 0, &at) || !digest_equal(at, root)) return false;
  if (n == 0xffffffff) return true; -- no room for one more
  Digest next = before;
  bool more = directory_below<&cas>(root, path, n + 1, &next);
  bool stays = !more && digest_equal(next, before);

  if (!directory_below<&cas>(root, path, n, &at)) return stays;
  blob b = {};
  if (read_whole<&cas>(at, &b) != RPC_OK) return stays;
  directory_message directory = directory_of(b);
  if (path[n] >= directory.n_directories) return stays;
  return more && digest_equal(next, directory.directories[path[n]]);
}
