module

public import CStyle
public import spec.requirements.Execution

/-! What the helpers mean that `spec.requirements.Execution` is written with. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

-- `cas_has` says whether a blob can be read.
bool prop_cas_has_says_if_it_can_be_read(blob_map cas, Digest d) {
  blob b = {};
  return cas_has<&cas>(d) == (read_whole<&cas>(d, &b) == RPC_OK);
}

-- What `inputs_check` answers for a directory, from what it answers for those in it. So it is right
-- for any tree, from the bottom up:
--
-- - `MISSING`, with its digest, if the directory cannot be read, or else a file in it: the first.
-- - What it answers for the first directory in it that is not complete.
-- - `COMPLETE` if there is none.
-- - But `INVALID` if there are too many directories. `count` is how many were found: this one, all
--   below those that are complete, what was found below the one that is not, and those after it. A
--   directory counts as often as it is referred to.
--
-- What was `before` in `missing` stays if nothing is.
bool prop_inputs_check_goes_through_a_directory(blob_map cas, Digest root, Digest before,
    uint32_t old) {
  Digest missing = before;
  uint32_t count = old;
  enum inputs_status status = inputs_check<&cas>(root, &missing, &count);

  blob b = {};
  if (read_whole<&cas>(root, &b) != RPC_OK) {
    return status == INPUTS_MISSING && digest_equal(missing, root) && count == 1;
  }
  directory_message directory = directory_of(b);
  if (!directory.valid) {
    return status == INPUTS_INVALID && digest_equal(missing, before) && count == 1;
  }
  for (uint32_t i = 0; i < directory.n_files; i += 1) {
    if (!cas_has<&cas>(directory.files[i])) {
      return status == INPUTS_MISSING && digest_equal(missing, directory.files[i]) && count == 1;
    }
  }

  enum inputs_status want = INPUTS_COMPLETE;
  Digest want_missing = before;
  uint64_t total = 1;
  for (uint32_t i = 0; i < directory.n_directories; i += 1) {
    if (want != INPUTS_COMPLETE) {
      total += 1;
    } else {
      uint32_t below = 0;
      want = inputs_check<&cas>(directory.directories[i], &want_missing, &below);
      total += below;
    }
  }
  if (total > MAX_INPUT_DIRECTORIES) {
    return status == INPUTS_INVALID && digest_equal(missing, before)
        && count == MAX_INPUT_DIRECTORIES + 1;
  }
  return status == want && digest_equal(missing, want_missing) && count == total;
}
