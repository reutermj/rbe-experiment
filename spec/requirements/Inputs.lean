module

public import CStyle
public import spec.external.reapi.Cas
public import spec.external.reapi.Action

/-! # The inputs of an action

What an action needs is a tree of directories, its input root. Our server looks for all of it before it runs the action. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

-- The most directories that an action's inputs may have, each counted as often as it is referred to. The server keeps them in memory while
-- it sets the action up.
const uint32_t MAX_INPUT_DIRECTORIES = 100000;

-- The number above is between 100,000 and 10 million.
--
-- Why: our choice. There has to be one, as a small tree can refer to the same directory again and again. It is a range, as no document
-- promises the number.
--
-- Not covered: who is refused by it. See `Inputs.check`, and the rules for `Execute` that use it.
bool prop_the_most_input_directories_are_100000_to_10_million(void) {
  return MAX_INPUT_DIRECTORIES >= 100000 && MAX_INPUT_DIRECTORIES <= 10000000;
}

enum inputs_status {
  INPUTS_COMPLETE, -- every directory and every file can be read
  INPUTS_MISSING,  -- one of them cannot be read
  INPUTS_INVALID   -- a blob that should be a directory is none, or there are too many directories
};

namespace Inputs

open cas_server

variable {Server : Type} [cas_server Server]

-- Looks at all that is below a directory, `root`. The first thing that is wrong settles the answer:
--
-- 1. It reads a directory. If that cannot be read, it is `missing`.
-- 2. It looks for the files in it. If one cannot be read, that is `missing`.
-- 3. It goes on with the directories in it, and then with what is left.
--
-- `count` is how many directories were found by then, read or not, and one more than allowed if they are too many.
enum inputs_status check<const Server *server>(Digest root, Digest *missing, uint32_t *count) {
  -- The directories to read, the next one last.
  Digest stack[] = malloc(sizeof(Digest) * MAX_INPUT_DIRECTORIES);
  stack[0] = root;
  *count = 1;
  for (uint32_t i = 0; i < *count; i += 1) {
    uint32_t left = *count - i - 1;
    Digest at = stack[left];
    Blob b = {};
    if (Cas.read_whole<server>(at, &b) != RPC_OK) {
      *missing = at;
      return INPUTS_MISSING;
    }
    directory_message directory = directory_of(b);
    if (!directory.valid) return INPUTS_INVALID;
    for (uint32_t j = 0; j < directory.n_files; j += 1) {
      if (!Cas.can_be_read<server>(directory.files[j])) {
        *missing = directory.files[j];
        return INPUTS_MISSING;
      }
    }
    if (directory.n_directories > MAX_INPUT_DIRECTORIES - *count) {
      *count = MAX_INPUT_DIRECTORIES + 1;
      return INPUTS_INVALID;
    }
    for (uint32_t j = 0; j < directory.n_directories; j += 1) {
      stack[left + j] = directory.directories[directory.n_directories - 1 - j];
    }
    *count += directory.n_directories;
  }
  return INPUTS_COMPLETE;
}

-- What the answer is, without which blob is missing and how many directories there are.
enum inputs_status status<const Server *server>(Digest root) {
  Digest missing = {};
  uint32_t count = 0;
  return check<server>(root, &missing, &count);
}

end Inputs
