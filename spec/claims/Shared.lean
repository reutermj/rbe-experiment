module

public import CStyle
public import spec.claims.Shared.History
public import spec.claims.Shared.Rules

/-! What is proved of the input files that a machine keeps for its next actions. `impl.Shared` has them in a directory, and an action gets
links to them. It knows which there are, and each change of that says which files are not kept any more. Those it removes.

Here some changes were made, one after the other, as each is made under a lock. At first nothing is kept.

Not proved:

- That the files are as it knows them. It looks at the size, the time and the permissions of each that it gives to an action.
- That it removes those that it is to remove. They take space until then, and those that an action has a link to until that is gone, too.
- That it asks how much space is free after each file that it keeps, and that the system says so. If files are too much, those that were
  not used for longest are to be removed, and it asks once more. If they still are, so are the others.

Not covered: for how long a file is kept. One that is not is copied for each action, which takes longer, but all it gives is right. The
example at the end has some that are kept, and `//impl:execution_test` has actions that get links to what the one before had. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

/-- A file that may be kept: its digest, whether it can be executed, its size, and what else `impl.Shared` knows of it. -/
abbrev kept_file := Shared.Kept

/-- A change: a file is added, or used, or forgotten, or all that was not used for some time is. And some changes, the first one first. -/
abbrev change := Shared.Op
abbrev changes := List Shared.Op

deriving instance DecidableEq for IO.FS.SystemTime, Shared.Kept

namespace Shared

/-! ## What the properties ask of the Lean code -/

/-- The files that are kept after some changes. Whether a file is one of them. What they take, and how many they are. -/
def files_kept (made : changes) : List kept_file := (after made).young.all ++ (after made).old.all
def is_kept (made : changes) (file : kept_file) : Bool := (files_kept made).contains file
def take_at_most (made : changes) (bytes : UInt64) : Bool := ((files_kept made).map (·.size)).sum ≤ bytes.toNat
def are_at_most (made : changes) (number : UInt64) : Bool := (files_kept made).length ≤ number.toNat

/-- The same changes and one more. Whether that one adds a file, and whether it says that a file is to be removed. -/
def and_then (made : changes) (next : change) : changes := made ++ [next]
def adds (next : change) (file : kept_file) : Bool := match next with
  | .add added => added == file
  | _ => false
def says_to_remove (made : changes) (next : change) (file : kept_file) : Bool := (next.run (after made)).1.contains file

/-- Whether this file is given to an action that asks for a digest, and for a file that can be executed or for one that cannot. -/
def gives (made : changes) (digest : Digest) (executable : Bool) (file : kept_file) : Bool :=
  ((after made).use digest executable).1.1 == some file
def has_digest (file : kept_file) (digest : Digest) : Bool := file.digest == digest
def can_be_executed (file : kept_file) : Bool := file.executable

/-- For examples: file number `n`, of 4 GiB, so that two are as much as is kept. And some changes, and the digest of a file. -/
def large_file (n : UInt8) : kept_file :=
  { digest := { hash := sha256_hash.modify_bytes default fun _ => .replicate 32 n, size_bytes := 4294967296 }
    executable := false, size := 4294967296, modified := { sec := 0, nsec := 0 }, mode := 0, number := n.toNat }
def add (file : kept_file) : change := .add file
def nothing_yet : changes := []
def digest_of (file : kept_file) : Digest := file.digest

/-! ### The space on the disk -/

/-- Whether files that are kept are too much. They take what is `young` and what is `old`, and there is `free` left, in bytes or in
files. -/
def are_too_much (young old free : UInt64) : Bool := isTooMuch young.toNat old.toNat free.toNat

/-- Whether they take no more than what is free, and whether they take more than a quarter of both together. -/
def take_no_more_than_is_free (young old free : UInt64) : Bool := young.toNat + old.toNat ≤ free.toNat
def take_more_than_a_quarter (young old free : UInt64) : Bool := 4 * (young.toNat + old.toNat) > young.toNat + old.toNat + free.toNat

end Shared

open Shared

/-! ## The limits -/

-- All files that are kept take at most 8 GiB.
--
-- Why: the README says so, and the disk has to have room for what actions write.
bool prop_kept_files_take_at_most_8_gib(changes made) {
  return take_at_most(made, 8589934592);
}

-- And they are at most 200,000.
--
-- Why: a file system has room for some number of files only, however small they are.
bool prop_at_most_200000_files_are_kept(changes made) {
  return are_at_most(made, 200000);
}

/-! ## The space on the disk

After each file that it keeps, the server asks whether all are too much, for bytes and for files. -/

-- Files that are not too much take no more than what is still free, so at most half of the space that there is for both.
--
-- Why: the README says so, and what actions write needs space on the same disk.
bool prop_kept_files_that_are_not_too_much_take_no_more_than_is_free(uint64_t young, uint64_t old, uint64_t free) {
  return are_too_much(young, old, free) || take_no_more_than_is_free(young, old, free);
}

-- They are too much only if they take more than a quarter of that space.
--
-- Why: otherwise a server could say so always, and files would be kept for no action.
bool prop_kept_files_are_too_much_only_if_they_take_more_than_a_quarter(uint64_t young, uint64_t old, uint64_t free) {
  return !are_too_much(young, old, free) || take_more_than_a_quarter(young, old, free);
}

/-! ## Files that are not kept any more -/

-- A file that was kept, or that is added, is kept after the next change, or that says to remove it.
--
-- Why: nobody else removes it, so it would take space as long as the server runs, and count for no limit.
bool prop_a_file_that_is_not_kept_any_more_is_to_be_removed(changes made, change next, kept_file file) {
  if (!is_kept(made, file) && !adds(next, file)) return true;
  return is_kept(and_then(made, next), file) || says_to_remove(made, next, file);
}

/-! ## What an action gets -/

-- An action gets only a file that is kept.
--
-- Why: of any other, nobody knows whether it is there still.
bool prop_a_file_that_an_action_gets_was_kept(changes made, Digest digest, bool executable, kept_file file) {
  return !gives(made, digest, executable, file) || is_kept(made, file);
}

-- It has the digest that was asked for.
--
-- Why: an action with another input gives another result, which is cached. Files are found by a hash of their digest, and two may have the
-- same.
bool prop_a_file_that_an_action_gets_has_its_digest(changes made, Digest digest, bool executable, kept_file file) {
  return !gives(made, digest, executable, file) || has_digest(file, digest);
}

-- It can be executed if that was asked for, and only then.
--
-- Why: an action that runs the file fails otherwise, and one may look whether it could. A link has the permissions of the file, so they
-- cannot differ for each action.
bool prop_a_file_that_an_action_gets_can_be_executed_if_asked_for(changes made, Digest digest, bool executable, kept_file file) {
  return !gives(made, digest, executable, file) || can_be_executed(file) == executable;
}

-- There is room for two files of 4 GiB, and an action gets each. A third one is kept, too.
--
-- Why: a server that keeps nothing would pass all rules above.
bool witness_files_are_kept(void) {
  changes two = and_then(and_then(nothing_yet, add(large_file(1))), add(large_file(2)));
  if (!gives(two, digest_of(large_file(1)), false, large_file(1))) return false;
  if (!gives(two, digest_of(large_file(2)), false, large_file(2))) return false;
  return is_kept(and_then(two, add(large_file(3))), large_file(3));
}
