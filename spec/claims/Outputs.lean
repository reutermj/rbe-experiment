module

public import CStyle
public import impl.Outputs

/-! What is proved of what is stored of an action's outputs. An action names paths, and there it may leave files, links and directories.
`Execution.storeOutputs` in `impl.Outputs` stores each file as a blob, also those that are in directories, and says which there are:

- A file is named with the digest of its blob, and a link with its target.
- A directory is named with the digest of a `Tree`, another blob. That has a message for the directory, its root, and one for each directory
  below it, its children. A message names what is in a directory: files and directories with their digests, and links.

`Execution.store` is what stores a blob, also for what a command wrote to its standard output and error.

Here what was left is a value, and does not change while it is stored. And the storage has room for some blobs and not for others. When the
call begins nothing is stored, as it never asks what is.

Not proved:

- That `Blobs.disk` in `impl.Execution` says what there is on disk, and that nothing that the action left running changes it. Looking at a
  file can fail, too, as can reading it, and if the name of one or the target of a link is not UTF-8. The action has no result then.
- That a client decodes the messages to what we encoded.
- That what was stored is there still when the client asks: the storage may evict it.
- That all blobs of an action go through `store`, also what the command wrote to its standard output and error. And that the server checks
  the size again of what a worker on another host sends.
- That hashes do not collide. And that no two entries of a directory have the same name, which the file system sees to.
- That a command which is run ends, or is ended after its timeout or when it is told to stop, with all that it started.
  `impl/ExecutionTest.lean` runs one that does not end and ones that start others, and checks that the answer comes in time.
  `tests/e2e/NodesTest.lean` has commands told to stop that would go on for minutes, and checks that Bazel has its answer in time. No
  test looks whether what a command started is gone.

The build runs no example, as Lean's kernel does not evaluate the SHA-256 of a blob. `//impl:execution_test` has outputs of each
kind, with directories in one another, and some that are refused. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

namespace Outputs

/-! ## What the properties ask of the Lean code -/

/-- What an action left at a place, with all that is below it. At a path that it names there may be nothing. A socket is something other.
-/
inductive Node where
  | nothing
  | file (data : ByteArray) (executable : Bool)
  | symlink (target : String)
  | directory (entries : List (String × Node))
  | other

/-- The digest of a blob: its hash, which `spec.claims.Hashing` says is its SHA-256, and its size. -/
def digest_of (data : ByteArray) : Digest := { hash := Sha256.hash data, size_bytes := data.size.toInt64 }

/-- Blobs that were stored, each with the digest that it was stored under. -/
abbrev Stored := List (Digest × ByteArray)

/-- What was left as the server looks at it, and a storage that has room for some blobs, and writes down what it stores. -/
def disk (room : ByteArray → Bool) : Execution.Disk (StateM Stored) Node where
  look node := return match node with
    | .nothing => .nothing
    | .file data executable => .file data.size.toUInt64 executable
    | .symlink target => .symlink target
    | .directory _ => .directory
    | .other => .other
  read node := return match node with
    | .file data _ => data
    | _ => .empty
  entries node := return match node with
    | .directory entries => entries
    | _ => []
  put digest data := modifyGet fun stored => if room data then (true, (digest, data) :: stored) else (false, stored)

/-- What comes of storing something: the answer, and all that is stored then. -/
def run {α : Type} (x : ExceptT Execution.Failure (StateM Stored) α) : Except Execution.Failure α × Stored :=
  StateT.run (ExceptT.run x) []

end Outputs

/-- What is in a directory, by name, or what an action left at the paths that it names. -/
abbrev named_nodes := List (String × Outputs.Node)

/-- For which blobs the storage has room. The bytes of a blob. A path as it is told to people. -/
abbrev storage_room := ByteArray → Bool
abbrev blob_data := ByteArray
abbrev path_told := String

/-- A call of `storeOutputs`: what an action `left`, for which blobs there is `room`, and what is known `before`, such as the exit code. -/
structure storing_call where
  left : named_nodes
  room : storage_room
  before : Messages.Outputs

namespace Outputs

/-- What comes of a call. Whether it stores all, and with which status it ends. The outputs that it names then. -/
def result (c : storing_call) : Except Execution.Failure Messages.Outputs × Stored :=
  run (Execution.storeOutputs (disk c.room) c.left c.before)
def succeeds (c : storing_call) : Bool := (result c).1.toBool
def status (c : storing_call) : rpc_code := match (result c).1 with
  | .ok _ => RPC_OK
  | .error (code, _) => code
def outputs (c : storing_call) : Messages.Outputs := match (result c).1 with
  | .ok outputs => outputs
  | .error _ => {}

/-- Whether a call stored a blob under its digest. Whether each blob that it stored is under its digest, and
whether each is small enough. -/
def has_stored (c : storing_call) (data : blob_data) : Bool := (result c).2.contains (digest_of data, data)
def has_stored_each_under_its_digest (c : storing_call) : Bool := (result c).2.all fun (digest, data) => digest == digest_of data
def is_small (data : blob_data) : Bool := data.size ≤ MAX_CAS_BLOB_SIZE_BYTES.toUInt64.toNat
def has_stored_only_small_blobs (c : storing_call) : Bool := (result c).2.all fun (_, data) => is_small data

/-! ### Directories and their messages -/

/-- What a message says of one thing in a directory. -/
inductive Shown where
  | file (digest : Digest) (executable : Bool)
  | symlink (target : String)
  | directory (digest : Digest)
  | nothing

/-- The message that names some things, sorted by their names. -/
def message (shown : List (String × Shown)) : ByteArray :=
  let shown := shown.mergeSort fun a b => a.1 ≤ b.1
  Messages.encodeDirectory {
    files := (shown.filterMap fun | (name, .file digest executable) => some (name, digest, executable) | _ => none).toArray
    symlinks := (shown.filterMap fun | (name, .symlink target) => some (name, target) | _ => none).toArray
    directories := (shown.filterMap fun | (name, .directory digest) => some (name, digest) | _ => none).toArray }

mutual
/-- What a message says of a file, a link, or a directory: that has the digest of its own message. Then the same for some, with names. -/
def shown : Node → Shown
  | .file data executable => .file (digest_of data) executable
  | .symlink target => .symlink target
  | .directory entries => .directory (digest_of (message (all_shown entries)))
  | .nothing | .other => .nothing
def all_shown : List (String × Node) → List (String × Shown)
  | [] => []
  | (name, node) :: others => (name, shown node) :: all_shown others
end

/-- The message of a directory. -/
def message_of (entries : named_nodes) : ByteArray := message (all_shown entries)

/-- All directories below one, without itself. -/
def directories_below : named_nodes → List named_nodes
  | [] => []
  | (_, .directory entries) :: others => entries :: directories_below entries ++ directories_below others
  | _ :: others => directories_below others

/-- The `Tree` that the server makes of a directory when there is room for everything, if it makes one. Its root, its children, and how many
those are. -/
def tree_made_of (entries : named_nodes) : Option Execution.Tree :=
  match (run (Execution.storeDirectory (disk fun _ => true) Execution.maxDepth "" (.directory entries) {})).1 with
  | .ok (root, children) => some (.of root children)
  | .error _ => none
def has_tree (entries : named_nodes) : Bool := (tree_made_of entries).isSome
def root_of (entries : named_nodes) : blob_data := (tree_made_of entries).elim .empty (·.root)
def children_of (entries : named_nodes) : List blob_data := (tree_made_of entries).elim [] (·.children.toList)
def number_of_children (entries : named_nodes) : UInt64 := (children_of entries).length.toUInt64

/-- The blob that the tree of a directory is, if there is one. -/
def tree_blob (entries : named_nodes) : Option blob_data :=
  (tree_made_of entries).map fun tree => Messages.encodeTree tree.root tree.children

/-- Whether two messages are the same. Whether there is a child for each directory below one. -/
def is_same_message (a b : blob_data) : Bool := a == b
def has_child_for_each_directory (entries : named_nodes) : Bool :=
  (directories_below entries).all fun below => (children_of entries).contains (message_of below)

/-- Whether child number `n`, counted from 0, is the message of some directory below, and all directories below that one have theirs after
it. -/
def is_directory_before_those_in_it (entries : named_nodes) (n : UInt64) : Bool := (directories_below entries).any fun below =>
  (children_of entries)[n.toNat]? == some (message_of below) &&
    (directories_below below).all fun inner => ((children_of entries).drop (n.toNat + 1)).contains (message_of inner)

/-- Whether two children that differ have one digest. Whether no child is there twice. -/
def has_collision (entries : named_nodes) : Bool := (children_of entries).any fun a => (children_of entries).any fun b =>
  digest_of a == digest_of b && a != b
def has_each_child_once (entries : named_nodes) : Bool := (children_of entries).Nodup

/-! ### What a call is to name -/

/-- What an action left that is a file, a link or a directory, as the outputs are to name it: with its path. A
directory has the digest of its `Tree`. -/
def files_left (c : storing_call) : List (String × Digest × Bool) := c.left.filterMap fun
  | (path, .file data executable) => some (path, digest_of data, executable)
  | _ => none
def symlinks_left (c : storing_call) : List (String × String) := c.left.filterMap fun
  | (path, .symlink target) => some (path, target)
  | _ => none
def directories_left (c : storing_call) : List (String × Option Digest) := c.left.filterMap fun
  | (path, .directory entries) => some (path, (tree_blob entries).map digest_of)
  | _ => none

/-- Whether the outputs name just these, and those that were known before, in any order. And whether all else is as it was known before. -/
def names_just_the_files_left (c : storing_call) : Bool := (outputs c).files.toList.isPerm (c.before.files.toList ++ files_left c)
def names_just_the_symlinks_left (c : storing_call) : Bool :=
  (outputs c).symlinks.toList.isPerm (c.before.symlinks.toList ++ symlinks_left c)
def names_just_the_directories_left (c : storing_call) : Bool :=
  ((outputs c).directories.toList.map fun (path, digest) => (path, some digest)).isPerm
    (c.before.directories.toList.map (fun (path, digest) => (path, some digest)) ++ directories_left c)
def keeps_what_was_known (c : storing_call) : Bool :=
  (outputs c).exitCode == c.before.exitCode && (outputs c).stdout == c.before.stdout && (outputs c).stderr == c.before.stderr

/-! ### The blobs of what was left -/

/-- The data of the files that are in some directories themselves. -/
def files_in (directories : List named_nodes) : List blob_data := directories.flatMap (·.filterMap fun
  | (_, .file data _) => some data
  | _ => none)

/-- The blobs of files, also of those in directories, and of `Tree`s. -/
def file_blobs (c : storing_call) : List blob_data := files_in (c.left :: directories_below c.left)
def tree_blobs (c : storing_call) : List blob_data := c.left.filterMap fun
  | (_, .directory entries) => tree_blob entries
  | _ => none
def blobs_left (c : storing_call) : List blob_data := file_blobs c ++ tree_blobs c
def is_blob_left (c : storing_call) (data : blob_data) : Bool := (blobs_left c).contains data

/-- Whether one of these is too large, and whether there is no room for one that is not. -/
def has_blob_that_is_too_large (c : storing_call) : Bool := (blobs_left c).any fun data => !is_small data
def has_blob_without_room (c : storing_call) : Bool := (blobs_left c).any fun data => is_small data && !c.room data

/-- How many directories are in one another. -/
def nesting : named_nodes → Nat
  | [] => 0
  | (_, .directory entries) :: others => max (nesting entries + 1) (nesting others)
  | _ :: others => nesting others

/-- Whether something cannot be an output: what is no file, link or directory, or more than 4096 directories in one another
(`Execution.maxDepth`), which is more than fit into a path of the system. In a directory, that there is nothing where there was something a
moment ago. -/
def has_what_cannot_be_output (c : storing_call) : Bool :=
  c.left.any (fun | (_, .other) => true | _ => false) || nesting c.left > Execution.maxDepth ||
    (directories_below c.left).any (·.any fun | (_, .other) | (_, .nothing) => true | _ => false)

/-! ### What a command wrote -/

/-- What comes of storing one blob. With which status that ends, whether it gives the digest of the blob, whether nothing is stored then,
and whether just that blob is, under its digest. -/
def stored_one (room : storage_room) (path : path_told) (data : blob_data) : Except Execution.Failure Digest × Stored :=
  run (Execution.store (disk room) path data)
def status_of_one (room : storage_room) (path : path_told) (data : blob_data) : rpc_code := match (stored_one room path data).1 with
  | .ok _ => RPC_OK
  | .error (code, _) => code
def gives_its_digest (room : storage_room) (path : path_told) (data : blob_data) : Bool := match (stored_one room path data).1 with
  | .ok digest => digest == digest_of data
  | .error _ => false
def stores_nothing (room : storage_room) (path : path_told) (data : blob_data) : Bool := (stored_one room path data).2.isEmpty
def stores_just_that (room : storage_room) (path : path_told) (data : blob_data) : Bool :=
  (stored_one room path data).2 == [(digest_of data, data)]
def has_room_for (room : storage_room) (data : blob_data) : Bool := room data

end Outputs

open Outputs

/-! ## What the outputs name -/

-- If all is stored, the outputs name each file that was left at a path, with its digest and whether it can be executed, and no others
-- but those that were known before. They may be in any order, as REAPI says of them.
--
-- Why: Bazel makes its files from what the result names, and takes a file that is not named as one that was not made.
bool prop_the_outputs_name_just_the_files_that_were_left(storing_call c) {
  return !succeeds(c) || names_just_the_files_left(c);
}

-- The same for links, with their targets. So a link is not followed.
--
-- Why: what it points to may be anywhere on the machine of the worker.
bool prop_the_outputs_name_just_the_links_that_were_left(storing_call c) {
  return !succeeds(c) || names_just_the_symlinks_left(c);
}

-- The same for directories, each with the digest of its `Tree`. What that says is below.
--
-- Why: the same as for files.
bool prop_the_outputs_name_just_the_directories_that_were_left(storing_call c) {
  return !succeeds(c) || names_just_the_directories_left(c);
}

-- The exit code, and what is known of the standard output and error, are as they were before.
--
-- Why: a build must not take a command that failed for one that did not.
bool prop_storing_outputs_keeps_what_was_known(storing_call c) {
  return !succeeds(c) || keeps_what_was_known(c);
}

/-! ## The `Tree` of a directory -/

-- The root of a tree names just what is in the directory, sorted by name.
--
-- Why: REAPI requires that of a `Directory`.
bool prop_the_root_of_a_tree_shows_its_directory(named_nodes entries) {
  return !has_tree(entries) || is_same_message(root_of(entries), message_of(entries));
}

-- Each directory below it is among the children.
--
-- Why: a client looks there for a directory, by its digest.
bool prop_a_tree_has_a_child_for_each_directory_below(named_nodes entries) {
  return !has_tree(entries) || has_child_for_each_directory(entries);
}

-- Each child shows a directory below, and comes before the directories in that. `n` is the number of any child.
--
-- Why: the result tells clients that its trees are sorted so (`is_topologically_sorted`).
bool prop_a_child_of_a_tree_comes_before_the_directories_in_it(named_nodes entries, uint64_t n) {
  return n >= number_of_children(entries) || is_directory_before_those_in_it(entries, n);
}

-- No child is there twice, unless two children that differ have the same digest.
--
-- Why: `is_topologically_sorted` tells clients that, too.
bool prop_a_tree_has_each_child_once(named_nodes entries) {
  return has_collision(entries) || has_each_child_once(entries);
}

/-! ## What is stored -/

-- If all is stored, each file is, also one in a directory, and each tree.
--
-- Why: a client must find each blob that a result refers to.
bool prop_each_blob_of_the_outputs_is_stored(storing_call c, blob_data data) {
  return !succeeds(c) || !is_blob_left(c, data) || has_stored(c, data);
}

-- Whether all is stored or not, each blob that is stored has the digest that it is stored under.
--
-- Why: other builds find it by that, and take it for what they asked for.
bool prop_an_output_is_stored_under_its_digest(storing_call c) {
  return has_stored_each_under_its_digest(c);
}

-- And none is larger than clients may store.
--
-- Why: `Read` relies on that.
bool prop_no_output_that_is_stored_is_too_large(storing_call c) {
  return has_stored_only_small_blobs(c);
}

/-! ## When outputs are not stored -/

-- If something cannot be an output, the call fails.
--
-- Why: a result that leaves it out would say that the action did not make it.
bool prop_what_cannot_be_an_output_is_refused(storing_call c) {
  return !has_what_cannot_be_output(c) || status(c) != RPC_OK;
}

-- Otherwise it fails only for a blob, and the status says why: `INVALID_ARGUMENT` if one is too large, and `RESOURCE_EXHAUSTED` if there is
-- no room for one that is not.
--
-- Why: the first would be so each time, and the second need not. `spec.claims.Statuses` says what Bazel does after each.
--
-- Not covered: which of the two it is, if both are so. Nor the status if something cannot be an output.
bool prop_outputs_are_refused_only_for_a_reason(storing_call c) {
  if (has_what_cannot_be_output(c) || succeeds(c)) return true;
  if (status(c) == RPC_INVALID_ARGUMENT) return has_blob_that_is_too_large(c);
  return status(c) == RPC_RESOURCE_EXHAUSTED && has_blob_without_room(c);
}

/-! ## What a command wrote to its standard output and error

Each is one blob. -/

-- It is stored if it is not too large and there is room. Otherwise the status says why not, as for an output.
--
-- Why: an action must not succeed with a part of what it wrote.
bool prop_what_a_command_wrote_is_stored_or_refused_for_a_reason(storage_room room, path_told path, blob_data data) {
  rpc_code status = status_of_one(room, path, data);
  if (!is_small(data)) return status == RPC_INVALID_ARGUMENT;
  if (!has_room_for(room, data)) return status == RPC_RESOURCE_EXHAUSTED;
  return status == RPC_OK && gives_its_digest(room, path, data);
}

-- If it is refused, nothing is stored, and if not, just this blob is, under its digest.
--
-- Why: as for outputs, others find it by that.
bool prop_nothing_but_what_a_command_wrote_is_stored(storage_room room, path_told path, blob_data data) {
  if (status_of_one(room, path, data) != RPC_OK) return stores_nothing(room, path, data);
  return stores_just_that(room, path, data);
}
