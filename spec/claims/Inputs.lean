module

public import CStyle
public import impl.Inputs
public import spec.claims.Requested
public import spec.model.service.Execution

/-! What is proved of which inputs an action has. Its input root is a directory, a blob that names files, links, and other directories with
theirs. `Execution.inputs` in `impl.Inputs` walks over all that is below it, and ends in one of these ways:

- It is complete: it has all inputs, in an order in which they can be made, and the action runs.
- It names blobs that are missing. Bazel uploads them, and asks again.
- It is refused, as a directory is too large to be read or cannot be decoded, or there are too many directories, or the inputs are too
  large. It may have named blobs before. Then those are the answer, as the client can do something about them.

Here the storage has some blobs, and that does not change while the walk goes on. In the server it can, but each reference to a blob is
looked up once, and what that finds is kept.

Not proved:

- That `impl.Execution` answers as the walk ends, and makes the inputs on disk as they are found, in their order. Two may have the same
  path, and then making the second one has to fail. That matters: a link may point anywhere, and what is in a directory of the same name
  must not go there. Files and threads do that, and `//impl:execution_test` runs it.
- What happens if a lookup fails with an error: the walk ends then, and so does the action. Here a lookup finds a blob, or does not.
- That `directory_of`, which the model leaves open, is what we decode. The first property assumes it, and no other needs it.

Not covered: that files that are missing count towards the limit, too, so that a walk ends soon that finds none of them. A client sees no
difference, as what is missing is the answer either way. So it is only tested, there too.

The build runs no example. Each lookup compares a digest with that of the empty blob, and Lean's kernel would have to compute its SHA-256.
Nor does decoding a `Directory` evaluate there. The same test has walks that are complete, that name one and many missing blobs, and that
are refused. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

/-- What the storage has: blobs, each with the digest that it is stored under. Any, also blobs that have another digest. -/
abbrev stored_blobs := List (Digest × ByteArray)
abbrev encoded_message := ByteArray

/-- Some inputs: files with their data, links and directories, each with its path below the input root. -/
abbrev some_inputs := List Execution.Input

deriving instance DecidableEq for directory_message

namespace Inputs

/-! ## What the properties ask of the Lean code -/

/-- The blob that a lookup finds. The empty one is always there. -/
def blob? (s : stored_blobs) (d : Digest) : Option ByteArray := if d = Store.emptyDigest then some .empty else s.lookup d
def is_stored (s : stored_blobs) (d : Digest) : Bool := (blob? s d).isSome

/-- The directory that a digest stands for, if it is stored and can be decoded. -/
def directory? (s : stored_blobs) (d : Digest) : Option Messages.Directory := (blob? s d).bind Messages.decodeDirectory

/-- What the walk of the server finds, with its limits. -/
def found (s : stored_blobs) (root : Digest) : Execution.Found := Execution.inputs (m := Id) (blob? s) (blob? s) Execution.Size.fits root

/-- How the walk ends. Whether it names a blob as missing, or any. Whether it is refused, which it may be as well. Whether it is refused as
the inputs are too large, as a directory is too large to be read, and whether for another reason. It is complete if it names none and is not
refused. -/
def names_as_missing (s : stored_blobs) (root d : Digest) : Bool := (found s root).missing.contains d
def names_any_as_missing (s : stored_blobs) (root : Digest) : Bool := !(found s root).missing.isEmpty
def is_refused (s : stored_blobs) (root : Digest) : Bool := (found s root).refused.isSome
def is_refused_as_too_large (s : stored_blobs) (root : Digest) : Bool := (found s root).refused.any (· matches .tooLarge)
def is_refused_for_a_large_directory (s : stored_blobs) (root : Digest) : Bool :=
  (found s root).refused.any (· matches .largeDirectory)
def is_refused_otherwise (s : stored_blobs) (root : Digest) : Bool :=
  is_refused s root && !is_refused_as_too_large s root && !is_refused_for_a_large_directory s root
def is_complete (s : stored_blobs) (root : Digest) : Bool := !names_any_as_missing s root && !is_refused s root

/-- Whether a walk looks a digest up as a directory. It is the same function as in `found`, with each digest written down that it looks up
with what it has to look up directories, and not with what it has for files. -/
def was_looked_up_as_a_directory (s : stored_blobs) (root d : Digest) : Bool :=
  ((Execution.inputs (Requested.look (blob? s)) (fun d => pure (blob? s d)) Execution.Size.fits root).run []).2.contains d

/-- Whether fewer blobs are named as missing than one answer may name, whether no more are, and whether each is named once. -/
def names_fewer_than_it_may (s : stored_blobs) (root : Digest) : Bool := (found s root).missing.size < Execution.maxMissing
def names_no_more_than_it_may (s : stored_blobs) (root : Digest) : Bool := (found s root).missing.size ≤ Execution.maxMissing
def names_each_once (s : stored_blobs) (root : Digest) : Bool := (found s root).missing.toList.Nodup

/-- The inputs that the walk has in the end, in their order. How many they are, and all but the last one. -/
def inputs_found (s : stored_blobs) (root : Digest) : some_inputs := (found s root).inputs.toList
def number_found (s : stored_blobs) (root : Digest) : UInt64 := (inputs_found s root).length.toUInt64
def all_but_the_last (inputs : some_inputs) : some_inputs := inputs.dropLast

/-- A directory with its path, and then all that are below it, each as often as it is referred to. At most `depth` are in one another. -/
def directories_from (s : stored_blobs) : (depth : Nat) → String × Digest → List (String × Digest)
  | 0, _ => []
  | depth + 1, (path, digest) => (path, digest) :: match directory? s digest with
    | none => []
    | some directory => directory.directories.toList.flatMap fun (name, digest) =>
      directories_from s depth (Execution.below path name, digest)

/-- The input root and all directories below it, or so many of them that there are more than `MAX_INPUT_DIRECTORIES`. -/
def directories_below (s : stored_blobs) (root : Digest) : List (String × Digest) :=
  directories_from s (MAX_INPUT_DIRECTORIES.toNat + 1) ("", root)

/-- What is in a directory itself, as inputs. A file that is missing is there without data. -/
def inputs_in (s : stored_blobs) : String × Digest → some_inputs
  | (path, digest) => match directory? s digest with
    | none => []
    | some directory =>
      (directory.files.toList.map fun (name, digest, executable) =>
        .file (Execution.below path name) digest ((blob? s digest).getD .empty) executable) ++
      (directory.symlinks.toList.map fun (name, target) => .symlink (Execution.below path name) target) ++
      directory.directories.toList.map fun (name, _) => .directory (Execution.below path name)

/-- All inputs that there are below the input root. -/
def inputs_below (s : stored_blobs) (root : Digest) : some_inputs := (directories_below s root).flatMap (inputs_in s)

/-- Whether two lists have the same inputs, each as often, in any order. -/
def are_the_same_inputs (a b : some_inputs) : Bool := a.isPerm b

/-- Whether some inputs fit `Execution.maxInputs`: how many files and links they are, and how many bytes files and names have. -/
def fits (inputs : some_inputs) : Bool := (inputs.foldl Execution.Size.add {}).fits

/-- Whether an action with this input root needs a blob: for a directory, or for a file in one. -/
def needs (s : stored_blobs) (root d : Digest) : Bool := (directories_below s root).any fun (_, digest) =>
  digest == d || (directory? s digest).any fun directory => directory.files.any fun (_, file, _) => file == d

/-- Whether each directory below the input root is stored, and can be decoded. -/
def are_all_directories_readable (s : stored_blobs) (root : Digest) : Bool :=
  (directories_below s root).all fun (_, digest) => (directory? s digest).isSome

/-- Whether a digest says that its blob is larger than a directory may be, which is 128 MiB. No blob has a size below 0. -/
def is_too_large_for_a_directory (d : Digest) : Bool := d.size_bytes < 0 || d.size_bytes > 134217728

/-- Whether one of the directories is that large, and whether a blob is a file in one of them. -/
def has_directory_that_is_too_large (s : stored_blobs) (root : Digest) : Bool :=
  (directories_below s root).any fun (_, digest) => is_too_large_for_a_directory digest
def is_file_below (s : stored_blobs) (root d : Digest) : Bool := (directories_below s root).any fun (_, digest) =>
  (directory? s digest).any fun directory => directory.files.any fun (_, file, _) => file == d

/-- Whether one of them is stored, but cannot be decoded. And whether they are more than there may be. -/
def has_directory_that_is_none (s : stored_blobs) (root : Digest) : Bool :=
  (directories_below s root).any fun (_, digest) => is_stored s digest && (directory? s digest).isNone
def has_too_many_directories (s : stored_blobs) (root : Digest) : Bool := (directories_below s root).length > MAX_INPUT_DIRECTORIES.toNat

/-- Whether input number `n`, counted from 0, is in some directory that is the input root, or is there before it. -/
def comes_after_its_directory (s : stored_blobs) (root : Digest) (n : UInt64) : Bool :=
  (directories_below s root).any fun (path, digest) =>
    (path.isEmpty || ((inputs_found s root).take n.toNat).contains (.directory path)) &&
      (inputs_found s root)[n.toNat]?.any ((inputs_in s (path, digest)).contains ·)

/-- Whether a name is proper: not empty, `.` or `..`, and without `/` and the character 0, which ends a path for the system. Whether all in
a directory are, if it can be decoded. -/
def is_proper_name (name : String) : Bool :=
  name != "" && name != "." && name != ".." && !name.contains '/' && !name.contains '\x00'
def has_only_proper_names (data : encoded_message) : Bool := (Messages.decodeDirectory data).all fun directory =>
  directory.files.all (is_proper_name ·.1) && directory.symlinks.all (is_proper_name ·.1) &&
    directory.directories.all (is_proper_name ·.1)

/-- The same blobs as the model has them, and what the server decodes a directory to. -/
def blobs_in_the_model (s : stored_blobs) : blob_map := ⟨fun d => (s.lookup d).map toBlob⟩
def decoded (data : ByteArray) : directory_message := match Messages.decodeDirectory data with
  | none => { valid := false, files := #[], n_files := 0, directories := #[], n_directories := 0 }
  | some d =>
    { valid := true
      files := d.files.map (·.2.1), n_files := d.files.size.toUInt32
      directories := d.directories.map (·.2), n_directories := d.directories.size.toUInt32 }

/-- Whether the model says of every blob, as a directory, what the server decodes: `directory_of`, of which nothing else is known. And
whether no blob is too large to count its bytes, and no directory what is in it. -/
def are_decoded_as_in_the_model (s : stored_blobs) : Bool := ((Store.emptyDigest, .empty) :: s).all fun (_, data) =>
  directory_of (toBlob data) == decoded data && data.size < 2 ^ 63 &&
    (Messages.decodeDirectory data).all fun d => d.files.size < 2 ^ 32 && d.directories.size < 2 ^ 32

end Inputs

open Inputs

/-! ## How the walk ends -/

-- The walk ends as `Inputs.check` does, which is how the model of `Execute` looks for the inputs: what is wrong first settles the answer.
-- If a blob is missing, it names some. If a directory cannot be decoded, or there are too many, it is refused. Else it is complete. It may
-- also find the inputs, or one directory, too large, which the model does not know of.
--
-- Why: what REAPI and Bazel require of `Execute` is proved of the model.
--
-- Not covered: which blob it names first. What is said of those that are missing is below.
bool prop_the_walk_over_inputs_ends_as_the_models(stored_blobs s, Digest root) {
  if (!are_decoded_as_in_the_model(s)) return true;
  blob_map cas = blobs_in_the_model(s);
  enum inputs_status status = Inputs.status(&cas, root);
  if (names_any_as_missing(s, root)) return status == INPUTS_MISSING;
  if (is_refused_as_too_large(s, root) || is_refused_for_a_large_directory(s, root)) return true;
  if (is_refused(s, root)) return status == INPUTS_INVALID;
  return status == INPUTS_COMPLETE;
}

-- Inputs are refused as too large only if all that there are do not fit.
--
-- Why: otherwise a client could not run an action that the server has room for, and sending its blobs again would not help.
bool prop_only_inputs_that_do_not_fit_are_too_large(stored_blobs s, Digest root) {
  return !is_refused_as_too_large(s, root) || !fits(inputs_below(s, root));
}

-- They are refused for another reason than that, or a directory that is too large to be read (below), only if a directory is stored that
-- cannot be decoded, or if there are too many. This also holds if blobs are named as missing.
--
-- Why: a walk that is refused goes no further, and then names only some of what is missing. Without a reason, a client would be told of
-- one blob with each attempt.
--
-- Not covered: which of the two it is. Only the text of the answer differs.
bool prop_a_walk_is_refused_otherwise_only_for_its_directories(stored_blobs s, Digest root) {
  return !is_refused_otherwise(s, root) || has_directory_that_is_none(s, root) || has_too_many_directories(s, root);
}

/-! ## The inputs of a walk that is complete -/

-- A walk that is complete has all inputs that there are below the input root, each as often as it is there, and no others.
--
-- Why: a command that lacks an input fails or, worse, gives another result, which is cached. So does one that finds a file that it did not
-- name.
bool prop_a_complete_walk_has_all_inputs_and_no_others(stored_blobs s, Digest root) {
  return !is_complete(s, root) || are_the_same_inputs(inputs_found(s, root), inputs_below(s, root));
}

-- It has read each directory below the input root.
--
-- Why: an action must not run without the inputs that are in a directory which cannot be decoded.
bool prop_a_complete_walk_has_read_each_directory(stored_blobs s, Digest root) {
  return !is_complete(s, root) || are_all_directories_readable(s, root);
}

-- Each input comes after the directory that it is in, or is in the input root. `n` is the number of any input.
--
-- Why: they are made in this order.
bool prop_an_input_comes_after_its_directory(stored_blobs s, Digest root, uint64_t n) {
  if (!is_complete(s, root) || n >= number_found(s, root)) return true;
  return comes_after_its_directory(s, root, n);
}

-- A directory with a name that is not proper, such as `..`, is not decoded.
--
-- Why: so the path of an input never leads out of the input root.
bool prop_a_directory_that_is_decoded_has_only_proper_names(encoded_message data) {
  return has_only_proper_names(data);
}

/-! ## The limit -/

-- The inputs of a walk that is complete fit.
--
-- Why: a small blob can stand for any number of inputs, and the server must not run out of memory or disk for them.
bool prop_the_inputs_of_a_complete_walk_fit(stored_blobs s, Digest root) {
  return !is_complete(s, root) || fits(inputs_found(s, root));
}

-- However the walk ends, its inputs without the last one fit.
--
-- Why: what it has is in memory, also if it is refused in the end.
bool prop_a_walk_ends_with_the_first_input_that_does_not_fit(stored_blobs s, Digest root) {
  return fits(all_but_the_last(inputs_found(s, root)));
}

/-! ## A directory that is too large

Why there is such a limit: our choice. A directory is read and decoded whole, and its entries are counted only then, while a client may
store any blob of 1 GiB and name it as one. The limit is exact, as the README tells users who is refused. In 128 MiB fit a million files,
the most inputs that an action may have, in one directory and with names of 50 bytes. Buildbarn has one limit for all messages:
`spec.requirements.Execution` has it.

Decoded, a directory takes more memory. Measured in a compiled program, one of 128 MiB took, besides these, 0.3 GiB with files that have
names of 50 bytes, 3.4 GiB with links of 5 bytes each, and 6.5 GiB with entries of 2 bytes, for which it is then refused. One of 32 MiB took
a quarter of that.

A digest may be a directory and a file of the same action. A file may be as large as any blob, and is read as such. -/

-- A walk does not look up a directory that is too large, be it the input root or any below it. `d` is any digest.
--
-- Not covered: that the walk does not look up a directory with what it has to look up files.
bool prop_no_directory_that_is_too_large_is_looked_up(stored_blobs s, Digest root, Digest d) {
  return !is_too_large_for_a_directory(d) || !was_looked_up_as_a_directory(s, root, d);
}

-- Nor does it name one as missing.
--
-- Why: a client would upload it for nothing, and be refused then.
bool prop_no_directory_that_is_too_large_is_named_as_missing(stored_blobs s, Digest root, Digest d) {
  return !is_too_large_for_a_directory(d) || !names_as_missing(s, root, d) || is_file_below(s, root, d);
}

-- A walk that is complete has met no directory that is too large.
--
-- Why: an action must not run without what is in it.
bool prop_a_complete_walk_has_no_directory_that_is_too_large(stored_blobs s, Digest root) {
  return !is_complete(s, root) || !has_directory_that_is_too_large(s, root);
}

-- A walk is refused for a directory that is too large only if there is one.
--
-- Why: an action that could run must not be refused.
bool prop_a_walk_is_refused_for_a_large_directory_only_if_there_is_one(stored_blobs s, Digest root) {
  return !is_refused_for_a_large_directory(s, root) || has_directory_that_is_too_large(s, root);
}

/-! ## Blobs that are missing -/

-- A blob that is named as missing is not stored. `d` is any digest.
--
-- Why: a client would send it for nothing, and be refused again.
bool prop_an_input_named_as_missing_is_not_stored(stored_blobs s, Digest root, Digest d) {
  return !names_as_missing(s, root, d) || !is_stored(s, d);
}

-- And the action needs it.
--
-- Why: a client may have no such blob otherwise, and its build fails.
bool prop_an_input_named_as_missing_is_needed(stored_blobs s, Digest root, Digest d) {
  return !names_as_missing(s, root, d) || needs(s, root, d);
}

-- All blobs that the action needs and that are not stored are named, unless the walk was refused, or named as many as it may.
--
-- Why: a client uploads what is named and asks again. If only some were named, it would take a turn for each.
bool prop_all_missing_inputs_are_named(stored_blobs s, Digest root, Digest d) {
  if (is_refused(s, root) || !names_fewer_than_it_may(s, root)) return true;
  return is_stored(s, d) || !needs(s, root, d) || names_as_missing(s, root, d);
}

-- No blob is named twice.
--
-- Why: there is room for so many in an answer, and a file that is missing may be referred to a million times.
bool prop_no_missing_input_is_named_twice(stored_blobs s, Digest root) {
  return names_each_once(s, root);
}

-- No more blobs are named than `Execution.maxMissing`.
--
-- Why: a client has to accept the answer as one message.
bool prop_no_more_missing_inputs_are_named_than_fit_an_answer(stored_blobs s, Digest root) {
  return names_no_more_than_it_may(s, root);
}
