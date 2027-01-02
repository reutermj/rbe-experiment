module

public import CStyle
public import impl.Affinity
public import impl.Platform
public import spec.external.bazel.Execution

/-! What is proved of the keys of actions that share a setup: `impl.Affinity`, which reads an action's key and how it wants that used,
and that `impl.Platform` asks no worker for the two properties that say so. Each property holds for every argument: the first lines
say when it is about them. Where an action goes by its key is in `spec.claims.Schedule`.

Not proved:

- That two sets of digests never have the same key, nor two texts that Bazel sent. The key is a SHA-256, which can collide,
  as can the names of all that is stored. What is proved is that what is hashed says which digests
  there are, or which text.
- That `impl.Execution` asks for what an action says before it is given to a worker, with the blobs that the storage has then,
  refuses it with the status here, hands what it read on with the action, and tells it whether the caller has left, whose
  action the pool does not run then: it reads from memory or from shards, and answers a caller. `impl.ExecutionTest` has these.
- That a directory has as many bytes as its digest says, by which the bytes that are read have a limit here: the storage sees to
  that when a blob comes.
- That `impl.Pool` hands what an action says to the line that takes it, and to the queue with what is wanted of the action:
  threads pass it on. `shared-setups` in `spec/tested/Pool.md` is about that. What the queue then does with it is in
  `spec.claims.Schedule`.
- That the paths which `rules/affinity.bzl` writes are where Bazel puts a test's files among its inputs: that is Bazel's to say.
  The tests with Bazel have each test look for its tools there, and read in the server's log that it found them. They have no
  tool from another repository: the path of such a one was only seen to be right with Bazel 9.3.3 and 10.0.0rc5 by hand.
- That what the server decodes as a `Command` and a `Directory` is what the client meant: `impl.ExecutionMessages` is tested alone.
- That `impl.Main` asks here whether a worker may have its properties, and has the log say of each action what was read of it:
  it reads its arguments and writes to a file. The tests with Bazel have both.

Left unproved though it could be proved, for less work and not because it has to be so:

- That each directory is read once for an action, and no more than the limits say. What is proved is that the answer is as if
  they were read as often as a path leads through them, and who is refused. `impl.AffinityTest` counts the reads of some
  examples. To close it, `Affinity.said` would be run in a monad that keeps the digests that it asks for, and a property would
  say that none is there twice and that they are within the limits: a few hundred lines of proof.
- What is said to a caller who has left: nothing is read or looked up for one from the path at which it is seen, and what is
  left counts as not there. The properties are about a caller who stays. `impl.ExecutionTest` has one who left.

Actions are placed by their keys, and the server reads the command itself, from the storage. A command that only a worker
holds, and the storage lost, gives no key of tools, and nobody is told.

The witnesses name no tools: the build cannot run one that does, as neither splitting a text at its `:` nor decoding a `Directory`
evaluates in Lean's kernel. `impl.AffinityTest` has those examples: tools that are there, one that is missing, too many, and too
much to read. Nor can it run what is made of platform properties, for the property about them: `impl.PoolTest` has an action with
both of them that a worker without them runs. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

/-- Where blobs come from: what is there for a digest, if anything. Any such, also what no storage would have. -/
abbrev blob_source := Digest → Option ByteArray

/-- Names with values: platform properties, or the variables of a command. Some text, and a list of them. -/
abbrev names_and_values := Array (String × String)
abbrev text := String
abbrev text_list := List String

/-- Digests one after the other, and one that may not be there. -/
abbrev digest_list := List Digest
abbrev found_digest := Option Digest

/-- What an action is found to say: that it is refused, or else its key and how that is to be used, if it has a key. -/
abbrev affinity_answer := Except String (Option Affinity.Said)

/-- An action as the server decodes it, and what is made of its platform properties. -/
abbrev decoded_action := Messages.Action
abbrev platform_answer := Except String Platform.Wanted

/-- The property that says how a key is to be used, with its two values, the property in which Bazel sends a key, and the variable
in which a test names its tools. -/
def MODE_PROPERTY : text := "affinity"
def PREFERRED : text := "preferred"
def EXCLUSIVE : text := "exclusive"
def KEY_PROPERTY : text := "persistentWorkerKey"
def TOOLS_VARIABLE : text := "RBE_AFFINITY"

/-- The properties by which the server places an action, which are not about setups. -/
def DEVICES_PROPERTY : text := "devices"
def WITHIN_PROPERTY : text := "within"
def NODES_PROPERTY : text := "nodes"
def NODES_WITHIN_PROPERTY : text := "nodes-within"

namespace Affinity

/-! ## The words of the properties -/

def is_same_text (a b : text) : Bool := a = b

/-- Whether a name is there at all, whether more than once, and whether with a value. -/
def is_named (all : names_and_values) (name : text) : Bool := all.toList.any (·.1 = name)
def is_named_twice (all : names_and_values) (name : text) : Bool := (all.toList.filter (·.1 = name)).length ≥ 2
def is_named_with (all : names_and_values) (name value : text) : Bool := (name, value) ∈ all.toList

/-- The value that a name has: that of the first, if it is there more than once, and no text if it is not there. An action that is not
refused says each name of this file once at most, so it is the one value that the name has. -/
def value_of (all : names_and_values) (name : text) : text := (all.toList.lookup name).getD ""

/-- Whether each value of `affinity` is one of the two. -/
def names_only_modes (properties : names_and_values) : Bool :=
  properties.toList.all fun p => p.1 ≠ MODE_PROPERTY || p.2 = PREFERRED || p.2 = EXCLUSIVE

/-- The paths in the value of the variable: what is between its `:`. The names in a path: what is between its `/`. -/
def paths_in (value : text) : text_list := value.splitOn ":"
def names_in (path : text) : text_list := path.splitOn "/"

/-- Whether each value of the variable has at most so many bytes, and so many paths. -/
def has_tools_within (variables : names_and_values) (bytes paths : UInt64) : Bool :=
  variables.toList.all fun p => p.1 ≠ TOOLS_VARIABLE || (p.2.utf8ByteSize ≤ bytes.toNat && (paths_in p.2).length ≤ paths.toNat)

/-- No names, one name, and a name before others. -/
def no_names : text_list := []
def one_name (name : text) : text_list := [name]
def name_and (name : text) (rest : text_list) : text_list := name :: rest
def is_no_name (names : text_list) : Bool := names.isEmpty

/-- What the directory of a digest calls `name`, if it is there and decodes: the first file of that name, or else the first
directory. Then the first directory alone. -/
def entry_called (blobs : blob_source) (directory : Digest) (name : text) : found_digest :=
  ((blobs directory).bind Messages.decodeDirectory).bind fun d =>
    ((d.files.toList.map fun file => (file.1, file.2.1)) ++ d.directories.toList).lookup name
def directory_called (blobs : blob_source) (directory : Digest) (name : text) : found_digest :=
  ((blobs directory).bind Messages.decodeDirectory).bind fun d => d.directories.toList.lookup name

/-- The directories that are looked into on the way to some names below one: that one, and then each that the next name calls, as
long as another name comes after it. Whether they are there or not. -/
def way (blobs : blob_source) (directory : Digest) : text_list → digest_list
  | [] => []
  | name :: rest => directory :: if rest.isEmpty then [] else match directory_called blobs directory name with
    | some below => way blobs below rest
    | none => []

/-- Digests with one more, unless it is among them. Then all that are looked into for some paths below the input root, each once. -/
def with_one_more (known : digest_list) (d : Digest) : digest_list := if known.contains d then known else d :: known
def looked_into (blobs : blob_source) (root : Digest) (paths : text_list) : digest_list :=
  (paths.flatMap fun path => way blobs root (names_in path)).foldl with_one_more []

/-- Whether these are more than so many, or their digests say that they have more than so many bytes together. -/
def are_too_much (directories : digest_list) (count bytes : UInt64) : Bool :=
  directories.length > count.toNat || (directories.map fun d => d.size_bytes.toUInt64.toNat).sum > bytes.toNat

def is_nothing (d : found_digest) : Bool := d.isNone
def is_same_found (a b : found_digest) : Bool := a = b
def digest_found (d : found_digest) : Digest := d.getD default

/-! ## What the properties ask of the Lean code -/

/-- The most paths that the variable may name, and the most bytes that it may have. -/
def most_paths : UInt64 := Affinity.maxPaths.toUInt64
def most_bytes : UInt64 := Affinity.maxBytes.toUInt64

/-- The most directories that are read for the paths of one action, and the most bytes that their digests say they have. -/
def most_directories : UInt64 := Affinity.maxDirectories.toUInt64
def most_directory_bytes : UInt64 := Affinity.maxDirectoryBytes.toUInt64

/-- Whether the paths that the variable names lead through too much to read, below an input root. -/
def leads_through_too_much (blobs : blob_source) (variables : names_and_values) (root : Digest) : Bool :=
  variables.toList.any fun p =>
    p.1 = TOOLS_VARIABLE && are_too_much (looked_into blobs root (paths_in p.2)) most_directories most_directory_bytes

/-- What is found at some names below a directory, with nothing between one read and the next. -/
def found_at (blobs : blob_source) (directory : Digest) (names : text_list) : found_digest :=
  Affinity.find (m := Id) blobs directory names

/-- What an action with these platform properties and variables says, whose input root has a digest, to a caller who stays. Then
for an action, whose variables are in its command. -/
def what_is_said (blobs : blob_source) (properties variables : names_and_values) (root : Digest) : affinity_answer :=
  Affinity.said (m := Id) blobs (pure false) properties variables root
def what_action_says (blobs : blob_source) (action : decoded_action) : affinity_answer :=
  Affinity.read (m := Id) blobs (pure false) action

/-- The most bytes that the digest of a command may say it has, for its variables to be read. -/
def most_command_bytes : UInt64 := Affinity.maxCommandBytes.toUInt64

/-- The platform properties of an action, the digest of its input root, and the variables of its command as the server decodes
that: none if it is not there, or does not decode, or its digest says that it is too large. -/
def properties_of (action : decoded_action) : names_and_values := action.platform
def root_of (action : decoded_action) : Digest := action.inputRoot
def variables_of (blobs : blob_source) (action : decoded_action) : names_and_values :=
  if action.command.size_bytes.toUInt64.toNat > most_command_bytes.toNat then #[]
  else match (blobs action.command).bind Messages.decodeCommand with
    | some command => command.environment
    | none => #[]

/-- Whether an action is refused, whether it has no key, and whether its key is one that Bazel sent, with that hash, or one of its
tools, with that hash. The two are different kinds of key: so no answer has both, whatever the hashes are. -/
def is_refused (a : affinity_answer) : Bool := match a with
  | .error _ => true
  | .ok _ => false
def has_no_key (a : affinity_answer) : Bool := match a with
  | .ok none => true
  | _ => false
def has_key_sent (a : affinity_answer) (hash : sha256_hash) : Bool := match a with
  | .ok (some said) => said.key = .sent hash
  | _ => false
def has_key_of_tools (a : affinity_answer) (hash : sha256_hash) : Bool := match a with
  | .ok (some said) => said.key = .tools hash
  | _ => false

/-- Whether it has a key that is to be used exclusively, and whether the two answers are the same. -/
def is_exclusive (a : affinity_answer) : Bool := match a with
  | .ok (some said) => said.mode = .exclusive
  | _ => false
def is_same_answer (a b : affinity_answer) : Bool := match a, b with
  | .ok a, .ok b => a = b
  | .error a, .error b => a = b
  | _, _ => false

/-- What the input root has at those of some paths at which it has something, in their order, and whether there is a path at
which it has nothing. -/
def digests_at (blobs : blob_source) (root : Digest) (paths : text_list) : digest_list :=
  paths.filterMap fun path => found_at blobs root (names_in path)
def lacks_one (blobs : blob_source) (root : Digest) (paths : text_list) : Bool :=
  paths.any fun path => (found_at blobs root (names_in path)).isNone

/-- The bytes that are hashed for some digests, and those for a text that Bazel sent. Then the SHA-256 of bytes, which
`spec.claims.Hashing` says is the spec's. -/
def what_is_hashed (digests : digest_list) : ByteArray := Affinity.hashed digests
def what_is_hashed_for_text (value : text) : ByteArray := Affinity.sentBytes value
def hash_of (bytes : ByteArray) : sha256_hash := Sha256.hash bytes
def are_same_bytes (a b : ByteArray) : Bool := a = b
def has_same_members (a b : digest_list) : Bool := a.all (b.contains ·) && b.all (a.contains ·)

/-- With what status an action is refused. -/
def status_when_refused : rpc_code := Affinity.refusedWith

/-- What is made of platform properties, whether they are accepted, and whether two that are accepted are the same in all. -/
def platform_of (properties : names_and_values) : platform_answer := Platform.wanted properties
def is_accepted (a : platform_answer) : Bool := match a with
  | .ok _ => true
  | .error _ => false
def is_same_platform (a b : platform_answer) : Bool := match a, b with
  | .ok a, .ok b => a = b
  | _, _ => false

/-- Properties without those called `affinity` and `persistentWorkerKey`. -/
def without_affinity (properties : names_and_values) : names_and_values :=
  properties.filter fun p => p.1 ≠ MODE_PROPERTY && p.1 ≠ KEY_PROPERTY

/-- The most properties that an action may have, and the most bytes in their names and values. Whether some are within that. -/
def most_properties : UInt64 := Platform.maxProperties.toUInt64
def most_property_bytes : UInt64 := Platform.maxPropertyBytes.toUInt64
def are_few (properties : names_and_values) (count bytes : UInt64) : Bool :=
  properties.size ≤ count.toNat && (properties.toList.map fun p => p.1.utf8ByteSize + p.2.utf8ByteSize).sum ≤ bytes.toNat

/-- Whether a worker is refused that says it has these properties. -/
def refuses_worker (properties : names_and_values) : Bool := (Platform.refusedOfWorker properties).isSome

/-- What the server's log says of an action of which this was read. -/
def log_of (a : affinity_answer) : text := Affinity.logged a

/-- Whether an action has a key that Bazel sent, whatever it is. -/
def has_any_key_sent (a : affinity_answer) : Bool := match a with
  | .ok (some { key := .sent _, .. }) => true
  | _ => false

/-- Examples: no blobs at all, names with values, and a digest. -/
def no_blobs : blob_source := fun _ => none
def nothing_named : names_and_values := #[]
def named (name value : text) : names_and_values := #[(name, value)]
def and_named (all : names_and_values) (name value : text) : names_and_values := all.push (name, value)
def example_key : text := "5f1a"
def not_mode : text := "always"
def example_digest : Digest := default

end Affinity

open Affinity

/-! ## The numbers -/

-- A test may name a thousand paths, in a hundred thousand bytes.
--
-- Why: our choice. The tools of a test are a few files, or a program with what it runs with, and a directory or an archive can stand for
-- many files. The numbers are exact, here and in the next property, as the README tells users who is refused.
bool prop_a_test_names_1000_tools_in_100000_bytes_at_most(void) {
  return most_paths == 1000 && most_bytes == 100000;
}

-- To look the paths up, a thousand directories are read at most, whose digests say that they have 4 MiB at most together. The variables of
-- a command are read only if its digest says that it has 1 MiB at most.
--
-- Why: our choices. The limit on paths does not limit these, as a directory on the way may be of any size.
-- - A thousand directories, as tools are many files in few directories. It is not enough for a thousand paths that are each in a directory
--   of its own: with the directories above them, these are more, and are refused.
-- - 4 MiB, as that is some forty thousand files in the directories on the way, and all of it is gone through for each path.
-- - 1 MiB, as that is ten times what the variable may have, for the arguments and the other variables of a test.
bool prop_tools_are_looked_up_in_1000_directories_of_4_MiB_and_a_command_of_1_MiB(void) {
  return most_directories == 1000 && most_directory_bytes == 4194304 && most_command_bytes == 1048576;
}

/-! ## Who is refused -/

namespace Affinity

-- Whether an action says one of these more than once: `affinity`, `persistentWorkerKey`, or the variable that names its tools.
bool says_something_twice(names_and_values properties, names_and_values variables) {
  return is_named_twice(properties, MODE_PROPERTY) || is_named_twice(properties, KEY_PROPERTY)
      || is_named_twice(variables, TOOLS_VARIABLE);
}

end Affinity

-- An action is refused if one of these is so, and not if none is:
-- 1. It says something twice of which it may say one thing.
-- 2. It says `affinity` with a value that is neither `preferred` nor `exclusive`.
-- 3. It names more paths than it may, or in more bytes.
-- 4. Its paths lead through more directories than are read, or through more bytes of them.
--
-- Why: our choice. One whose paths lead through too much could be taken for one without a key. But then it would be placed otherwise, and
-- nobody would know why.
--
-- So these are no reasons: what the input root has at the paths, a key without `affinity`, and `affinity` without a key.
bool prop_an_action_is_refused_if_it_says_its_affinity_wrongly(blob_source blobs, names_and_values properties,
    names_and_values variables, Digest root) {
  return is_refused(what_is_said(blobs, properties, variables, root))
      == (says_something_twice(properties, variables) || !names_only_modes(properties)
          || !has_tools_within(variables, most_bytes, most_paths) || leads_through_too_much(blobs, variables, root));
}

-- `affinity` with a value that is neither of the two is refused.
bool witness_another_mode_is_refused(void) {
  return is_refused(what_is_said(no_blobs, named(MODE_PROPERTY, not_mode), nothing_named, example_digest));
}

-- It is refused with `INVALID_ARGUMENT`, after which Bazel does not ask again.
--
-- Why: our choice. The action would say the same the next time.
bool prop_an_action_that_says_its_affinity_wrongly_is_INVALID_ARGUMENT(void) {
  return status_when_refused == RPC_INVALID_ARGUMENT && !bazel_asks_again_after(status_when_refused);
}

/-! ## Which key -/

namespace Affinity

-- Whether an action names tools, and the input root has something at the path of each.
bool has_its_tools(blob_source blobs, names_and_values variables, Digest root) {
  return is_named(variables, TOOLS_VARIABLE) && !lacks_one(blobs, root, paths_in(value_of(variables, TOOLS_VARIABLE)));
}

end Affinity

-- If a test names its tools and they are all there, its key is the hash of what is hashed for their digests, whatever Bazel sent as a key.
--
-- Why: our choice. Bazel sends the key only of an action that can have a persistent worker, and a test is none.
bool prop_an_action_with_tools_has_the_key_of_its_tools(blob_source blobs, names_and_values properties, names_and_values variables,
    Digest root) {
  affinity_answer said = what_is_said(blobs, properties, variables, root);
  if (is_refused(said) || !has_its_tools(blobs, variables, root)) return true;
  digest_list tools = digests_at(blobs, root, paths_in(value_of(variables, TOOLS_VARIABLE)));
  return has_key_of_tools(said, hash_of(what_is_hashed(tools)));
}

-- If it names none, or one of them is not there, its key is the hash of the text that Bazel sent, if it sent one. So two actions that
-- were sent the same text have the same key.
--
-- Why: our choice. That a tool is missing is no error: Bazel gives the variable to a second action of each test, which has none of the
-- files. And the hash, as the text may have ten thousand bytes, and the queue of a platform compares keys.
bool prop_an_action_without_tools_has_the_key_of_what_bazel_sent(blob_source blobs, names_and_values properties,
    names_and_values variables, Digest root) {
  affinity_answer said = what_is_said(blobs, properties, variables, root);
  if (is_refused(said) || has_its_tools(blobs, variables, root) || !is_named(properties, KEY_PROPERTY)) return true;
  return has_key_sent(said, hash_of(what_is_hashed_for_text(value_of(properties, KEY_PROPERTY))));
}

-- The same is hashed for two texts that Bazel sent if they are one text, and not otherwise. So actions that were sent different texts
-- have different keys, unless SHA-256 collides.
bool prop_what_is_hashed_for_a_sent_key_says_which_text(text a, text b) {
  return are_same_bytes(what_is_hashed_for_text(a), what_is_hashed_for_text(b)) == is_same_text(a, b);
}

-- A key that Bazel sent is never the key of any tools, and a key of tools never one that Bazel sent, though both are hashes: so actions
-- that share one setup are not taken for those of another. `sent` and `tools` are any hashes, also the same one.
bool prop_a_key_that_bazel_sent_is_no_key_of_tools(affinity_answer a, sha256_hash sent, sha256_hash tools) {
  return !has_key_sent(a, sent) || !has_key_of_tools(a, tools);
}

-- If Bazel sent none either, the action has no key, whatever `affinity` says: that is allowed, and means nothing.
bool prop_an_action_without_tools_or_a_sent_key_has_no_key(blob_source blobs, names_and_values properties, names_and_values variables,
    Digest root) {
  affinity_answer said = what_is_said(blobs, properties, variables, root);
  if (is_refused(said) || has_its_tools(blobs, variables, root) || is_named(properties, KEY_PROPERTY)) return true;
  return has_no_key(said);
}

-- Bazel's key, with no tools named. Which hash it has is not looked at: the build cannot run a SHA-256 in reasonable time.
bool witness_bazels_key_is_used(void) {
  return has_any_key_sent(what_is_said(no_blobs, named(KEY_PROPERTY, example_key), nothing_named, example_digest));
}

-- `affinity` alone.
bool witness_affinity_alone_is_no_key(void) {
  return has_no_key(what_is_said(no_blobs, named(MODE_PROPERTY, EXCLUSIVE), nothing_named, example_digest));
}

-- If two lists have the same digests, in any order and each however often, the same is hashed for both. If one has a digest that the other
-- does not, something else is.
--
-- Why: our choice. So the key is of the contents of the tools alone. Tests with the same tools have the same key, whatever they and their
-- tools are called, and a tool that changes gives another key, unless SHA-256 collides.
bool prop_what_is_hashed_for_tools_says_which_digests(digest_list a, digest_list b) {
  return are_same_bytes(what_is_hashed(a), what_is_hashed(b)) == has_same_members(a, b);
}

-- If an action has a key and says `affinity` with `exclusive`, the key is to be used exclusively. If it says `preferred`, or nothing, it is
-- not.
bool prop_a_key_is_exclusive_if_the_action_says_so(blob_source blobs, names_and_values properties, names_and_values variables,
    Digest root) {
  affinity_answer said = what_is_said(blobs, properties, variables, root);
  if (is_refused(said) || has_no_key(said)) return true;
  return is_exclusive(said) == is_named_with(properties, MODE_PROPERTY, EXCLUSIVE);
}

-- A key with `exclusive`, and one without `affinity`.
bool witness_exclusive_and_not(void) {
  names_and_values both = and_named(named(KEY_PROPERTY, example_key), MODE_PROPERTY, EXCLUSIVE);
  return is_exclusive(what_is_said(no_blobs, both, nothing_named, example_digest))
      && !is_exclusive(what_is_said(no_blobs, named(KEY_PROPERTY, example_key), nothing_named, example_digest));
}

-- An action says what its platform properties, the variables of its command and its input root say. `variables_of` says which variables
-- those are: none if the command is not there, does not decode, or is larger than may be read here.
--
-- Why: our choice. The worker says what is wrong with a command that is not there or does not decode. And it runs one that is too large to
-- be read here and has up to 16 MiB (`spec.claims.Requested`), so such an action is not refused, and has no key of tools.
bool prop_the_affinity_of_an_action_is_what_its_properties_command_and_inputs_say(blob_source blobs, decoded_action action) {
  return is_same_answer(what_action_says(blobs, action),
      what_is_said(blobs, properties_of(action), variables_of(blobs, action), root_of(action)));
}

-- With `--log`, the server writes a line for each action that is to run, which tells what was read of it. If two actions have the same
-- line, the same is so of both: whether they are refused, have no key, have one that Bazel sent, and are to use it exclusively.
--
-- Why: no client sees a key, and the tests with Bazel read these lines.
bool prop_the_log_tells_what_was_read_of_an_actions_affinity(affinity_answer a, affinity_answer b) {
  if (!is_same_text(log_of(a), log_of(b))) return true;
  return is_refused(a) == is_refused(b) && has_no_key(a) == has_no_key(b) && has_any_key_sent(a) == has_any_key_sent(b)
      && is_exclusive(a) == is_exclusive(b);
}

/-! ## What is at a path -/

-- A path without names leads nowhere.
bool prop_a_path_without_names_leads_nowhere(blob_source blobs, Digest directory) {
  return is_nothing(found_at(blobs, directory, no_names));
}

-- One name leads to what the directory calls so: a file, or a directory, whose digest says all that is below it. If the directory is not
-- there, or has nothing of that name, it leads nowhere.
bool prop_a_path_of_one_name_leads_to_what_the_directory_calls_so(blob_source blobs, Digest directory, text name) {
  return is_same_found(found_at(blobs, directory, one_name(name)), entry_called(blobs, directory, name));
}

-- A name before others leads through the directory that is called so: the others are looked up in that. If there is no such directory, they
-- lead nowhere.
bool prop_a_path_of_more_names_leads_through_a_directory(blob_source blobs, Digest directory, text name, text_list rest) {
  if (is_no_name(rest)) return true;
  found_digest below = directory_called(blobs, directory, name);
  if (is_nothing(below)) return is_nothing(found_at(blobs, directory, name_and(name, rest)));
  return is_same_found(found_at(blobs, directory, name_and(name, rest)), found_at(blobs, digest_found(below), rest));
}

-- Two names where there is no directory.
bool witness_two_names_without_a_directory(void) {
  return is_nothing(found_at(no_blobs, example_digest, name_and(example_key, one_name(example_key))));
}

/-! ## What a worker has to have -/

-- All that is made of an action's platform properties is the same with `affinity` and `persistentWorkerKey` as without them: the workers
-- that it is for, and the devices and machines that it asks for.
--
-- Why: our choice. No worker has to say that it has these two.
bool prop_affinity_properties_change_nothing_of_the_platform(names_and_values properties) {
  if (!is_accepted(platform_of(properties)) || !is_accepted(platform_of(without_affinity(properties)))) return true;
  return is_same_platform(platform_of(properties), platform_of(without_affinity(properties)));
}

-- An action may have a hundred properties, in ten thousand bytes.
--
-- Why: our choice, which `spec.requirements.Execution` has with what we do not support. Without its command, an action has little else in
-- it.
bool prop_an_action_has_100_properties_in_10000_bytes_at_most(void) {
  return most_properties == 100 && most_property_bytes == 10000;
}

-- If an action would be accepted without the two properties, and has no more properties than it may, counted with them, it is accepted. If
-- one of these is not so, it is not.
--
-- Why: our choice. The limit is on what the server reads of an action, whatever it is for, and a client can count what it sends.
bool prop_properties_with_affinity_are_accepted_as_without_if_they_are_few(names_and_values properties) {
  return is_accepted(platform_of(properties))
      == (is_accepted(platform_of(without_affinity(properties))) && are_few(properties, most_properties, most_property_bytes));
}

-- If a worker says that it has one of the two properties, or one of those by which actions are placed, it is refused when it comes. If it
-- says none of them, it is not refused for its properties.
--
-- Why: our choice. It would never have an action, as none is for workers with such a property.
bool prop_no_worker_says_what_actions_say(names_and_values properties) {
  bool setups = is_named(properties, MODE_PROPERTY) || is_named(properties, KEY_PROPERTY);
  bool places = is_named(properties, DEVICES_PROPERTY) || is_named(properties, WITHIN_PROPERTY)
      || is_named(properties, NODES_PROPERTY) || is_named(properties, NODES_WITHIN_PROPERTY);
  return refuses_worker(properties) == (setups || places);
}

-- A worker with `affinity` is refused, and one with a key of Bazel's, and one with nothing is not.
bool witness_a_worker_with_affinity_is_refused(void) {
  return refuses_worker(named(MODE_PROPERTY, EXCLUSIVE)) && refuses_worker(named(KEY_PROPERTY, example_key))
      && !refuses_worker(nothing_named);
}
