module

public import impl.ExecutionMessages
public import impl.Sha256
public import impl.Affinity.Key

/-! Which actions share a setup: an action may have a key, and those with the same key are to run where that setup is. The setup is the
user's own: a script of theirs makes it on a machine, locks it and cleans up. The server only reads the key here, and how the action
wants it used: `impl.Affinity.Key` has the words for that. Where an action goes by its key is decided in `impl.Schedule`.

A key comes in one of two ways:

- Bazel sends the platform property `persistentWorkerKey` for actions that can use persistent workers, if it is run with
  `--experimental_remote_mark_tool_inputs`. The key is the hash of that text: so a key has 32 bytes, whatever was sent, and the
  queue of a platform compares no long texts.
- A test names its tools in the variable `RBE_AFFINITY`: the paths at which they are in its input root, with `:` between them. The key
  is the hash of what the input root has at these paths, and of nothing else: not of the paths, which have the test's own name in them,
  nor of their order, nor of how often a path is there.
  If one of them is not there, the variable says nothing: Bazel gives it to a second action of each test that has none of the files.
  If both ways give a key, it is this one, which says more exactly what the action needs.

The platform property `affinity` says how the key is to be used: `preferred`, which is also so without it, or `exclusive`, with
which a worker runs actions of one such key at a time. Without a key it says nothing.

`m` is what reading a blob takes, `IO` in the server. `spec.claims.Affinity` says what is proved of this. -/

@[expose] public section

namespace Affinity

/-- The platform properties for how a key is to be used, and for the key that Bazel sends. The variable that names a test's tools. -/
def modeName : String := "affinity"
def keyName : String := "persistentWorkerKey"
def toolsName : String := "RBE_AFFINITY"

/-- The most paths that `RBE_AFFINITY` may name, and the most bytes that it may have. -/
def maxPaths : Nat := 1000
def maxBytes : Nat := 100000

/-- The most directories that are read to look the paths up, each of them once, and the most bytes that their digests say they have. The
paths do not limit that: a directory on the way may be of any size. -/
def maxDirectories : Nat := 1000
def maxDirectoryBytes : Nat := 4194304

/-- The most bytes that the digest of a command may say it has, for its variables to be read. -/
def maxCommandBytes : Nat := 1048576

/-! ## What is asked for -/

/-- The start of some text, for a message. -/
def short (s : String) : String := if s.length ≤ 100 then s else s!"{s.take 100}..."

/-- The value of a name that may be there once, among names and values. -/
def only (what : String) (all : Array (String × String)) (name : String) : Except String (Option String) :=
  match all.toList.filter (·.1 == name) with
  | [] => .ok none
  | [one] => .ok (some one.2)
  | _ => .error s!"the {what} {name} is there twice"

/-- How a key is to be used, by the platform properties. -/
def modeOf (properties : Array (String × String)) : Except String Mode :=
  match only "property" properties modeName with
  | .error e => .error e
  | .ok none => .ok .preferred
  | .ok (some value) =>
    if value = "preferred" then .ok .preferred
    else if value = "exclusive" then .ok .exclusive
    else .error s!"the property {modeName} is preferred or exclusive, and not {short value}"

/-- The paths that a command's variables name, if they name any. -/
def pathsOf (environment : Array (String × String)) : Except String (Option (List String)) :=
  match only "variable" environment toolsName with
  | .error e => .error e
  | .ok none => .ok none
  | .ok (some value) =>
    if value.utf8ByteSize > maxBytes then
      .error s!"the variable {toolsName}, which has the test_tools of a rule, has more than {maxBytes} bytes"
    else if (value.splitOn ":").length > maxPaths then
      .error s!"the variable {toolsName}, which has the test_tools of a rule, names more than {maxPaths} paths"
    else .ok (some (value.splitOn ":"))

/-- What an action asks for, before anything is looked up. -/
structure Asks where
  mode : Mode
  /-- The key that Bazel sent. -/
  sent : Option String
  /-- The paths of a test's tools. -/
  paths : Option (List String)

def asks (properties environment : Array (String × String)) : Except String Asks :=
  match modeOf properties, only "property" properties keyName, pathsOf environment with
  | .ok mode, .ok sent, .ok paths => .ok { mode, sent, paths }
  | .error e, _, _ | _, .error e, _ | _, _, .error e => .error e

/-! ## Looking up paths -/

/-- The digest of what a directory calls `name`: a file, or else a directory. -/
def entry (d : Messages.Directory) (name : String) : Option Digest :=
  match d.files.toList.find? (·.1 == name) with
  | some file => some file.2.1
  | none => (d.directories.toList.find? (·.1 == name)).map (·.2)

/-- The digest of the file or directory at a path, given as its names, below the directory with a digest. Nothing if that is not there,
or a directory on the way is not, or does not decode. -/
@[specialize] def find {m : Type → Type} [Monad m] (blob? : Digest → m (Option ByteArray)) (directory : Digest) :
    List String → m (Option Digest)
  | [] => return none
  | name :: rest => do
    match (← blob? directory).bind Messages.decodeDirectory with
    | none => return none
    | some d =>
      if rest.isEmpty then return entry d name
      else match d.directories.toList.find? (·.1 == name) with
        | none => return none
        | some below => find blob? below.2 rest

/-! `find` reads a directory as often as a path leads through it. The server reads each one once for an action, and only so many:
`impl.proofs.spec.claims.Affinity` proves that what it finds is what `find` does. -/

/-- How many bytes the digest of a blob says it has. -/
def saidSize (d : Digest) : Nat := d.size_bytes.toUInt64.toNat

/-- The directories that were read for an action, the last one first: each with what it decodes to, if it was there and does. -/
structure Read where
  seen : List (Digest × Option Messages.Directory) := []
  /-- How many bytes their digests say they have, together. -/
  bytes : Nat := 0

/-- The directory of a digest, which is read unless it was. Nothing if that would be one directory too many, or too many bytes: then
it is not read. -/
@[specialize] def Read.directory {m : Type → Type} [Monad m] (blob? : Digest → m (Option ByteArray)) (r : Read) (d : Digest) :
    m (Option (Option Messages.Directory × Read)) :=
  match r.seen.lookup d with
  | some known => return some (known, r)
  | none =>
    if r.seen.length ≥ maxDirectories || r.bytes + saidSize d > maxDirectoryBytes then return none
    else do
      let decoded := (← blob? d).bind Messages.decodeDirectory
      return some (decoded, { seen := (d, decoded) :: r.seen, bytes := r.bytes + saidSize d })

/-- `find`, with each directory read once. Nothing if it is too much to read. -/
@[specialize] def Read.find {m : Type → Type} [Monad m] (blob? : Digest → m (Option ByteArray)) (r : Read) (directory : Digest) :
    List String → m (Option (Option Digest × Read))
  | [] => return some (none, r)
  | name :: rest => do
    match ← r.directory blob? directory with
    | none => return none
    | some (none, r) => return some (none, r)
    | some (some d, r) =>
      if rest.isEmpty then return some (entry d name, r)
      else match d.directories.toList.find? (·.1 == name) with
        | none => return some (none, r)
        | some below => r.find blob? below.2 rest

/-- What is found at each of some paths below the input root. Nothing if it is too much to read. Once the caller is `gone`, nothing
more is looked up, and the paths that are left count as not there. -/
@[specialize] def Read.findEach {m : Type → Type} [Monad m] (blob? : Digest → m (Option ByteArray)) (gone : m Bool) (r : Read)
    (root : Digest) : List String → m (Option (List (Option Digest)))
  | [] => return some []
  | path :: paths => do
    if ← gone then return some ((path :: paths).map fun _ => none)
    match ← r.find blob? root (path.splitOn "/") with
    | none => return none
    | some (found, r) => return (← r.findEach blob? gone root paths).map (found :: ·)

/-- The digests, if each of them is there. -/
def allFound : List (Option Digest) → Option (List Digest)
  | [] => some []
  | none :: _ => none
  | some digest :: rest => (allFound rest).map (digest :: ·)

/-! ## The key -/

/-- The eight bytes of a number, the lowest first. -/
def wordBytes (w : UInt64) : List UInt8 :=
  [0, 1, 2, 3, 4, 5, 6, 7].map fun i => (w.toNat / 256 ^ i % 256).toUInt8

/-- The 40 bytes of a digest: its hash, and its size. -/
def digestBytes (d : Digest) : List UInt8 :=
  let ⟨w0, w1, w2, w3⟩ := d.hash.storage
  wordBytes w0 ++ wordBytes w1 ++ wordBytes w2 ++ wordBytes w3 ++ wordBytes d.size_bytes.toUInt64

/-- A number for a digest, unlike that of any other: its hash and its size as one number. -/
def rank (d : Digest) : Nat :=
  let ⟨w0, w1, w2, w3⟩ := d.hash.storage
  (((w0.toNat * 2 ^ 64 + w1.toNat) * 2 ^ 64 + w2.toNat) * 2 ^ 64 + w3.toNat) * 2 ^ 64 + d.size_bytes.toUInt64.toNat

/-- Some digests in the order of their numbers, with one more, unless it is there. -/
def insert (d : Digest) : List Digest → List Digest
  | [] => [d]
  | e :: rest => if rank d < rank e then d :: e :: rest else if rank d = rank e then e :: rest else e :: insert d rest

/-- Each of some digests once, in the order of their numbers: the same list for the same digests, however they came. -/
def once (digests : List Digest) : List Digest := digests.foldr insert []

/-- What is hashed for a key: each digest once, one after the other in that order. -/
def hashed (digests : List Digest) : ByteArray := ⟨((once digests).flatMap digestBytes).toArray⟩

/-- What is hashed for a key that Bazel sent: the bytes of the text. -/
def sentBytes (value : String) : ByteArray := value.toUTF8

/-- The key of actions that were sent a text. -/
def sentKey (value : String) : Key := .sent (Sha256.hash (sentBytes value))

/-- The key of an action, given the digests of its tools if it names some and all are there. A key of tools and one that was sent are
two kinds, so neither is taken for the other, whatever is hashed for them. -/
def Asks.key (a : Asks) (tools : Option (List Digest)) : Option Key :=
  match tools with
  | some digests => some (.tools (Sha256.hash (hashed digests)))
  | none => a.sent.map sentKey

/-- What an action says, given the same. -/
def Asks.say (a : Asks) (tools : Option (List Digest)) : Option Said :=
  (a.key tools).map fun key => { key, mode := a.mode }

/-- Why an action is refused whose paths lead through too much. -/
def tooMuch : String :=
  s!"the paths in {toolsName}, which has the test_tools of a rule, lead through more than {maxDirectories} directories, or through \
    more than {maxDirectoryBytes} bytes of them"

/-- What an action with these platform properties and variables says, whose inputs are below `root`. An error is why it is refused.
`gone` is whether whoever asked has left: what is said then goes to nobody. -/
@[specialize] def said {m : Type → Type} [Monad m] (blob? : Digest → m (Option ByteArray)) (gone : m Bool)
    (properties environment : Array (String × String)) (root : Digest) : m (Except String (Option Said)) :=
  match asks properties environment with
  | .error e => return .error e
  | .ok a =>
    match a.paths with
    | none => return .ok (a.say none)
    | some paths => do
      match ← ({} : Read).findEach blob? gone root paths with
      | none => return .error tooMuch
      | some found => return .ok (a.say (allFound found))

/-- The same for an action, whose variables are in its command. If that is not there or does not decode, it has none: the worker says
what is wrong with it. So a command that only a worker has, and not the storage that is read here, gives no key of tools.

A command whose digest says that it is larger than a command with all its paths needs to be is not read either: the worker reads
one of up to 16 MiB (`impl.Requested`). Nor is anything read for a caller who is gone, whose action is not run. -/
@[specialize] def read {m : Type → Type} [Monad m] (blob? : Digest → m (Option ByteArray)) (gone : m Bool)
    (action : Messages.Action) : m (Except String (Option Said)) := do
  if ← gone then return .ok none
  let command ← if saidSize action.command > maxCommandBytes then pure none
    else do pure ((← blob? action.command).bind Messages.decodeCommand)
  said blob? gone action.platform ((command.map (·.environment)).getD #[]) action.inputRoot

/-- What the server's log says of an action that is to run, with `--log`: which kind of key was read of it, and how that is to be
used. -/
def logged : Except String (Option Said) → String
  | .error _ => "action: refused for what it says of its key"
  | .ok none => "action: no key"
  | .ok (some { key := .sent _, mode := .preferred }) => "action: the key that Bazel sent, preferred"
  | .ok (some { key := .sent _, mode := .exclusive }) => "action: the key that Bazel sent, exclusive"
  | .ok (some { key := .tools _, mode := .preferred }) => "action: a key of its tools, preferred"
  | .ok (some { key := .tools _, mode := .exclusive }) => "action: a key of its tools, exclusive"

/-- With what status an action is refused that says this wrongly. -/
def refusedWith : rpc_code := RPC_INVALID_ARGUMENT

end Affinity
