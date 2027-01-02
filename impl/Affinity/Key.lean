module

public import spec.external.fips.Sha256

/-! The key of actions that share a setup, and how an action wants it used: the words of `impl.Affinity`, which reads them, apart from
it, so that the queue of a platform (`impl.Schedule`) knows a key without knowing how one is read. -/

@[expose] public section

namespace Affinity

/-- Whether actions with the same key would rather run where their setup is, or must. -/
inductive Mode where
  | preferred
  | exclusive
deriving DecidableEq

inductive Key where
  /-- The hash of the text that Bazel sent: see `sentBytes` in `impl.Affinity`. So a key has 32 bytes, however long that text is. -/
  | sent (hash : sha256_hash)
  /-- The hash of the digests of a test's tools: see `hashed` in `impl.Affinity`. -/
  | tools (hash : sha256_hash)
deriving DecidableEq

/-- What an action says of where it is to run, if it has a key. -/
structure Said where
  key : Key
  mode : Mode
deriving DecidableEq

/-- The key that an action has a worker for among keys: its own if it says `exclusive`, and none if it says `preferred` or has no key. -/
def claimOf : Option Said → Option Key
  | some { key, mode := .exclusive } => some key
  | _ => none

end Affinity
