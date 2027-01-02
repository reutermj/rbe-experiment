module

public import CStyle
public import impl.Messages
public import impl.Shards
public import spec.model.cluster.Cas

/-! What is proved of storage that is spread over several hosts, as with `--shards`: which shard a blob is on, and that asking all shards
for some blobs gives what one store would say that has all that they have. Each shard has a storage like that of a server alone.
`impl.Shards` decides which digests each shard is asked about, in `split`, and puts the answers together, in `merge`. `FindMissingBlobs`
answers with that, in `present`, and a cached result is only given if all its blobs are there by that: see `spec.claims.ActionCache`.

Here each shard has some blobs, and that does not change while it is asked.

Not proved:

- The messages between server and shards: `impl.Frames`, the rest of `impl.Shards` and `impl.ShardServer`. So also that a shard is sent what
  `split` gives and says for each digest in turn whether it has the blob, and that what is stored and read goes to the shard of its digest.
  Those are about sockets and threads, and `//impl:shards_test` runs them.
- What clients see while a shard cannot be reached, which is `UNAVAILABLE`. The same test has shards that are gone.
- That the shards fill evenly: that rests on the bits of a hash, which are as good as random. Each gets something, as is said below.

There is no example here of asking for a blob. Each digest is compared with that of the empty blob, and Lean's kernel would have to compute
its SHA-256. The test above has some.

`spec.claims.Fetched` is about the memory for what comes from shards, and `spec.claims.Addresses` about which shards a list names. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

/-- For each shard, in the order of the list, whether it has a blob. -/
abbrev blobs_of_shards := Array (Digest → Bool)

/-- The digests that are asked about, a place among them, counted from 0, and what is said for each. -/
abbrev digests_asked := List Digest
abbrev place_asked := Nat
abbrev said_of_each := List Bool

/-- What each shard says, in the order of the list: for each digest that it was asked about, or for fewer. -/
abbrev said_by_each := Array (List Bool)

namespace Shards

/-! ## What the properties ask of the Lean code -/

/-- What the shards say together: each is asked about some of the digests, and the answers are put together. -/
def asked_of_all (shards : blobs_of_shards) (digests : digests_asked) : said_of_each :=
  merge shards.size digests (shards.mapIdx fun i has => (split shards.size digests i).map has)

/-- What the server says with that, for each of some digests: whether the blob can be read. -/
def said_by_shards (shards : blobs_of_shards) (digests : digests_asked) : said_of_each := present (m := Id) (asked_of_all shards) digests

/-- Whether the digest at a place is this one, whether it is said there that the blob is there, and whether that it is missing. -/
def is_asked_at (digests : digests_asked) (i : place_asked) (d : Digest) : Bool := digests[i]? == some d
def says_there (said : said_of_each) (i : place_asked) : Bool := said[i]? == some true
def says_missing (said : said_of_each) (i : place_asked) : Bool := said[i]? == some false
def has_one_for_each (said : said_of_each) (digests : digests_asked) : Bool := said.length == digests.length

/-- What is made of any answers, for some digests. Whether the shard of the digest at a place gives no answer for it: it says something for
no more digests than those of its own that come before. -/
def put_together (said : said_by_each) (digests : digests_asked) : said_of_each := merge said.size digests said
def has_no_answer (said : said_by_each) (digests : digests_asked) (i : place_asked) : Bool := digests[i]?.any fun d =>
  (said[shardOf said.size d]?.getD []).length ≤ (digests.take i).countP fun e => shardOf said.size e == shardOf said.size d

/-- Whether a digest belongs to one of `n` shards, which are counted from 0. -/
def is_of_some_shard (d : Digest) (n : UInt32) : Bool := shardOf n.toNat d < n.toNat

/-- Some digests that differ, by number. Whether one belongs to this shard, of `n`, among those with the numbers below `64 * n` and the same
numbers moved up by some bytes. -/
def digest_numbered (k : Nat) : Digest :=
  { hash := Messages.ofWords k.toUInt64 k.toUInt64 k.toUInt64 k.toUInt64, size_bytes := 1 }
def has_some_digest (n shard : UInt32) : Bool :=
  (List.range (64 * n.toNat)).any fun k => (List.range 8).any fun bytes =>
    shardOf n.toNat (digest_numbered (k * 256 ^ bytes)) == shard.toNat

/-- Whether a digest belongs to this shard, of `n`. Whether the shard that it belongs to has the blob. -/
def is_of_shard (d : Digest) (n shard : UInt32) : Bool := shardOf n.toNat d == shard.toNat
def is_on_its_shard (shards : blobs_of_shards) (d : Digest) : Bool := shards[shardOf shards.size d]?.any (· d)

/-- Whether a digest is that of the empty blob. -/
def is_of_no_bytes (d : Digest) : Bool := d == Store.emptyDigest

end Shards

open Shards

/-! ## Asking for some blobs -/

-- For each digest it is said that the blob is there if the shard that it belongs to has it, and that it is missing if not. The empty blob
-- is always there. `i` is any place in the list, and `d` the digest there.
--
-- Why: that is the answer of one store with all that the shards have. A client does not upload what it is told is there, so a wrong answer
-- makes its action fail, or has it upload a blob again.
--
-- Not covered: a blob on another shard than its own. None is stored there, and if it were, nobody would look there.
bool prop_a_blob_is_there_if_its_own_shard_has_it(blobs_of_shards shards, digests_asked digests, place_asked i, Digest d) {
  if (!is_asked_at(digests, i, d)) return true;
  said_of_each said = said_by_shards(shards, digests);
  if (is_of_no_bytes(d) || is_on_its_shard(shards, d)) return says_there(said, i);
  return says_missing(said, i);
}

-- There is one answer for each digest, and no more.
--
-- Why: whoever asks whether all of some blobs are there looks at every answer.
bool prop_shards_say_one_thing_for_each_digest(blobs_of_shards shards, digests_asked digests) {
  return has_one_for_each(said_by_shards(shards, digests), digests);
}

-- A blob for which its shard gives no answer is said to be missing. `said` is any answers, also fewer than there are digests.
--
-- Why: a client then uploads it again, or has its action run again. If it were told that the blob is there, its action would fail.
bool prop_a_blob_without_an_answer_is_missing(said_by_each said, digests_asked digests, place_asked i) {
  return !has_no_answer(said, digests, i) || says_missing(put_together(said, digests), i);
}

/-! ## Which shard -/

-- A digest belongs to one of the shards, however many there are.
--
-- Why: a blob that belongs to none could never be stored.
bool prop_a_digest_belongs_to_one_of_the_shards(Digest d, uint32_t n) {
  return n == 0 || is_of_some_shard(d, n);
}

-- To each shard belong some digests. They are looked for among many more than it takes, with numbers in all places of the hash: so a rule
-- that goes by other bits, or mixes them first, would do as well.
--
-- Why: what the shards take together is the memory that the server has, and one without digests adds none.
bool prop_each_shard_has_some_digests(uint32_t n, uint32_t shard) {
  return shard >= n || has_some_digest(n, shard);
}

-- With as many shards as the model has, a digest belongs to the same one.
--
-- Why: what the model of several shards does, in `spec.model.cluster.Cas`, is proved to look like one store.
bool prop_a_digest_belongs_to_the_shard_of_the_models(Digest d) {
  return is_of_shard(d, NUM_SHARDS, shard_of(d));
}
