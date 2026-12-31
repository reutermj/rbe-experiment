module

public import impl.Frames
public import impl.Store
public import Std.Sync.Mutex

/-! Storage on several hosts. Each of them, a shard, has the blobs and results whose digest it is for, and evicts what
it has not used for longest. This is the end that asks them: the server, and its workers. The other end is
`impl.ShardServer`.

A digest always goes to the same shard, so all who use the same shards have to list them in the same order. What a
shard had is gone when it ends, which is as if it had evicted all of that. -/

@[expose] public section

namespace Shards

/-! ## Which shard has what -/

/-- The shard for a digest, of `n`. The bits of a hash are as good as random, so they fill evenly. -/
def shardOf (n : Nat) (d : Digest) : Nat := (hash d).toNat % n

/-- The digests that one shard is asked about, in order. -/
def split (n : Nat) (digests : List Digest) (shard : Nat) : List Digest := digests.filter (shardOf n · == shard)

/-- Puts together what the shards answer for each digest of theirs, in the order of all `digests`. A digest for which
there is no answer is taken for missing. -/
def merge (n : Nat) : List Digest → Array (List Bool) → List Bool
  | [], _ => []
  | d :: digests, answers =>
    let i := shardOf n d
    match answers[i]? with
    | some (a :: rest) => a :: merge n digests (answers.setIfInBounds i rest)
    | _ => false :: merge n digests answers

end Shards

end

public section

/-- A shard, and connections to it that nobody uses now. -/
private structure Shard where
  address : UInt32
  port : UInt16
  idle : Std.Mutex (List Socket)

/-- All shards. There is one at least. -/
structure Shards where
  private mk ::
  /-- Where they are, as the server was told: `ADDRESS:PORT,...`. -/
  names : String
  private all : Array Shard
  private nonempty : 0 < all.size

namespace Shards

/-! ## Calls

Whoever connects says `version`, and then asks one thing after the other, each answered before the next. -/

/-- Change it with the protocol. -/
def version : ByteArray := "rbe-shard 1".toUTF8

def Frame.hello : UInt8 := 1
/-- A key, answered with `data` or `no`. -/
def Frame.get : UInt8 := 2
/-- A key and what to store for it, answered with `yes`, or `no` if there is no room. -/
def Frame.put : UInt8 := 3
/-- `encodeDigests`, answered with `data`: a byte for each blob, 1 if it is there. -/
def Frame.find : UInt8 := 4
def Frame.data : UInt8 := 5
def Frame.yes : UInt8 := 6
def Frame.no : UInt8 := 7

/-- How long to wait for a shard while nothing moves, in seconds. -/
def patience : Nat := 30

/-- The most connections to one shard to keep while nobody uses them. -/
private def maxIdle : Nat := 64

/-- `ADDRESS:PORT`, the address as four numbers with dots. -/
def readAddress (s : String) : Option (UInt32 × UInt16) := do
  let [address, port] := s.splitOn ":" | none
  let port ← port.toNat?
  if port ≥ 65536 then none
  let bytes ← (address.splitOn ".").mapM fun part => do
    let n ← part.toNat?
    if n < 256 then some n.toUInt32 else none
  let [a, b, c, d] := bytes | none
  return (a <<< 24 ||| b <<< 16 ||| c <<< 8 ||| d, port.toUInt16)

/-- Addresses with commas between them. -/
def readNames (names : String) : Option (List (UInt32 × UInt16)) := (names.splitOn ",").mapM readAddress

def new (names : String) (addresses : List (UInt32 × UInt16)) : IO Shards := do
  let all ← addresses.toArray.mapM fun (address, port) => return { address, port, idle := ← Std.Mutex.new [] }
  if h : 0 < all.size then return { names, all, nonempty := h } else throw <| .userError "no shards"

/-- Asks a shard something, on a connection that nobody else uses meanwhile. All that is asked may be asked twice, so a
connection that was idle may turn out to have ended. -/
private def _root_.Shard.ask (s : Shard) (kind : UInt8) (data : ByteArray) (first : ByteArray := .empty) :
    IO (UInt8 × ByteArray) := do
  let on (c : Socket) : IO (UInt8 × ByteArray) := do
    try
      Frames.send c kind data first
      let answer ← Frames.receive c
      let kept ← s.idle.atomically do
        if (← get).length ≥ maxIdle then return false
        modify (c :: ·)
        return true
      if !kept then c.close
      return answer
    catch e => c.close; throw e
  if let some c ← s.idle.atomically (modifyGet fun idle => (idle.head?, idle.tail)) then
    if let .ok answer ← (on c).toBaseIO then return answer
    -- The shard may have ended since, and then the others are of no use either.
    for c in ← s.idle.atomically (modifyGet fun idle => (idle, [])) do c.close
  let c ← Socket.connect s.address s.port
  try
    c.setPatience patience.toUInt32
    Frames.send c Frame.hello version
  catch e => c.close; throw e
  on c

private def unexpected (kind : UInt8) : IO.Error := .userError s!"a shard answers with a frame of kind {kind}"

private def shard (s : Shards) (d : Digest) : Shard :=
  s.all[shardOf s.all.size d]'(Nat.mod_lt _ s.nonempty)

/-- What there is for a key. That uses it. -/
def get? (s : Shards) (key : index_key) : IO (Option ByteArray) := do
  let (kind, data) ← (s.shard key.digest).ask Frame.get (Frames.encodeKey key)
  if kind == Frame.data then return some data
  if kind == Frame.no then return none
  throw (unexpected kind)

/-- Stores something, or gives `false` if there is no room. -/
def put (s : Shards) (key : index_key) (data : ByteArray) : IO Bool := do
  let (kind, _) ← (s.shard key.digest).ask Frame.put data (first := Frames.encodeKey key)
  if kind == Frame.yes then return true
  if kind == Frame.no then return false
  throw (unexpected kind)

/-- For each blob, whether it is there. That uses it. All shards are asked at once. -/
def find (s : Shards) (digests : List Digest) : IO (List Bool) := do
  let one (shard : Shard) (theirs : List Digest) : IO (List Bool) := do
    let (kind, data) ← shard.ask Frame.find (Frames.encodeDigests theirs)
    if kind != Frame.data || data.size != theirs.length then throw (unexpected kind)
    return data.toList.map (· == 1)
  -- The first one is asked on this thread: often there is no other.
  let some mine := digests.head?.map (shardOf s.all.size) | return []
  let theirs := split s.all.size digests
  let others ← s.all.mapIdxM fun i shard =>
    if i == mine || (theirs i).isEmpty then return Task.pure (.ok [])
    else IO.asTask (prio := .dedicated) (one shard (theirs i))
  let answer ← one (s.shard digests.head!) (theirs mine)
  let answers ← others.mapM fun t => do IO.ofExcept (← IO.wait t)
  let answers := answers.setIfInBounds mine answer
  return merge s.all.size digests answers

end Shards
