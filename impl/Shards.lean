module

public import impl.Frames
public import impl.Store
public import Std.Sync.Mutex

/-! Storage on several hosts. Each of them, a shard, has the blobs and results whose digest it is for, and evicts what it has not used for
longest. This is the end that asks them: the server, and its workers. The other end is `impl.ShardServer`.

A digest always goes to the same shard, so all who use the same shards have to list them in the same order. What a shard had is gone when it
ends, which is as if it had evicted all of that. -/

@[expose] public section

namespace Shards

/-! ## Which shard has what -/

/-- The shard for a digest, of `n`. The bits of a hash are as good as random, so they fill evenly. -/
def shardOf (n : Nat) (d : Digest) : Nat := (hash d).toNat % n

/-- The digests that one shard is asked about, in order. -/
def split (n : Nat) (digests : List Digest) (shard : Nat) : List Digest := digests.filter (shardOf n · == shard)

/-- Puts together what the shards answer for each digest of theirs, in the order of all `digests`. A digest for which there is no answer is
taken for missing. -/
def merge (n : Nat) : List Digest → Array (List Bool) → List Bool
  | [], _ => []
  | d :: digests, answers =>
    let i := shardOf n d
    match answers[i]? with
    | some (a :: rest) => a :: merge n digests (answers.setIfInBounds i rest)
    | _ => false :: merge n digests answers

/-! ## How much to take -/

/-- The most bytes to take from a shard for a key. For a blob that is what its digest says, or nothing if no blob has so many. -/
def most (key : index_key) : Nat :=
  if key.is_result then Frames.maxFrame
  else if key.digest.size_bytes > MAX_CAS_BLOB_SIZE_BYTES then 0
  else key.digest.size_bytes.toNatClampNeg

/-- Whether to take an answer of `size` bytes, if it may have `most`. -/
def fits (most size : Nat) : Bool := size ≤ most

/-! ## Asking about many -/

/-- Puts the empty blob, which is always there, back among answers for all others. -/
def withEmpty : List Digest → List Bool → List Bool
  | [], _ => []
  | d :: digests, there =>
    if d = Store.emptyDigest then true :: withEmpty digests there
    else there.headD false :: withEmpty digests there.tail

section
variable {m : Type → Type} [Monad m] (find : List Digest → m (List Bool))

/-- For each blob, whether it can be read. `find` looks up all but the empty one. -/
@[specialize] def present (digests : List Digest) : m (List Bool) :=
  return withEmpty digests (← find (digests.filter (· != Store.emptyDigest)))

/-- The most blobs to ask about at once. A shard says nothing until it has looked all of them up, and `merge` takes some of the stack for
each. A tree may have millions. -/
def maxAtOnce : Nat := 100000

/-- Whether all of some blobs can be read. It does not ask on once one cannot. -/
@[specialize] def hasAll (digests : List Digest) : m Bool := do
  if h : digests = [] then return true
  if (← present find (digests.take maxAtOnce)).all id then hasAll (digests.drop maxAtOnce) else return false
termination_by digests.length
decreasing_by
  have := List.length_pos_iff.mpr h
  simp only [List.length_drop, maxAtOnce]; omega

end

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
  /-- How many calls wait for shards. -/
  private calls : IO.Ref Nat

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

/-- The number that some characters are, as `String.toNat?` reads them: digits, and between two digits there may be one `_`, which
counts for nothing. `digit` says whether the last character was a digit, and `n` is the number so far. -/
def numberIn (digit : Bool) (n : Nat) : List Char → Option Nat
  | [] => if digit then some n else none
  | c :: rest =>
    if c = '_' then (if digit then numberIn false n rest else none)
    else if c.isDigit then numberIn true (n * 10 + (c.toNat - '0'.toNat)) rest
    else none

/-- What is between the `sep` in some characters: always one part more than there are `sep`. -/
def parts (sep : Char) : List Char → List (List Char)
  | [] => [[]]
  | c :: rest =>
    if c = sep then [] :: parts sep rest
    else match parts sep rest with
      | first :: others => (c :: first) :: others
      | [] => [[c]]

/-- `ADDRESS:PORT` in some characters, the address as four numbers with dots. -/
def addressIn (text : List Char) : Option (UInt32 × UInt16) := do
  let [address, port] := parts ':' text | none
  let port ← numberIn false 0 port
  if port ≥ 65536 then none
  let bytes ← (parts '.' address).mapM fun part => do
    let n ← numberIn false 0 part
    if n < 256 then some n.toUInt32 else none
  let [a, b, c, d] := bytes | none
  return (a <<< 24 ||| b <<< 16 ||| c <<< 8 ||| d, port.toUInt16)

/-- `ADDRESS:PORT`, the address as four numbers with dots: `spec.claims.Addresses` says what is proved of it. -/
def readAddress (s : String) : Option (UInt32 × UInt16) := addressIn s.toList

/-- Addresses with commas between them. -/
def readNames (names : String) : Option (List (UInt32 × UInt16)) := (parts ',' names.toList).mapM addressIn

def new (names : String) (addresses : List (UInt32 × UInt16)) : IO Shards := do
  let all ← addresses.toArray.mapM fun (address, port) => return { address, port, idle := ← Std.Mutex.new [] }
  if h : 0 < all.size then return { names, all, nonempty := h, calls := ← IO.mkRef 0 }
  else throw <| .userError "no shards"

/-- Closes the connections that nobody uses. -/
def close (s : Shards) : IO Unit := do
  for shard in s.all do
    for c in ← shard.idle.atomically (modifyGet fun idle => (idle, [])) do c.close

/-- The most calls that may wait for shards: each has a thread, and a process that cannot have another one ends. -/
private def maxCalls : Nat := 2000

/-- Whether another call may wait for shards. It has to `leave` then, once it does not any more. -/
def enter (s : Shards) : BaseIO Bool :=
  s.calls.modifyGet fun n => if n < maxCalls then (true, n + 1) else (false, n)

def leave (s : Shards) : BaseIO Unit := s.calls.modify (· - 1)

/-- What calls to shards fail with if they cannot be reached, or do not answer as they should. -/
private def unreachable (e : IO.Error) : IO.Error := .resourceVanished 0 s!"no answer from a shard: {e}"

/-- Whether an error says that asking again later may help. -/
def isUnreachable : IO.Error → Bool
  | .resourceVanished .. => true
  | _ => false

/-- Asks a shard something, on a connection that nobody else uses meanwhile. All that is asked may be asked twice, so a connection that was
idle may turn out to have ended. Gives what the answer is, and its bytes, or how many there are if that is more than `most`. -/
private def _root_.Shard.ask (s : Shard) (kind : UInt8) (data : ByteArray) (first : ByteArray := .empty)
    (most : Nat := Frames.maxFrame) : IO (UInt8 × Except Nat ByteArray) := do
  let on (c : Socket) : IO (UInt8 × Except Nat ByteArray) := do
    try
      Frames.send c kind data first
      let (kind, n) ← Frames.receiveHeader c
      if !fits most n then
        c.close -- as nobody takes what comes now
        return (kind, .error n)
      let answer := (kind, .ok (← Frames.exactly c n))
      let kept ← s.idle.atomically do
        if (← get).length ≥ maxIdle then return false
        modify (c :: ·)
        return true
      if !kept then c.close
      return answer
    catch e => c.close; throw e
  if let some c ← s.idle.atomically (modifyGet fun idle => (idle.head?, idle.tail)) then
    match ← (on c).toBaseIO with
    | .ok answer => return answer
    -- It took too long, and would again.
    | .error e@(.resourceExhausted ..) => throw (unreachable e)
    | .error _ => pure ()
    -- The shard may have ended since, and then the others are of no use either.
    for c in ← s.idle.atomically (modifyGet fun idle => (idle, [])) do c.close
  try
    let c ← Socket.connect s.address s.port patience.toUInt32
    try Frames.send c Frame.hello version catch e => c.close; throw e
    on c
  catch e => throw (unreachable e)

private def unexpected (kind : UInt8) : IO.Error := unreachable <| .userError s!"a shard answers with a frame of kind {kind}"

private def shard (s : Shards) (d : Digest) : Shard :=
  s.all[shardOf s.all.size d]'(Nat.mod_lt _ s.nonempty)

/-- What there is for a key, or how many bytes that has if it is more than `most`. That uses it. -/
def getWithin (s : Shards) (key : index_key) (most : Nat) : IO (Except Nat (Option ByteArray)) := do
  let (kind, data) ← (s.shard key.digest).ask Frame.get (Frames.encodeKey key) (most := most)
  if kind == Frame.data then return data.map some
  if kind == Frame.no then return .ok none
  throw (unexpected kind)

/-- What there is for a key. That uses it. A shard gives no more for a blob than its digest says. -/
def get? (s : Shards) (key : index_key) : IO (Option ByteArray) := do
  match ← s.getWithin key (most key) with
  | .ok data => return data
  | .error _ => throw <| unreachable <| .userError "a shard answers with more than a blob has"

/-- Stores something, or gives `false` if there is no room. -/
def put (s : Shards) (key : index_key) (data : ByteArray) : IO Bool := do
  let (kind, _) ← (s.shard key.digest).ask Frame.put data (first := Frames.encodeKey key)
  if kind == Frame.yes then return true
  if kind == Frame.no then return false
  throw (unexpected kind)

/-- For each of at most `maxAtOnce` blobs, whether it is there. That uses it. All shards are asked at once. -/
def find (s : Shards) (digests : List Digest) : IO (List Bool) := do
  let one (shard : Shard) (theirs : List Digest) : IO (List Bool) := do
    let (kind, data) ← shard.ask Frame.find (Frames.encodeDigests theirs)
    let .ok data := data | throw (unexpected kind)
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
