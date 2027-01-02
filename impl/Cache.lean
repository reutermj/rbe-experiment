module

public import Std.Sync.Mutex
public import impl.ActionCache
public import impl.Grpc
public import impl.Messages
public import impl.Room
public import impl.Shards
public import impl.Storage

/-! The cache's calls, on one store in memory, or on several in `impl.Shards`. `FindMissingBlobs`, `Read` and `Write` answer with the
functions of `impl.Store`, and the action cache with those of `impl.ActionCache`, which are proved to be the model's. -/

public section

open Grpc

/-- The storage, each part with a lock of its own.

Lean never updates in place what several threads can reach, so adding to a table copies all of it. In parts, that is a few entries, and
calls rarely wait for each other. -/
structure Locked where
  private mk ::
  /-- The most memory that entries may take. -/
  limit : Nat
  private ledger : Std.Mutex Ledger
  private evicting : Std.Mutex Unit
  private parts : Array (Std.Mutex Store)
  private nonempty : 0 < parts.size

namespace Locked

/-- How many parts: a million digests make 61 in each. -/
def count : Nat := 16384

def new (limit : Nat) : IO Locked := do
  let ledger ← Std.Mutex.new {}
  let evicting ← Std.Mutex.new ()
  let first ← Std.Mutex.new {}
  let mut parts : { s : Array (Std.Mutex Store) // 0 < s.size } := ⟨#[first], by simp⟩
  for _ in [1:count] do
    parts := ⟨parts.val.push (← Std.Mutex.new {}), by simp⟩
  return { limit, ledger, evicting, parts := parts.val, nonempty := parts.property }

/-- The part that `d` is in, by high bits of the hash: a `HashMap` in it uses the low ones. -/
@[inline] private def part (s : Locked) (d : Digest) : Std.Mutex Store :=
  s.parts[(hash d >>> 32).toNat % s.parts.size]'(Nat.mod_lt _ s.nonempty)

/-- What calls do with the storage. -/
abbrev Step := ReaderT Locked IO

@[always_inline] private instance : Steps Step where
  ledger f s := s.ledger.atomically (modifyGet f)
  part d f s := (s.part d).atomically (modifyGet f)
  parts f init and s := s.parts.foldlM (init := init) fun all part => return and all (← part.atomically (modifyGet f))
  alone steps s := s.evicting.atomically (steps s)

/-- `Storage.newest`, `use` and `put`, with these locks. -/
def newest (s : @& Locked) : IO UInt64 := (Storage.newest : Step UInt64) s
def use (s : @& Locked) (group : UInt64) (key : index_key) : IO (Option ByteArray × UInt64) :=
  (Storage.use s.limit group key : Step _) s
def put (s : Locked) (key : index_key) (data : ByteArray) : IO Bool := (Storage.put s.limit key data : Step _) s

/-- How much memory the ledger says is taken, and how much entries take. The same between calls. -/
def bytes (s : Locked) : IO (Nat × Nat) := do
  let ledger ← s.ledger.atomically get
  let mut bytes := 0
  for part in s.parts do
    bytes := bytes + (← part.atomically get).entries.fold (init := 0) fun n _ e => n + Storage.memoryOf e.data
  return (ledger.bytes, bytes)

end Locked

/-- The newest group, which each call asks for once, and keeps. It is apart from the storage so that looking something up only borrows that:
counting references to it, all threads on one place in memory, would take longer than the rest. -/
abbrev Group := IO.Ref UInt64

def Locked.group (s : Locked) : IO Group := do IO.mkRef (← s.newest)

def Locked.get? (s : @& Locked) (g : Group) (key : index_key) : IO (Option ByteArray) := do
  let group ← g.get
  let (data, now) ← s.use group key
  if now != group then g.set now
  return data

/-- The blob for a digest, if it can be read. The empty one always can. -/
def Locked.blob? (s : @& Locked) (g : Group) (d : Digest) : IO (Option ByteArray) :=
  if d = Store.emptyDigest then return some .empty else s.get? g (blobKey d)

def Locked.has (s : @& Locked) (g : Group) (d : Digest) : IO Bool := return (← s.blob? g d).isSome

/-- Where blobs and results are. -/
inductive Cache where
  | here (storage : Locked)
  | shards (shards : Shards)

namespace Cache

/-- A cache whose blobs and action results take at most `limit` bytes. -/
def new (limit : Nat) : IO Cache := return .here (← Locked.new limit)

/-- Whether its calls wait for other hosts. -/
def waits : Cache → Bool
  | here _ => false
  | shards _ => true

/-- With shards, each has groups of its own, and starts from its newest at each request. -/
def group : @& Cache → IO Group
  | here s => s.group
  | shards _ => IO.mkRef 0

private def get? (c : @& Cache) (g : Group) (key : index_key) : IO (Option ByteArray) :=
  match c with
  | here s => s.get? g key
  | shards s => s.get? key

/-- The blob for a digest, if it can be read. The empty one always can. -/
def blob? (c : @& Cache) (g : Group) (d : Digest) : IO (Option ByteArray) :=
  match c with
  | here s => s.blob? g d
  | shards s => if d = Store.emptyDigest then return some .empty else s.get? (blobKey d)

def has (c : @& Cache) (g : Group) (d : Digest) : IO Bool :=
  match c with
  | here s => s.has g d
  | shards s => Shards.hasAll s.find [d]

/-- Whether all of these blobs can be read. -/
def hasAll (c : @& Cache) (g : Group) (digests : Array Digest) : IO Bool :=
  match c with
  | here s => digests.allM (s.has g)
  | shards s => Shards.hasAll s.find digests.toList

def put (c : Cache) (key : index_key) (data : ByteArray) : IO Bool :=
  match c with
  | here s => s.put key data
  | shards s => s.put key data

end Cache

private def malformed : Reply := { status := invalidArgument Messages.notServed }

/-- A status with words for whoever reads Bazel's output, where what decides gives a code alone. `NOT_FOUND` has none: Bazel expects
it, and shows it to nobody. -/
private def because (code : rpc_code) (why : String) : Status := { code, message := if code == RPC_NOT_FOUND then "" else why }

/-- The answer when other calls take all the memory that one makes room for, again and again. -/
private def full : Reply := { status := resourceExhausted "no memory for this now" }

/-- From how many bytes to parse or hash on, a call is worth another thread. Handing it over takes several µs of work, and this many bytes
take more. -/
private def largeSize : Nat := 4096
private def largeHash : Nat := 32768

/-- Runs something on another thread. If the cache waits for others, then on a thread that is there for that alone: if there are too many
of those, or the others fail, it ends with `failed`, and the client may try again. -/
private def Cache.onThread {α : Type} (c : Cache) (failed : Status → α) (act : Unit → IO α) : IO (Task (Except IO.Error α)) := do
  let .shards s := c | IO.asTask (do act (← pure ()))
  if !(← s.enter) then return .pure (.ok (failed (resourceExhausted "too many calls wait for the storage")))
  IO.asTask (prio := .dedicated) do
    try act () catch e =>
      IO.eprintln (toString e)
      return failed { code := RPC_UNAVAILABLE, message := "no answer from the storage" }
    finally s.leave

/-- `Grpc.answering`, but on another thread too if the cache waits for others. -/
private def Cache.answering (c : Cache) (large : Bool) (reply : Unit → IO Reply) : IO Answer := do
  if c.waits then return .later (← c.onThread (fun status => { status }) reply) else Grpc.answering large reply

/-- What to do if the client of a call leaves, which the connection's thread says, while other threads make the reply. -/
private structure Leaving where
  hasLeft : IO.Ref Bool
  /-- Has the call not wait for room any more. -/
  act : IO.Ref (BaseIO Unit)

/-- The client has left. -/
private def Leaving.leave (l : Leaving) : BaseIO Unit := do
  l.hasLeft.set true
  (← l.act.get)

/-- From now on, `act` is what to do if the client leaves, also if it has left already: one of the two sees what the other did. -/
private def Leaving.set (l : Leaving) (act : BaseIO Unit) : BaseIO Unit := do
  l.act.set act
  if ← l.hasLeft.get then act

/-- Carries out the turns of a call, from this one on. `ticket` is the room that it has, which it holds until its reply is sent, and gives
back before it asks again: so nobody who has room waits for more. `reply` is given how many bytes it may have, and says how many it needs
if those are more. -/
private partial def Cache.carryOut (c : Cache) (room : Room) (leaving : Leaving) (reply : Nat → IO (Except Nat Reply))
    (ticket : Option Room.Ticket) : Room.Turn Reply → BaseIO (Task (Except IO.Error Reply))
  | .left => return .pure (.ok { status := { code := RPC_CANCELLED } })
  | .refused => return .pure (.ok { status := noRoom })
  | .answer reply =>
    let free : BaseIO Unit := if let some ticket := ticket then ticket.done else pure ()
    return .pure (.ok { reply with done := some do (reply.done.getD (pure ())); free })
  | .ask size => do
    let ticket ← room.ask size
    leaving.set ticket.left
    let next (got : Bool) := c.carryOut room leaving reply (if got then some ticket else none) (Room.asked size got)
    if ← IO.hasFinished ticket.got then next ticket.got.get else BaseIO.bindTask ticket.got next
  | .work size => do
    let free : BaseIO Unit := if let some ticket := ticket then ticket.done else pure ()
    let work ← (c.onThread (fun status => .ok { status }) fun _ => reply size).toBaseIO
    BaseIO.bindTask (match work with | .ok made => made | .error e => .pure (.error e)) fun
      | .ok made => do
        let next := Room.worked (← leaving.hasLeft.get) made
        if next matches .answer _ then c.carryOut room leaving reply ticket next
        else
          free
          c.carryOut room leaving reply none next
      | .error e => do
        free
        return .pure (.error e)

/-- A reply that is made with room for so many bytes at first. -/
private def Cache.answeringWithin (c : Cache) (room : Room) (size : Nat) (reply : Nat → IO (Except Nat Reply)) : IO Answer := do
  let leaving : Leaving := { hasLeft := ← IO.mkRef false, act := ← IO.mkRef (pure ()) }
  return .later (← c.carryOut room leaving reply none (Room.begin false size)) leaving.leave

private def Cache.findMissingBlobs (c : Cache) (data : ByteArray) : IO Answer := c.answering (data.size ≥ largeSize) fun _ => do
  if let .shards s := c then
    let some digests := Messages.decodeFindMissingBlobs data | return malformed
    let there ← Shards.present s.find digests.toList
    return .one (Messages.encodeDigests ((digests.toList.zip there).filterMap fun (d, is) => if is then none else some d).toArray)
  let group ← c.group
  if let some request := Messages.decodeUsualFindMissingBlobs data then
    return .one (← Messages.copyDigests data request fun d => return !(← c.has group d))
  let some request := Messages.decodeAnyFindMissingBlobs data | return malformed
  return .one (Messages.encodeDigests (← request.filterM fun d => return !(← c.has group d)))

/-- The messages for some pieces of a blob, each with what comes before it. The pieces stay where the blob is. -/
private def pieceMessages (blob : ByteArray) (pieces : List (Nat × Nat)) : Array Bytes :=
  pieces.foldl (init := Array.emptyWithCapacity (2 * pieces.length)) fun out (start, stop) =>
    let n := stop - start
    let field := Messages.putVarint (ByteArray.empty.push 82) n.toUInt64 -- `data`, field 10
    (out.push (.ofByteArray (messageHeader (field.size + n) ++ field))).push ((Bytes.ofByteArray blob).slice start stop)

/-- Why a `Read` is refused. -/
private def notRead (code : rpc_code) : Status :=
  because code "a Read with a read_limit, which this server does not have, or from beyond the end of the blob"

/-- The answer to a `Read` of a blob that is no one else's: all of it is in the reply. -/
private def readWhole (blob : Option ByteArray) (request : ReadRequest) : Reply := Id.run do
  let (code, start) := Store.readStart (blob.map (·.size)) request
  let some blob := blob | return { status := notRead code }
  if code != RPC_OK then return { status := notRead code }
  return { status := ok, messages := pieceMessages blob (Room.pieces blob.size start (blob.size / Room.readPiece + 1)) }

/-- The next messages of a `Read` from the storage here, from `pos` on. The blob is looked up each time, which uses it, and nothing keeps
it meanwhile: what the client cannot take now is a copy. So it may be evicted before its end, and then that is the answer. -/
private def readNext (s : Locked) (group : Group) (d : Digest) (pos : IO.Ref Nat) (most : Nat) : IO Next := do
  let some blob ← s.blob? group d | return .last #[] { code := RPC_NOT_FOUND }
  let pieces := Room.pieces blob.size (← pos.get) (Room.piecesFor most)
  let messages := pieceMessages blob pieces
  let messages := if !Room.isCopied most (messages.foldl (· + ·.size) 0) then messages
    else messages.map fun part => .ofByteArray part.toByteArray
  let stop := (pieces.getLast?.map (·.2)).getD blob.size
  pos.set stop
  return if stop < blob.size then .more messages else .last messages ok

private def Cache.read (c : Cache) (room : Room) (data : ByteArray) : IO Answer := do
  let some request := Messages.decodeRead data | return .now malformed
  -- No blob has a size that is not its own, so if this one is none, then there is no such blob.
  let size := request.resource.size_bytes
  if size < 0 || size > MAX_CAS_BLOB_SIZE_BYTES then return .now { status := { code := (Store.readStart none request).1 } }
  match c with
  | .shards _ =>
    c.answeringWithin room (Shards.most (blobKey request.resource)) fun _ =>
      return .ok (readWhole (← c.blob? (← c.group) request.resource) request)
  | .here s =>
    let group ← s.group
    let blob ← s.blob? group request.resource
    -- A small one is sent as it is: that is no more than each call has anyway.
    if blob.all (·.size ≤ Room.readPiece) then return .now (readWhole blob request)
    let (code, start) := Store.readStart (blob.map (·.size)) request
    if code != RPC_OK then return .now { status := notRead code }
    let pos ← IO.mkRef start
    return .now { status := ok, rest := some {
      size := (blob.map (·.size)).getD 0 - start
      next := readNext s group request.resource pos } }

/-- An upload waits when about twice this many of its bytes are still to be hashed. -/
private def maxUnhashed : Nat := 1048576

private def tooLarge : Status := invalidArgument "the blob is larger than max_cas_blob_size_bytes"

private def Cache.write (c : Cache) : IO Handler := do
  let upload ← IO.mkRef ({} : Store.PartialUpload)
  let answer (upload : Store.Done) : IO Reply := do
    let (code, data) := Store.verdict (← c.has (← c.group) upload.resource) upload
    if code != RPC_OK then
      return { status := because code "an upload that names no blob, or whose bytes are not those of the digest and size in its \
        name, or are more than max_cas_blob_size_bytes" }
    if let some data := data then
      if !(← c.put (blobKey upload.resource) data) then return full
    return .one (Messages.encodeWrite upload.resource.size_bytes)
  -- What was being hashed a while ago, and up to where. We wait for it before going much further.
  let earlier ← IO.mkRef (Task.pure Sha256.initial, 0)
  -- The blob that the call has room for, or waits to have.
  let asked ← IO.mkRef (none : Option Digest)
  return {
    -- All of the blob, which the first message names: if that is not whole yet, its name comes first.
    room := fun message _ => do
      let mut named ← upload.modifyGet fun u => (if u.started then some u.resource else none, u)
      if named.isNone then
        match Room.nameAt message.size (message.get 0) (message.get 1) (message.get 2) with
        | .later => return .later
        | .nowhere => pure ()
        | .at start stop => named := Messages.parseWriteName (message.slice start stop).toByteArray
      let some resource := named
        | return .answer { status := invalidArgument "a first message of a Write of more than 64 KiB that does not begin with its \
            resource_name, or that names no blob" }
      if resource.size_bytes > MAX_CAS_BLOB_SIZE_BYTES then return .answer { status := tooLarge }
      -- If it is there already, the rest of it need not come.
      if let .here s := c then
        if ← s.has (← s.group) resource then return .answer (.one (Messages.encodeWrite resource.size_bytes))
      asked.set resource
      return .room resource.size_bytes.toNatClampNeg
    holds := upload.modifyGet fun u => ((u.data.size, if u.whole then u.resource.size_bytes.toNatClampNeg - u.data.size else 0), u)
    message := fun data => do
      let some (request, bytes) := Messages.decodeWrite data | return .error malformed.status
      -- A message may name two blobs, of which the last one counts: then there is no room for that.
      if let some resource := ← asked.get then
        if request.has_resource && request.resource ≠ resource then
          return .error (invalidArgument "a Write that names more than one blob")
      upload.modify (·.add request bytes)
      -- What `Store.write` would answer in the end, but before the bytes fill our memory. The first message names the blob, and none this
      -- large is there already.
      if (← upload.modifyGet fun u => (u.resource.size_bytes, u)) > MAX_CAS_BLOB_SIZE_BYTES then
        return .error tooLarge
      let (hash, hashed) ← upload.modifyGet fun u => ((u.hash, u.hashed), u)
      let (task, upTo) ← earlier.get
      if hashed ≥ upTo + maxUnhashed then
        discard <| IO.wait task
        earlier.set (hash, hashed)
      return .ok ()
    finish := do
      let upload ← upload.swap {}
      if c.waits then return ← c.answering true fun _ => do answer upload.done
      if (← IO.hasFinished upload.hash) && upload.data.size < upload.hashed + largeHash then
        return .now (← answer upload.done)
      return .later (← IO.mapTask (answer <| upload.doneWith ·) upload.hash) }

/-- What `GetActionResult` says of an action, for a call that has room for so many bytes, or how many it needs if those are more. -/
private def Cache.resultWithin (c : Cache) (action : Digest) (most : Nat) : IO (Except Nat (rpc_code × ByteArray)) := do
  let group ← c.group
  let result? (most : Nat) : IO (Except Nat (Option ByteArray)) := match c with
    | .here s => return .ok (← s.get? group (resultKey action))
    | .shards s => s.getWithin (resultKey action) most
  ActionCache.getWithin (c.blob? group) (c.hasAll group) result? most

/-- Carries out the turns of a call for the result of an action, from this one on, to the last one, which it gives with the room that the
call has then. That is `carryOut` for a call whose thread is there for it alone: it waits here, for room and for shards. -/
private partial def Cache.lookUp (c : Cache) (room : Room) (leaving : Leaving) (action : Digest) (ticket : Option Room.Ticket) :
    Room.Turn (rpc_code × ByteArray) → IO (Room.Turn (rpc_code × ByteArray) × Option Room.Ticket)
  | .ask size => do
    let ticket ← room.ask size
    leaving.set ticket.left
    let got ← IO.wait ticket.got
    c.lookUp room leaving action (if got then some ticket else none) (Room.asked size got)
  | .work size => do
    let free : BaseIO Unit := if let some ticket := ticket then ticket.done else pure ()
    let made ← try c.resultWithin action size catch e => free; throw e
    let next := Room.worked (← leaving.hasLeft.get) made
    if next matches .answer _ then return (next, ticket)
    free
    c.lookUp room leaving action none next
  | last => return (last, ticket)

/-- What `Execute` finds for its action. -/
inductive CachedResult where
  /-- The result to answer with, still encoded, and what to run once that answer is sent: until then the call has room for it. -/
  | found (result : ByteArray) (sent : BaseIO Unit)
  /-- There is none to answer with. The action is to run, and the call has no room. -/
  | nothing
  /-- So it is too, but there was no room to look. -/
  | noRoom

/-- Looks for the cached result that `Execute` answers with. Call it only on a thread that no others need, as it may wait for long.
`onLeaving` is to run what it is given once the client has left. -/
def Cache.cachedResult (c : Cache) (room : Room) (action : Digest) (onLeaving : BaseIO Unit → BaseIO Unit) :
    IO CachedResult := do
  let leaving : Leaving := { hasLeft := ← IO.mkRef false, act := ← IO.mkRef (pure ()) }
  onLeaving leaving.leave
  let (last, ticket) ← c.lookUp room leaving action none (Room.begin false Room.firstWindow)
  let free : BaseIO Unit := if let some ticket := ticket then ticket.done else pure ()
  if let some result := ActionCache.cached last then return .found result free
  free
  return if last matches .refused then .noRoom else .nothing

private def Cache.getActionResult (c : Cache) (room : Room) (data : ByteArray) : IO Answer := do
  let some digest := Messages.decodeGetActionResult data | return .now malformed
  let reply : rpc_code × ByteArray → Reply := fun (code, result) => if code == RPC_OK then .one result else { status := { code } }
  let within (most : Nat) : IO (Except Nat Reply) := return (← c.resultWithin digest most).map reply
  match c with
  | .shards _ =>
    -- Its size is not known. Most are so small that they need no room: a shard that has a larger one says how large it is.
    c.answeringWithin room Room.firstWindow within
  | .here s =>
    let group ← s.group
    let found := ActionCache.find (← s.get? group (resultKey digest))
    let need := ActionCache.roomFor found
    -- While it waits for room it holds on to nothing that was found.
    if need > 0 then return ← c.answeringWithin room need within
    let large := found.any fun (result, blobs) => result.size ≥ largeSize || !blobs.trees.isEmpty
    Grpc.answering large fun _ => return reply (← ActionCache.get (c.blob? group) (c.hasAll group) found)

private def Cache.updateActionResult (c : Cache) (data : ByteArray) : IO Answer := c.answering false fun _ => do
  let some (digest, result) := Messages.decodeUpdateActionResult data | return malformed
  let code ← ActionCache.update (c.put (resultKey digest)) result
  return if code == RPC_OK then .one result
    else if code == RPC_RESOURCE_EXHAUSTED then full else malformed

/-- The calls of the cache. `room` is for those that need much memory while they are in progress. `execution` is whether there are more
calls, for `GetCapabilities` to say. -/
def Cache.service (c : Cache) (room : Room) (execution : Bool := false) : Service
  | "/build.bazel.remote.execution.v2.Capabilities/GetCapabilities" =>
    some (unary fun _ => return .now (.one (Messages.encodeCapabilities (Capabilities.GetCapabilities execution))))
  | "/build.bazel.remote.execution.v2.ContentAddressableStorage/FindMissingBlobs" =>
    some (unary c.findMissingBlobs (large := true))
  | "/build.bazel.remote.execution.v2.ActionCache/GetActionResult" => some (unary (c.getActionResult room))
  | "/build.bazel.remote.execution.v2.ActionCache/UpdateActionResult" =>
    some (unary c.updateActionResult (large := true))
  | "/google.bytestream.ByteStream/Read" => some (unary (c.read room))
  | "/google.bytestream.ByteStream/Write" => some c.write
  | _ => none -- answered with UNIMPLEMENTED
