module

import impl.Execution
import impl.ShardServer

/-! Three shards on this machine, and a cache that asks them: what it stores is found again, in the right order, a result is gone once a
blob of it is, calls have room for what they fetch, `Execute` too, and shards may end and come back empty. Results with trees are asked for
without shards too. -/

def check (ok : Bool) (message : String) : IO Unit := do
  if !ok then throw (.userError message)

def here : UInt32 := 0x7f000001

def digestOf (data : ByteArray) : Digest := { hash := Sha256.hash data, size_bytes := data.size.toInt64 }

/-- What a task gives, which must be done after so many seconds. -/
def within {α : Type} (seconds : Nat) (late : String) (task : Task (Except IO.Error α)) : IO α := do
  let stop := (← IO.monoMsNow) + 1000 * seconds
  while !(← IO.hasFinished task) do
    check ((← IO.monoMsNow) < stop) s!"{late} after {seconds} seconds: does it wait for room while it has some?"
    IO.sleep 1
  IO.ofExcept task.get

/-- What a call with one message answers. -/
def answerOf (service : Grpc.Service) (path : String) (request : ByteArray) : IO Grpc.Reply := do
  let some handler := service path | throw (.userError s!"no {path}")
  let handler ← handler
  if let .error e ← handler.message (.ofByteArray request) then return { status := e }
  match ← handler.finish with
  | .now reply => return reply
  | .later reply _ => within 30 s!"no answer to {path}" reply

def call (cache : Cache) (room : Room) (path : String) (request : ByteArray) : IO Grpc.Reply :=
  answerOf (cache.service room false) path request

/-- The messages of an answer, one after the other. -/
def bytes (r : Grpc.Reply) : ByteArray := r.messages.foldl (fun out m => out ++ m.toByteArray) .empty

def getResult : String := "/build.bazel.remote.execution.v2.ActionCache/GetActionResult"

/-- A result with an output directory is given once the `Tree` of that is stored, with every file in it. Until then there is none. A client
stores the result and asks for it. -/
def resultsWithTrees (cache : Cache) (storage : String) : IO Unit := do
  let room ← Room.new 100000000
  let directory (files : List ByteArray) (children : List ByteArray) := Messages.encodeDirectory
    { files := (files.map fun data => ("file", digestOf data, false)).toArray
      directories := (children.map fun child => ("child", digestOf child)).toArray, symlinks := #[] }
  let there := "a file that is there".toUTF8
  let atRoot := "a file at the root".toUTF8
  let below := "a file below the root".toUTF8
  let child := directory [below] []
  let middle := directory [] [child]
  let flat := Messages.encodeTree (directory [atRoot] []) #[]
  let deep := Messages.encodeTree (directory [there] [middle]) #[middle, child]
  let unstored := Messages.encodeTree (directory [there] []) #[]
  -- What is missing, the tree, what is stored before the result, and what is stored after the first question.
  for (missing, tree, before, after) in [("a file at the root", flat, [flat], atRoot),
      ("a file two directories below the root", deep, [there, deep], below), ("the tree", unstored, [there], unstored)] do
    for data in before do check (← cache.put (blobKey (digestOf data)) data) "no room for a blob"
    let action := Messages.putDigest .empty (digestOf missing.toUTF8)
    let result := Messages.putBytes .empty 3
      (Messages.putBytes (Messages.putBytes .empty 1 "out".toUTF8) 3 (Messages.putDigest .empty (digestOf tree)))
    let stored ← call cache room "/build.bazel.remote.execution.v2.ActionCache/UpdateActionResult"
      (Messages.putBytes (Messages.putBytes .empty 2 action) 3 result)
    check (stored.status.code == RPC_OK) s!"{storage}: a result without {missing} is not stored: {stored.status.code}"
    let ask := call cache room getResult (Messages.putBytes .empty 2 action)
    check ((← ask).status.code == RPC_NOT_FOUND) s!"{storage}: a result is there without {missing}"
    check (← cache.put (blobKey (digestOf after)) after) "no room for a blob"
    let reply ← ask
    check (reply.status.code == RPC_OK && bytes reply == bytes (.one result))
      s!"{storage}: no result though {missing} is there: {reply.status.code}"

/-- Waits until so many calls wait for room. -/
def waiting (room : Room) (calls : Nat) : IO Unit := do
  let stop := (← IO.monoMsNow) + 30000
  while (← room.inUse).2 != calls do
    check ((← IO.monoMsNow) < stop) s!"{(← room.inUse).2} calls wait for room, and not {calls}"
    IO.sleep 1

def test : IO Unit := do
  let stores ← (List.replicate 3 ()).mapM fun _ => Locked.new 100000000
  let sockets ← stores.mapM fun store => do
    let s ← Socket.listen here 0
    discard <| IO.asTask (prio := .dedicated) (ShardServer.serve store s)
    return s
  let shards ← Shards.new "three" (← sockets.mapM fun s => return (here, ← s.port))
  let cache := Cache.shards shards
  let group ← cache.group

  -- Every other one of some blobs is stored. All answers are in order, and each blob is in one shard.
  let blobs := (List.range 1000).map fun i => s!"blob {i}".toUTF8
  for (data, i) in blobs.zipIdx do
    if i % 2 == 0 then check (← cache.put (blobKey (digestOf data)) data) "no room"
  let digests := blobs.map digestOf
  check ((← shards.find digests) == (List.range 1000).map (· % 2 == 0)) "not what was stored"
  check ((← shards.find (digests ++ digests)).length == 2000) "not an answer for each"
  for (data, i) in blobs.zipIdx do
    check ((← cache.blob? group (digestOf data)) == if i % 2 == 0 then some data else none) s!"blob {i} is wrong"
  let counts ← stores.mapM fun store => do (digests.filterM (store.has (← store.group))).map List.length
  check (counts.sum == 500 && counts.all (· > 100)) s!"not spread: {counts}"
  check (← cache.has group (digestOf .empty)) "the empty blob is not there"
  check (!(← cache.hasAll group digests.toArray) && (← cache.hasAll group #[digests[0]!, digests[2]!])) "hasAll is wrong"

  -- A large blob, and calls from many threads at once, which share the connections.
  let large : ByteArray := ⟨Array.replicate 20000000 7⟩
  check (← cache.put (blobKey (digestOf large)) large) "no room for the large one"
  let tasks ← (List.range 200).mapM fun i => IO.asTask (prio := .dedicated) do
    check ((← shards.find digests) == (List.range 1000).map (· % 2 == 0)) s!"thread {i} got other answers"
    if i % 20 == 0 then check ((← cache.blob? group (digestOf large)) == some large) "the large one is not as it was"
  for t in tasks do IO.ofExcept (← IO.wait t)

  -- A tree may refer to millions, and asking about them takes no more of the stack.
  let many := List.replicate 3000000 digests[0]!
  check (← Shards.hasAll (fun ds => return ds.map fun _ => true) many) "not all of three million"

  -- What clients are to get has a limit: the next one waits until one before it is done.
  let narrow ← Room.new 30000000
  let hash := String.fromUTF8! (Messages.pushHash .empty (digestOf large).hash)
  let read := Messages.putBytes .empty 1 s!"blobs/{hash}/{large.size}".toUTF8
  let one ← call cache narrow "/google.bytestream.ByteStream/Read" read
  let some done := one.done | throw (.userError "nothing to run once it is sent")
  let two ← IO.asTask (prio := .dedicated) (call cache narrow "/google.bytestream.ByteStream/Read" read)
  IO.sleep 300
  check (!(← IO.hasFinished two)) "two large blobs at once"
  done
  let two ← within 40 "no answer to the second Read" two
  check (two.status.code == RPC_OK && two.done.isSome) s!"no room after the first was done: {two.status.code}"

  -- A result is fetched once there is room for it, and its trees once there is room for it and the largest of them. It keeps that room
  -- until it is sent.
  let file (d : Digest) := Messages.putBytes (Messages.putBytes .empty 1 "a".toUTF8) 2 (Messages.putDigest .empty d)
  let tree := Messages.putBytes (Messages.putBytes .empty 1 (Messages.putBytes .empty 1 (file digests[0]!))) 99 ⟨Array.replicate 600000 1⟩
  let smaller := Messages.putBytes .empty 99 ⟨Array.replicate 300000 1⟩
  for t in [smaller, tree] do check (← cache.put (blobKey (digestOf t)) t) "no room for a tree"
  let directory (t : ByteArray) := Messages.putBytes (Messages.putBytes .empty 1 "d".toUTF8) 3 (Messages.putDigest .empty (digestOf t))
  let result := Messages.putBytes (Messages.putBytes (Messages.putBytes .empty 3 (directory smaller)) 3 (directory tree)) 5
    ⟨Array.replicate 200000 2⟩
  let asked := digestOf "large".toUTF8
  check (← cache.put (resultKey asked) result) "no room for a large result"
  let question := Messages.putBytes .empty 2 (Messages.putDigest .empty asked)
  let both := result.size + tree.size
  for (limit, fits) in [(both, true), (both - 1, false)] do
    let narrow ← Room.new limit
    let reply ← call cache narrow getResult question
    if fits then
      check (reply.status.code == RPC_OK && reply.messages.size == 1) s!"a large result: {reply.status.code}"
      check ((← narrow.inUse) == (both, 0)) s!"room for a large result: {← narrow.inUse}, not {both}"
    else check (reply.status.code == RPC_RESOURCE_EXHAUSTED) s!"a result larger than all the room: {reply.status.code}"
    reply.done.getD (pure ())
    check ((← narrow.inUse) == (0, 0)) s!"a result keeps its room: {← narrow.inUse}"

  -- `Execute` takes the same room for a cached result, until its answer is sent. If there is none, it has no room when the action runs.
  let referring (root : Digest) := Messages.putBytes (Messages.putBytes .empty 1 (Messages.putDigest .empty digests[0]!)) 2
    (Messages.putDigest .empty root)
  let action := referring digests[2]!
  let request : ExecuteRequest := { action_digest := digestOf action, skip_cache_lookup := false }
  check (← cache.put (blobKey (digestOf action)) action) "no room for an action"
  check (← cache.put (resultKey (digestOf action)) result) "no room for its result"
  -- How much room calls have when an action runs, for each that did.
  let ran : IO.Ref (List (Nat × Nat)) ← IO.mkRef []
  let noted : IO.Ref (List String) ← IO.mkRef []
  let note (line : String) : IO Unit := noted.modify (line :: ·)
  let executorIn (room : Room) (cache := cache) := Execution.Executor.new cache (note := note) fun _ _ _ => do
    let now ← room.inUse
    ran.modify (now :: ·)
    return .gaveUp RPC_ABORTED "run"
  let narrow ← Room.new both
  let executor ← executorIn narrow
  let executePath := "/build.bazel.remote.execution.v2.Execution/Execute"
  let reply ← answerOf (executor.service narrow) executePath (Messages.putBytes .empty 6 (Messages.putDigest .empty (digestOf action)))
  check (reply.told.map (·.code) == some RPC_OK && (← ran.get).isEmpty) "an action with a cached result ran"
  check ((← narrow.inUse) == (both, 0)) s!"room for the result of an action: {← narrow.inUse}, not {both}"
  -- While another call has the room, one waits. It gives up its place once its client leaves, and has the room once that is free.
  let execute (caller : Execution.Caller) := IO.asTask (prio := .dedicated) (executor.execute narrow caller request)
  let leaves ← Execution.Caller.new
  let left ← execute leaves
  waiting narrow 1
  let stays ← execute (← Execution.Caller.new)
  waiting narrow 2
  check (!(← IO.hasFinished left) && !(← IO.hasFinished stays)) "it does not wait for room"
  leaves.leave
  let (done, _) ← within 30 "a call whose client has left still waits" left
  check (!done.cached) "a cached result without room"
  check ((← narrow.inUse) == (both, 1)) s!"after one has left: {← narrow.inUse}"
  reply.done.getD (pure ())
  let (done, free) ← within 30 "no room after the first was sent" stays
  check (done.cached && done.result == result && (← narrow.inUse) == (both, 0)) s!"the cached result: {← narrow.inUse}"
  free
  check ((← narrow.inUse) == (0, 0)) s!"the result of an action keeps its room: {← narrow.inUse}"
  -- Without enough room for the result, the action runs, and so it does if a file in a tree is missing, which is seen with room for both.
  let holed := Messages.putBytes (Messages.putBytes .empty 1 (Messages.putBytes .empty 1 (file digests[1]!))) 99 ⟨Array.replicate 600000 1⟩
  let broken := referring digests[4]!
  for (key, data) in [(blobKey (digestOf holed), holed), (blobKey (digestOf broken), broken),
      (resultKey (digestOf broken), Messages.putBytes .empty 3 (directory holed))] do
    check (← cache.put key data) "no room for an action whose result is not whole"
  for (limit, action, refused) in [(both - 1, action, true), (both, broken, false)] do
    ran.set []
    noted.set []
    let narrow ← Room.new limit
    let executor ← executorIn narrow
    let caller ← Execution.Caller.new
    let (done, free) ← within 30 "an action with too little room has no answer" <| ← IO.asTask (prio := .dedicated)
      (executor.execute narrow caller { request with action_digest := digestOf action })
    free
    check ((← noted.get).any (·.startsWith "no room") == refused) s!"with room for {limit}, the log has {← noted.get}"
    check (done.status == RPC_ABORTED && (← ran.get) == [(0, 0)]) s!"with room for {limit}, room when it ran: {← ran.get}"
    check ((← narrow.inUse) == (0, 0)) s!"an action that ran keeps room: {← narrow.inUse}"

  -- A shard that ends while `Execute` has room for a result: the client is told to try again, and the room is free.
  let ending ← Socket.listen here 0
  let shard ← IO.asTask (prio := .dedicated) do
    let s ← ending.accept
    for _ in [0:2] do discard <| Frames.receive s
    Frames.send s Shards.Frame.data action
    discard <| Frames.receive s
    s.send ⟨#[Shards.Frame.data, 0, 0, 0, 0, 0, 1, 17, 112]⟩ -- 70000 bytes of a result, for which the call asks for room
    let s ← ending.accept
    for _ in [0:2] do discard <| Frames.receive s
    s.close
  let wide ← Room.new 100000
  let executor ← executorIn wide (Cache.shards (← Shards.new "ending" [(here, ← ending.port)]))
  let reply ← answerOf (executor.service wide) executePath (Messages.putBytes .empty 6 (Messages.putDigest .empty request.action_digest))
  within 30 "the shard was not asked for the result twice" shard
  reply.done.getD (pure ())
  check (reply.told.map (·.code) == some RPC_UNAVAILABLE) s!"a shard that ended: {reply.told.map (·.code)}"
  check ((← wide.inUse) == (0, 0)) s!"a call whose shard ended keeps its room: {← wide.inUse}"

  -- What `FindMissingBlobs` names is what is missing.
  let room ← Room.new 100000000
  let find := "/build.bazel.remote.execution.v2.ContentAddressableStorage/FindMissingBlobs"
  let reply ← call cache room find (digests.foldl (fun out d => Messages.putBytes out 2 (Messages.putDigest .empty d)) .empty)
  let odd := (digests.zipIdx.filter (·.2 % 2 == 1)).map (·.1)
  let want := Grpc.Reply.one (Messages.encodeDigests odd.toArray)
  check (reply.status.code == RPC_OK && bytes reply == bytes want) "FindMissingBlobs names others"

  -- A result is there as long as its blobs are, wherever those are.
  let action := digestOf "action".toUTF8
  let resultOf (d : Digest) := Messages.putBytes .empty 2
    (Messages.putBytes (Messages.putBytes .empty 1 "out".toUTF8) 2 (Messages.putDigest .empty d))
  let some elsewhere := digests.zipIdx.find? fun (d, i) => i % 2 == 0 && Shards.shardOf 3 d != Shards.shardOf 3 action
    | throw (.userError "all in one shard")
  let whole := resultOf elsewhere.1
  check (← cache.put (resultKey action) whole) "no room for a result"
  let ask := call cache room getResult (Messages.putBytes .empty 2 (Messages.putDigest .empty action))
  check (bytes (← ask) == bytes (.one whole)) "the result is not there"
  let some gone := digests.zipIdx.find? fun (d, i) => i % 2 == 1 && Shards.shardOf 3 d != Shards.shardOf 3 action
    | throw (.userError "all in one shard")
  check (← cache.put (resultKey action) (resultOf gone.1)) "no room for a result"
  check ((← ask).status.code == RPC_NOT_FOUND) "a result is there without its blob"

  resultsWithTrees cache "with shards"
  resultsWithTrees (← Cache.new 100000000) "without shards"

  -- A blob under another digest is not stored: the shard ends the connection.
  let wrong ← (cache.put (blobKey (digestOf "one".toUTF8)) "other".toUTF8).toBaseIO
  check (wrong matches .error _) "stored a blob under another digest"
  check (!(← cache.has group (digestOf "one".toUTF8))) "and it is there"

  -- If a shard cannot be reached, the client is told to try again. It is not told that anything is missing.
  let closed ← Socket.listen here 0
  let port ← closed.port
  closed.close
  let dead := Cache.shards (← Shards.new "dead" [(here, port)])
  let reply ← call dead room find (Messages.putBytes .empty 2 (Messages.putDigest .empty digests.head!))
  check (reply.status.code == RPC_UNAVAILABLE) s!"a shard that is not there: {reply.status.code}"

  -- A shard that says that it will send a byte more than the blob has is not listened to, and the connection to it ends. Nothing comes
  -- after the length: whoever waits for that waits until the time limit.
  let liar ← Socket.listen here 0
  let connection ← IO.asTask (prio := .dedicated) do
    let s ← liar.accept
    discard <| Frames.receive s
    discard <| Frames.receive s
    s.send ⟨#[Shards.Frame.data, 0, 0, 0, 0, 0, 0, 3, 233]⟩ -- 1001
    s.setPatience 15
    try discard <| Frames.exactly s 1; return "it says more"
    catch e => return toString e
  let lying := Cache.shards (← Shards.new "liar" [(here, ← liar.port)])
  let blob : ByteArray := ⟨Array.replicate 1000 1⟩
  let hash := String.fromUTF8! (Messages.pushHash .empty (digestOf blob).hash)
  let begun ← IO.monoMsNow
  let reply ← call lying room "/google.bytestream.ByteStream/Read" (Messages.putBytes .empty 1 s!"blobs/{hash}/1000".toUTF8)
  check (reply.status.code == RPC_UNAVAILABLE) s!"more than a blob has: {reply.status.code}"
  check ((← IO.monoMsNow) < begun + 15000) "the bytes of an answer that is too long are waited for"
  let how ← IO.ofExcept (← IO.wait connection)
  check (how == "the connection ended") s!"the connection to a shard that sends too much goes on: {how}"
  IO.println s!"all as expected; blobs in each shard: {counts}"

public def main : IO UInt32 := do
  -- The shards' threads never end, so the process has to.
  try test; IO.Process.exit 0
  catch e => IO.eprintln e; IO.Process.exit 1
