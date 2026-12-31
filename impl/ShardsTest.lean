module

import impl.ShardServer

/-! Three shards on this machine, and a cache that asks them: what it stores is found again, in the right order, a result is gone once a
blob of it is, and shards may end and come back empty. -/

def check (ok : Bool) (message : String) : IO Unit := do
  if !ok then throw (.userError message)

def here : UInt32 := 0x7f000001

def digestOf (data : ByteArray) : Digest := { hash := Sha256.hash data, size_bytes := data.size.toInt64 }

/-- What a call with one message answers. -/
def call (cache : Cache) (path : String) (request : ByteArray) : IO Grpc.Reply := do
  let some handler := cache.service (execution := false) path | throw (.userError s!"no {path}")
  let handler ← handler
  if let .error e ← handler.message (.ofByteArray request) then return { status := e }
  match ← handler.finish with
  | .now reply => return reply
  | .later reply _ => IO.ofExcept (← IO.wait reply)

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
  let narrow := Cache.shards (← Shards.new "narrow" (← sockets.mapM fun s => return (here, ← s.port)) (memory := 30000000))
  let hash := String.fromUTF8! (Messages.pushHash .empty (digestOf large).hash)
  let read := Messages.putBytes .empty 1 s!"blobs/{hash}/{large.size}".toUTF8
  let one ← call narrow "/google.bytestream.ByteStream/Read" read
  let some done := one.done | throw (.userError "nothing to run once it is sent")
  let two ← IO.asTask (prio := .dedicated) (call narrow "/google.bytestream.ByteStream/Read" read)
  IO.sleep 300
  check (!(← IO.hasFinished two)) "two large blobs at once"
  done
  let two ← IO.ofExcept (← IO.wait two)
  check (two.status.code == RPC_OK && two.done.isSome) s!"no room after the first was done: {two.status.code}"

  -- What `FindMissingBlobs` names is what is missing.
  let find := "/build.bazel.remote.execution.v2.ContentAddressableStorage/FindMissingBlobs"
  let reply ← call cache find (digests.foldl (fun out d => Messages.putBytes out 2 (Messages.putDigest .empty d)) .empty)
  let odd := (digests.zipIdx.filter (·.2 % 2 == 1)).map (·.1)
  let want := Grpc.Reply.one (Messages.encodeDigests odd.toArray)
  let bytes (r : Grpc.Reply) := r.messages.foldl (fun out m => out ++ m.toByteArray) ByteArray.empty
  check (reply.status.code == RPC_OK && bytes reply == bytes want) "FindMissingBlobs names others"

  -- A result is there as long as its blobs are, wherever those are.
  let action := digestOf "action".toUTF8
  let resultOf (d : Digest) := Messages.putBytes .empty 2
    (Messages.putBytes (Messages.putBytes .empty 1 "out".toUTF8) 2 (Messages.putDigest .empty d))
  let some elsewhere := digests.zipIdx.find? fun (d, i) => i % 2 == 0 && Shards.shardOf 3 d != Shards.shardOf 3 action
    | throw (.userError "all in one shard")
  let whole := resultOf elsewhere.1
  check (← cache.put (resultKey action) whole) "no room for a result"
  check ((← cache.result? group action) == some whole) "the result is not there"
  let some gone := digests.zipIdx.find? fun (d, i) => i % 2 == 1 && Shards.shardOf 3 d != Shards.shardOf 3 action
    | throw (.userError "all in one shard")
  check (← cache.put (resultKey action) (resultOf gone.1)) "no room for a result"
  check ((← cache.result? group action) == none) "a result is there without its blob"

  -- A blob under another digest is not stored: the shard ends the connection.
  let wrong ← (cache.put (blobKey (digestOf "one".toUTF8)) "other".toUTF8).toBaseIO
  check (wrong matches .error _) "stored a blob under another digest"
  check (!(← cache.has group (digestOf "one".toUTF8))) "and it is there"

  -- If a shard cannot be reached, the client is told to try again. It is not told that anything is missing.
  let closed ← Socket.listen here 0
  let port ← closed.port
  closed.close
  let dead := Cache.shards (← Shards.new "dead" [(here, port)])
  let reply ← call dead find (Messages.putBytes .empty 2 (Messages.putDigest .empty digests.head!))
  check (reply.status.code == RPC_UNAVAILABLE) s!"a shard that is not there: {reply.status.code}"
  IO.println s!"all as expected; blobs in each shard: {counts}"

public def main : IO UInt32 := do
  -- The shards' threads never end, so the process has to.
  try test; IO.Process.exit 0
  catch e => IO.eprintln e; IO.Process.exit 1
