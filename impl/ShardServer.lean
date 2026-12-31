module

public import impl.Cache
public import impl.Shards

/-! The end of `impl.Shards` that has the storage: it answers whoever connects. Whatever it is sent, it stores no blob
under a digest that is not the blob's. That a result is an action's, it has to believe. -/

public section

namespace ShardServer

open Shards

/-- Answers one connection until the other end closes it. -/
private def serveOne (storage : Locked) (s : Socket) : IO Unit := do
  let (kind, data) ← Frames.receive s
  if kind != Frame.hello || data != version then throw <| .userError "someone with another version"
  repeat
    let some (kind, size) ← (try some <$> Frames.receiveHeader s catch _ => pure none) | return
    if kind == Frame.find then
      if size > maxAtOnce * Frames.digestSize then throw <| .userError "too many digests at once"
      let some digests := Frames.decodeDigests (← Frames.exactly s size) | throw <| .userError "malformed digests"
      let group ← storage.group
      let mut out := ByteArray.emptyWithCapacity digests.length
      for d in digests do out := out.push (if ← storage.has group d then 1 else 0)
      Frames.send s Frame.data out
      continue
    if size < Frames.keySize then throw <| .userError "a frame without a key"
    let some key := Frames.decodeKey (← Frames.exactly s Frames.keySize) | throw <| .userError "a malformed key"
    let data ← Frames.exactly s (size - Frames.keySize)
    if kind == Frame.get then
      match ← storage.get? (← storage.group) key with
      | some data => Frames.send s Frame.data data
      | none => Frames.send s Frame.no .empty
    else if kind == Frame.put then
      if !key.is_result && key.digest != { hash := Sha256.hash data, size_bytes := data.size.toInt64 } then
        throw <| .userError "a blob under another digest"
      Frames.send s (if ← storage.put key data then Frame.yes else Frame.no) .empty
    else throw <| .userError s!"a frame of kind {kind}"

/-- Accepts connections, for ever. -/
def serve (storage : Locked) (listening : Socket) : IO Unit := do
  repeat
    try
      let s ← listening.accept
      discard <| IO.asTask (prio := .dedicated) do
        try serveOne storage s catch e => IO.eprintln s!"a connection ended: {e}"
        s.close
    catch e =>
      IO.eprintln s!"cannot accept a connection: {e}"
      IO.sleep 100

end ShardServer
