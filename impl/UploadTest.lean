module

import impl.Cache

/-! That the message an upload is joined into gets the answer from the model's `Write`, and leaves
the store, that all its messages would. Random uploads, most of them nearly right. To be proved. -/

open Cache

def bytes (n seed : Nat) : ByteArray :=
  ⟨Array.ofFn fun (i : Fin n) => (seed + i.val * 7).toUInt8⟩

def ofBytes (b : ByteArray) : blob := { data := b, size := b.size.toUInt64 }

/-- True once in `n` times. -/
def rarely (n : Nat) : IO Bool := return (← IO.rand 1 n) == 1

def randomUpload (d other : Digest) (data : ByteArray) : IO (Array WriteRequest) := do
  let n ← IO.rand 0 5
  let mut out := #[]
  let mut pos := 0
  for i in [0:n] do
    let size ← if i + 1 == n && !(← rarely 10) then pure (data.size - pos)
      else IO.rand 0 (data.size - pos)
    let piece := data.extract pos (pos + size)
    let offset := if ← rarely 30 then pos + 1 else pos
    let last := i + 1 == n
    out := out.push {
      has_resource := (i == 0) != (← rarely 15)
      resource := if ← rarely 20 then other else d
      write_offset := offset.toInt64
      finish_write := last != (← rarely 30)
      data := ofBytes (if ← rarely 30 then piece ++ bytes 3 1 else piece) }
    pos := pos + size
  return out

public def main : IO UInt32 := do
  let mut accepted := 0
  let mut refused := 0
  for round in [0:3000] do
    let data := bytes (← IO.rand 0 40) round
    let good := digest_of (ofBytes data)
    let d ← if ← rarely 15 then
        pure { good with size_bytes := good.size_bytes + (← IO.rand 0 4).toInt64 - 2 }
      else if ← rarely 15 then pure { good with size_bytes := -1 } else pure good
    let other := digest_of (ofBytes (bytes 5 round))
    let requests ← randomUpload d other data
    let cas := if ← rarely 10 then blob_map_put cas_new d (ofBytes data) else cas_new
    let upload := requests.foldl Upload.add {}
    let (code, after, response) := Write cas requests requests.size.toUInt32 default
    let joined := upload.join
    let (code', after', response') := Write cas joined joined.size.toUInt32 default
    let find (m : blob_map) := [d, other].map fun d => (m.find d).map fun b => (b.data, b.size)
    if code != code' || response.committed_size != response'.committed_size
        || find after != find after' then
      IO.eprintln s!"round {round}: {code} for the {requests.size} messages, {code'} for them joined"
      return 1
    if code == RPC_OK then accepted := accepted + 1 else refused := refused + 1
  IO.println s!"{accepted} accepted, {refused} refused"
  return if accepted > 500 && refused > 500 then 0 else 1
