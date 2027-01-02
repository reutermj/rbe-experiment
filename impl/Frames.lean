module

public import impl.Messages
public import impl.Socket
public import spec.model.storage.Index

/-! What our own programs send each other: frames, and the keys of what is stored. A frame is a byte that says what it is, the length of the
rest in eight bytes, the highest first, and the rest. -/

public section

namespace Frames

/-- What a key takes: whether it is of a result, a hash, and a size. -/
def keySize : Nat := 41

/-- The longest frame: a blob and its key. The rest of them are far shorter. -/
def maxFrame : Nat := MAX_CAS_BLOB_SIZE_BYTES.toUInt64.toNat + keySize

/-- Eight bytes, the lowest first. -/
private def putWord (out : ByteArray) (w : UInt64) : ByteArray :=
  out |>.push w.toUInt8 |>.push (w >>> 8).toUInt8 |>.push (w >>> 16).toUInt8 |>.push (w >>> 24).toUInt8
    |>.push (w >>> 32).toUInt8 |>.push (w >>> 40).toUInt8 |>.push (w >>> 48).toUInt8 |>.push (w >>> 56).toUInt8

private def wordAt (data : ByteArray) (i : Nat) : UInt64 :=
  data[i]!.toUInt64 ||| data[i + 1]!.toUInt64 <<< 8 ||| data[i + 2]!.toUInt64 <<< 16 ||| data[i + 3]!.toUInt64 <<< 24
    ||| data[i + 4]!.toUInt64 <<< 32 ||| data[i + 5]!.toUInt64 <<< 40 ||| data[i + 6]!.toUInt64 <<< 48
    ||| data[i + 7]!.toUInt64 <<< 56

def putDigest (out : ByteArray) (d : Digest) : ByteArray :=
  let ⟨w0, w1, w2, w3⟩ := d.hash.storage
  putWord (putWord (putWord (putWord (putWord out w0) w1) w2) w3) d.size_bytes.toUInt64

/-- What a digest takes. -/
def digestSize : Nat := 40

/-- The digest at `i`. -/
def digestAt (data : ByteArray) (i : Nat) : Digest :=
  { hash := Messages.ofWords (wordAt data i) (wordAt data (i + 8)) (wordAt data (i + 16)) (wordAt data (i + 24))
    size_bytes := (wordAt data (i + 32)).toInt64 }

def encodeKey (key : index_key) : ByteArray :=
  putDigest (ByteArray.emptyWithCapacity keySize |>.push (if key.is_result then 1 else 0)) key.digest

def decodeKey (data : ByteArray) : Option index_key :=
  if data.size != keySize || data[0]! > 1 then none
  else some { is_result := data[0]! == 1, digest := digestAt data 1 }

def encodeDigests (digests : List Digest) : ByteArray :=
  digests.foldl putDigest (.emptyWithCapacity (digestSize * digests.length))

def decodeDigests (data : ByteArray) : Option (List Digest) :=
  if data.size % digestSize != 0 then none
  else some <| (List.range (data.size / digestSize)).map fun i => digestAt data (digestSize * i)

/-! ## On a connection -/

/-- Sends a frame with `first` and then `data`. -/
def send (s : Socket) (kind : UInt8) (data : ByteArray) (first : ByteArray := .empty) : IO Unit := do
  let n := (first.size + data.size).toUInt64
  let header := (List.range 8).foldl (init := ByteArray.empty.push kind) fun out i =>
    out.push (n >>> (56 - 8 * i).toUInt64).toUInt8
  s.send (header ++ first)
  if !data.isEmpty then s.send data

/-- The next `n` bytes. The memory for them grows as they come, not as the other end says: it is for twice as many each time that it is
full, as what is there is copied then. `recv` asks for no more than fits, and so uses it again. -/
def exactly (s : Socket) (n : Nat) : IO ByteArray := do
  let mut data := ByteArray.empty
  let mut fits := min n 65536
  while data.size < n do
    let had := data.size
    if had == fits then fits := min n (2 * fits)
    data ← s.recv data 0 (fits - had).toUSize
    if data.size == had then throw <| .userError "the connection ended"
  return data

/-- What the next frame is, and how long the rest of it. -/
def receiveHeader (s : Socket) : IO (UInt8 × Nat) := do
  let header ← exactly s 9
  let n := (header.extract 1 9).foldl (init := 0) fun n b => n * 256 + b.toNat
  if n > maxFrame then throw <| .userError "a frame that is too long"
  return (header.get! 0, n)

def receive (s : Socket) : IO (UInt8 × ByteArray) := do
  let (kind, n) ← receiveHeader s
  return (kind, ← exactly s n)

end Frames
