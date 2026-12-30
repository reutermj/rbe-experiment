module

public import model.service.ByteStream
public import model.service.Cas
public import model.wire.Protobuf

/-! Decoding and encoding the messages of the calls we answer, on top of `model.wire.Protobuf`,
which is proved. The messages themselves are only tested so far. -/

public section

namespace Messages

/-- A field and, for a length-delimited one, its bytes. -/
structure Field where
  number : UInt64
  wireType : UInt64
  value : UInt64
  bytes : ByteArray
deriving Inhabited

/-- All fields of a message, or `none` if it is malformed. -/
def fields (data : ByteArray) : Option (Array Field) := do
  let n := data.size.toUInt64
  let mut out := #[]
  let mut pos : UInt64 := 0
  while pos < n do
    let (ok, next, f) := field_decode data n pos default
    if !ok then none
    let bytes := if f.wire_type == 2 then data.extract f.start.toNat (f.start + f.size).toNat
      else .empty
    out := out.push ⟨f.number, f.wire_type, f.value, bytes⟩
    pos := next
  return out

/-- The occurrences of a length-delimited field. One of another wire type is an unknown field. -/
def repeated (fs : Array Field) (number : UInt64) : Array ByteArray :=
  fs.filterMap fun f => if f.number == number && f.wireType == 2 then some f.bytes else none

/-- A string or bytes field: the last occurrence counts. -/
def lastBytes (fs : Array Field) (number : UInt64) : ByteArray :=
  (repeated fs number).back?.getD .empty

/-- A message field: several occurrences are merged, which joining their bytes does. -/
def submessage (fs : Array Field) (number : UInt64) : Option ByteArray :=
  let all := repeated fs number
  if all.isEmpty then none else some (all.foldl (· ++ ·) .empty)

/-- A number, boolean or enum: the last occurrence counts. -/
def lastVarint (fs : Array Field) (number : UInt64) : UInt64 :=
  match fs.findRev? fun f => f.number == number && f.wireType == 0 with
  | some f => f.value
  | none => 0

def putVarint (out : ByteArray) (value : UInt64) : ByteArray :=
  let (_, bytes, _) := varint_encode (⟨Array.replicate (varint_size value).toNat 0⟩ : ByteArray) 0 value
  out ++ bytes

/-- A number, which proto3 leaves out when it is 0. -/
def putNumber (out : ByteArray) (number value : UInt64) : ByteArray :=
  if value == 0 then out else putVarint (putVarint out (number <<< 3)) value

def putBytes (out : ByteArray) (number : UInt64) (bytes : ByteArray) : ByteArray :=
  putVarint (putVarint out (number <<< 3 ||| 2)) bytes.size.toUInt64 ++ bytes

/-! ## Digests -/

private def hexValue (c : UInt8) : Option UInt8 :=
  if 48 ≤ c && c ≤ 57 then some (c - 48) else if 97 ≤ c && c ≤ 102 then some (c - 87) else none

/-- A SHA-256 in lowercase hexadecimal. -/
def parseHash (hex : ByteArray) : Option sha256_hash := do
  if hex.size != 64 then none
  let mut bytes : Array UInt8 := Array.emptyWithCapacity 32
  for i in [0:32] do
    bytes := bytes.push ((← hexValue hex[2 * i]!) * 16 + (← hexValue hex[2 * i + 1]!))
  return sha256_hash.modify_bytes default fun _ => bytes

def hashHex (h : sha256_hash) : ByteArray := Id.run do
  let digit (n : UInt8) : UInt8 := if n < 10 then n + 48 else n + 87
  let mut out := ByteArray.empty
  for byte in h.bytes do
    out := out.push (digit (byte >>> 4)) |>.push (digit (byte &&& 15))
  return out

def decodeDigest (data : ByteArray) : Option Digest := do
  let fs ← fields data
  return { hash := ← parseHash (lastBytes fs 1), size_bytes := (lastVarint fs 2).toInt64 }

def encodeDigest (d : Digest) : ByteArray :=
  putNumber (putBytes .empty 1 (hashHex d.hash)) 2 d.size_bytes.toUInt64

/-! ## Resource names -/

/-- A size in decimal, without a sign or leading zeros. -/
private def parseSize (s : String) : Option Int64 := do
  if s.isEmpty || !s.all Char.isDigit || (s.length > 1 && s.startsWith "0") then none
  let n ← s.toNat?
  if n < 2 ^ 63 then some n.toInt64 else none

private def parseBlobName : List String → Option Digest
  | ["blobs", hash, size] => do
    return { hash := ← parseHash hash.toUTF8, size_bytes := ← parseSize size }
  | _ => none

/-- `blobs/{hash}/{size}`. We serve only the instance whose name is empty, so nothing comes before. -/
def parseReadName (name : ByteArray) : Option Digest := do
  parseBlobName ((← String.fromUTF8? name).splitOn "/")

/-- `uploads/{uuid}/blobs/{hash}/{size}`, and maybe more, which REAPI has servers ignore. -/
def parseWriteName (name : ByteArray) : Option Digest := do
  match (← String.fromUTF8? name).splitOn "/" with
  | "uploads" :: _ :: rest => parseBlobName (rest.take 3)
  | _ => none

/-! ## Requests -/

/-- Whether a request is for the instance and the digest function we serve: the empty name, and
SHA256 (1), said or left out. -/
def servedHere (fs : Array Field) (digestFunctionField : UInt64) : Bool :=
  (lastBytes fs 1).isEmpty && lastVarint fs digestFunctionField ≤ 1

def decodeFindMissingBlobs (data : ByteArray) : Option FindMissingBlobsRequest := do
  let fs ← fields data
  if !servedHere fs 3 then none
  let digests ← (repeated fs 2).mapM decodeDigest
  return { blob_digests := digests, n_blob_digests := digests.size.toUInt32 }

def encodeFindMissingBlobs (r : FindMissingBlobsResponse) : ByteArray := Id.run do
  let mut out := ByteArray.empty
  for i in [0:r.n_missing_blob_digests.toNat] do
    out := putBytes out 2 (encodeDigest r.missing_blob_digests[i]!)
  return out

def decodeRead (data : ByteArray) : Option ReadRequest := do
  let fs ← fields data
  return {
    resource := ← parseReadName (lastBytes fs 1)
    read_offset := (lastVarint fs 2).toInt64
    read_limit := (lastVarint fs 3).toInt64 }

/-- `none` also when the resource name is set but names no blob. -/
def decodeWrite (data : ByteArray) : Option WriteRequest := do
  let fs ← fields data
  let name := lastBytes fs 1
  let bytes := lastBytes fs 10
  return {
    has_resource := !name.isEmpty
    resource := ← if name.isEmpty then some default else parseWriteName name
    write_offset := (lastVarint fs 2).toInt64
    finish_write := lastVarint fs 3 != 0
    data := { data := bytes, size := bytes.size.toUInt64 } }

def encodeWrite (r : WriteResponse) : ByteArray :=
  putNumber .empty 1 r.committed_size.toUInt64

/-! ## Action results -/

/-- The blobs a `Tree` needs: the files of its `root` (1) and `children` (2). -/
def treeFiles (tree : ByteArray) : Option (Array Digest) := do
  let fs ← fields tree
  let mut out := #[]
  for directory in (submessage fs 1).toArray ++ repeated fs 2 do
    for file in repeated (← fields directory) 1 do
      out := out.push (← decodeDigest (← submessage (← fields file) 2))
  return out

/-- The blobs an `ActionResult` refers to directly: those of output files (2), stdout (6) and
stderr (8); and apart from them, the trees of output directories (3). -/
def actionResultBlobs (result : ByteArray) : Option (Array Digest × Array Digest) := do
  let fs ← fields result
  let files ← (repeated fs 2).mapM fun f => do decodeDigest (← submessage (← fields f) 2)
  let logs ← ((submessage fs 6).toArray ++ (submessage fs 8).toArray).mapM decodeDigest
  let trees ← (repeated fs 3).mapM fun d => do decodeDigest (← submessage (← fields d) 3)
  return (files ++ logs, trees)

def decodeGetActionResult (data : ByteArray) : Option Digest := do
  let fs ← fields data
  if !servedHere fs 6 then none
  decodeDigest (← submessage fs 2)

/-- The action's digest, and its result, still encoded. -/
def decodeUpdateActionResult (data : ByteArray) : Option (Digest × ByteArray) := do
  let fs ← fields data
  if !servedHere fs 5 then none
  return (← decodeDigest (← submessage fs 2), ← submessage fs 3)

/-- `ServerCapabilities`: a cache for SHA256 whose action cache takes updates and which allows
symlinks to absolute paths, for REAPI 2.0. -/
def serverCapabilities : ByteArray :=
  let update := putNumber .empty 1 1
  let cache := putNumber (putBytes (putBytes .empty 1 (putVarint .empty 1)) 2 update) 5 2
  let version := putNumber .empty 1 2
  putBytes (putBytes (putBytes .empty 1 cache) 4 version) 5 version

end Messages
