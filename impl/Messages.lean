module

public import spec.model.service.ByteStream
public import spec.model.service.Capabilities
public import spec.model.service.Cas
public import spec.model.wire.Protobuf
public import impl.Bytes
public import impl.Hex

/-! Decoding and encoding the messages of the calls we answer, on top of `spec.model.wire.Protobuf`, which is proved. Decoding hashes is
proved too, in `impl.proofs.Messages`; the messages themselves are only tested so far. -/

public section

namespace Messages

/-- A field of a message, and where its bytes are if it is length-delimited. -/
structure Field where
  number : UInt64
  wireType : UInt64
  value : UInt64
  start : UInt64
  size : UInt64
deriving Inhabited

/-- A message, taken apart. -/
structure Fields where
  data : Bytes
  fields : Array Field

/-- All fields of a message, or `none` if it is malformed. -/
def fieldsOf (data : Bytes) : Option Fields := do
  let n := data.stop.toUInt64
  let mut out := #[]
  let mut pos : UInt64 := data.start.toUInt64
  while pos < n do
    let (ok, next, f) := Protobuf.field_decode data.buffer n pos default
    if !ok then none
    out := out.push ⟨f.number, f.wire_type, f.value, f.start, f.size⟩
    pos := next
  return ⟨data, out⟩

def fields (data : ByteArray) : Option Fields := fieldsOf (.ofByteArray data)

/-- The bytes of a length-delimited field. -/
def Fields.bytes (fs : Fields) (f : Field) : Bytes :=
  let i := f.start.toNat - fs.data.start
  fs.data.slice i (i + f.size.toNat)

/-- The occurrences of a length-delimited field. One of another wire type is an unknown field. -/
def repeated (fs : Fields) (number : UInt64) : Array ByteArray :=
  fs.fields.filterMap fun f =>
    if f.number == number && f.wireType == 2 then some (fs.bytes f).toByteArray else none

/-- `lastBytes`, without a copy. -/
def lastPart (fs : Fields) (number : UInt64) : Bytes :=
  match fs.fields.findRev? fun f => f.number == number && f.wireType == 2 with
  | some f => fs.bytes f
  | none => default

/-- A string or bytes field: the last occurrence counts. -/
def lastBytes (fs : Fields) (number : UInt64) : ByteArray :=
  (lastPart fs number).toByteArray

/-- A message field: several occurrences are merged, which joining their bytes does. -/
def submessage (fs : Fields) (number : UInt64) : Option ByteArray :=
  let all := repeated fs number
  if all.isEmpty then none else some (all.foldl (· ++ ·) .empty)

/-- A number, boolean or enum: the last occurrence counts. -/
def lastVarint (fs : Fields) (number : UInt64) : UInt64 :=
  match fs.fields.findRev? fun f => f.number == number && f.wireType == 0 with
  | some f => f.value
  | none => 0

def putVarint (out : ByteArray) (value : UInt64) : ByteArray :=
  if _h : value < 128 then out.push value.toUInt8
  else putVarint (out.push (value.toUInt8 ||| 128)) (value >>> 7)
termination_by value.toNat
decreasing_by
  have := UInt64.le_iff_toNat_le.mp (UInt64.not_lt.mp _h)
  simp only [UInt64.toNat_shiftRight, UInt64.reduceToNat, Nat.reduceMod, Nat.shiftRight_eq_div_pow] at *
  omega

/-- A number, which proto3 leaves out when it is 0. -/
def putNumber (out : ByteArray) (number value : UInt64) : ByteArray :=
  if value == 0 then out else putVarint (putVarint out (number <<< 3)) value

def putBytes (out : ByteArray) (number : UInt64) (bytes : ByteArray) : ByteArray :=
  putVarint (putVarint out (number <<< 3 ||| 2)) bytes.size.toUInt64 ++ bytes

/-! ## Digests -/

/-- A hexadecimal digit's value, or 16 if `c` is not one in lowercase. -/
@[inline] def hexDigit (c : UInt8) : UInt64 :=
  if c - 48 < 10 then (c - 48).toUInt64 else if c - 97 < 6 then (c - 87).toUInt64 else 16

/-- Eight bytes, the first one lowest, from 16 digits at `i`; and all digits' bits together, which are 16 or more if one is not a digit. -/
@[inline] def hexWord (hex : ByteArray) (i : Nat) : UInt64 × UInt64 :=
  let a0 := hexDigit hex[i + 0]!; let b0 := hexDigit hex[i + 1]!
  let a1 := hexDigit hex[i + 2]!; let b1 := hexDigit hex[i + 3]!
  let a2 := hexDigit hex[i + 4]!; let b2 := hexDigit hex[i + 5]!
  let a3 := hexDigit hex[i + 6]!; let b3 := hexDigit hex[i + 7]!
  let a4 := hexDigit hex[i + 8]!; let b4 := hexDigit hex[i + 9]!
  let a5 := hexDigit hex[i + 10]!; let b5 := hexDigit hex[i + 11]!
  let a6 := hexDigit hex[i + 12]!; let b6 := hexDigit hex[i + 13]!
  let a7 := hexDigit hex[i + 14]!; let b7 := hexDigit hex[i + 15]!
  (a0 <<< 4 ||| b0 ||| a1 <<< 12 ||| b1 <<< 8 ||| a2 <<< 20 ||| b2 <<< 16 ||| a3 <<< 28 ||| b3 <<< 24
      ||| a4 <<< 36 ||| b4 <<< 32 ||| a5 <<< 44 ||| b5 <<< 40 ||| a6 <<< 52 ||| b6 <<< 48
      ||| a7 <<< 60 ||| b7 <<< 56,
    a0 ||| b0 ||| a1 ||| b1 ||| a2 ||| b2 ||| a3 ||| b3 ||| a4 ||| b4 ||| a5 ||| b5 ||| a6 ||| b6
      ||| a7 ||| b7)

/-- A SHA-256 as four numbers, each with eight of its bytes, the first one lowest. -/
def ofWords (w0 w1 w2 w3 : UInt64) : sha256_hash :=
  { storage := ⟨w0, w1, w2, w3⟩, wf := ⟨rfl, fun _ hj h => (h ⟨Nat.zero_le _, hj⟩).elim⟩ }

/-- A SHA-256 in lowercase hexadecimal, the 64 bytes at `i`, digit by digit. -/
def hashAtSimple (hex : ByteArray) (i : Nat) : Option sha256_hash :=
  let (w0, d0) := hexWord hex i
  let (w1, d1) := hexWord hex (i + 16)
  let (w2, d2) := hexWord hex (i + 32)
  let (w3, d3) := hexWord hex (i + 48)
  if d0 ||| d1 ||| d2 ||| d3 < 16 then some (ofWords w0 w1 w2 w3) else none

/-- `hashAtSimple`, eight digits at a time. `impl.proofs.Messages` proves that it is the same. -/
def hashAt (hex : ByteArray) (i : Nat) : Option sha256_hash :=
  if h : hex.size < USize.size ∧ i + 64 ≤ hex.size then
    Hex.decode hex i.toUSize (by rw [USize.toNat_ofNat_of_lt' (by omega)]; exact h.2) h.1
      (fun w0 w1 w2 w3 => some (ofWords w0 w1 w2 w3)) none
  else hashAtSimple hex i

/-- A SHA-256 in lowercase hexadecimal. -/
def parseHash (hex : ByteArray) : Option sha256_hash :=
  if hex.size = 64 then hashAt hex 0 else none

/-- The digit for the four bits of `w` from bit `n` on. -/
@[inline] def hexOf (w n : UInt64) : UInt8 :=
  let v := (w >>> n).toUInt8 &&& 15
  if v < 10 then v + 48 else v + 87

/-- Appends the 16 digits of `w`'s bytes, the lowest first. -/
def pushHexWord (out : ByteArray) (w : UInt64) : ByteArray :=
  out |>.push (hexOf w 4) |>.push (hexOf w 0) |>.push (hexOf w 12) |>.push (hexOf w 8)
    |>.push (hexOf w 20) |>.push (hexOf w 16) |>.push (hexOf w 28) |>.push (hexOf w 24)
    |>.push (hexOf w 36) |>.push (hexOf w 32) |>.push (hexOf w 44) |>.push (hexOf w 40)
    |>.push (hexOf w 52) |>.push (hexOf w 48) |>.push (hexOf w 60) |>.push (hexOf w 56)

/-- Appends a hash in lowercase hexadecimal. -/
def pushHash (out : ByteArray) (h : sha256_hash) : ByteArray :=
  let ⟨w0, w1, w2, w3⟩ := h.storage
  pushHexWord (pushHexWord (pushHexWord (pushHexWord out w0) w1) w2) w3

/-- A `Digest`, however its fields are encoded. -/
def decodeAnyDigest (data : ByteArray) : Option Digest := do
  let fs ← fields data
  return { hash := ← parseHash (lastBytes fs 1), size_bytes := (lastVarint fs 2).toInt64 }

/-- The varint that is all of the bytes from `i` to `stop`, if that is one of at most nine bytes. -/
def varintIn (data : ByteArray) (i stop : Nat) (shift value : UInt64) : Option UInt64 :=
  if i < stop ∧ shift < 63 then
    let b := data[i]!
    let value := value ||| (b &&& 127).toUInt64 <<< shift
    if b < 128 then if i + 1 = stop then some value else none
    else varintIn data (i + 1) stop (shift + 7) value
  else none
termination_by stop - i

/-- The `Digest` that is the bytes from `i` to `stop`. Encoders write a hash and then a size, which is read in place; any other encoding
goes to `decodeAnyDigest`. -/
def digestAt (data : ByteArray) (i stop : Nat) : Option Digest :=
  let size := if i + 67 < stop ∧ stop ≤ data.size ∧ data[i]! = 10 ∧ data[i + 1]! = 64 ∧ data[i + 66]! = 16
    then varintIn data (i + 67) stop 0 0 else none
  match size with
  | some size => (hashAt data (i + 2)).map fun hash => { hash, size_bytes := size.toInt64 }
  | none => decodeAnyDigest (data.extract i stop)

def decodeDigest (data : ByteArray) : Option Digest := digestAt data 0 data.size

/-- Appends a `Digest`. -/
def putDigest (out : ByteArray) (d : Digest) : ByteArray :=
  putNumber (pushHash (out |>.push 10 |>.push 64) d.hash) 2 d.size_bytes.toUInt64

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

/-- What a client is told whose request is not read: it is malformed, or not for what `servedHere` says. In ASCII, as a status has
it. -/
def notServed : String :=
  "a request that is malformed, or for an instance name or a digest function that this server does not have: \
    it has no instance names, so leave out --remote_instance_name, and SHA-256 alone"

/-- Whether a request is for the instance and the digest function we serve: the empty name, and SHA256 (1), said or left out. -/
def servedHere (fs : Fields) (digestFunctionField : UInt64) : Bool :=
  (lastBytes fs 1).isEmpty && lastVarint fs digestFunctionField ≤ 1

/-- The digests of a `FindMissingBlobsRequest`, however its fields are encoded. -/
def decodeAnyFindMissingBlobs (data : ByteArray) : Option (Array Digest) := do
  let fs ← fields data
  if !servedHere fs 3 then none
  (repeated fs 2).mapM decodeDigest

/-- The digests from `i` on, in a request that has only them, with one-byte lengths, and then maybe that the digest function is SHA256. -/
def digestsFrom (data : ByteArray) (i : Nat) (out : Array Digest) : Option (Array Digest) :=
  if h : i + 1 < data.size then
    let tag := data[i]
    let next := i + 2 + data[i + 1].toNat
    if tag = 18 ∧ data[i + 1] < 128 ∧ next ≤ data.size then
      match digestAt data (i + 2) next with
      | some d => digestsFrom data next (out.push d)
      | none => none
    else if tag = 24 ∧ data[i + 1] = 1 ∧ i + 2 = data.size then some out
    else none
  else if i = data.size then some out else none
termination_by data.size - i

/-- The digests of a `FindMissingBlobsRequest`, if it is such as `digestsFrom` reads. -/
def decodeUsualFindMissingBlobs (data : ByteArray) : Option (Array Digest) :=
  digestsFrom data 0 (Array.emptyWithCapacity (data.size / 70))

/-- The digests of a `FindMissingBlobsRequest`. -/
def decodeFindMissingBlobs (data : ByteArray) : Option (Array Digest) :=
  match decodeUsualFindMissingBlobs data with
  | some digests => some digests
  | none => decodeAnyFindMissingBlobs data

/-- `encodeDigests` of those of `digests` that `missing` holds for, out of the request that `digestsFrom` found them in: it has each in the
encoding that the response needs. -/
@[specialize] def copyDigests (data : ByteArray) (digests : Array Digest)
    (missing : Digest → IO Bool) : IO ByteArray := do
  let mut out := ByteArray.empty
  let mut start := 0 -- what is before is done with
  let mut pos := 0
  for d in digests do
    let next := pos + 2 + data[pos + 1]!.toNat
    if !(← missing d) then
      if start < pos then out := data.copySlice start out out.size (pos - start) false
      start := next
    pos := next
  if start == 0 then return data.extract 0 pos
  if start < pos then out := data.copySlice start out out.size (pos - start) false
  return out

/-- A `FindMissingBlobsResponse`. -/
def encodeDigests (digests : Array Digest) : ByteArray :=
  digests.foldl (init := .emptyWithCapacity (75 * digests.size)) fun out d =>
    let size := d.size_bytes.toUInt64
    putDigest (putVarint (out.push 18) (if size = 0 then 66 else 67 + Protobuf.varint_size size)) d

def decodeRead (data : ByteArray) : Option ReadRequest := do
  let fs ← fields data
  return {
    resource := ← parseReadName (lastBytes fs 1)
    read_offset := (lastVarint fs 2).toInt64
    read_limit := (lastVarint fs 3).toInt64 }

/-- A `WriteRequest`, and apart from it, its data. `none` also when the resource name is set but names no blob. -/
def decodeWrite (data : Bytes) : Option (WriteRequest × Bytes) := do
  let fs ← fieldsOf data
  let name := lastBytes fs 1
  return ({
    has_resource := !name.isEmpty
    resource := ← if name.isEmpty then some default else parseWriteName name
    write_offset := (lastVarint fs 2).toInt64
    finish_write := lastVarint fs 3 != 0
    data := default }, lastPart fs 10)

/-- A `WriteResponse`. -/
def encodeWrite (committed_size : Int64) : ByteArray :=
  putNumber .empty 1 committed_size.toUInt64

/-! ## Action results -/

/-- The blobs a `Tree` needs: the files of its `root` (1) and `children` (2). -/
def treeFiles (tree : ByteArray) : Option (Array Digest) := do
  let fs ← fields tree
  let mut out := #[]
  for directory in (submessage fs 1).toArray ++ repeated fs 2 do
    for file in repeated (← fields directory) 1 do
      out := out.push (← decodeDigest (← submessage (← fields file) 2))
  return out

/-- What an `ActionResult` refers to: the digests of output files and of the trees of output directories, and those of stdout and stderr if
it has them. -/
structure ResultBlobs where
  files : Array Digest
  stdout : Option Digest
  stderr : Option Digest
  trees : Array Digest

/-- Fields 2, 6, 8 and 3 of an `ActionResult`. -/
def actionResultBlobs (result : ByteArray) : Option ResultBlobs := do
  let fs ← fields result
  let files ← (repeated fs 2).mapM fun f => do decodeDigest (← submessage (← fields f) 2)
  let stdout ← (submessage fs 6).mapM decodeDigest
  let stderr ← (submessage fs 8).mapM decodeDigest
  let trees ← (repeated fs 3).mapM fun d => do decodeDigest (← submessage (← fields d) 3)
  return { files, stdout, stderr, trees }

def decodeGetActionResult (data : ByteArray) : Option Digest := do
  let fs ← fields data
  if !servedHere fs 6 then none
  decodeDigest (← submessage fs 2)

/-- The action's digest, and its result, still encoded. -/
def decodeUpdateActionResult (data : ByteArray) : Option (Digest × ByteArray) := do
  let fs ← fields data
  if !servedHere fs 5 then none
  return (← decodeDigest (← submessage fs 2), ← submessage fs 3)

private def encodeSemVer (v : SemVer) : ByteArray :=
  putNumber (putNumber (putNumber .empty 1 v.major.toUInt32.toUInt64) 2 v.minor.toUInt32.toUInt64)
    3 v.patch.toUInt32.toUInt64

/-- `ServerCapabilities`. What it says is the model's `GetCapabilities`. -/
def encodeCapabilities (c : ServerCapabilities) : ByteArray :=
  let cache := c.cache_capabilities
  let functions := (cache.digest_functions.extract 0 cache.n_digest_functions.toNat).foldl
    (fun out f => putVarint out f.toUInt64) .empty
  let update := putNumber .empty 1 (if cache.update_enabled then 1 else 0)
  let out := putBytes (putBytes .empty 1 functions) 2 update
  let out := putNumber out 5 cache.symlink_absolute_path_strategy.toUInt64
  let out := putNumber out 8 cache.max_cas_blob_size_bytes.toUInt64
  let out := putBytes .empty 1 out
  let out := if !c.has_execution_capabilities then out else
    let run := c.execution_capabilities
    let functions := (run.digest_functions.extract 0 run.n_digest_functions.toNat).foldl
      (fun out f => putVarint out f.toUInt64) .empty
    let enabled := if run.exec_enabled then 1 else 0
    putBytes out 2 (putBytes (putNumber (putNumber .empty 1 run.digest_function.toUInt64) 2 enabled) 5 functions)
  putBytes (putBytes out 4 (encodeSemVer c.low_api_version))
    5 (encodeSemVer c.high_api_version)

end Messages
