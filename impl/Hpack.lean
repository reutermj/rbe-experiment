module

public import Std.Data.HashMap
public import impl.HpackTables

/-! HPACK (RFC 7541), the compression of HTTP/2 headers: a full decoder, and an encoder that never compresses, which the RFC allows. Tested,
not proved. -/

public section

namespace Hpack

structure Header where
  name : ByteArray
  value : ByteArray
deriving BEq, Inhabited

def Header.ofStrings (name value : String) : Header := ⟨name.toUTF8, value.toUTF8⟩

/-- The size an entry counts for (section 4.1). -/
def Header.size (h : Header) : Nat := h.name.size + h.value.size + 32

/-- The largest dynamic table we let a client use, HTTP/2's default for SETTINGS_HEADER_TABLE_SIZE. -/
def maxTableSize : Nat := 4096

/-- The most bytes of headers a request may have once decompressed, counted as `Header.size` does. A small block can refer to a large entry
many times over. -/
def maxHeaderListSize : Nat := 65536

structure Decoder where
  /-- The dynamic table, newest entry last. -/
  entries : Array Header := #[]
  size : Nat := 0
  /-- The limit the client chose, up to `maxTableSize`. -/
  limit : Nat := maxTableSize
deriving Inhabited

private def staticTable : Array Header :=
  hpackStaticTable.map fun (n, v) => .ofStrings n v

/-- Symbols by code, keyed by `length * 2^32 + code`. -/
private def huffmanSymbols : Std.HashMap UInt64 Nat := Id.run do
  let mut m := ∅
  for h : i in 0...hpackHuffmanCodes.size do
    let (code, len) := hpackHuffmanCodes[i]
    m := m.insert (len.toUInt64 <<< 32 ||| code.toUInt64) i
  return m

/-- Decodes a Huffman-coded string (section 5.2). -/
def huffmanDecode (data : ByteArray) : Option ByteArray := do
  let mut out := ByteArray.empty
  let mut code : UInt64 := 0
  let mut len : UInt64 := 0
  for byte in data do
    for i in [0:8] do
      code := code <<< 1 ||| ((byte >>> (7 - i).toUInt8) &&& 1).toUInt64
      len := len + 1
      match huffmanSymbols[len <<< 32 ||| code]? with
      | some symbol =>
        if symbol == 256 then none -- EOS may not appear
        out := out.push symbol.toUInt8
        code := 0
        len := 0
      | none => if len ≥ 30 then none
  -- Padding is the start of EOS, all ones, and shorter than a byte.
  if len > 7 || code != (1 <<< len) - 1 then none
  return out

/-- Decodes an integer with an `n`-bit prefix (section 5.1): the value and the next position. -/
def decodeInt (data : ByteArray) (pos n : Nat) : Option (Nat × Nat) := do
  let first ← data[pos]?
  let max := 2 ^ n - 1
  let prefixValue := first.toNat % 2 ^ n
  if prefixValue < max then return (prefixValue, pos + 1)
  let mut value := max
  -- Four more bytes reach past 2^28, more than any length or index here.
  for i in [0:4] do
    let byte ← data[pos + 1 + i]?
    value := value + (byte.toNat % 128) * 2 ^ (7 * i)
    if byte < 128 then return (value, pos + 2 + i)
  none

private def decodeString (data : ByteArray) (pos : Nat) : Option (ByteArray × Nat) := do
  let first ← data[pos]?
  let (len, start) ← decodeInt data pos 7
  if start + len > data.size then none
  let raw := data.extract start (start + len)
  let s ← if first ≥ 128 then huffmanDecode raw else some raw
  return (s, start + len)

namespace Decoder

private def lookup (d : Decoder) (index : Nat) : Option Header :=
  if index == 0 then none
  else if index ≤ staticTable.size then staticTable[index - 1]?
  else
    let i := index - staticTable.size -- 1 is the newest
    if i ≤ d.entries.size then d.entries[d.entries.size - i]? else none

/-- Drops the oldest entries until the table takes at most `limit` bytes. -/
private def evictTo (d : Decoder) (limit : Nat) : Decoder := Id.run do
  let mut drop := 0
  let mut size := d.size
  for e in d.entries do
    if size ≤ limit then break
    size := size - e.size
    drop := drop + 1
  return { d with entries := d.entries.extract drop, size }

private def insert (d : Decoder) (h : Header) : Decoder :=
  if h.size > d.limit then { d with entries := #[], size := 0 }
  else
    let d := d.evictTo (d.limit - h.size)
    { d with entries := d.entries.push h, size := d.size + h.size }

/-- Decodes a whole header block. `none` is a COMPRESSION_ERROR, or too many headers. -/
def decode (d : Decoder) (block : ByteArray) : Option (Array Header × Decoder) := do
  let mut d := d
  let mut headers : Array Header := #[]
  let mut total := 0
  let mut pos := 0
  while pos < block.size do
    let first ← block[pos]?
    if first ≥ 128 then -- 6.1: an indexed field
      let (index, next) ← decodeInt block pos 7
      let h ← d.lookup index
      headers := headers.push h
      total := total + h.size
      pos := next
    else if first &&& 0xe0 == 0x20 then -- 6.3: a new table size, only before the first field
      if !headers.isEmpty then none
      let (limit, next) ← decodeInt block pos 5
      if limit > maxTableSize then none
      d := { d.evictTo limit with limit }
      pos := next
    else -- 6.2: a literal; 01 adds it to the table, 0000 and 0001 do not
      let indexed := first ≥ 64
      let (index, next) ← decodeInt block pos (if indexed then 6 else 4)
      let (name, next) ← if index == 0 then decodeString block next
        else (d.lookup index).map fun h => (h.name, next)
      let (value, next) ← decodeString block next
      let h : Header := { name, value }
      headers := headers.push h
      total := total + h.size
      if indexed then d := d.insert h
      pos := next
    if total > maxHeaderListSize then none
  return (headers, d)

end Decoder

/-- Encodes an integer with a 7-bit prefix whose first bit is 0. -/
private def encodeInt (out : ByteArray) (value : Nat) : ByteArray := Id.run do
  if value < 127 then return out.push value.toUInt8
  let mut out := out.push 127
  let mut rest := value - 127
  while rest ≥ 128 do
    out := out.push (rest % 128 + 128).toUInt8
    rest := rest / 128
  return out.push rest.toUInt8

/-- Encodes headers as literals that neither side adds to its table. -/
def encode (headers : Array Header) : ByteArray := Id.run do
  let mut out := ByteArray.empty
  for h in headers do
    out := out.push 0
    out := encodeInt out h.name.size ++ h.name
    out := encodeInt out h.value.size ++ h.value
  return out

end Hpack
