module

import impl.Hpack

/-! The examples of RFC 7541, appendix C, taken from its text: whole header blocks, decoded one after the other on one connection, with the
size of the dynamic table after each. And blocks that change the size of that table. -/

open Hpack

def ofHex (s : String) : ByteArray := Id.run do
  let digit (c : Char) : Nat := if c.isDigit then c.toNat - 48 else c.toNat - 87
  let cs := s.toList.toArray
  let mut out := ByteArray.empty
  for i in [0:cs.size / 2] do
    out := out.push (digit cs[2 * i]! * 16 + digit cs[2 * i + 1]!).toUInt8
  return out

/-- By name and the table's limit: each block, the table's size after it, and its headers. -/
def examples : List (String × Nat × List (String × Nat × List (String × String))) := [
  ("C.3: requests", 4096, [
    ("828684410f7777772e6578616d706c652e636f6d", 57, [
      (":method", "GET"),
      (":scheme", "http"),
      (":path", "/"),
      (":authority", "www.example.com")]),
    ("828684be58086e6f2d6361636865", 110, [
      (":method", "GET"),
      (":scheme", "http"),
      (":path", "/"),
      (":authority", "www.example.com"),
      ("cache-control", "no-cache")]),
    ("828785bf400a637573746f6d2d6b65790c637573746f6d2d76616c7565", 164, [
      (":method", "GET"),
      (":scheme", "https"),
      (":path", "/index.html"),
      (":authority", "www.example.com"),
      ("custom-key", "custom-value")])]),
  ("C.4: requests, Huffman coded", 4096, [
    ("828684418cf1e3c2e5f23a6ba0ab90f4ff", 57, [
      (":method", "GET"),
      (":scheme", "http"),
      (":path", "/"),
      (":authority", "www.example.com")]),
    ("828684be5886a8eb10649cbf", 110, [
      (":method", "GET"),
      (":scheme", "http"),
      (":path", "/"),
      (":authority", "www.example.com"),
      ("cache-control", "no-cache")]),
    ("828785bf408825a849e95ba97d7f8925a849e95bb8e8b4bf", 164, [
      (":method", "GET"),
      (":scheme", "https"),
      (":path", "/index.html"),
      (":authority", "www.example.com"),
      ("custom-key", "custom-value")])]),
  ("C.5: responses, evicting", 256, [
    ("4803333032580770726976617465611d4d6f6e2c203231204f637420323031332032303a31333a323120474d" ++
      "546e1768747470733a2f2f7777772e6578616d706c652e636f6d", 222, [
      (":status", "302"),
      ("cache-control", "private"),
      ("date", "Mon, 21 Oct 2013 20:13:21 GMT"),
      ("location", "https://www.example.com")]),
    ("4803333037c1c0bf", 222, [
      (":status", "307"),
      ("cache-control", "private"),
      ("date", "Mon, 21 Oct 2013 20:13:21 GMT"),
      ("location", "https://www.example.com")]),
    ("88c1611d4d6f6e2c203231204f637420323031332032303a31333a323220474d54c05a04677a69707738666f" ++
      "6f3d4153444a4b48514b425a584f5157454f50495541585157454f49553b206d61782d6167653d333630303b" ++
      "2076657273696f6e3d31", 215, [
      (":status", "200"),
      ("cache-control", "private"),
      ("date", "Mon, 21 Oct 2013 20:13:22 GMT"),
      ("location", "https://www.example.com"),
      ("content-encoding", "gzip"),
      ("set-cookie", "foo=ASDJKHQKBZXOQWEOPIUAXQWEOIU; max-age=3600; version=1")])]),
  ("C.6: responses, Huffman coded, evicting", 256, [
    ("488264025885aec3771a4b6196d07abe941054d444a8200595040b8166e082a62d1bff6e919d29ad171863c7" ++
      "8f0b97c8e9ae82ae43d3", 222, [
      (":status", "302"),
      ("cache-control", "private"),
      ("date", "Mon, 21 Oct 2013 20:13:21 GMT"),
      ("location", "https://www.example.com")]),
    ("4883640effc1c0bf", 222, [
      (":status", "307"),
      ("cache-control", "private"),
      ("date", "Mon, 21 Oct 2013 20:13:21 GMT"),
      ("location", "https://www.example.com")]),
    ("88c16196d07abe941054d444a8200595040b8166e084a62d1bffc05a839bd9ab77ad94e7821dd7f2e6c7b335" ++
      "dfdfcd5b3960d5af27087f3672c1ab270fb5291f9587316065c003ed4ee5b1063d5007", 215, [
      (":status", "200"),
      ("cache-control", "private"),
      ("date", "Mon, 21 Oct 2013 20:13:22 GMT"),
      ("location", "https://www.example.com"),
      ("content-encoding", "gzip"),
      ("set-cookie", "foo=ASDJKHQKBZXOQWEOPIUAXQWEOIU; max-age=3600; version=1")])])]

/-- The same for a table that is made smaller and larger again, which the RFC has no example of. Each entry takes 34 bytes. -/
def resized : List (String × Nat × List (String × Nat × List (String × String))) := [
  ("a table that changes its size", 4096, [
    ("400161016240016301644001650166", 102, [("a", "b"), ("c", "d"), ("e", "f")]),
    -- 70 bytes: the oldest goes.
    ("3f27bebf", 68, [("e", "f"), ("c", "d")]),
    -- One more, for which the next goes.
    ("4001670168bebf", 68, [("g", "h"), ("g", "h"), ("e", "f")]),
    -- Nothing, and then 4096 again.
    ("203fe11f400169016abe", 34, [("i", "j"), ("i", "j")])])]

/-- Blocks of which the last is an error: the index of an entry that one before it has pushed out. -/
def pushedOut : List (String × List String) := [
  ("an entry for which a smaller table has no room", ["400161016240016301644001650166", "3f27", "c0"]),
  ("an entry that made room for another", ["400161016240016301644001650166", "3f27", "4001670168", "c0"]),
  ("an entry of a table that had no room at all", ["4001610162", "203fe11f", "be"])]

/-- Blocks that are errors. -/
def malformed : List (String × String) := [
  ("index 0", "80"),
  ("an index past both tables", "be"),
  ("a string that ends early", "000561"),
  ("an integer that ends early", "ff"),
  ("an integer with no end", "ffffffffffffffffffff01"),
  ("a table larger than allowed", "3fe21f"),
  ("a table size after a field", "8220"),
  ("EOS in a Huffman string", "000161" ++ "84ffffffff"),
  ("Huffman padding of zeros", "000161" ++ "8118"),
  ("a whole byte of Huffman padding", "000161" ++ "821fff")]

public def main : IO UInt32 := do
  let mut failed := 0
  for (name, limit, blocks) in examples ++ resized do
    let mut decoder : Decoder := { limit }
    for (hex, size, want) in blocks do
      match decoder.decode (ofHex hex) with
      | some (got, next) =>
        decoder := next
        let want := (want.map fun (n, v) => Header.ofStrings n v).toArray
        if got != want || next.size != size then
          IO.eprintln s!"{name}: wrong headers, or a table of {next.size} and not {size}"
          failed := 1
        -- What we encode has to decode to the same.
        if (({} : Decoder).decode (encode want)).map (·.1) != some want then
          IO.eprintln s!"{name}: encoding changed the headers"
          failed := 1
      | none =>
        IO.eprintln s!"{name}: refused"
        failed := 1
  for (name, blocks) in pushedOut do
    let before := blocks.dropLast.foldl (fun d hex => d.bind fun d => (d.decode (ofHex hex)).map (·.2)) (some ({} : Decoder))
    if before.isNone || (before.bind (·.decode (ofHex blocks.getLast!))).isSome then
      IO.eprintln s!"{name}: still there, or a block before it is refused"
      failed := 1
  for (name, hex) in malformed do
    if (({} : Decoder).decode (ofHex hex)).isSome then
      IO.eprintln s!"accepted {name}"
      failed := 1
  return failed
