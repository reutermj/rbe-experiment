module

import impl.Cache

/-! What an entry of the storage takes besides its data, measured. The server counts `Storage.overhead` bytes for it, and its limit on
memory is as good as that number. This stores many small entries, each with data of its own, and reads how much memory the process
has before and after, at several fills: the tables of the storage grow in steps, so what an entry takes goes up and down with how
many there are.

It is a measurement and no property: the number is the allocator's and the tables' doing, and differs with how the keys fall into
the tables. So it fails only if an entry takes more than half as much again as the server counts, at any of the fills, and says
what it measured.
Where the system does not say how much memory a process has, it measures nothing and passes. -/

/-- The memory that this process has, in bytes, by `VmRSS` of `/proc/self/status`: none where that is not there. -/
def resident : IO (Option Nat) := do
  let status := System.FilePath.mk "/proc/self/status"
  if !(← status.pathExists) then return none
  for line in (← IO.FS.readFile status).splitOn "\n" do
    if line.startsWith "VmRSS:" then
      let digits := String.ofList (line.toList.filter Char.isDigit)
      return digits.toNat?.map (· * 1024)
  return none

/-- A key that no other entry has, with a hash that is made up: it is spread over the parts of the storage as a real one is, and
hashing in earnest would take most of the time. -/
def key (i : Nat) : index_key :=
  let word (n : Nat) : UInt64 := (i + n + 1).toUInt64 * 0x9e3779b97f4a7c15
  blobKey { hash := Messages.ofWords (word 0) (word 1) (word 2) (word 3), size_bytes := i.toInt64 }

/-- How many bytes of data each entry has. -/
def dataSize : Nat := 100

/-- Data that no other entry has. -/
def dataOf (i : Nat) : ByteArray := Id.run do
  let mut data := ByteArray.emptyWithCapacity dataSize
  for j in [0:dataSize] do data := data.push (i + j).toUInt8
  return data

/-- How many entries there are before the first reading, and how many more at each reading after it. -/
def first : Nat := 50000
def fills : List Nat := [100000, 200000, 300000, 400000, 500000]

public def main : IO UInt32 := do
  let storage ← Locked.new (1 <<< 40)
  -- Each part of the storage has its table before the first reading.
  for i in [0:first] do discard <| storage.put (key i) (dataOf i)
  let some before ← resident | IO.println "this system does not say how much memory a process has: nothing is measured"; return 0
  let mut stored := first
  let mut most := 0
  for fill in fills do
    for i in [stored:first + fill] do
      if !(← storage.put (key i) (dataOf i)) then IO.eprintln "an entry was refused"; return 1
    stored := first + fill
    let some now ← resident | IO.eprintln "the memory could not be read again"; return 1
    let each := (now - before) / fill
    let beside := each - dataSize
    IO.println s!"{fill} entries of {dataSize} bytes: {each} bytes each, {beside} besides the data"
    most := max most beside
  IO.println s!"at most {most} bytes besides the data, and the server counts {Storage.overhead}"
  if most * 2 > Storage.overhead * 3 then
    IO.eprintln s!"an entry takes {most} bytes besides its data, which is more than half as much again as {Storage.overhead}"
    return 1
  return 0
