module

import impl.Cache

/-! What an entry of the storage takes besides its data, measured. The server counts `Storage.overhead` bytes for it, whatever its size, and
its limit on memory is as good as that number.

For each of several sizes of data, a process of its own fills a storage: first with `first` entries of 100 bytes, so that each part of the
storage has its table, and then with entries of that size, each with data of its own. It reads how much memory the process has before
those and at several fills, and says how much that is for each entry besides its data. The tables of the storage grow in steps, so the
number goes up and down with how many entries there are: the least and the most of the fills are what is reported, and what the bounds are
for.

`bazel run -c opt //impl:overhead_test` prints the table, and so does the test. With a size and fills as arguments, it measures that size
alone, and prints the numbers of a row: `bazel run -c opt //impl:overhead_test -- 1024 50000 100000`.

It is a measurement and no property:

- The number is the allocator's and the tables' doing. It differs with how the keys fall into the tables, and with the sizes of blocks that
  the allocator has, four between a size and its double: an array has 24 bytes before its data, so data of 1000 bytes fits a block of 1024,
  and data of 2025 bytes, one more than fits a block of 2048, is in one of 2560.
- The memory is what the system says the process has in use (`VmRSS`), in whole pages. Pages that the allocator has and no entry uses
  count. Pages of 4096 bytes that a block has and that nothing was written to do not: data of 100,000 bytes is in a block of 114,688, and
  takes 102,400 of it.
- The system is told to give the process no large pages (`rbe_pages_small` in `pages.c`). Linux gives them without being asked if it is set
  so, when it has some, and then all of a block counts, for some entries and not for others: the numbers differ from run to run, and on a
  machine that is busy no bounds hold. A server has such pages where the system gives them. `bazel run -c opt //impl:overhead_test --
  large` measures with them, and checks nothing: on a quiet machine an entry of 100,000 bytes took 17,454 bytes besides its data then,
  and one of 100 bytes what it takes without, to a few bytes. A row that is measured alone may have a large page or two from before it
  asked for none.
- The keys are made up and spread evenly, all entries of a run have one size, and nothing is evicted or replaced meanwhile. A server that
  has run for long has blocks that were freed and not used again, which this does not see.

Two things are checked. The bounds say what was measured when they were written, with some room: the test fails if an entry of 100 bytes
takes 16 bytes more than then, or less, which is one more step of the allocator for one of its objects, and the bounds and the numbers that
`AGENTS.md` and `spec/claims/Storage.lean` quote are then to be measured again. And for each size it is said whether what the server
counts, `Storage.overhead`, is enough: then an entry takes no more than that at any fill, and else more at every fill. So the test fails
if the number is changed and what is said here of it is not.

Both are for the allocator as a server has it. With its checks (`--config=checks`) every object is 8 bytes larger, which is another block
for some: the numbers are printed then, and held against nothing. So they are where the system cannot be told to give no large pages and
gives some.
Where the system does not say how much memory a process has, it measures nothing and passes.

The times are for one thread, and are printed for comparing one build with another on one machine. Nothing is held against them. -/

/-- Has the system give this process, and those that it starts, no large pages from now on. Whether it did. -/
@[extern "rbe_pages_small"] opaque smallPages : IO Bool

/-- The number of bytes that a file of `/proc/self` gives in the line that starts with `name`: none where that is not there. -/
def ofProcess (file name : String) : IO (Option Nat) := do
  let path := System.FilePath.mk s!"/proc/self/{file}"
  if !(← path.pathExists) then return none
  for line in (← IO.FS.readFile path).splitOn "\n" do
    if line.startsWith name then
      let digits := String.ofList (line.toList.filter Char.isDigit)
      return digits.toNat?.map (· * 1024)
  return none

/-- The memory that this process has. -/
def resident : IO (Option Nat) := ofProcess "status" "VmRSS:"

/-- How much of it is in large pages. -/
def inLargePages : IO Nat := return (← ofProcess "smaps_rollup" "AnonHugePages:").getD 0

/-- A key that no other entry has, with a hash that is made up: it is spread over the parts of the storage as a real one is, and
hashing in earnest would take most of the time. -/
def key (i : Nat) : index_key :=
  let word (n : Nat) : UInt64 := (i + n + 1).toUInt64 * 0x9e3779b97f4a7c15
  blobKey { hash := Messages.ofWords (word 0) (word 1) (word 2) (word 3), size_bytes := i.toInt64 }

/-- Data of `size` bytes that no other entry has, in memory for just that many. -/
def dataOf (size i : Nat) : ByteArray := Id.run do
  let mut data := ByteArray.emptyWithCapacity size
  for j in [0:size] do data := data.push (i + j).toUInt8
  return data

/-- How many entries of 100 bytes there are before the first reading. -/
def first : Nat := 50000

/-- A size of data, how many entries of it there are at each reading, the least and the most that an entry may take besides its data over
the readings, and whether what the server counts is enough for it: nothing where it is at some fills and not at others. -/
structure Case where
  size : Nat
  fills : List Nat
  least : Nat
  most : Nat
  enough : Option Bool

/-- What is measured. The bounds are what was measured, with 10 bytes to either side for entries of 100 bytes, and more for larger ones, of
which there are fewer. -/
def cases : List Case := [
  { size := 100, fills := [100000, 200000, 300000, 400000, 500000], least := 170, most := 205, enough := some true },
  { size := 1000, fills := [50000, 100000, 150000, 200000], least := 181, most := 225, enough := some true },
  { size := 2025, fills := [25000, 50000, 75000, 100000], least := 712, most := 793, enough := some false },
  { size := 2100, fills := [25000, 50000, 75000, 100000], least := 637, most := 718, enough := some false },
  { size := 100000, fills := [500, 1000, 1500, 2000], least := 2650, most := 3000, enough := some false }]

/-- What a process measured: for each fill what an entry takes besides its data, the nanoseconds that storing an entry and looking one up
took, and whether some of its memory was in large pages. -/
structure Reading where
  besides : List Nat
  store : Nat
  lookup : Nat
  large : Bool

/-- What a process prints where the system does not say how much memory it has. -/
def unread : String := "unread"

/-- Fills a storage with entries of `size` bytes, and prints a `Reading` as a line of numbers, or `unread`. Looking
up is timed three times over all entries, and the fastest counts. They are looked up in another order than they were stored in, far from
each other: in the same order, the processor has the next one ready, as no client's requests would have it. -/
def measureSize (size : Nat) (fills : List Nat) : IO UInt32 := do
  let storage ← Locked.new (1 <<< 44)
  for i in [0:first] do discard <| storage.put (key i) (dataOf 100 i)
  let some before ← resident | IO.println unread; return 0
  let mut stored := 0
  let mut besides := #[]
  let mut storing := 0
  for fill in fills do
    for i in [first + stored:first + fill] do
      let key := key i
      let data := dataOf size i
      let start ← IO.monoNanosNow
      let fits ← storage.put key data
      storing := storing + ((← IO.monoNanosNow) - start)
      if !fits then IO.eprintln "an entry was refused"; return 1
    stored := fill
    let some now ← resident | IO.eprintln "the memory could not be read again"; return 1
    besides := besides.push ((now - before) / fill - size)
  let group ← storage.newest
  let mut looking := none
  for _ in [0:3] do
    let start ← IO.monoNanosNow
    for i in [0:stored] do
      if (← storage.use group (key (first + i * 1000003 % stored))).1.isNone then IO.eprintln "an entry is not there"; return 1
    let took := (← IO.monoNanosNow) - start
    looking := some (min took (looking.getD took))
  IO.println (" ".intercalate ((besides.toList ++ [storing / stored, looking.getD 0 / stored, ← inLargePages]).map toString))
  return 0

/-- Runs this program again for one size, and reads what it prints: none where it says that memory cannot be read. -/
def Case.reading (c : Case) (large : Bool) : IO (Option Reading) := do
  let args := (if large then ["large"] else []) ++ (c.size :: c.fills).map toString
  let out ← IO.Process.output { cmd := (← IO.appPath).toString, args := args.toArray }
  if out.exitCode != 0 then throw (IO.userError s!"measuring entries of {c.size} bytes failed: {out.stderr}")
  let line := out.stdout.trimAscii.toString
  if line == unread then return none
  let numbers := (line.splitOn " ").filterMap String.toNat?
  let n := c.fills.length
  if numbers.length != n + 3 then throw (IO.userError s!"measuring entries of {c.size} bytes printed what is no reading: {line}")
  return some { besides := numbers.take n, store := numbers[n]!, lookup := numbers[n + 1]!, large := numbers[n + 2]! > 0 }

public def main (args : List String) : IO UInt32 := do
  let large := args.contains "large"
  if !large then discard smallPages
  if let size :: fills := args.filterMap String.toNat? then return ← measureSize size fills
  let checks := (← IO.getEnv "ALLOCATOR_CHECKS") == some "1"
  IO.println s!"The server counts {Storage.overhead} bytes for an entry besides its data. Measured, in bytes and nanoseconds:"
  IO.println "| Data | Besides the data, least and most | At fills of | What is counted | To store | To look up |"
  IO.println "|---|---|---|---|---|---|"
  let mut failed := false
  let mut inLarge := false
  for c in cases do
    let some r ← c.reading large
      | IO.println "this system does not say how much memory a process has: nothing is measured"; return 0
    let least := r.besides.foldl min (r.besides.headD 0)
    let most := r.besides.foldl max 0
    let counted := if most ≤ Storage.overhead then "enough" else if least > Storage.overhead then "too little" else "enough for some"
    IO.println s!"| {c.size} | {least} to {most} | {", ".intercalate (r.besides.map toString)} | {counted} | {r.store} | {r.lookup} |"
    inLarge := inLarge || r.large
    if !checks && !r.large then
      if least < c.least || most > c.most then
        IO.eprintln s!"an entry of {c.size} bytes takes {least} to {most} besides its data: not within {c.least} to {c.most}"
        failed := true
      if c.enough == some true && most > Storage.overhead then
        IO.eprintln s!"an entry of {c.size} bytes takes up to {most} besides its data: the server counts {Storage.overhead}, too little"
        failed := true
      if c.enough == some false && least ≤ Storage.overhead then
        IO.eprintln s!"an entry of {c.size} bytes takes as little as {least} besides its data: the {Storage.overhead} counted are enough"
        failed := true
  if inLarge then IO.println "The system gave large pages: all of a block counts for some entries, and nothing was checked of those."
  if checks then IO.println "The allocator has its checks: every object is larger than in a server, and nothing was checked."
  return if failed then 1 else 0
