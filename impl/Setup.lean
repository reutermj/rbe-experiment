module

public import impl.Affinity
public import impl.Nodes
public import impl.Platform
public import impl.Shards

/-! What the program is to be and to do, as its arguments say it: a server, a shard or a worker, where each listens and connects,
whether a server runs actions, how much memory there is, and what a worker's machine has. Nothing here opens a socket or a file:
`impl.Main` does what these say.

Anyone who can connect to a server that runs actions can run commands as the user that they run as, and a shard believes who sends it
a result. So a server that runs actions, its workers and shards are refused any address that is not of this machine:
`spec.claims.Listening` says what is proved of that, and of which flags are refused. -/

public section

namespace Setup

/-- What is wrong with the arguments: the flag first, where it is about one. -/
abbrev Parse := Except String

/-- The least memory to give the cache, in GiB: it has to fit any blob that we accept. -/
def minMemory : Nat := MAX_CAS_BLOB_SIZE_BYTES.toUInt64.toNat / 1073741824 + 1

/-- What a role has if a flag is left out. -/
def defaultListen : String := "127.0.0.1:8980"
def defaultMemory : Nat := 4

/-- A flag that is a number `of` something, and what it is if the flag is left out. `Platform.number` reads it: digits, between
which there may be single `_`, as Lean's `String.toNat?` takes them. -/
def number (args : List (String × String)) (name : String) (least default : Nat) (of : String := "") : Parse Nat :=
  match args.lookup name with
  | none => return default
  | some value => match (Platform.number value).filter (· ≥ least) with
    | some n => return n
    | none => throw s!"{name} is a number{of}, and at least {least}: not {Affinity.short value}"

/-- The address and port that a flag names. With `thisMachine`, an address that is not of this machine is refused. -/
def addressOf (name value : String) (thisMachine : Bool) : Parse (UInt32 × UInt16) := do
  let some (address, port) := Shards.readAddress value | throw s!"{name} is an IPv4 address and a port: {value}"
  if thisMachine && address >>> 24 != 127 then
    throw s!"{name} has to be an address of this machine alone where actions run, such as 127.0.0.1:8980"
  return (address, port)

/-- In GiB. -/
def memoryOf (args : List (String × String)) : Parse Nat :=
  return (← number args "--memory" minMemory defaultMemory " of GiB") * 1073741824

/-- The longest that a server may be told to wait for a worker that went, in seconds: a day. Whoever says more probably has milliseconds in
mind. -/
def maxGrace : Nat := 86400

/-- For how long a server remembers a machine or a worker that went, in milliseconds. The flag says it in seconds, and 0 is not at all. -/
def graceOf (args : List (String × String)) : Parse Nat := do
  let seconds ← number args "--grace" 0 (Nodes.grace / 1000) " of seconds"
  if seconds > maxGrace then throw s!"--grace is a number of seconds, and at most {maxGrace}, which is a day"
  return seconds * 1000

/-- Where to listen: the flag's value as it was written, and the address and port that it names. -/
structure Place where
  said : String
  address : UInt32
  port : UInt16
deriving DecidableEq

/-- The place that a flag names. -/
def placeOf (name said : String) (thisMachine : Bool) : Parse Place := do
  let (address, port) ← addressOf name said thisMachine
  return { said, address, port }

/-- The shards that `--shards` names, with commas between them, each on this machine: as they were written, and where each is. -/
def shardsOf (names : String) : Parse (String × List (UInt32 × UInt16)) := do
  return (names, ← ((Shards.parts ',' names.toList).map String.ofList).mapM (addressOf "--shards" · true))

/-- How much memory there is for calls in progress, in bytes, with so much memory. If shards have the storage, that is all of it. Else it
comes on top of what the storage has: a quarter of that, but at least 2 GiB. -/
def inProgressOf (memory : Nat) (elsewhere : Bool) : Nat := if elsewhere then memory else max 2147483648 (memory / 4)

/-- What a server is to do. -/
structure Server where
  /-- The directory in which it runs actions itself, if it does. -/
  execute : Option String
  /-- Where workers connect that run actions for it, if any may. -/
  workers : Option Place
  /-- Where clients connect. -/
  clients : Place
  /-- The shards that have its storage, if it has none itself: as they were written, and where to connect to each. -/
  shards : Option (String × List (UInt32 × UInt16))
  /-- In bytes. -/
  memory : Nat
  /-- The memory for calls in progress, in bytes. -/
  inProgress : Nat
  /-- For how long it remembers a worker that went, and is new itself, in milliseconds. -/
  grace : Nat
deriving DecidableEq

/-- Whether it answers `Execute`: only if it runs actions itself, or has workers that do. -/
def Server.runsActions (s : Server) : Bool := s.execute.isSome || s.workers.isSome

/-- What a shard is to do: where it listens for the server, and its memory in bytes. -/
structure Shard where
  listen : Place
  memory : Nat
deriving DecidableEq

/-- What a worker is to do, but for its machine: where its server is, the directory for actions, and the memory for input files that
are on their way, in bytes. -/
structure Worker where
  address : UInt32
  port : UInt16
  directory : String
  memory : Nat
deriving DecidableEq

/-- What the flags of a server say, but for its machine. -/
def server (args : List (String × String)) : Parse Server := do
  let execute := args.lookup "--execute"
  let workers := args.lookup "--workers"
  if execute.isSome && workers.isSome then throw "either --execute or --workers"
  if execute == some "" then throw "--execute needs a directory"
  if execute.isNone && ["--jobs", "--devices", "--platform", "--node", "--address", "--location"].any
      (fun name => (args.lookup name).isSome) then
    throw "--jobs, --devices, --platform and --node go with --execute"
  if (args.lookup "--grace").isSome && execute.isNone && workers.isNone then throw "--grace goes with --execute or --workers"
  let listen := (args.lookup "--listen").getD defaultListen
  let clients ← placeOf "--listen" listen (execute.isSome || workers.isSome)
  let forWorkers ← workers.mapM (placeOf "--workers" · true)
  let memory ← memoryOf args
  let shards ← (args.lookup "--shards").mapM shardsOf
  let grace ← graceOf args
  return { execute, workers := forWorkers, clients, shards, memory, inProgress := inProgressOf memory shards.isSome, grace }

/-- What the flags of a shard say. -/
def shard (args : List (String × String)) : Parse Shard := do
  let some listen := args.lookup "--listen" | throw "--listen is missing"
  return { listen := ← placeOf "--listen" listen true, memory := ← memoryOf args }

/-- What the flags of a worker say, but for its machine. -/
def worker (args : List (String × String)) : Parse Worker := do
  let some server := args.lookup "--server" | throw "--server is missing"
  let some directory := (args.lookup "--directory").filter (!·.isEmpty) | throw "--directory is missing"
  let (address, port) ← addressOf "--server" server true
  return { address, port, directory, memory := ← memoryOf args }

/-! ## The machine -/

/-- How many actions a worker runs at once if no flag says it. -/
def defaultJobs : Nat := 8

/-- What is wrong with the value of a flag, with the flag before it. -/
def ofFlag (name : String) (r : Except String α) : Parse α := r.mapError fun e => s!"{name}: {e}"

/-- A machine that takes part in actions for several: what it is called, where commands on other machines reach it, and the places
that it is in, the largest first, with `/` between them. -/
structure Node where
  name : String
  address : String
  location : String
deriving DecidableEq

/-- Whether a character may be in the name of a machine: a letter, a digit, `_`, `-` or `.`. In a word there may be `:` too. -/
def inName (c : Char) : Bool := c.isAlphanum || c == '_' || c == '-' || c == '.'
def inWord (c : Char) : Bool := inName c || c == ':'

/-- Whether some characters are a word: at least one, and all of them may be in one. -/
def isWord (s : List Char) : Bool := !s.isEmpty && s.all inWord

/-- The machine that `--node` names, if the flag is there, with its `--address`, which is its name if no flag says it, and its
`--location`. -/
def nodeOf (args : List (String × String)) : Parse (Option Node) :=
  match args.lookup "--node" with
  | none =>
    if (args.lookup "--address").isSome || (args.lookup "--location").isSome then
      throw "--address and --location go with --node"
    else pure none
  | some name => do
    if name.toList.isEmpty || !name.toList.all inName || name.toList.length > 60 then
      throw "--node is a name of letters, digits, '_', '-' and '.'"
    let address := (args.lookup "--address").getD name
    let location := (args.lookup "--location").getD ""
    if !isWord address.toList then throw "--address has letters, digits, '_', '-', '.' and ':'"
    if !((Shards.parts '/' location.toList).filter (!·.isEmpty)).all isWord then
      throw "--location is places of letters, digits, '_', '-', '.' and ':', with '/' between them"
    pure (some { name, address, location })

/-- What a worker has: its platform properties, as `Platform.keyOf`, its devices, and its machine if it has a name. -/
structure Machine where
  key : String
  devices : String
  node : Option Node
deriving DecidableEq

/-- What the flags say of a worker's machine: `--jobs` is short for that many cores. -/
def machine (args : List (String × String)) : Parse Machine := do
  if (args.lookup "--jobs").isSome && (args.lookup "--devices").isSome then throw "either --jobs or --devices"
  let properties ← ofFlag "--platform" (Platform.readProperties ((args.lookup "--platform").getD ""))
  if let some why := Platform.refusedOfWorker properties then throw why
  let devices := (args.lookup "--devices").getD s!"{← number args "--jobs" 1 defaultJobs} cpu"
  let said := if (args.lookup "--devices").isSome then "--devices" else "--jobs"
  if (Platform.deviceNames (← ofFlag said (Platform.readItems devices))).isEmpty then throw s!"{said}: a worker needs a device"
  let node ← nodeOf args
  -- The device that only this machine has: see `Platform.nodeKind`.
  let devices := match node with
    | none => devices
    | some node => s!"{devices}, 1 {Platform.nodeKind node.name}"
  -- What can be wrong now is what the device of the machine adds, such as one device too many.
  discard <| ofFlag "--node" ((Platform.readItems devices).mapError fun e => s!"with the device that stands for the machine, {e}")
  return { key := Platform.keyOf properties, devices, node }

/-! ## The arguments -/

/-- The name of an argument: what is before its first `=`, or all of it. Its value: what is after that `=`. -/
def nameOf (arg : String) : String := String.ofList (arg.toList.takeWhile (· != '='))
def valueOf (arg : String) : String := String.ofList ((arg.toList.dropWhile (· != '=')).drop 1)

/-- `--name=value` arguments by name, and `--name` ones with nothing, the last first. Anything else is refused, and so is a name
that is not one of these or comes twice: the error says which it is, and what there is. -/
def parseArguments (names : List String) (args : List String) : Parse (List (String × String)) :=
  args.foldlM (init := []) fun all arg => do
    let name := nameOf arg
    if !names.contains name then throw s!"{Affinity.short name} is no flag here: there are {" ".intercalate names}"
    if (all.lookup name).isSome then throw s!"{name} is there twice"
    return (name, valueOf arg) :: all

/-- Where the lines of the log go, if there is one: to standard error with `--log` alone, and else to the file that it names. -/
inductive Log where
  | none
  | standardError
  | file (path : String)
deriving DecidableEq

def logOf (args : List (String × String)) : Log :=
  match args.lookup "--log" with
  | none => .none
  | some "" => .standardError
  | some path => .file path

/-- The flags that each role has. -/
def serverFlags : List String :=
  ["--listen", "--memory", "--execute", "--jobs", "--devices", "--platform", "--workers", "--shards", "--log", "--node", "--address",
    "--location", "--grace"]
def shardFlags : List String := ["--listen", "--memory"]
def workerFlags : List String :=
  ["--server", "--directory", "--jobs", "--devices", "--platform", "--memory", "--node", "--address", "--location"]

def usage : String :=
  s!"usage: rbe server [--listen=ADDRESS:PORT] [--memory=GIB] [--shards=ADDRESS:PORT,...] [--log[=FILE]] \
    [--execute=DIRECTORY [MACHINE] | --workers=ADDRESS:PORT] [--grace=SECONDS]
       rbe shard --listen=ADDRESS:PORT [--memory=GIB]
       rbe worker --server=ADDRESS:PORT --directory=DIRECTORY [--memory=GIB] [MACHINE]
MACHINE: [--jobs=N | --devices=DEVICES] [--platform=NAME=VALUE,...] [--node=NAME [--address=HOST] [--location=PLACES]]
DEVICES: such as '8 cpu, 2 board(2 pair(2 gpu))'; --jobs=8 is '8 cpu'
PLACES: such as 'spine1/leaf3/ultra2', for actions that run on several machines
If left out: --listen={defaultListen} for a server, --memory={defaultMemory}, in GiB and at least {minMemory}, --jobs={defaultJobs}, and \
    --grace={Nodes.grace / 1000}, for how long a server waits for workers that went, and for how long after its start \
    an action without workers is UNAVAILABLE, and not refused for good. \
    --log alone writes to standard error."

/-- What the program is to be, with all that its flags say. -/
inductive Role where
  | server (setup : Server) (machine : Machine) (log : Log)
  | shard (setup : Shard)
  | worker (setup : Worker) (machine : Machine)
deriving DecidableEq

/-- The flags of a role. A flag that is not known is named, above the usage: what is wrong with the value of one that is, is said
alone. -/
def flagsOf (names : List String) (args : List String) : Parse (List (String × String)) :=
  (parseArguments names args).mapError fun e => s!"{e}\n{usage}"

/-- What the arguments of the program say: the first is the role, and the others are its flags. -/
def read : List String → Parse Role
  | "server" :: args => do
    let flags ← flagsOf serverFlags args
    return .server (← server flags) (← machine flags) (logOf flags)
  | "shard" :: args => do return .shard (← shard (← flagsOf shardFlags args))
  | "worker" :: args => do
    let flags ← flagsOf workerFlags args
    return .worker (← worker flags) (← machine flags)
  | _ => throw usage

end Setup
