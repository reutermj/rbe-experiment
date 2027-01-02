module

public import CStyle
public import impl.Setup
public import spec.claims.Platform

/-! What is proved of what the arguments of the program say: what it is to be, where it listens and connects, whether it runs
actions, how much memory it has, what is known of a worker's machine, and which arguments are refused. There is no sandbox and no
authentication: whoever can connect to a server that runs actions, or to where its workers connect, can run commands as the user
that they run as, and a shard believes who sends it a result. All that protects them is that they are at addresses of this
machine alone. `Setup.read` in `impl.Setup` decides all of it, with `Setup.server`, `Setup.shard`, `Setup.worker` and
`Setup.machine`: what they say is all that `impl.Main` has of what to be, of where to listen and connect at its start, of
whether to run actions, of its memory, and of how long it waits for workers. Each property holds for every argument, so for
any flags, also ones that no role has.

What text is an address, and which one, is said in `spec.claims.Addresses`: the properties here speak of what
`Shards.readAddress` and `Shards.readNames` read, and those there say what that is.

Not proved, as it is about sockets, threads, files or other programs:

- That `impl.Main` gives the pool the time that a server is told: it has one line for it, and `tests/e2e/GraceTest.lean` sees it.
- That a socket listens at the address that it is given, and at no other, and connects to that: `impl/socket.c` does that with
  the system's calls, and `impl.Socket` says what is trusted of it.
- That the system gives nobody on another machine a connection to an address whose first number is 127: that is the system's doing.
  Every other user of this machine can connect.
- That `impl.Main` listens and connects only where these say, runs actions itself only with a directory for them, has workers
  connect only where they are to, and answers `Execute` only for a server that runs actions: it opens the sockets and starts
  the threads. It decides none of that itself: it has one line for each, with what `impl.Setup` says.
- That a worker started by hand is the same program: `rbe worker` asks here, and another program that speaks to a server need not.
- That a server without flags gets as far as listening at the usual place: `tests/e2e/ExecutionTest.lean` starts one, and sees
  it listen there, or say that it cannot listen there. Nothing shows that the port is free.

Not covered: a worker of a server with `--shards` connects to the shards that its server names to it, once it is connected
(`Workers.work` in `impl.Workers`), and does not look whether those are addresses of this machine. So of a worker, what is said
here is all of where it connects at its start, and not of where it connects later: it takes its server's word, and its server
is on this machine.

`--memory` and `--jobs` are read as numbers by `Platform.number_of` in `spec.claims.Platform`, which says there what a number is. What
a machine has and its platform properties are read by `Platform.items_of` and `Platform.properties_said_with` there, and
`spec.claims.Affinity` says
with which properties a worker is refused: the properties here say that these decide whether a machine is taken, and the ones there say
what they read.

No witness has a machine without `--devices`: what it has is then written with Lean's `toString` of a number, which Lean's kernel
does not run in the build. The properties are about such machines too, and the tests with Bazel start them. -/

open CStyle.Ext.Api CStyle.Ext.Lean

public section

/-- The flags of a program by name, each with its value: any, also ones that no role has. -/
abbrev program_flags := List (String × String)
abbrev flag_name := String

/-- What a role is to do, or that its flags are refused. -/
abbrev server_setup := Except String Setup.Server
abbrev shard_setup := Except String Setup.Shard
abbrev worker_setup := Except String Setup.Worker

/-- Addresses, each as `impl.Socket` takes it: an IPv4 address in 32 bits, its first number highest. -/
abbrev addresses := List UInt32

/-- The two flags with which a server runs actions: itself, or on workers that connect. -/
def EXECUTE : flag_name := "--execute"
def WORKERS : flag_name := "--workers"

/-- The flags that say where a server and a shard listen, and where a worker finds its server. -/
def LISTEN : flag_name := "--listen"
def SERVER : flag_name := "--server"

/-- The flags for the shards of a server, for the directory in which a worker runs actions, and for the memory, in GiB. -/
def SHARDS : flag_name := "--shards"
def DIRECTORY : flag_name := "--directory"
def MEMORY : flag_name := "--memory"

/-- Where a server listens if no flag says it. -/
def USUAL_LISTEN : String := "127.0.0.1:8980"

/-- The memory of a role in bytes, or none for flags that are refused. -/
abbrev memory_setup := Option Nat

/-- The flags of a worker's machine: how many actions at once, or which devices, its name for actions on several machines, and
where that is reached and is. -/
def JOBS : flag_name := "--jobs"
def DEVICES : flag_name := "--devices"
def NODE : flag_name := "--node"
def ADDRESS : flag_name := "--address"
def LOCATION : flag_name := "--location"

def PLATFORM : flag_name := "--platform"

/-- How many actions a machine runs at once if no flag says it. -/
def USUAL_JOBS : how_many := 8

/-- The flag for how long a server waits for workers that went, in seconds, how long that is if no flag says it, and the longest that it may
be, which is a day. -/
def GRACE : flag_name := "--grace"
def USUAL_GRACE : Nat := 900
def LONGEST_GRACE : Nat := 86400

/-- The arguments of the program, and the names of the flags that a role has. -/
abbrev arguments := List String
abbrev flag_names := List String

/-- The flags of each role. -/
def SERVER_FLAGS : flag_names :=
  ["--listen", "--memory", "--execute", "--jobs", "--devices", "--platform", "--workers", "--shards", "--log", "--node", "--address",
    "--location", "--grace"]
def SHARD_FLAGS : flag_names := ["--listen", "--memory"]
def WORKER_FLAGS : flag_names :=
  ["--server", "--directory", "--jobs", "--devices", "--platform", "--memory", "--node", "--address", "--location"]

/-- The machine of a worker and its name for actions on several, or that the flags are refused. -/
abbrev machine_setup := Except String Setup.Machine
abbrev node_setup := Except String (Option Setup.Node)

/-- The flags that arguments are read as, for a role, or that they are refused. -/
abbrev flags_setup := Except String program_flags

/-- What the program is to be, or that its arguments are refused. -/
abbrev program_setup := Except String Setup.Role

namespace Listening

/-! ## The words of the properties -/

/-- Whether a flag is there with nothing after it. Whether any flag is there that says what a machine has. -/
def has_no_value (f : program_flags) (name : flag_name) : Bool := f.lookup name == some ""
def names_machine (f : program_flags) : Bool :=
  ["--jobs", "--devices", "--platform", "--node", "--address", "--location"].any fun name => (f.lookup name).isSome

/-- Whether the flag for the memory, if it is there, is a number of GiB that are more than the largest blob: a number as
`Platform.number_of` in `spec.claims.Platform` reads one. Without the flag that is so. -/
def has_good_memory (f : program_flags) : Bool := match f.lookup MEMORY with
  | none => true
  | some text => (Platform.number_of text).any fun gib => gib * 1073741824 > MAX_CAS_BLOB_SIZE_BYTES.toUInt64.toNat

/-- Whether the flag for how long a server waits for workers, if it is there, is a number of seconds that are at most a day. -/
def has_good_grace (f : program_flags) : Bool := (f.lookup GRACE).all fun text => (Platform.number_of text).any (· ≤ LONGEST_GRACE)

/-- Whether the memory of a role is at least the largest blob, and whether it is the GiB that the flag says, if the flag is there:
both are so of none. -/
def fits_largest_blob (memory : memory_setup) : Bool := memory.all (· ≥ MAX_CAS_BLOB_SIZE_BYTES.toUInt64.toNat)
def is_memory_told (f : program_flags) (memory : memory_setup) : Bool := memory.all fun bytes => match f.lookup MEMORY with
  | none => true
  | some text => Platform.number_of text = some (bytes / 1073741824) && bytes % 1073741824 = 0

/-- Whether the memory of a role is so many GiB. -/
def is_so_many_gib (memory : memory_setup) (gib : UInt32) : Bool := memory == some (gib.toNat * 1073741824)

def has_flag (f : program_flags) (name : flag_name) : Bool := (f.lookup name).isSome

/-- Whether a character may be in the name of a machine: a letter, a digit, `_`, `-` or `.`. In a word there may be `:` too. -/
def may_be_in_name (c : Char) : Bool := c.isAlphanum || c == '_' || c == '-' || c == '.'
def may_be_in_word (c : Char) : Bool := may_be_in_name c || c == ':'

/-- Whether text is the name of a machine: 1 to 60 characters that may be in one. Whether it is a word: at least one character,
and all may be in one. Whether it is places: words with `/` between them, where nothing between two `/` counts. -/
def is_machine_name (t : String) : Bool := !t.toList.isEmpty && t.toList.length ≤ 60 && t.toList.all may_be_in_name
def is_word (t : String) : Bool := !t.toList.isEmpty && t.toList.all may_be_in_word
def is_places (t : String) : Bool := ((t.toList.splitOn '/').filter (!·.isEmpty)).all fun place => place.all may_be_in_word

/-- Whether the flags of a machine with a name are good: its name is one, where it is reached, which is its name if no flag says
it, is a word, and where it is, if a flag says it, is places. Without a name: that no flag says where it is reached or is. -/
def has_good_node (f : program_flags) : Bool := match f.lookup NODE with
  | none => (f.lookup ADDRESS).isNone && (f.lookup LOCATION).isNone
  | some name => is_machine_name name && is_word ((f.lookup ADDRESS).getD name) && is_places ((f.lookup LOCATION).getD "")

/-- Whether the flag for how many actions run at once, if it is there, is a number that is not 0. -/
def has_good_jobs (f : program_flags) : Bool := (f.lookup JOBS).all fun text => (Platform.number_of text).any (· ≥ 1)

/-- The name of an argument: what is before its first `=`, or all of it. Its value: what is after that `=`. -/
def name_in (argument : String) : flag_name := String.ofList (argument.toList.takeWhile (· != '='))
def value_in (argument : String) : String := String.ofList ((argument.toList.dropWhile (· != '=')).drop 1)

/-- Whether each argument has one of some names, and whether no two have the same. The flags that arguments are, the last first. -/
def are_known (names : flag_names) (args : arguments) : Bool := args.all fun argument => names.contains (name_in argument)
def are_there_once (args : arguments) : Bool := (args.map name_in).Nodup
def flags_written (args : arguments) : program_flags := (args.map fun argument => (name_in argument, value_in argument)).reverse

/-- The flags that arguments are for a role, or nothing if one is not known or is there twice. -/
def flags_said (names : flag_names) (args : arguments) : Option program_flags :=
  if are_known names args && are_there_once args then some (flags_written args) else none

/-- Where the log goes by the flags: nowhere without `--log`, to standard error with `--log` alone, and else to the file. -/
def log_said (f : program_flags) : Setup.Log := match f.lookup "--log" with
  | none => .none
  | some "" => .standardError
  | some path => .file path

/-- Whether each address is of this machine alone: its first number is 127. RFC 1122, 3.2.1.3 (g), of `{ 127, <any> }`: "Internal
host loopback address. Addresses of this form MUST NOT appear outside a host." -/
def are_of_this_machine (all : addresses) : Bool := all.all fun address => address >>> 24 == 127

/-! ## What the properties ask of the Lean code -/

/-- Whether a flag is there and is read as an address of this machine alone, by `Shards.readAddress`, and as a list of such with
commas between them, by `Shards.readNames`: `spec.claims.Addresses` says what those read. -/
def names_address_here (f : program_flags) (name : flag_name) : Bool :=
  ((f.lookup name).bind Shards.readAddress).any fun place => are_of_this_machine [place.1]
def names_addresses_here (f : program_flags) (name : flag_name) : Bool :=
  ((f.lookup name).bind Shards.readNames).any fun places => are_of_this_machine (places.map (·.1))

/-- Whether where a server is to listen for clients, by its flag or else the usual, is read as an address: with `here`, one of
this machine alone. -/
def has_good_place_to_listen (f : program_flags) (here : Bool) : Bool :=
  (Shards.readAddress ((f.lookup LISTEN).getD USUAL_LISTEN)).any fun place => !here || are_of_this_machine [place.1]

/-- Whether a place to listen has the address and the port that its text is read as. -/
def is_as_written (place : Setup.Place) : Bool := Shards.readAddress place.said = some (place.address, place.port)

def server_for (f : program_flags) : server_setup := Setup.server f
def shard_for (f : program_flags) : shard_setup := Setup.shard f
def worker_for (f : program_flags) : worker_setup := Setup.worker f

def refuses_server (s : server_setup) : Bool := !s.toBool
def refuses_shard (s : shard_setup) : Bool := !s.toBool
def refuses_worker_flags (s : worker_setup) : Bool := !s.toBool

/-- Whether a server runs actions itself, whether workers may connect that run them for it, and whether it answers `Execute`. -/
def runs_actions_itself (s : server_setup) : Bool := s.toOption.any (·.execute.isSome)
def has_workers (s : server_setup) : Bool := s.toOption.any (·.workers.isSome)
def answers_Execute (s : server_setup) : Bool := s.toOption.any (·.runsActions)

/-- Whether a server has the directory for actions that its flag says, if any, and whether where it listens and where its shards
are is the text that its flags say, and has the addresses and ports that the text is read as. All are so of flags that are refused. -/
def has_directory_told (f : program_flags) (s : server_setup) : Bool := s.toOption.all fun s => s.execute = f.lookup EXECUTE
def has_places_told (f : program_flags) (s : server_setup) : Bool := s.toOption.all fun s =>
  s.clients.said = (f.lookup LISTEN).getD USUAL_LISTEN && s.workers.map (·.said) = f.lookup WORKERS && s.shards.map (·.1) = f.lookup SHARDS
def has_places_as_written (s : server_setup) : Bool := s.toOption.all fun s =>
  is_as_written s.clients && s.workers.all is_as_written && s.shards.all fun shards => Shards.readNames shards.1 = some shards.2

/-- The same of a shard, and of a worker with its directory for actions. -/
def is_shard_told (f : program_flags) (s : shard_setup) : Bool := s.toOption.all fun s =>
  f.lookup LISTEN = some s.listen.said && is_as_written s.listen
def is_worker_told (f : program_flags) (s : worker_setup) : Bool := s.toOption.all fun s =>
  (f.lookup SERVER).bind Shards.readAddress = some (s.address, s.port) && f.lookup DIRECTORY = some s.directory

def server_memory (s : server_setup) : memory_setup := s.toOption.map (·.memory)
/-- The memory of a server for calls in progress. Whether it is all of `--memory` if shards have the storage, and else, on top of what
the storage has, a quarter of `--memory` but at least 2 GiB. -/
def memory_for_calls (s : server_setup) : memory_setup := s.toOption.map (·.inProgress)
def is_memory_for_calls_told (f : program_flags) (s : server_setup) : Bool := s.toOption.all fun s =>
  s.inProgress = if (f.lookup SHARDS).isSome then s.memory else max (2 * 1073741824) (s.memory / 4)
/-- Whether a server remembers workers that went, and counts as new, for as long as the flag says, or else as is usual: it has that in
milliseconds. It is so of flags that are refused, too. Whether a server waits for so many milliseconds. -/
def is_grace_told (f : program_flags) (s : server_setup) : Bool := s.toOption.all fun s => match f.lookup GRACE with
  | none => s.grace = USUAL_GRACE * 1000
  | some text => (Platform.number_of text).any fun seconds => s.grace = seconds * 1000
def waits_for_ms (s : server_setup) (ms : UInt64) : Bool := s.toOption.any (·.grace = ms.toNat)
def shard_memory (s : shard_setup) : memory_setup := s.toOption.map (·.memory)
def worker_memory (s : worker_setup) : memory_setup := s.toOption.map (·.memory)

/-- Every address at which a server listens: for clients, and for workers if they may connect. Then those of its shards, to which
it connects. None for flags that are refused. -/
def server_listens_at (s : server_setup) : addresses := match s with
  | .ok s => s.clients.address :: (s.workers.map (·.address)).toList
  | .error _ => []
def shards_are_at (s : server_setup) : addresses := match s with
  | .ok s => (s.shards.map (·.2.map (·.1))).getD []
  | .error _ => []

/-- The address at which a shard listens, and that of the server to which a worker connects. None for flags that are refused. -/
def shard_listens_at (s : shard_setup) : addresses := (s.toOption.map (·.listen.address)).toList
def worker_connects_to (s : worker_setup) : addresses := (s.toOption.map (·.address)).toList

/-- What the server makes of the flags of a machine and of its name, and whether it refuses them. -/
def machine_for (f : program_flags) : machine_setup := Setup.machine f
def node_for (f : program_flags) : node_setup := Setup.nodeOf f
def refuses_machine (m : machine_setup) : Bool := !m.toBool
def refuses_node (n : node_setup) : Bool := !n.toBool

/-- What a machine says with `--platform`, which is nothing without the flag. Whether that is read as properties with which a
worker is not refused. -/
def platform_said (f : program_flags) : text := (f.lookup PLATFORM).getD ""
def has_good_platform (f : program_flags) : Bool := match Platform.properties_said_with (platform_said f) with
  | .ok properties => !Affinity.refuses_worker properties
  | .error _ => false

/-- What a machine says it has: the text of `--devices`, or else as many `cpu` as `--jobs` says, which is 8 without that flag.
Then that with the device that stands for the machine, if it has a name: one more, of the kind of its name. -/
def devices_said (f : program_flags) : text :=
  (f.lookup DEVICES).getD (toString (((f.lookup JOBS).bind Platform.number_of).getD USUAL_JOBS) ++ " cpu")
def devices_with_machine (f : program_flags) : text := match f.lookup NODE with
  | none => devices_said f
  | some name => devices_said f ++ ", 1 " ++ Platform.kind_of_machine name

/-- Whether a text is read as items, and whether it is read as items with a device among them. -/
def is_read_as_items (said : text) : Bool := !Platform.is_no_items (Platform.items_of said)
def is_read_with_device (said : text) : Bool := match Platform.items_of said with
  | .ok items => Platform.has_device items
  | .error _ => false

/-- Whether a machine has the key of the properties that its `--platform` is read as, and has what its flags say it has, with
the device that stands for it. So of flags that are refused. Whether a machine says that it has this. -/
def is_machine_told (f : program_flags) (m : machine_setup) : Bool := m.toOption.all fun m =>
  (Platform.properties_said_with (platform_said f)).toOption.any (fun properties => m.key = Platform.key_of properties)
    && m.devices = devices_with_machine f
def says_it_has (m : machine_setup) (devices : text) : Bool := m.toOption.any (·.devices = devices)

/-- Whether a machine with a name is as the flags say: it has the name, is reached where a flag says or else at its name, and is
where a flag says or else nowhere. And whether there is none without the flag. So of flags that are refused. -/
def is_node_told (f : program_flags) (n : node_setup) : Bool := n.toOption.all fun node => match f.lookup NODE with
  | none => node.isNone
  | some name => node.any fun node =>
    node.name = name && node.address = (f.lookup ADDRESS).getD name && node.location = (f.lookup LOCATION).getD ""

/-- Whether a machine has the name, if any, that the flags about it give. So of flags that are refused. -/
def has_node_of (m : machine_setup) (n : node_setup) : Bool := m.toOption.all fun m => n.toOption == some m.node

/-- What the server reads of arguments, for the flags of a role, and whether that is these flags. -/
def flags_for (names : flag_names) (args : arguments) : flags_setup := Setup.parseArguments names args
def are_flags (r : flags_setup) (said : Option program_flags) : Bool := r.toOption == said

/-- What the server takes the program to be, and what the arguments say that it is: the first says the role, and the others are
the flags of that role, of which each part is made. Nothing if any part is refused. -/
def program_for (args : arguments) : program_setup := Setup.read args
def program_said (args : arguments) : Option Setup.Role := match args with
  | "server" :: rest => (flags_said SERVER_FLAGS rest).bind fun f =>
    (Setup.server f).toOption.bind fun server => (Setup.machine f).toOption.map fun machine => .server server machine (log_said f)
  | "shard" :: rest => (flags_said SHARD_FLAGS rest).bind fun f => (Setup.shard f).toOption.map .shard
  | "worker" :: rest => (flags_said WORKER_FLAGS rest).bind fun f =>
    (Setup.worker f).toOption.bind fun worker => (Setup.machine f).toOption.map fun machine => .worker worker machine
  | _ => none
def is_program (r : program_setup) (said : Option Setup.Role) : Bool := r.toOption == said

/-- Whether the arguments of a program are refused, whether it is a shard that listens at a port, and whether it is a worker
whose machine says that it has this. -/
def refuses_program (r : program_setup) : Bool := !r.toBool
def is_shard_at_port (r : program_setup) (port : UInt16) : Bool := match r with
  | .ok (.shard shard) => shard.listen.port == port
  | _ => false
def is_worker_with (r : program_setup) (devices : text) : Bool := match r with
  | .ok (.worker _ machine) => machine.devices == devices
  | _ => false

/-- Flags for the examples: none, those of a server that runs actions at a place of this machine and at one of all machines, and of three
that are told how long to wait for workers, of a shard, of a worker, for how long to wait alone, and of a shard with 2 GiB and with 1 GiB.
-/
def no_flags : program_flags := []
def flags_to_run_here : program_flags := [("--execute", "d"), ("--listen", "127.0.0.1:1")]
def flags_to_run_elsewhere : program_flags := [("--execute", "d"), ("--listen", "0.0.0.0:1")]
def flags_without_grace : program_flags := [("--execute", "d"), ("--grace", "0")]
def flags_with_longest_grace : program_flags := [("--execute", "d"), ("--grace", "86400")]
def flags_with_too_much_grace : program_flags := [("--execute", "d"), ("--grace", "86401")]
def flags_of_shard : program_flags := [("--listen", "127.0.0.1:9001")]
def flags_of_worker : program_flags := [("--server", "127.0.0.1:8981"), ("--directory", "d")]
def flags_of_grace_alone : program_flags := [("--grace", "5")]
def flags_with_memory : program_flags := [("--listen", "127.0.0.1:9001"), ("--memory", "2")]
def flags_with_little_memory : program_flags := [("--listen", "127.0.0.1:9001"), ("--memory", "1")]
def flags_of_node : program_flags := [("--node", "a"), ("--location", "hall/row2")]

/-- The flags of a machine with devices, a property and a name, and what it has then. Flags of one without a device, of one
that runs no action at once, and of one with a property that is for actions to say. -/
def flags_of_machine : program_flags := [("--devices", "8 cpu, 2 gpu"), ("--platform", "pool=gpus"), ("--node", "a")]
def devices_of_machine : text := "8 cpu, 2 gpu, 1 a.node"
def flags_of_no_device : program_flags := [("--devices", "0 cpu")]
def flags_of_no_jobs : program_flags := [("--jobs", "0")]
def flags_of_action : program_flags := [("--platform", "devices=2 gpu")]

/-- The arguments of a shard and of a worker, and what that worker has. Arguments with a flag twice, with a flag that a shard
does not have, and with a first argument that is no role. -/
def arguments_of_shard : arguments := ["shard", "--listen=127.0.0.1:9001"]
def arguments_of_worker : arguments := ["worker", "--server=127.0.0.1:8981", "--directory=d", "--devices=2 cpu"]
def devices_of_worker : text := "2 cpu"
def arguments_with_flag_twice : arguments := ["shard", "--listen=127.0.0.1:9001", "--listen=127.0.0.1:9002"]
def arguments_with_flag_of_another : arguments := ["shard", "--listen=127.0.0.1:9001", "--directory=d"]
def arguments_of_no_role : arguments := ["cache", "--listen=127.0.0.1:9001"]

end Listening

open Listening

/-! ## A server -/

namespace Listening

-- Whether the flags of a server make sense together:
-- - it is not told both to run actions itself and to have workers that run them,
-- - if it runs them itself, it has a directory for them,
-- - it is told of a machine, as with `--devices`, only if it runs them itself, and
-- - it is told how long to wait for workers only if it runs actions, itself or on workers.
bool make_sense_for_server(program_flags f) {
  if (has_flag(f, EXECUTE)) return !has_flag(f, WORKERS) && !has_no_value(f, EXECUTE);
  if (has_flag(f, GRACE) && !has_flag(f, WORKERS)) return false;
  return !names_machine(f);
}

-- Whether the places that a server is told are good: each is read as an address, and is on this machine. Only a server that is a cache
-- alone may listen for clients elsewhere.
bool have_good_places_for_server(program_flags f) {
  if (has_flag(f, WORKERS) && !names_address_here(f, WORKERS)) return false;
  if (has_flag(f, SHARDS) && !names_addresses_here(f, SHARDS)) return false;
  return has_good_place_to_listen(f, has_flag(f, EXECUTE) || has_flag(f, WORKERS));
}

end Listening

-- A server is taken if its flags make sense together, its places are good, its memory is, and for how long it waits for workers. If not, it
-- is refused.
--
-- Why: our choice. Whoever starts it is told at once what is wrong. And no flag opens a server that runs actions to other machines, as
-- there is no authentication.
bool prop_a_server_is_taken_if_its_flags_are_good(program_flags f) {
  bool good = make_sense_for_server(f) && have_good_places_for_server(f) && has_good_memory(f) && has_good_grace(f);
  return refuses_server(server_for(f)) == !good;
}

-- A server that is taken has the directory that it is told, and listens and has its shards where it is told: at the addresses and ports
-- that the texts of its flags are read as. If no flag says where to listen for clients, that is at the usual place.
bool prop_a_server_is_as_its_flags_say(program_flags f) {
  server_setup s = server_for(f);
  return has_directory_told(f, s) && has_places_told(f, s) && has_places_as_written(s);
}

-- If a server runs actions, itself or on workers, it answers `Execute`. If it is a cache alone, it does not.
--
-- Why: the property before this one says that it has a directory for actions, and a place for workers, only if its flags say one. So it
-- answers `Execute` only if it is told to run actions.
bool prop_a_server_answers_Execute_if_it_runs_actions(program_flags f) {
  server_setup s = server_for(f);
  return answers_Execute(s) == (runs_actions_itself(s) || has_workers(s));
}

-- A server that runs actions, itself or on workers, listens at addresses of this machine alone, for clients and for workers.
--
-- Why: there is no authentication, and whoever can connect can run commands.
bool prop_a_server_that_runs_actions_listens_on_this_machine_alone(program_flags f) {
  server_setup s = server_for(f);
  if (!runs_actions_itself(s) && !has_workers(s)) return true;
  return are_of_this_machine(server_listens_at(s));
}

-- The shards of a server are on this machine, whether it runs actions or not.
bool prop_a_server_has_its_shards_on_this_machine(program_flags f) {
  return are_of_this_machine(shards_are_at(server_for(f)));
}

-- A server waits for workers that went as long as its flag says, from 0 seconds to a day, or for 900 seconds if no flag says it.
--
-- Why: our choice, and Buildbarn's `platform_queue_with_no_workers_timeout`, of which it says "Recommended value: 900s". For as long
-- after its start, the server tells an action for a platform without workers that it may ask again, as the workers may not have come yet.
-- The usual time is exact, as the README tells users how long an action waits. What either comes to is in `spec.claims.Waiting` and
-- `spec.claims.Statuses`, for any time.
bool prop_a_server_waits_for_workers_as_long_as_told(program_flags f) {
  return is_grace_told(f, server_for(f));
}

/-! ## A shard and a worker -/

-- A shard is taken if it is told where to listen, at an address of this machine, and its memory is good. If not, it is refused.
bool prop_a_shard_is_taken_if_its_flags_are_good(program_flags f) {
  bool good = names_address_here(f, LISTEN) && has_good_memory(f);
  return refuses_shard(shard_for(f)) == !good;
}

-- A shard that is taken listens where it is told.
bool prop_a_shard_is_as_its_flags_say(program_flags f) {
  return is_shard_told(f, shard_for(f));
}

-- A shard listens at an address of this machine alone.
--
-- Why: there is no authentication, and a shard believes who sends it a result.
bool prop_a_shard_listens_on_this_machine_alone(program_flags f) {
  return are_of_this_machine(shard_listens_at(shard_for(f)));
}

-- A worker is taken if it is told where its server is, at an address of this machine, and a directory, and its memory is good. If not, it
-- is refused.
bool prop_a_worker_is_taken_if_its_flags_are_good(program_flags f) {
  bool good = names_address_here(f, SERVER) && has_flag(f, DIRECTORY) && !has_no_value(f, DIRECTORY) && has_good_memory(f);
  return refuses_worker_flags(worker_for(f)) == !good;
}

-- A worker that is taken has the server and the directory that it is told.
bool prop_a_worker_is_as_its_flags_say(program_flags f) {
  return is_worker_told(f, worker_for(f));
}

-- A worker connects to a server on this machine alone.
--
-- Why: there is no authentication, and a worker runs what its server sends it.
bool prop_a_worker_has_its_server_on_this_machine(program_flags f) {
  return are_of_this_machine(worker_connects_to(worker_for(f)));
}

/-! ## Memory -/

-- A server, a shard and a worker that are taken have memory for the largest blob that a client may send.
bool prop_the_memory_of_a_server_shard_or_worker_fits_the_largest_blob(program_flags f) {
  return fits_largest_blob(server_memory(server_for(f))) && fits_largest_blob(shard_memory(shard_for(f)))
      && fits_largest_blob(worker_memory(worker_for(f)));
}

-- A server has memory for calls in progress: all of its memory if shards have the storage, and else a quarter of it, but at least 2 GiB,
-- which the storage does not have. It fits the largest blob, so that no upload waits for room that there never is.
--
-- Why: our choice. The README tells users how much the server takes besides what it stores.
bool prop_a_server_has_memory_for_calls_in_progress(program_flags f) {
  return is_memory_for_calls_told(f, server_for(f)) && fits_largest_blob(memory_for_calls(server_for(f)));
}

-- If a flag says how many GiB of memory they have, they have as many.
bool prop_the_memory_of_a_server_shard_or_worker_is_as_told(program_flags f) {
  return is_memory_told(f, server_memory(server_for(f))) && is_memory_told(f, shard_memory(shard_for(f)))
      && is_memory_told(f, worker_memory(worker_for(f)));
}

/-! ## The machine of a worker -/

-- The flags of a machine's name are taken if they are good, and refused if not. They are good if there is none of them, or if there is a
-- name, and where the machine is reached and where it is are words that can say that.
bool prop_a_node_is_taken_if_its_flags_are_good(program_flags f) {
  return refuses_node(node_for(f)) == !has_good_node(f);
}

-- If they are taken, the machine has the name that they say, or none if they say none, and is reached and is where they say.
bool prop_a_node_is_as_its_flags_say(program_flags f) {
  return is_node_told(f, node_for(f));
}

namespace Listening

-- Whether the flags of a machine are good by themselves: it is not told both how many actions to run at once and which devices it has, it
-- may run one at least, and the flags of its name are good.
bool has_good_machine_flags(program_flags f) {
  return !(has_flag(f, JOBS) && has_flag(f, DEVICES)) && has_good_jobs(f) && has_good_node(f);
}

-- Whether what a machine says can be read: `--platform` as properties that a worker may have, and what it has as items with a device among
-- them. If it has a name, they must also be read with the device that stands for it, as that is one item more.
bool can_be_read_of_machine(program_flags f) {
  return has_good_platform(f) && is_read_with_device(devices_said(f)) && is_read_as_items(devices_with_machine(f));
}

end Listening

-- A machine is taken if its flags are good and what they say can be read. If not, it is refused.
bool prop_a_machine_is_taken_if_what_it_says_is_read(program_flags f) {
  return refuses_machine(machine_for(f)) == !(has_good_machine_flags(f) && can_be_read_of_machine(f));
}

-- A machine that is taken has the key of its properties, what it says it has with the device that stands for it, and its name, if any.
bool prop_a_machine_is_as_its_flags_say(program_flags f) {
  machine_setup m = machine_for(f);
  return is_machine_told(f, m) && has_node_of(m, node_for(f));
}

/-! ## The arguments -/

-- If each argument has a name that is known, and no two have the same, the flags are what is written: for each argument its name with its
-- value. If not, the arguments are refused.
bool prop_arguments_are_the_flags_that_are_written(flag_names names, arguments args) {
  return are_flags(flags_for(names, args), flags_said(names, args));
}

-- The program is what its first argument says, with what the others make as flags of that role:
-- - a server, with its machine and its log,
-- - a shard, or
-- - a worker, with its machine.
-- It is refused if the first argument is none of the three, if the others are no flags of the role, or if what they make is refused.
bool prop_the_program_is_what_its_arguments_say(arguments args) {
  return is_program(program_for(args), program_said(args));
}

/-! ## Examples -/

-- With no flags, a server is taken: it is a cache alone, and listens on this machine.
bool witness_a_server_without_flags_is_a_cache(void) {
  server_setup s = server_for(no_flags);
  return !refuses_server(s) && !answers_Execute(s) && are_of_this_machine(server_listens_at(s));
}

-- A server that is to run actions is taken at a place of this machine, and answers `Execute`. At a place of all machines
-- it is refused.
bool witness_a_server_runs_actions_on_this_machine_alone(void) {
  server_setup s = server_for(flags_to_run_here);
  if (refuses_server(s) || !answers_Execute(s) || !runs_actions_itself(s)) return false;
  return refuses_server(server_for(flags_to_run_elsewhere));
}

-- A server waits for workers for as long as it is told, also not at all, or for a quarter of an hour. It is refused if it is told to wait
-- for longer than a day, or is told how long and runs no actions.
bool witness_a_server_waits_for_workers(void) {
  if (!waits_for_ms(server_for(flags_to_run_here), 900000) || !waits_for_ms(server_for(flags_without_grace), 0)) return false;
  if (!waits_for_ms(server_for(flags_with_longest_grace), 86400000)) return false;
  return refuses_server(server_for(flags_with_too_much_grace)) && refuses_server(server_for(flags_of_grace_alone));
}

-- A shard and a worker are taken with places of this machine, and refused without flags.
bool witness_a_shard_and_a_worker_are_taken(void) {
  if (refuses_shard(shard_for(flags_of_shard)) || refuses_worker_flags(worker_for(flags_of_worker))) return false;
  return refuses_shard(shard_for(no_flags)) && refuses_worker_flags(worker_for(no_flags));
}

-- A shard that is told 2 GiB has them. With 1 GiB it is refused: that is the largest blob, and no more.
bool witness_a_shard_has_the_memory_that_it_is_told(void) {
  shard_setup s = shard_for(flags_with_memory);
  if (refuses_shard(s) || !is_so_many_gib(shard_memory(s), 2)) return false;
  return refuses_shard(shard_for(flags_with_little_memory));
}

-- A machine with devices, a property and a name is taken, and has the device that stands for it. Without a device it is
-- refused, and so it is if it runs no action at once, or has a property that is for actions to say.
bool witness_a_machine_of_a_worker_is_taken(void) {
  machine_setup m = machine_for(flags_of_machine);
  if (refuses_machine(m) || !says_it_has(m, devices_of_machine)) return false;
  return refuses_machine(machine_for(flags_of_no_device)) && refuses_machine(machine_for(flags_of_no_jobs))
      && refuses_machine(machine_for(flags_of_action));
}

-- A machine with a name and a location is taken, and one without either.
bool witness_a_node_is_taken(void) {
  return !refuses_node(node_for(flags_of_node)) && !refuses_node(node_for(no_flags));
}

-- A program with the arguments of a shard is a shard that listens at the port that they say, and one with those of a worker is
-- a worker with the devices that they say. Arguments are refused with a flag twice, with a flag that the role does not have,
-- and with a first argument that is no role.
bool witness_a_program_is_what_its_arguments_say(void) {
  if (!is_shard_at_port(program_for(arguments_of_shard), 9001)) return false;
  if (!is_worker_with(program_for(arguments_of_worker), devices_of_worker)) return false;
  return refuses_program(program_for(arguments_with_flag_twice))
      && refuses_program(program_for(arguments_with_flag_of_another)) && refuses_program(program_for(arguments_of_no_role));
}
