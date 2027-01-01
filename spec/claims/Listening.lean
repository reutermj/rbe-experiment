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
whether to run actions, and of its memory. Each property holds for every argument, so for any flags, also ones that no role has.

What text is an address, and which one, is said in `spec.claims.Addresses`: the properties here speak of what
`Shards.readAddress` and `Shards.readNames` read, and those there say what that is.

Not proved, as it is about sockets, threads, files or other programs:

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

`--memory` and `--jobs` are read as numbers by `number_of` in `spec.claims.Platform`, which says there what a number is. What
a machine has and its platform properties are read by `items_of` and `properties_said_with` there, and `spec.claims.Affinity` says
with which properties a worker is refused: the properties here say that a machine is taken just by those, and the ones there say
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

/-! ## The words of the properties -/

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

/-- Whether a flag is there with nothing after it. Whether any flag is there that says what a machine has. -/
def has_no_value (f : program_flags) (name : flag_name) : Bool := f.lookup name == some ""
def names_a_machine (f : program_flags) : Bool :=
  ["--jobs", "--devices", "--platform", "--node", "--address", "--location"].any fun name => (f.lookup name).isSome

/-- Whether the flag for the memory, if it is there, is a number of GiB that are more than the largest blob: a number as
`number_of` in `spec.claims.Platform` reads one. Without the flag that is so. -/
def memory_is_good (f : program_flags) : Bool := match f.lookup MEMORY with
  | none => true
  | some text => (number_of text).any fun gib => gib * 1073741824 > MAX_CAS_BLOB_SIZE_BYTES.toUInt64.toNat

/-- The memory of a role in bytes, or none for flags that are refused. Whether it is at least the largest blob, and whether it
is the GiB that the flag says, if the flag is there: both are so of none. -/
abbrev memory_setup := Option Nat
def fits_the_largest_blob (memory : memory_setup) : Bool := memory.all (· ≥ MAX_CAS_BLOB_SIZE_BYTES.toUInt64.toNat)
def memory_is_as_told (f : program_flags) (memory : memory_setup) : Bool := memory.all fun bytes => match f.lookup MEMORY with
  | none => true
  | some text => number_of text = some (bytes / 1073741824) && bytes % 1073741824 = 0

/-- Whether the memory of a role is so many GiB. -/
def is_so_many_gib (memory : memory_setup) (gib : UInt32) : Bool := memory == some (gib.toNat * 1073741824)

def has_flag (f : program_flags) (name : flag_name) : Bool := (f.lookup name).isSome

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

/-- Whether a character may be in the name of a machine: a letter, a digit, `_`, `-` or `.`. In a word there may be `:` too. -/
def may_be_in_a_name (c : Char) : Bool := c.isAlphanum || c == '_' || c == '-' || c == '.'
def may_be_in_a_word (c : Char) : Bool := may_be_in_a_name c || c == ':'

/-- Whether text is the name of a machine: 1 to 60 characters that may be in one. Whether it is a word: at least one character,
and all may be in one. Whether it is places: words with `/` between them, where nothing between two `/` counts. -/
def is_a_machine_name (t : String) : Bool := !t.toList.isEmpty && t.toList.length ≤ 60 && t.toList.all may_be_in_a_name
def is_a_word (t : String) : Bool := !t.toList.isEmpty && t.toList.all may_be_in_a_word
def is_places (t : String) : Bool := ((t.toList.splitOn '/').filter (!·.isEmpty)).all fun place => place.all may_be_in_a_word

/-- Whether the flags of a machine with a name are good: its name is one, where it is reached, which is its name if no flag says
it, is a word, and where it is, if a flag says it, is places. Without a name: that no flag says where it is reached or is. -/
def node_flags_are_good (f : program_flags) : Bool := match f.lookup NODE with
  | none => (f.lookup ADDRESS).isNone && (f.lookup LOCATION).isNone
  | some name => is_a_machine_name name && is_a_word ((f.lookup ADDRESS).getD name) && is_places ((f.lookup LOCATION).getD "")

/-- Whether the flag for how many actions run at once, if it is there, is a number that is not 0. -/
def jobs_are_good (f : program_flags) : Bool := (f.lookup JOBS).all fun text => (number_of text).any (· ≥ 1)

/-- The arguments of the program, and the names of the flags that a role has. -/
abbrev arguments := List String
abbrev flag_names := List String

/-- The name of an argument: what is before its first `=`, or all of it. Its value: what is after that `=`. -/
def name_in (argument : String) : flag_name := String.ofList (argument.toList.takeWhile (· != '='))
def value_in (argument : String) : String := String.ofList ((argument.toList.dropWhile (· != '=')).drop 1)

/-- Whether each argument has one of some names, and whether no two have the same. The flags that arguments are, the last first. -/
def are_known (names : flag_names) (args : arguments) : Bool := args.all fun argument => names.contains (name_in argument)
def are_there_once (args : arguments) : Bool := (args.map name_in).Nodup
def flags_written (args : arguments) : program_flags := (args.map fun argument => (name_in argument, value_in argument)).reverse

/-- The flags of each role. -/
def SERVER_FLAGS : flag_names :=
  ["--listen", "--memory", "--execute", "--jobs", "--devices", "--platform", "--workers", "--shards", "--log", "--node", "--address",
    "--location"]
def SHARD_FLAGS : flag_names := ["--listen", "--memory"]
def WORKER_FLAGS : flag_names :=
  ["--server", "--directory", "--jobs", "--devices", "--platform", "--memory", "--node", "--address", "--location"]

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
def names_an_address_here (f : program_flags) (name : flag_name) : Bool :=
  ((f.lookup name).bind Shards.readAddress).any fun place => are_of_this_machine [place.1]
def names_addresses_here (f : program_flags) (name : flag_name) : Bool :=
  ((f.lookup name).bind Shards.readNames).any fun places => are_of_this_machine (places.map (·.1))

/-- Whether where a server is to listen for clients, by its flag or else the usual, is read as an address: with `here`, one of
this machine alone. -/
def server_listen_is_good (f : program_flags) (here : Bool) : Bool :=
  (Shards.readAddress ((f.lookup LISTEN).getD USUAL_LISTEN)).any fun place => !here || are_of_this_machine [place.1]

/-- Whether a place to listen has the address and the port that its text is read as. -/
def is_as_written (place : Setup.Place) : Bool := Shards.readAddress place.said = some (place.address, place.port)

def server_for (f : program_flags) : server_setup := Setup.server f
def shard_for (f : program_flags) : shard_setup := Setup.shard f
def worker_for (f : program_flags) : worker_setup := Setup.worker f

def server_flags_are_refused (s : server_setup) : Bool := !s.toBool
def shard_flags_are_refused (s : shard_setup) : Bool := !s.toBool
def worker_flags_are_refused (s : worker_setup) : Bool := !s.toBool

/-- Whether a server runs actions itself, whether workers may connect that run them for it, and whether it answers `Execute`. -/
def runs_actions_itself (s : server_setup) : Bool := s.toOption.any (·.execute.isSome)
def has_workers (s : server_setup) : Bool := s.toOption.any (·.workers.isSome)
def answers_Execute (s : server_setup) : Bool := s.toOption.any (·.runsActions)

/-- Whether a server has the directory for actions that its flag says, if any, and whether where it listens and where its shards
are is the text that its flags say, and has the addresses and ports that the text is read as. All are so of flags that are refused. -/
def server_directory_is_told (f : program_flags) (s : server_setup) : Bool := s.toOption.all fun s => s.execute = f.lookup EXECUTE
def server_places_are_told (f : program_flags) (s : server_setup) : Bool := s.toOption.all fun s =>
  s.clients.said = (f.lookup LISTEN).getD USUAL_LISTEN && s.workers.map (·.said) = f.lookup WORKERS && s.shards.map (·.1) = f.lookup SHARDS
def server_places_are_as_written (s : server_setup) : Bool := s.toOption.all fun s =>
  is_as_written s.clients && s.workers.all is_as_written && s.shards.all fun shards => Shards.readNames shards.1 = some shards.2

/-- The same of a shard, and of a worker with its directory for actions. -/
def shard_is_as_told (f : program_flags) (s : shard_setup) : Bool := s.toOption.all fun s =>
  f.lookup LISTEN = some s.listen.said && is_as_written s.listen
def worker_is_as_told (f : program_flags) (s : worker_setup) : Bool := s.toOption.all fun s =>
  (f.lookup SERVER).bind Shards.readAddress = some (s.address, s.port) && f.lookup DIRECTORY = some s.directory

def server_memory (s : server_setup) : memory_setup := s.toOption.map (·.memory)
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

/-- The machine of a worker and its name for actions on several, or that the flags are refused. -/
abbrev machine_setup := Except String Setup.Machine
abbrev node_setup := Except String (Option Setup.Node)
def machine_for (f : program_flags) : machine_setup := Setup.machine f
def node_for (f : program_flags) : node_setup := Setup.nodeOf f
def machine_flags_are_refused (m : machine_setup) : Bool := !m.toBool
def node_flags_are_refused (n : node_setup) : Bool := !n.toBool

/-- What a machine says with `--platform`, which is nothing without the flag. Whether that is read as properties with which a
worker is not refused. -/
def platform_said (f : program_flags) : text := (f.lookup PLATFORM).getD ""
def platform_is_good (f : program_flags) : Bool := match properties_said_with (platform_said f) with
  | .ok properties => !worker_is_refused properties
  | .error _ => false

/-- What a machine says it has: the text of `--devices`, or else as many `cpu` as `--jobs` says, which is 8 without that flag.
Then that with the device that stands for the machine, if it has a name: one more, of the kind of its name. -/
def devices_said (f : program_flags) : text :=
  (f.lookup DEVICES).getD (toString (((f.lookup JOBS).bind number_of).getD USUAL_JOBS) ++ " cpu")
def devices_with_the_machine (f : program_flags) : text := match f.lookup NODE with
  | none => devices_said f
  | some name => devices_said f ++ ", 1 " ++ kind_of_machine name

/-- Whether a text is read as items, and whether it is read as items with a device among them. -/
def is_read_as_items (said : text) : Bool := !is_no_items (items_of said)
def is_read_with_a_device (said : text) : Bool := match items_of said with
  | .ok items => has_a_device items
  | .error _ => false

/-- Whether a machine has the key of the properties that its `--platform` is read as, and has what its flags say it has, with
the device that stands for it. So of flags that are refused. Whether a machine says that it has this. -/
def machine_is_as_told (f : program_flags) (m : machine_setup) : Bool := m.toOption.all fun m =>
  (properties_said_with (platform_said f)).toOption.any (fun properties => m.key = key_of properties)
    && m.devices = devices_with_the_machine f
def says_it_has (m : machine_setup) (devices : text) : Bool := m.toOption.any (·.devices = devices)

/-- Whether a machine with a name is as the flags say: it has the name, is reached where a flag says or else at its name, and is
where a flag says or else nowhere. And whether there is none without the flag. So of flags that are refused. -/
def node_is_as_told (f : program_flags) (n : node_setup) : Bool := n.toOption.all fun node => match f.lookup NODE with
  | none => node.isNone
  | some name => node.any fun node =>
    node.name = name && node.address = (f.lookup ADDRESS).getD name && node.location = (f.lookup LOCATION).getD ""

/-- Whether a machine has the name, if any, that the flags about it give. So of flags that are refused. -/
def has_the_node_of (m : machine_setup) (n : node_setup) : Bool := m.toOption.all fun m => n.toOption == some m.node

/-- The flags that arguments are read as, for a role, or that they are refused. -/
abbrev flags_setup := Except String program_flags
def flags_for (names : flag_names) (args : arguments) : flags_setup := Setup.parseArguments names args
def are_the_flags (r : flags_setup) (said : Option program_flags) : Bool := r.toOption == said

/-- What the program is to be, or that its arguments are refused. What the arguments say that it is: the first says the role,
and the others are the flags of that role, of which each part is made. Nothing if any part is refused. -/
abbrev program_setup := Except String Setup.Role
def program_for (args : arguments) : program_setup := Setup.read args
def program_said (args : arguments) : Option Setup.Role := match args with
  | "server" :: rest => (flags_said SERVER_FLAGS rest).bind fun f =>
    (Setup.server f).toOption.bind fun server => (Setup.machine f).toOption.map fun machine => .server server machine (log_said f)
  | "shard" :: rest => (flags_said SHARD_FLAGS rest).bind fun f => (Setup.shard f).toOption.map .shard
  | "worker" :: rest => (flags_said WORKER_FLAGS rest).bind fun f =>
    (Setup.worker f).toOption.bind fun worker => (Setup.machine f).toOption.map fun machine => .worker worker machine
  | _ => none
def is_the_program (r : program_setup) (said : Option Setup.Role) : Bool := r.toOption == said

/-- Whether the arguments of a program are refused, whether it is a shard that listens at a port, and whether it is a worker
whose machine says that it has this. -/
def program_is_refused (r : program_setup) : Bool := !r.toBool
def is_a_shard_at_port (r : program_setup) (port : UInt16) : Bool := match r with
  | .ok (.shard shard) => shard.listen.port == port
  | _ => false
def is_a_worker_with (r : program_setup) (devices : text) : Bool := match r with
  | .ok (.worker _ machine) => machine.devices == devices
  | _ => false

/-- Flags for the examples: none, those of a server that runs actions at a place of this machine and at one of all machines, of
a shard, of a worker, and of a shard with 2 GiB and with 1 GiB. -/
def no_flags : program_flags := []
def flags_to_run_here : program_flags := [("--execute", "d"), ("--listen", "127.0.0.1:1")]
def flags_to_run_elsewhere : program_flags := [("--execute", "d"), ("--listen", "0.0.0.0:1")]
def flags_of_a_shard : program_flags := [("--listen", "127.0.0.1:9001")]
def flags_of_a_worker : program_flags := [("--server", "127.0.0.1:8981"), ("--directory", "d")]
def flags_with_memory : program_flags := [("--listen", "127.0.0.1:9001"), ("--memory", "2")]
def flags_with_little_memory : program_flags := [("--listen", "127.0.0.1:9001"), ("--memory", "1")]
def flags_of_a_node : program_flags := [("--node", "a"), ("--location", "hall/row2")]

/-- The flags of a machine with devices, a property and a name, and what it has then. Flags of one without a device, of one
that runs no action at once, and of one with a property that is for actions to say. -/
def flags_of_a_machine : program_flags := [("--devices", "8 cpu, 2 gpu"), ("--platform", "pool=gpus"), ("--node", "a")]
def devices_of_the_machine : text := "8 cpu, 2 gpu, 1 a.node"
def flags_of_no_device : program_flags := [("--devices", "0 cpu")]
def flags_of_no_jobs : program_flags := [("--jobs", "0")]
def flags_of_an_action : program_flags := [("--platform", "devices=2 gpu")]

/-- The arguments of a shard and of a worker, and what that worker has. Arguments with a flag twice, with a flag that a shard
does not have, and with a first argument that is no role. -/
def arguments_of_a_shard : arguments := ["shard", "--listen=127.0.0.1:9001"]
def arguments_of_a_worker : arguments := ["worker", "--server=127.0.0.1:8981", "--directory=d", "--devices=2 cpu"]
def devices_of_the_worker : text := "2 cpu"
def arguments_with_a_flag_twice : arguments := ["shard", "--listen=127.0.0.1:9001", "--listen=127.0.0.1:9002"]
def arguments_with_a_flag_of_another : arguments := ["shard", "--listen=127.0.0.1:9001", "--directory=d"]
def arguments_of_no_role : arguments := ["cache", "--listen=127.0.0.1:9001"]

/-! ## A server -/

-- A server is taken just if its flags make sense, its places are good and its memory is. They make sense if it is not told both
-- to run actions itself and to have workers, has a directory if it runs them itself, and is told of a machine only then. Its
-- places are good if where it listens is an address, of this machine if it runs actions, and where workers connect and where
-- its shards are, if it has any, are addresses of this machine.
bool prop_a_server_is_taken_just_if_its_flags_are_good(program_flags f) {
  bool itself = has_flag(f, EXECUTE);
  bool sense = !(itself && has_flag(f, WORKERS)) && !has_no_value(f, EXECUTE) && (itself || !names_a_machine(f));
  bool places = server_listen_is_good(f, itself || has_flag(f, WORKERS))
      && (!has_flag(f, WORKERS) || names_an_address_here(f, WORKERS)) && (!has_flag(f, SHARDS) || names_addresses_here(f, SHARDS));
  return server_flags_are_refused(server_for(f)) == !(sense && places && memory_is_good(f));
}

-- One that is taken has the directory that it is told, and listens and has its shards where it is told: at the addresses and
-- ports that the texts of its flags are read as, and for clients at the usual place if no flag says one.
bool prop_a_server_is_as_its_flags_say(program_flags f) {
  server_setup s = server_for(f);
  return server_directory_is_told(f, s) && server_places_are_told(f, s) && server_places_are_as_written(s);
}

-- A server answers `Execute` just if it runs actions, itself or on workers: so just if it is told to, as it has a
-- directory for actions and a place for workers just if its flags say one.
bool prop_a_server_answers_Execute_just_if_it_runs_actions(program_flags f) {
  server_setup s = server_for(f);
  return answers_Execute(s) == (runs_actions_itself(s) || has_workers(s));
}

-- A server that runs actions, itself or on workers, listens at addresses of this machine alone, for clients and for workers.
bool prop_who_runs_actions_listens_on_this_machine_alone(program_flags f) {
  server_setup s = server_for(f);
  if (!runs_actions_itself(s) && !has_workers(s)) return true;
  return are_of_this_machine(server_listens_at(s));
}

-- The shards of a server are on this machine, whether it runs actions or not.
bool prop_a_server_has_its_shards_on_this_machine(program_flags f) {
  return are_of_this_machine(shards_are_at(server_for(f)));
}

/-! ## A shard and a worker -/

-- A shard is taken just if it is told where to listen, at an address of this machine, and its memory is good. It listens
-- where it is told then.
bool prop_a_shard_is_taken_just_if_its_flags_are_good(program_flags f) {
  bool good = names_an_address_here(f, LISTEN) && memory_is_good(f);
  return shard_flags_are_refused(shard_for(f)) == !good && shard_is_as_told(f, shard_for(f));
}

-- A shard listens at an address of this machine alone.
bool prop_a_shard_listens_on_this_machine_alone(program_flags f) {
  return are_of_this_machine(shard_listens_at(shard_for(f)));
}

-- A worker is taken just if it is told where its server is, at an address of this machine, and a directory, and its memory
-- is good. It has that server and that directory then.
bool prop_a_worker_is_taken_just_if_its_flags_are_good(program_flags f) {
  bool good = names_an_address_here(f, SERVER) && has_flag(f, DIRECTORY) && !has_no_value(f, DIRECTORY) && memory_is_good(f);
  return worker_flags_are_refused(worker_for(f)) == !good && worker_is_as_told(f, worker_for(f));
}

-- A worker connects to a server on this machine alone.
bool prop_a_worker_has_its_server_on_this_machine(program_flags f) {
  return are_of_this_machine(worker_connects_to(worker_for(f)));
}

/-! ## Memory -/

-- Whoever is taken has memory for the largest blob that a client may send, and as many GiB as its flag says, if it has the flag.
bool prop_the_memory_fits_the_largest_blob_and_is_as_told(program_flags f) {
  memory_setup server = server_memory(server_for(f));
  memory_setup shard = shard_memory(shard_for(f));
  memory_setup worker = worker_memory(worker_for(f));
  if (!fits_the_largest_blob(server) || !fits_the_largest_blob(shard) || !fits_the_largest_blob(worker)) return false;
  return memory_is_as_told(f, server) && memory_is_as_told(f, shard) && memory_is_as_told(f, worker);
}

/-! ## The machine of a worker -/

-- The flags of a machine's name are taken just if they are good: a name, where it is reached and where it is, or none of
-- the three. The machine has a name just if a flag says one, and is reached and is where the flags say.
bool prop_a_node_is_taken_just_if_its_flags_are_good(program_flags f) {
  return node_flags_are_refused(node_for(f)) == !node_flags_are_good(f) && node_is_as_told(f, node_for(f));
}

-- A machine is taken just if its flags are good and what they say is read. The flags are good if it is not told both how many
-- actions to run at once and which devices it has, the number of actions is one, and the flags of its name are good. What they
-- say is read if `--platform` is properties that a worker may have, what it has is items with a device among them, and, with
-- the device that stands for a machine with a name, is items still.
bool prop_a_machine_is_taken_just_if_what_it_says_is_read(program_flags f) {
  bool flags = !(has_flag(f, JOBS) && has_flag(f, DEVICES)) && jobs_are_good(f) && node_flags_are_good(f);
  bool read = platform_is_good(f) && is_read_with_a_device(devices_said(f)) && is_read_as_items(devices_with_the_machine(f));
  return machine_flags_are_refused(machine_for(f)) == !(flags && read);
}

-- One that is taken has the key of its properties, what it says it has with the device that stands for it, and its name, if any.
bool prop_a_machine_is_as_its_flags_say(program_flags f) {
  machine_setup m = machine_for(f);
  return machine_is_as_told(f, m) && has_the_node_of(m, node_for(f));
}

/-! ## The arguments -/

-- Arguments are taken as flags just if each has a name that is known and no two have the same. They are then the flags that
-- are written: for each argument its name with its value.
bool prop_arguments_are_the_flags_that_are_written(flag_names names, arguments args) {
  return are_the_flags(flags_for(names, args), flags_said(names, args));
}

-- The program is what its first argument says, a server, a shard or a worker, with what the other arguments make as flags of
-- that role: a server with its machine and its log, a shard, or a worker with its machine. It is refused if the first
-- argument is none of the three, if the others are no flags of the role, or if what they make is refused.
bool prop_the_program_is_what_its_arguments_say(arguments args) {
  return is_the_program(program_for(args), program_said(args));
}

/-! ## Examples -/

-- With no flags, a server is taken: it is a cache alone, and listens on this machine.
bool witness_a_server_without_flags_is_a_cache(void) {
  server_setup s = server_for(no_flags);
  return !server_flags_are_refused(s) && !answers_Execute(s) && are_of_this_machine(server_listens_at(s));
}

-- A server that is to run actions is taken at a place of this machine, and answers `Execute`. At a place of all machines
-- it is refused.
bool witness_a_server_runs_actions_on_this_machine_alone(void) {
  server_setup s = server_for(flags_to_run_here);
  if (server_flags_are_refused(s) || !answers_Execute(s) || !runs_actions_itself(s)) return false;
  return server_flags_are_refused(server_for(flags_to_run_elsewhere));
}

-- A shard and a worker are taken with places of this machine, and refused without flags.
bool witness_a_shard_and_a_worker_are_taken(void) {
  if (shard_flags_are_refused(shard_for(flags_of_a_shard)) || worker_flags_are_refused(worker_for(flags_of_a_worker))) return false;
  return shard_flags_are_refused(shard_for(no_flags)) && worker_flags_are_refused(worker_for(no_flags));
}

-- A shard that is told 2 GiB has them. With 1 GiB it is refused: that is the largest blob, and no more.
bool witness_a_shard_has_the_memory_that_it_is_told(void) {
  shard_setup s = shard_for(flags_with_memory);
  if (shard_flags_are_refused(s) || !is_so_many_gib(shard_memory(s), 2)) return false;
  return shard_flags_are_refused(shard_for(flags_with_little_memory));
}

-- A machine with devices, a property and a name is taken, and has the device that stands for it. Without a device it is
-- refused, and so it is if it runs no action at once, or has a property that is for actions to say.
bool witness_a_machine_of_a_worker_is_taken(void) {
  machine_setup m = machine_for(flags_of_a_machine);
  if (machine_flags_are_refused(m) || !says_it_has(m, devices_of_the_machine)) return false;
  return machine_flags_are_refused(machine_for(flags_of_no_device)) && machine_flags_are_refused(machine_for(flags_of_no_jobs))
      && machine_flags_are_refused(machine_for(flags_of_an_action));
}

-- A machine with a name and a location is taken, and one without either.
bool witness_a_node_is_taken(void) {
  return !node_flags_are_refused(node_for(flags_of_a_node)) && !node_flags_are_refused(node_for(no_flags));
}

-- A program with the arguments of a shard is a shard that listens at the port that they say, and one with those of a worker is
-- a worker with the devices that they say. Arguments are refused with a flag twice, with a flag that the role does not have,
-- and with a first argument that is no role.
bool witness_a_program_is_what_its_arguments_say(void) {
  if (!is_a_shard_at_port(program_for(arguments_of_a_shard), 9001)) return false;
  if (!is_a_worker_with(program_for(arguments_of_a_worker), devices_of_the_worker)) return false;
  return program_is_refused(program_for(arguments_with_a_flag_twice))
      && program_is_refused(program_for(arguments_with_a_flag_of_another)) && program_is_refused(program_for(arguments_of_no_role));
}
