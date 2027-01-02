# rbe-experiment

A remote build execution backend for Bazel, written spec first in Lean. People review the specs,
which are C ([cstyle-lean](https://github.com/reutermj/cstyle-lean)); Lean checks the proofs.

## Scope

Only the calls Bazel makes, the way it makes them; Bazel's source decides. Anything else answers
`UNIMPLEMENTED`, or is not modelled. The first goal is a remote cache Bazel can use:
`FindMissingBlobs`, `ByteStream`'s `Read` and `Write`, the action cache and `GetCapabilities`. The second
is `Execute`, on workers of one machine: see `spec/requirements/Execution.lean`. Bazel
never calls `BatchReadBlobs` or `BatchUpdateBlobs`.

Calls, messages and fields have REAPI's names, and so do the properties about them.

## Layout

- `spec/external/reapi/`: what the Remote Execution API requires, as properties about any server. What that is, is a C header: the files
  `Server.lean` in `Cas/`, `ActionCache/`, `Execution/` and `Capabilities/`. STYLE.md says how one is written.
- `spec/external/bazel/`: what Bazel requires beyond REAPI, as properties that cite its source. They hold for
  every version of Bazel we support, now 9 and 10: the table in `Capabilities.lean` says at which
  releases the source was read. The `onboard-bazel-version` skill adds one.
- `spec/requirements/`: what we require of the server ourselves, as properties: what REAPI only says it SHOULD do, our
  picks where it leaves them to us, what we do not support, what is evicted, and which calls count as uses.
- `spec/external/grpc/`: gRPC's status codes and their numbers.
- `spec/external/protobuf/`: what protobuf's encoding guide requires of whatever reads or writes the wire format, as properties.
  `Coder.lean` has the header.
- `spec/model/wire/`: our functions that decode and encode messages.
- `spec/model/service/`: the executable model of what clients see, one logical server.
- `spec/model/storage/`: what one server keeps in memory, by name and size, and what it evicts. Clients cannot
  see it, and `spec/model/service/` lets a server evict anything. `Server.lean` has both: the calls, on a store
  with a limit.
- `spec/model/cluster/`: the same calls over several hosts, proved to look like the one server and to follow the same rules: the CAS in
  shards, as with `--shards`, and `Execute` on workers.
- `spec/external/fips/Sha256/Spec.lean`: SHA-256, copied from
  [cslib-frontier](https://github.com/cslib-community/cslib-frontier) so that nothing else has to load
  Mathlib, which cslib-frontier uses. `Sha256/Standard.lean` proves the copy equal to the original, and
  only `tests/checks/` imports it. `spec/external/fips/Sha256.lean` converts to and from the C types.
- `impl/proofs/`: proofs, and nothing else. The proofs about `spec/a/B.lean` are in `impl/proofs/spec/a/B.lean`, and
  those about `impl/B.lean` in `impl/proofs/B.lean`. No other file holds one, except that some theorems of
  `spec/claims/Claims.lean` have a few lines of proof below them, `impl/Schedule.lean` has two about lengths that a
  function there needs to end, and `spec/external/fips/Sha256/Standard.lean` has those that the copy of SHA-256 is the original.
- `spec/claims/`: `Claims.lean`, the properties in C that replace its sections, but for the assembly (`Group.lean`, `Combine.lean`,
  `Waiting.lean`, `Machines.lean`, `Schedule.lean`, `Lost.lean`, `Refused.lean`, `Statuses.lean`, `Affinity.lean`, `Metadata.lean`,
  `Platform.lean`, `Listening.lean`, `Addresses.lean`, `Hex.lean`, `Progress.lean`, `Room.lean`, `Fetched.lean`, `Inputs.lean`,
  `Outputs.lean`, `Shared.lean`, `Devices.lean`, `ActionCache.lean`, `Plain.lean`, `Shards.lean`, `Storage.lean`, `WhyNoWorker.lean`,
  `Queued.lean`, `Actions.lean`, `Lines.lean`, `Admitted.lean`, `Hashing.lean`, `Requested.lean`), and beside them the definitions that only
  these statements need (`ActionCache/Model.lean`, the `History.lean` of `Schedule`, `Pool`, `Nodes` and `Shared`, `Storage/Threads.lean`,
  which says what threads can do to the storage, and `Assembly/Steps.lean`, which says what one step of the assembly may write), and the
  small functions that decide something and are read like a model (`Pool/Group.lean`, `Combine/Rules.lean`, `Metadata/Rules.lean`,
  `Statuses/Rules.lean`, `Platform/Layout.lean`, `Progress/Rules.lean`, `Room/Rules.lean`, `Inputs/Rules.lean`, `Outputs/Rules.lean`,
  `Shared/Rules.lean`). The server in `impl/` imports these.
- `spec/tested/`: statements that are not proved, but checked by tests that run the server at random.
- `spec/assumptions/`: what the proofs take for granted. `LeanObject.lean` says where compiled Lean has the parts of a `ByteArray`.
- `spec/COVERAGE.md`: every file of the server, and whether it is proved, proved in part, tested or neither yet.
- Whatever people review is in `spec/`. Nothing in `impl/` needs a review of what it says, only that it has claims or
  tests.
- `tests/checks/Checks.lean`: runs `#check_api`.
- `impl/asm/`: assembly, written and proved in Lean. `Sha256.lean` is the program, in the instructions of
  [Kraken](https://github.com/AeneasVerif/kraken), a model of x86-64 processors that is tested against Intel's emulator. Lean calls it
  with its own objects, with no C between them: it updates a state that nobody else has in place, and jumps to the compiled Lean
  function `blocksPlain` with every other call, and on the way writes nothing but that state. `impl/proofs/asm/Sha256.lean` proves both
  of every call (`assembly_computes_blocks` and `assembly_hands_on_the_rest` in `Claims.lean`). The build prints the program to a `.S`
  file, with Kraken's printer.
  - Trusted: that Kraken describes and prints each instruction as Intel's manual does; that the assembler and the linker make the bytes
    of it, with its constants after its code; and that compiled Lean calls it by the calling convention of x86-64 Unix, with objects as
    `spec/assumptions/LeanObject.lean` has them. `//impl:sha256_test` runs all of it, which is no proof.
  - Checked by the build: that `lean.h` has the numbers of `LeanObject.lean` (`PrintLayout.lean` prints static assertions of them), and
    that `blocksPlain` takes and owns the same arguments as what Lean calls (`tests/checks/Signatures.lean`).
  - Whether the processor has the instructions is read from `/proc/cpuinfo` when the program starts (`Sha256/Call.lean`). The proofs
    take nothing from it, as a wrong answer ends the program and gives no wrong hash.
  - Where there is no x86-64 Linux, `Sha256/Elsewhere.lean` has the symbol of the assembly, and is `blocksPlain`.
  - What the server links imports nothing of Kraken: only the program, what prints it and the proofs do, and `Sha256/Call.lean` names
    the assembly by its symbol.
- `impl/`: the server, plain Lean. `spec/claims/` states what is proved of it, for people to review. The proofs named
  here are below `impl/proofs/`.
  - Proved: `Store.lean`, the store and joining uploads, gives the model's answers, in parts too
    (`Store.lean` there), and `Sha256.lean` computes the spec's hash (`Sha256.lean`). A table of the storage has each key as one
    object, `Entries.Key`, which is the model's key and no other: the two are proved to turn into each other without loss, and to
    be equal and hashed alike (`Store.lean`), and the proofs about the storage are about the model's keys throughout.
  - `Storage.lean`, the limit on memory and eviction: `spec/claims/Storage.lean` says what is proved of it. What is stored never
    exceeds the limit, for any number of threads and any interleaving (`Storage.lean`), and for calls one after another it
    holds what `spec/model/storage/`'s index does, so what `spec/requirements/Eviction.lean` says holds
    (`Storage/Model.lean`), and eviction leaves half the limit but for one entry (`Storage/Groups.lean`).
    Not proved: which entries go when calls overlap, and that an upload never fails then because others
    keep taking the room it made. A test with eight threads sees none fail.
  - `ActionCache.lean`, what the action cache answers with what its storage has, is the model's
    (`spec/claims/ActionCache.lean`), if a `Tree` refers to what we decode, which the model leaves open.
    Not proved: that `spec/requirements/Uses.lean` holds here. `Claims.lean` says how the uses differ.
  - `Hex.lean`, which decodes a hash's digits eight at a time, for `hashAt` in `Messages.lean`: `spec/claims/Hex.lean` says what
    is proved of that: a hash is read if there are 64 digits, and not otherwise, and it has the bytes that they stand for.
  - `Placement.lean`, which devices of a worker an action gets: `spec/claims/Devices.lean` says what is proved of it: they do for the
    action, by `spec/requirements/Placement.lean`, and it finds some if there are any. Of the proofs, `Placement.lean` is about the search,
    and `Placement/Model.lean` ties it to the spec.
  - `Schedule.lean`, which action runs next: `spec/claims/Schedule.lean` says what is proved of it, over any history of
    `spec/claims/Schedule/History.lean`.
  - `Pool/Steps.lean`, what happens to actions and workers: `spec/claims/Queued.lean`, `Actions.lean`, `Lines.lean` and `Admitted.lean` say
    what is proved of it, over any steps of `spec/claims/Pool/History.lean`, so for any interleaving of threads, as each step is taken
    with a lock held. `Pool.lean` takes the steps, with a lock for each platform, and does what they say is to be done before it lets go.
    That layer is only tested: decide nothing in it.
  - `Nodes.lean`, which machines an action has that runs on several, and whether it may wait for them: `spec/claims/Machines.lean` and
    `spec/claims/Waiting.lean` say what is proved of it, over any events of `spec/claims/Nodes/History.lean`. When such an
    action begins, is stopped and is answered is decided in `spec/claims/Pool/Group.lean`, and what it ended with in
    `spec/claims/Combine/Rules.lean`: `spec/claims/Group.lean` and `spec/claims/Combine.lean` say what is proved of those.
    `Combine.lean` puts the outputs of the machines together, which is tested only.
  - `Platform.lean`, which reads what workers have and actions ask for, and has the numbers for their names.
    `spec/claims/Platform.lean` says what is proved of it: what a text means, when an action is accepted and which workers it is
    for, that the numbers stand for what was said, that the devices have their names in the order of the numbers, and that asking
    for a whole machine asks for all of its devices. And
    that the numbers stand for the same names, whatever names come and go (`Platform.lean`). What reads a text does not
    call itself without an end: keep it so, as Lean proves nothing of a `partial` function.
  - `Plain.lean`, which makes text fit to print that a client or a worker wrote in part: a line of the log (`Reply.logged`), and
    what a server and a worker say of each other. It is cut to a length, and has a space for each control character.
    `spec/claims/Plain.lean` says what is proved of it.
  - `Affinity.lean`, which reads the key of an action that shares a setup with others, and how it wants that used: from Bazel's
    `persistentWorkerKey`, or from the tools that a test names in `RBE_AFFINITY`, which it looks up among the inputs.
    `spec/claims/Affinity.lean` says what is proved of it. `impl/Execution.lean` asks it when an action is to run, and `impl/Pool.lean`
    hands what it says to the line that takes the action, and with `Platform.Wanted` to the queue. `Affinity/Key.lean` has the key
    and the two ways to use it, apart, so that `Schedule.lean` knows a key without knowing how one is read. The queue sends an
    action to where one of its key last started, if it can start there (`Schedule.choose`): `spec/claims/Schedule.lean` says what
    is proved of that, and `impl/proofs/Schedule/Keys.lean` proves it. A worker runs actions that say `exclusive` with one key at a
    time (`Worker.closed`, `Line.takers`), and between keys the oldest goes first: the section "Actions that say `exclusive`" there.
  - `Requested.lean`, how `Execute` reads an action, and a worker its command: `spec/claims/Requested.lean` says what is proved of it: that
    one that is too large is refused before it is read, and any other is read, or named as missing.
  - `Inputs.lean`, which inputs an action has: `spec/claims/Inputs.lean` says what is proved of it: that it ends as the model does, if
    a `Directory` says what we decode, which the model leaves open; that all inputs are found, each after the directory that it is in,
    and within limits; that no directory that is too large is read; and that what is named as missing is, and all of it.
  - `Outputs.lean`, what is stored of an action's outputs: `spec/claims/Outputs.lean` says what is proved of it: that the messages show
    what there was, that all they refer to is stored, and that outputs are refused only for a reason, on a disk that does not change
    meanwhile.
  - Tested only: HTTP/2 (`Http2.lean`, `Hpack.lean`), gRPC (`Grpc.lean`), the messages (`Messages.lean`,
    whose fast paths a test compares with its general decoder), and how `Cache.lean` puts all of it
    together.
  - Tested only, too: running actions (`Execution.lean`, `ExecutionMessages.lean`). `Executor.execute` takes
    the steps of the model's `Execute` in the same order, `Worker.perform` some of them: change both
    together. A result says which worker ran it and when: the clocks are read there, and
    `spec/claims/Metadata/Rules.lean` makes the times and the name of that, which is proved.
    Before the answer a client is told how far its action is: `spec/claims/Progress/Rules.lean` decides what and when, which
    is proved (`spec/claims/Progress.lean`), `Pool.lean` says what the queue said, and `Grpc.lean` sends it (`Early`).
    With what status a run is given up where REAPI names none, such as for a program that does not start, is asked of
    `spec/claims/Statuses/Rules.lean`, by what the operating system said: `spec/claims/Statuses.lean` says what is proved of that.
    `Workers.lean` has other processes run them, over a protocol of our own that it describes.
    Change `version` in it with the protocol. It runs whatever it is
    sent, without a sandbox, so it is allowed at an address of this machine alone. Keep that until there
    is a sandbox and authentication.
  - `Setup.lean`, what the arguments of the program say: whether it is a server, a shard or a worker, where each listens and
    connects, whether a server runs actions, its memory, how long it waits for workers, and which flags of a worker's machine go together.
    `spec/claims/Listening.lean` says what is proved of it: which arguments are taken, that each role is as its flags say, that
    whoever runs actions, and every shard, is at addresses of this machine alone, that the memory fits the largest blob, and
    that a machine is taken if its flags go together and `Platform.lean` reads its `--devices` and `--platform`, with a device among
    them, and not otherwise.
    `Main.lean` opens the sockets and files that it says, and decides none of that itself.
  - `Shards.lean`, the storage on several hosts, and `ShardServer.lean`, the other end, which has the same
    storage as a server alone. They speak a protocol of our own, in the frames of `Frames.lean`: change
    `version` in `Shards.lean` with it. Proved: that asking each shard for its part and putting the answers
    together is asking one store (`spec/claims/Shards.lean`), also for more blobs than are asked about at once
    (`spec/claims/ActionCache.lean`), what text is read as an address and a port (`spec/claims/Addresses.lean`), and how much is taken
    from a shard (`spec/claims/Fetched.lean`). The rest is tested only. A shard believes who sends
    it a result, so it keeps to this machine too. The server has nothing in memory that a shard may evict:
    it asks for all blobs of a cached result before it gives that out. What it reads for clients
    has its room (`Room.lean`), and how many calls wait for shards has a limit too.
  - `Room.lean`, the memory for calls in progress, which all connections share: `spec/claims/Room/Rules.lean` decides who has room and
    who waits, how much a client may send, when a call ends whose client does nothing, and what of a blob is sent next, and
    `spec/claims/Room.lean` says what is proved of that.
    `Grpc.lean` has a call ask once, for all that it needs, before its client may send more than 64 KiB, and gives its room back however
    the call ends. Keep to these: whoever has room never asks for more, or two calls wait for each other; and whatever a client can make
    large, in a request or an answer, has room before it is there, or is read step by step (`Reply.rest`).
  - `Shared.lean` keeps input files for the next actions, which get links to them. So an action that changes
    one can harm others that have it at that time, until there is a sandbox. `spec/claims/Shared.lean` says what is proved of it, over
    any changes of `spec/claims/Shared/History.lean`: that what is kept stays within its limits, that all else is said
    to be removed, and that an action gets the file that it asked for; and when it is too much for the disk. The rest is tested only.
  - Trusted: `files.c`, which does what the comments in `Files.lean` say.
  - `GetCapabilities` encodes what the model's returns, so there is one place to change it.
  - Trusted: `Cache.lean`'s instance of `Storage.Steps`, that each step runs under its lock as
    `Storage.lean` says. Keep it to that. And what an entry takes besides its data (`overhead`), for which the server counts 256 bytes
    whatever its size. `//impl:overhead_test` measures it, with pages of 4096 bytes, and `bazel run -c opt //impl:overhead_test` prints
    it: 180 to 195 bytes for entries of 100 bytes, 193 to 213 for 1000, and more than is counted for larger ones, as the allocator
    has blocks of some sizes only: 657 to 698 for 2100, 732 to 773 for 2025, which is just above a block, and 2.8 KB for 100,000.
    Where the system gives large pages, all of a large block counts: 17 KB for 100,000, measured on a quiet machine, and not by the
    test. The test fails if an entry of 100 bytes takes 16 more, or less, and if what it says of the 256 is no longer so. `pages.c`,
    which only this test links, asks the system for small pages.
  - Trusted: `socket.c`, which does what the comments in `Socket.lean` say. Each connection has a
    thread, which waits in its calls: Lean's own sockets pass every byte through one thread for all.
  - A connection's thread moves bytes. Work of more than about 10 µs goes to other threads, with
    `Grpc.answering` or a `Task`, and `Waker` tells the connection's thread that a reply is there.
  - Sockets are used in `Main.lean`, which has the connections of clients, in `Workers.lean`, `Shards.lean` and
    `ShardServer.lean`, which accept and connect for workers and shards, and in `Frames.lean`, which reads and writes their
    messages. What answers a client's call (`Http2.lean`, `Grpc.lean`, `Cache.lean`) does no network I/O itself, but for what it
    asks of shards through `Shards.lean`. Keep it so: the rest can be specified then.
- `rules/`: Starlark for workspaces that build on the server. `affinity.bzl` has the test rules that name a test's tools.
- `tests/e2e/`: tests that run Bazel against the server, each of them with every major version we support.

## Implementation

- Write the server in Lean, networking and decoding included, and prove that it meets the spec.
- Try 64-bit arithmetic on eight bytes at once before assembly, as in `Hex.lean`: it is about as fast
  for short inputs, works on every processor, and adds nothing to trust.
- Move a part to assembly only once it is both hot, by measurement, and stable, such as SHA-256.
  Prove it equal to the Lean version, or to the spec, so that nothing that calls it changes.
- Before you make a part as fast or as small as it can be, design it with the `design-for-speed` skill: the least possible time and memory
  first, then the layout, then the code.
- Give every buffer a limit, and prove that no client can make the server exceed it.
- Call C only for what Lean cannot do, such as a system call its library lacks. Keep such a function
  tiny, and state what the proofs assume of it. Prefer proposing the missing piece to Lean.
- Measure before making something faster.
- Lean never updates in place what several threads can reach, such as a value in a `Mutex`: every
  change copies the array or table it is in. Keep shared tables small, as `Cache.lean`'s parts are.
- Take what all threads share as a borrowed argument (`@&`), and do not put it into objects made for each
  call: counting references to one object from eight threads halved the rate of `FindMissingBlobs`.
- Measure with small blobs, many of them and several connections too, not only with one large blob.

## Specs and proofs

[STYLE.md](STYLE.md) says where a requirement goes, how much to require, and how properties, models and
proofs are written. Read it before adding or changing any. Two rules from it that must not be missed:

- Changing a property, or a model or helper a property uses, needs a review with the
  `review-properties` skill before the change is done.
- Never weaken a property to get a proof through. If one turns out to be false, stop and say so.

## Before a push

- No change goes to `main` without a review by an agent that did not write it: the `review-change` skill, for every change,
  whatever it touches, and `review-properties` as well where it has properties, models or claims. A change that touches no claim
  is the one that most needs it: what is missing from it is the claim.
- What a change decides is a function without threads, clock, files or sockets, with properties in `spec/claims/`. Code that takes
  a lock, waits or reads the clock hands what it has to such a function and does what that says (`impl/Driver.lean`).
- A new file of the server goes into `spec/COVERAGE.md`, or the build fails: proved, with its claims, in part, with its claims and
  its test, or tested or unproved, with its test.
- What a change leaves unproved is said at the top of the file of claims that it belongs to, under "Not proved", with the reason.
  The reason has to be that it cannot be proved here: threads, locks, the clock, sockets, files, processes, other programs. That it
  was less work is no reason. The review looks at each such line and says which it is (`review-change`, step 3), and one that a
  change adds for less work holds the change, unless the owner leaves it in.

## Building

- `./bazel test //...` checks everything; it has to pass before a commit.
- `./bazel run //:gazelle` after adding, moving or deleting a file, or changing imports. It does not move targets that were written by
  hand, such as a `lean_test`: move those yourself.
- `lake build tests.checks.Checks impl.Main` checks all proofs, and is faster while you work. It sees neither BUILD files nor tests, so
  it does not replace `./bazel test //...`. In a new checkout, first download Mathlib's modules, as below.
- Import `CStyle`, and none of the modules inside it, such as `CStyle.Property`: Lake finds those, and Bazel does not.
- Lake is for editors, and for pinning Lean packages: Bazel reads them from `lake-manifest.json`.
  `lakefile.toml` and `MODULE.bazel` pin the same cstyle-lean commit.
- After changing a package's version, run `lake update` and `./bazel run @lake_lock//:lock`. Lean,
  rules_lean, cstyle-lean, cslib-frontier and Kraken have to agree on the Lean version. For cstyle-lean, these change together:
  `lakefile.toml`, `MODULE.bazel`, `lake-manifest.json`, `lake-config.lock.json` and `MODULE.bazel.lock`.
- Import nothing of Mathlib or cslib-frontier outside `spec/external/fips/Sha256/Standard.lean`: it is about
  950 modules, which every file above would load and the server would link.
- For the editor, download the built Mathlib modules that file needs, which otherwise compile for a
  while, then build the rest:

  ```sh
  lake exe cache get Mathlib.Algebra.BigOperators.Fin Mathlib.Tactic.Ring \
    Mathlib.Data.Fin.Tuple.Take Mathlib.Data.List.Lex Mathlib.Data.Nat.Size
  lake build
  ```

## Skills

Skills are in `.skills/`, which `.claude/skills` and `.agents/skills` link to. `CLAUDE.md` links to
this file. Edit the originals.
