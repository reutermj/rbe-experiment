# rbe-experiment

An exploration of a remote build execution backend for Bazel, written spec first in Lean. The specs
are in C syntax, through [cstyle-lean](https://github.com/reutermj/cstyle-lean), and everything
builds with Bazel and [rules_lean](https://github.com/reutermj/rules_lean).

So far there is a remote cache that Bazel can use, and a first version of remote execution, with any
number of workers but all on one machine, and without a sandbox. The calls are specified. The cache's storage, and what decides
which action runs where and when, are proved; the network, the messages, running commands and the threads are tested, and still to be
proved. [spec/COVERAGE.md](spec/COVERAGE.md) says which it is for each file.

## Layout

What people review is in `spec/`. What is in `impl/` is checked by Lean against it, or by tests.

| Path | What it is |
|---|---|
| [spec/external/reapi/](spec/external/reapi) | What the Remote Execution API says: its words, such as a digest or a complete upload, and what it requires, each quoting its text |
| [spec/external/fips/](spec/external/fips) | SHA-256 |
| [spec/external/bazel/](spec/external/bazel) | What Bazel 9 and 10 require beyond that: properties, each citing Bazel's source |
| [spec/external/grpc/](spec/external/grpc), [spec/external/protobuf/](spec/external/protobuf) | The numbers of gRPC's status codes, and protobuf's wire format |
| [spec/requirements/](spec/requirements) | What we require ourselves: what REAPI leaves to a server, and what is evicted |
| [spec/model/service/](spec/model/service) | The server as clients see it: the CAS, the action cache, execution and capabilities |
| [spec/model/storage/](spec/model/storage) | What one server keeps in memory, and what it evicts |
| [spec/model/cluster/](spec/model/cluster) | The CAS over several shards, and execution on several workers |
| [spec/model/wire/](spec/model/wire) | Protobuf's decoder and encoder |
| [spec/claims/](spec/claims) | What is proved of the server's own code, and what is not, with the definitions that this is said in |
| [spec/COVERAGE.md](spec/COVERAGE.md) | Every file of the server, and whether it is proved, proved in part, tested or neither yet: the build checks that none is missing |
| [spec/tested/](spec/tested) | Statements that are not proved, but checked by tests that run the server at random |
| [spec/assumptions/](spec/assumptions) | What the proofs take for granted: where compiled Lean has the parts of an array of bytes in memory |
| [impl/](impl) | The server |
| [impl/proofs/](impl/proofs) | All proofs, of what is in `spec/` and of the server, in the same places below it |
| [impl/asm/](impl/asm) | SHA-256 with the processor's SHA instructions, as a program in Lean, proved by [Kraken](https://github.com/AeneasVerif/kraken)'s model of the processor |
| [rules/](rules) | Starlark for the workspaces that build on the server: tests that share a setup |
| [tests/e2e/](tests/e2e) | Bazel run against the server |
| [tests/checks/](tests/checks) | Fails the build if a proof is missing or relies on anything but Lean's standard axioms |

## Reading it

Start with [spec/external/reapi/Blob.lean](spec/external/reapi/Blob.lean), [spec/external/reapi/Digest.lean](spec/external/reapi/Digest.lean),
[spec/external/reapi/Upload.lean](spec/external/reapi/Upload.lean) and
[spec/external/reapi/Cas/Messages.lean](spec/external/reapi/Cas/Messages.lean),
which are REAPI's words. Then [spec/external/reapi/Cas/Server.lean](spec/external/reapi/Cas/Server.lean) is a C header with the calls that
any server has, [spec/external/reapi/Cas/History.lean](spec/external/reapi/Cas/History.lean) is what may happen to one, and
[spec/external/reapi/Cas.lean](spec/external/reapi/Cas.lean) has REAPI's rules for all of them. Our server is in
[spec/model/service/Cas.lean](spec/model/service/Cas.lean) and
[spec/model/service/ByteStream.lean](spec/model/service/ByteStream.lean), and that over several hosts in
[spec/model/cluster/Cas.lean](spec/model/cluster/Cas.lean) and
[spec/model/cluster/Cas/Properties.lean](spec/model/cluster/Cas/Properties.lean). The action cache goes the same way:
[spec/external/reapi/ActionResult.lean](spec/external/reapi/ActionResult.lean) has its words,
[spec/external/reapi/ActionCache/Server.lean](spec/external/reapi/ActionCache/Server.lean) the calls that it adds,
[spec/external/reapi/ActionCache.lean](spec/external/reapi/ActionCache.lean) the rules for any server, and
[spec/model/service/ActionCache.lean](spec/model/service/ActionCache.lean) is ours. What every correct server does is in
`spec/external/reapi/`, and what only ours promises in `spec/requirements/`:
[spec/requirements/Cas.lean](spec/requirements/Cas.lean), [spec/requirements/ActionCache.lean](spec/requirements/ActionCache.lean),
[spec/requirements/Eviction.lean](spec/requirements/Eviction.lean) and [spec/requirements/Uses.lean](spec/requirements/Uses.lean).
For execution, [spec/external/reapi/Action.lean](spec/external/reapi/Action.lean) has the words,
[spec/external/reapi/Execution/Server.lean](spec/external/reapi/Execution/Server.lean) the call,
[spec/external/reapi/Execution.lean](spec/external/reapi/Execution.lean) the rules for any server,
[spec/model/service/Execution.lean](spec/model/service/Execution.lean) ours, and
[spec/requirements/Inputs.lean](spec/requirements/Inputs.lean) and
[spec/requirements/Execution.lean](spec/requirements/Execution.lean) what it promises.

A property is a C function returning `bool`; the build proves that it returns `true` for every
argument. What needs review is the C: whether the properties say what the API's text does, and
whether the model leaves anything out. The proofs, all below `impl/proofs/`, are checked by Lean and can
be skipped.

[spec/claims/](spec/claims) says what is proved of the server's own code, as properties in C for the newer parts and as theorems in
[Claims.lean](spec/claims/Claims.lean) for the others. What is not proved is said at the top of each file there, and
[spec/COVERAGE.md](spec/COVERAGE.md) has the files that rest on tests alone. These statements need the same review. [STYLE.md](STYLE.md)
says what belongs where and how much to require, and
[AGENTS.md](AGENTS.md) how to work on it.

## Not modelled yet

- Calls that overlap, messages between hosts, and crashes: a call reaches its shard and returns at
  once.
- What a `Tree`, the listing of an output directory, refers to: the action cache's properties hold for
  any way of decoding it.
- The memory that calls take while they are in progress. It has a limit, which [spec/claims/Room.lean](spec/claims/Room.lean) is about.
- The messages between the server and its workers.
- Compression, instance names, and digest functions other than SHA-256.
- How each message is encoded, and resource names, which the server has all the same.
- What running a command does: the model takes its outcome as given, and says what comes before and after.

## Building

```sh
./bazel test //...       # check every proof and run the tests
./bazel run //:gazelle   # after adding a file or changing imports
```

The first build compiles Lean itself.

For VS Code, install [elan](https://github.com/leanprover/elan) and the Lean 4 extension, run
`lake build` once, and open this directory as the workspace folder. The Lake files are there for the
editor alone: Bazel is the build, and they pin the same cstyle-lean commit as `MODULE.bazel`.
cstyle-lean's [editors/vscode](https://github.com/reutermj/cstyle-lean/tree/main/editors/vscode) highlights the C in these
files as C.

## Running the server

```sh
./bazel build -c opt //impl:rbe
bazel-bin/impl/rbe server --log                       # listens on 127.0.0.1:8980
bazel build //... --remote_cache=grpc://127.0.0.1:8980   # in another workspace
```

It is a remote cache. It keeps everything in memory, loses it when it stops, and
has no authentication. `--memory=GIB`, 4 by default, limits what it stores: once that is full, it evicts
what was not used for longest. The process takes up to about a third more, and calls in progress come on top, as below.
[spec/requirements/Eviction.lean](spec/requirements/Eviction.lean) specifies what is evicted, and
[spec/requirements/Uses.lean](spec/requirements/Uses.lean) what counts as a use.

Its store, its action cache, its eviction and its SHA-256 are proved to do what the models do, and
what it stores to stay within the limit however its threads interleave. The network and message
layers, and what puts the parts together, are only tested so far.
`./bazel test //tests/e2e:all` has real Bazels, 9 and 10, fill the cache and build from it.

### Memory for calls in progress

What clients send, and what the server reads to answer them, has a limit of its own, beside what is stored: a quarter of `--memory`, but at
least 2 GiB, so 2 GiB unless `--memory` is more than 8. With `--shards` it is all of `--memory`, as the server stores nothing then. The
process was seen to take up to about an eighth more than that with large uploads, and to keep that memory when they were over. Each
connection that stays open keeps about 8 MB once a blob of a megabyte or more was uploaded on it. With `--shards`, a blob or result that is
on its way from a shard may take up to twice its size for a moment, which does not count. A call that needs no room of its own takes up to
64 KiB for what its client sends, and as much for its answer. One that needs more than 64 KiB has its room before its client may send the
rest, all of it at once:

- An upload needs the size of its blob. A cached result needs its own size and that of the largest `Tree` that it refers to. With
  `--shards`, a download needs the size of its blob too. Without, it needs none, however slowly the client takes it: if the blob is
  evicted before its end, the client is told `NOT_FOUND`. Without `--shards`, an upload of a blob that is stored
  already needs none either, and ends at once.
- `Execute` looks for a cached result first, which needs the same room as when it is asked for alone. If the call is refused that room,
  the action runs. While it runs it has none of this room, and all that it takes, such as its inputs, has no limit in bytes together.
- If there is no room, the call waits for it, in the order in which calls came, for as long as its client does. Bazel gives up and tries
  again once a call took as long as `--remote_timeout` says, 60 seconds by default. It does so up to `--remote_retries` times, 5 by
  default, and then the call fails. `Execute` is the exception: Bazel sets no time limit for it, so it waits until there is room, and
  Bazel shows the action as scheduling meanwhile. If many large uploads share a slow line, set a larger `--remote_timeout`. A call
  is refused with `RESOURCE_EXHAUSTED` only if it needs more than all the room there is, or if 10,000 calls wait already. Small uploads
  need no room, and are not held up.
- A call is ended with `CANCELLED` if its client has something to send or to take for it and does nothing for 60 seconds, so that one that
  is stuck keeps no room. A call that waits for room, or for an action, is not.
- A connection whose client is gone without a word, such as with its machine, is closed after about a minute. One that has nothing to ask
  stays open.
- There are 1000 connections of clients at most. The next one waits until one of them ends.

[spec/claims/Room.lean](spec/claims/Room.lean) has what is proved of this, and what each connection takes besides;
[spec/claims/Fetched.lean](spec/claims/Fetched.lean) has what is proved of what comes from shards, and
[spec/tested/Room.md](spec/tested/Room.md) what is tested.

### Storage on several hosts

```sh
bazel-bin/impl/rbe shard --listen=127.0.0.1:9001 --memory=16
bazel-bin/impl/rbe shard --listen=127.0.0.1:9002 --memory=16
bazel-bin/impl/rbe server --shards=127.0.0.1:9001,127.0.0.1:9002
```

The server then stores nothing itself, and its own `--memory` is for calls in progress: blobs that clients send or are about to get.
A digest decides which shard has a blob or a result, by its place in the list, so the list has to stay as it is. Workers ask the shards
for blobs directly.
Each shard evicts on its own. A cached result is given out only if all its blobs are there, on whichever shards, when the server
asks. A shard that comes back is empty, and what it had is made again. While one cannot be reached, calls that need it answer
`UNAVAILABLE`. For now shards have to be on the machine of the server, as nothing checks who connects to them.

### Remote execution

```sh
bazel-bin/impl/rbe server --execute=/var/tmp/actions --jobs=8
bazel build //... --remote_executor=grpc://127.0.0.1:8980   # in another workspace
```

With `--execute`, the server runs actions itself. With `--workers`, it leaves them to workers, which are
the same program and connect to it:

```sh
bazel-bin/impl/rbe server --workers=127.0.0.1:8981
bazel-bin/impl/rbe worker --server=127.0.0.1:8981 --directory=/var/tmp/one --jobs=4
bazel-bin/impl/rbe worker --server=127.0.0.1:8981 --directory=/var/tmp/two --jobs=4
```

Workers can come and go. An action whose worker goes away is run by another, and fails once three have gone while they had it. A worker that
went is waited for, for a quarter of an hour, as Buildbarn has it: actions that only it could run wait that long, also those that come
meanwhile, whether other workers are there or not. If it is back in time, they run on it, and the build only takes longer. If it is not back
by then they are `UNAVAILABLE`, after which Bazel asks again. The server remembers 1000 such workers of a platform: when more go, the one
that went first is waited for no longer. What comes after that is refused at once with `FAILED_PRECONDITION`, as is an action for a platform
that never had a worker: Bazel does not ask again then, the action fails, and the rest of a build with `--keep_going` goes on. In the first
quarter of an hour after the server started it is otherwise, as Buildbarn has it: the workers may not have come yet, so an action for a
platform without workers is `UNAVAILABLE`. Bazel asks for it six times then, within about four seconds, and if no worker has come it ends
the build with `Unavailable: no worker … is there that could run this`, also one with `--keep_going`. Whoever is refused reads which
platform properties the action has, and what to do: `no worker with the platform properties "pool"="gpu" is there that could run this: start
one with these in --platform that has the devices that the action asks for, and a --node if it asks for nodes, or change the exec_properties
of the action`.

`--grace=SECONDS`, for a server with `--execute` or `--workers`, sets both times: for how long a worker that went is waited for, and for
how long the server counts as new. Without it that is a quarter of an hour, and it is a day at most. With a short one, a build fails
sooner if its workers are gone for good, and with a long one it waits for a machine that takes long to start again. With `--grace=0` no
worker is waited for: an action that none can run is refused at once, also right after the server has started, so start the workers
before the first build.

All blobs are on the server or its shards, and a worker keeps what it fetched, up to its own `--memory`.

A worker that the server does not take, such as one of another version, or a second one with the same `--node`, writes why to
standard error, as the server told it, and tries again every second: `no connection to the server: the server does not take this
worker: there is a machine called n1 already: give each worker a --node of its own`.

Either way, up to `--jobs` actions run at once, each in a directory of its own below the one given.

While an action has no answer yet, Bazel is told how far it is: that it waits, once the queue has let it in, and that it runs, once
a worker has begun with it, or all of its machines if it runs on several. So Bazel's progress shows which actions run and which
wait, such as `(12 actions, 8 running)`, where it showed none as running before. Each of the two is told once at most and in that
order, and that it waits may be left out. An answer from the cache and a refusal come alone, as before. Nothing is sent now and
then to keep a connection open on which nothing happens: something between Bazel and the server that closes such connections
still does. If a connection breaks before the answer, Bazel asks with `WaitExecution` for the operation that it was told of, is
told `NOT_FOUND`, and calls `Execute` again: that takes two of its `--remote_retries` where it took one, each after a wait, so
with `--remote_retries=1` one broken connection fails the action. [spec/claims/Progress.lean](spec/claims/Progress.lean) has what
is proved of this.

A result says which worker ran the action and when: REAPI's `ExecutedActionMetadata`, from which Bazel takes the times in its
profile and in `--execution_log_json_file`. The worker is named by its `--node`, or else by the name of its host: in at most 255
bytes and without control characters, or the result says `unnamed`. The times are the clocks' of the server, for when it gave the
action out, and of the worker for the rest. They are in order whatever the clocks said: a time of the worker that would be before
the one before it is that one, and if the worker's clock is behind the server's, the action is said to have been given out when
the worker took it. How long the worker took is as its own clock measured it. A result from the cache says what it said when it
was stored, so the times of the run that made it.
[spec/claims/Metadata.lean](spec/claims/Metadata.lean) has what is proved of that, and
[spec/tested/Metadata.md](spec/tested/Metadata.md) what is tested.

Instead of `--jobs`, a machine may say which devices it has, in groups that are close to each other. This one has
a board with eight cores and two pairs of GPUs:

```sh
bazel-bin/impl/rbe worker ... --devices="board(8 cpu, 2 pair(2 gpu))" --platform=pool=gpus
```

Actions ask for them in Bazel's `exec_properties`, and get one `cpu` if they do not. Other properties have to be those
of the worker's `--platform`, all of them, and each such platform has a queue of its own. Only the properties that the server reads
itself are no worker's to have, and a worker that names one in `--platform` is refused: `devices`, `within`, `nodes` and
`nodes-within`, and `affinity` and `persistentWorkerKey`, for which see [below](#actions-that-share-a-setup).

```python
exec_properties = {
    "pool": "gpus",
    "devices": "2 gpu in pair, 1 gpu + 2 cpu",  # two parts, which share no device
    "within": "board",                          # all parts in one board
}
```

What a target says in `exec_properties` holds for all its actions. So a test that says it as above is also compiled and linked by
workers of that pool, with those devices. Bazel takes a property for the action that runs a test alone if its name begins with
`test.`, and sends it to the server without that beginning: what builds the test then has no properties, and runs on the workers
that have no `--platform`.

```python
cc_test(
    name = "gpu_test",
    srcs = ["gpu_test.cc"],
    exec_properties = {
        "test.pool": "gpus",
        "test.devices": "2 gpu in pair",
    },
)
```

A command that asked for devices, with `devices` or `within`, finds their names in `RBE_DEVICES`, such as `gpu2 gpu3;cpu0
cpu1 gpu0`. One that did not has no such variable, whatever it got. So a worker cannot have a kind of device whose name ends
in a digit: `gpu1` and `gpu` might both have a `gpu10`. This only reserves them: nothing keeps a command from others. The
oldest action that fits runs first. So small ones may overtake one that waits for much. Once 16 did, it holds devices on one
worker, which younger ones no longer get. They still get all others. It starts once what it holds is free, or before that if
it fits elsewhere. It does not start to hold any while several older actions hold devices of a kind that it asks for, on
workers that could run it, though it may want none of theirs, such as GPUs of another board: it waits until one of those
starts, leaves, or no longer holds such devices. What is held on other workers does not count, nor do devices of other
kinds. While large actions wait on a platform that is nearly full, the devices that are held for them have nothing to do, so
small ones may wait too. An action goes to a worker where it breaks up no board or pair that is all free, if we find one,
unless its key has a home with room (see [below](#actions-that-share-a-setup)).
[spec/claims/Schedule.lean](spec/claims/Schedule.lean) has what is proved of that. [impl/Platform.lean](impl/Platform.lean)
has the syntax.

An action may also run on several machines at once, each of which it has to itself. A worker that takes part says what
it is called, and where it is, the largest place first:

```sh
bazel-bin/impl/rbe worker ... --node=n7 --address=n7.cluster --location=spine1/leaf3/ultra2
```

```python
exec_properties = {
    "test.nodes": "4",             # four machines, which run nothing else meanwhile
    "test.nodes-within": "ultra",  # all in one ultraserver: a place is of the type that its name is without the digits
}
```

A place is told from others by all that it is in: `spine1/leaf3` and `spine2/leaf3` are two places.

These are for a test, as above: without `test.`, what builds the test would have four machines to itself as well.

- The same command runs on each machine. It finds `RBE_NODE_RANK`, from 0 on, `RBE_NODE_COUNT`, in `RBE_NODES` the
  addresses of all its machines, in that order, and in `RBE_NODE` the name of its own.
- To Bazel it is one action. It succeeds if it does on every machine. What the machines wrote is all there, each below a
  line that says which machine it is, and what a test left in `TEST_UNDECLARED_OUTPUTS_DIR` is in `machine0`,
  `machine1` and so on. All other outputs are those of the first machine, and so are the worker and the times that the result
  names. That is so if it ends with an exit code, whichever. If it ends with a timeout or another error on a machine, the result
  is that machine's alone, with its worker and times, and what the others wrote is not there.
- Once it fails on one machine, it is stopped on the others. If a machine goes away, the action fails as `UNAVAILABLE`,
  so that Bazel asks again.
- Such actions get machines in the order they came, and none overtakes another, but one that waits for a machine which went: that is in
  nobody's way meanwhile. So is one whose machine came back in another place, until the server looks again at who waits in vain.
  An action then waits until nothing else runs on its machines, like any that asks for all devices of a worker:
  behind what waited there before, and then overtaken only so often. Machines that are ready early wait for the others, with nothing to
  do.
- It cannot ask for `devices` too. Up to 64 machines for one action, 400 on a platform, each in at most 8 places.
- If there are not the machines that an action asks for, nor were of late, it is `UNAVAILABLE` at once. If its platform has
  no machine at all, none there and none that went of late, it is answered like any action for a platform without workers:
  `UNAVAILABLE` in the server's first quarter of an hour, and `FAILED_PRECONDITION` after that. A machine that goes is
  remembered for a quarter of an hour, as it may be back: meanwhile actions wait for it, and after that those are
  `UNAVAILABLE` that cannot do without it. `--grace` sets that time. That is how Buildbarn treats a platform whose workers
  went. The server remembers 400 such machines of a platform, which is our choice: when more go, one of them is
  waited for no longer, usually the one that went first, and what cannot do without it is `UNAVAILABLE` at once. An action that
  waits so counts among the 1000 that may wait for machines on a platform. One that comes when as many wait is
  `RESOURCE_EXHAUSTED`, after which Bazel asks again.
- A machine that goes without a word, such as with its power, keeps its name until the server sends it something and
  finds out. Until then it cannot come back under that name.

An action that takes its workers down takes three of them in a build, and no more: once three went away while they had it, it
fails as `FAILED_PRECONDITION`, after which Bazel does not ask again, as it would several times after `INTERNAL`. That is all
the protection there is. The server remembers nothing of such an action, so another build, or the same one run again, can lose
three more. And an action for several machines that loses one is `UNAVAILABLE` each time, so it can take a machine with it as
often as Bazel asks again: five times more, unless `--remote_retries` says otherwise.

**There is no sandbox.** A command runs as the user who started the server or the worker, and can read and
change all that they can. As there is no authentication either, a server that runs actions listens on
this machine alone, for workers too, and refuses any other address.

- Input files stay in `rbe-shared` below the directory given, up to 8 GiB and about half of the space there is, and other
  actions get hard links to them. They are read-only, but a command can change that, and then what it
  writes is what others see that have the file at that time. A file that was changed is not given out again.
- An action sees its inputs, its environment and the machine's own tools. Nothing keeps it from
  using files that it did not declare.
- A command is stopped, with all it started, after its timeout, or after an hour if it has none. An action with a timeout of more
  than an hour is not cut to that: it is refused with `INVALID_ARGUMENT`. If the server or
  worker is killed, commands that run then are not stopped. A worker that is started again does not
  know of them, and gives out all its devices.
- An action that no worker could run, even with nothing else to do, is refused when it comes: with `INVALID_ARGUMENT`, or with
  `FAILED_PRECONDITION` if the platform has no worker at all, which is `UNAVAILABLE` in the server's first quarter of an hour.
  `--grace` sets that time. Workers that went less than a quarter of an hour ago count for that as if they were there. An
  action that waits, or whose worker goes, is `UNAVAILABLE` once no worker could run it of those that are there and those
  that went less than a quarter of an hour ago.
- A command may write 64 MiB to its standard output, and as much to its standard error, and an output file may have 1 GiB. An
  action with more is `INVALID_ARGUMENT`, so Bazel runs it once, and so is one that left something running which goes on writing to
  its output for a minute after it ended. If there is no room for its outputs now, it is `RESOURCE_EXHAUSTED`, after which Bazel
  asks again.
- An action may have 16 KiB as it is encoded, and its command 16 MiB, which is its arguments, its environment and the paths of its
  outputs. Each directory of its inputs may have 128 MiB, without what is in its files and in the directories below it: that is enough
  for a million files in one directory, with names of 50 bytes. An action with one of these that is larger, by the size in its digest, is
  refused with `INVALID_ARGUMENT`, and that one is not read. If blobs were found missing before a directory that is too large, Bazel is
  asked for those first.
- A program that is not there or may not be run, which a directory may not, is `INVALID_ARGUMENT`, and so are two inputs of one
  name. A file that may be run and is no program is handed to `/bin/sh`, as `execvp` does: a text without a first line that names
  its interpreter runs as a shell script, and anything else fails with the shell's exit code. Whatever else keeps a worker from
  making the inputs or starting the program, such as a full disk, is `INTERNAL`, after which Bazel asks again. So are some things
  that are the action's to mend: arguments or a name that are too long, a program below something that is no directory, and links
  that lead in a circle.
- Where Buildbarn has an answer for one of these, the status is Buildbarn's:
  [spec/requirements/Execution.lean](spec/requirements/Execution.lean) says what it and Buildfarm do.
- Only what succeeded is cached.

[spec/requirements/Execution.lean](spec/requirements/Execution.lean) has these choices. `./bazel test //tests/e2e:all` has Bazel 9
and 10 run a workspace on it, too: by itself, with three workers, one of which is killed, with three more that are killed while they
run one action, with actions that are refused for good, on several machines, with shards, with tests that share a setup, and
with tests that keep those of another key off their worker.

### Actions that share a setup

Some actions need something that takes long to make and that many of them can use: a compiler that stays in memory, a database
that a test fills. Such actions can have a key, and those with the same key are meant to run where that setup already is. The
setup is yours: a script of your own makes it on the machine when the first action with a key comes, and has to do its own
locking and cleaning up, as several actions with one key may run there at once, and the server tells nobody when the last one is
done.

**An action goes to the worker where an action of its key last started, if it can start there now.** If it cannot, because
that worker has no room for it, could not run it, or has gone, it starts elsewhere at once, as it would without a key, and
from then on that worker is where its key last started. So no action waits for its home: one that could start somewhere
starts at once, as it would without a key. But what it takes there may be what a later action needs: a key may break up a
board, a pair or a worker that would have stayed whole, or take the only worker with a GPU, and that action then waits
longer. The server remembers this for 1000 keys of a platform, and forgets some when there are more. A worker that goes is
forgotten with it, and one that comes back is a new worker. A setup that is left on a machine is not the server's to clean
up: it tells nobody when a key is forgotten. Actions of one key that start at the very same moment, as when a worker comes,
do not know of each other: each goes where the key last started before, or where it would without a key.
[spec/claims/Schedule.lean](spec/claims/Schedule.lean) has what is proved of this, in the section "Where an action with a key
goes".

That is what `preferred` means, and what a key means of which nothing more is said. **An action that says `exclusive` with its
key also keeps the actions that say `exclusive` with another key off its worker while it runs**, so that actions of two keys do
not run on one worker at once. What the first key set up is still there until your script removes it. A worker is the program
that was started with `rbe worker`: two of them on one machine are two workers. Actions that say `preferred`, or have no key,
run beside it as ever, and so do those that say `exclusive` with the same key, on that worker and on others: one key may have
several workers at a time, and its actions still go to where it last started if they can.

So an action that says `exclusive` may wait though there is room for it, and for two things only:

- On a worker where an action runs that says `exclusive` with another key, it waits for those to be done.
- On a worker that could run an older action which waits and says `exclusive` with another key, it waits for that one to start,
  there or elsewhere. Between keys the oldest goes first: otherwise the actions of one key could keep a worker for ever while they
  keep coming. So while such an action waits, every worker that could run it takes no younger action that says `exclusive` with
  another key, and those workers have less to do for that time.

It starts at its home if it can, and else where an action without a key would, of the workers where neither is so. If its home
is closed to it, it starts elsewhere and that is its home then. An action that does not say `exclusive` never waits for a key,
its own or another. An action that waits long begins to hold devices (see [Remote execution](#remote-execution)) only on a
worker that is not closed to it, so that nothing is kept from others for a worker that it cannot have yet.

For a database per machine: say `exclusive`, run one worker on each machine, and have the setup script take a lock, stop a
database of another key if one runs, and start its own if it does not. Not guaranteed: that a key has one machine only, so two
machines may each have a database of it; that anything is stopped when the last test ends; and that nothing of another key runs
after a worker was lost and came back: it is a new worker then, and may get another key while a program of the old one still
runs on that machine.

Actions that ask for the same `devices` wait in one line, and those that say `exclusive` in a line for each key. While 600 lines
wait on a platform, an action that would make one more is `RESOURCE_EXHAUSTED`, after which Bazel asks again. But one that says
`preferred`, or has no key, is still let in whenever some action waits for the same `devices`, whatever that one says of a
key: so 1200 lines at most are let in, and actions whose worker went wait again beside these. So 600 different `exclusive` keys
may wait at a time, fewer if other actions wait for other devices. An action that runs on several machines does not go by its
key: it has each of its machines to itself in any case.
[spec/claims/Schedule.lean](spec/claims/Schedule.lean) has what is proved of this, in the section "Actions that say `exclusive`".

A key comes in one of two ways:

- For ordinary actions, from Bazel. With `--experimental_remote_mark_tool_inputs`, Bazel sends the platform property
  `persistentWorkerKey` for each action that says it `supports-workers`, has tools, and takes its arguments from an `@file`: a
  hash of its tools, arguments and variables. Actions with the same text have the same key, and a key from Bazel
  is never taken for the key of a test's tools. The action has to run remotely for that: with the strategy `worker`, Bazel
  runs it in a worker of its own.
- For tests, from the tools that a test names. [rules/affinity.bzl](rules/affinity.bzl) has `affinity_test`, which wraps any test:

  ```python
  load("//rules:affinity.bzl", "affinity_test")  # where the file is: copy it into your workspace, as tests/e2e does

  affinity_test(
      name = "db_test",
      test = ":db_test_inner",        # any test, tagged "manual"
      test_tools = ["//db:server"],   # what the setup is made of
      exec_properties = {"affinity": "exclusive"},
  )
  ```

  The tools are added to the test's files, and the variable `RBE_AFFINITY` of its action lists the paths at which they are among
  its inputs, sorted, with `:` between them. The server looks up what the inputs have at each path, a file or a directory.
  **The key is of the contents alone: the hash of those digests, each once and in an order of their own, and not of the paths,
  their order, or how often one is named.** The paths have the test's own name in them, so a key of the paths would be another
  one for each test, and no two tests would share a setup. So tests with the same tools have the same key, whatever they and
  their tools are called, and a tool that changes gives another. If one of the paths is not among the inputs, the variable
  means nothing, and that is no error: Bazel gives it to a second action of each test too, which writes `test.xml` and has none
  of the files. The test itself has the variable as well.
  A rule of your own calls `affinity.tools(ctx, exe)`, which returns the variable and the files to add: `affinity_script_test`
  there is an example. What the wrapped test says of itself in `args`, `size`, `timeout`, `tags`, `flaky`, `shard_count` and
  `exec_properties` does not carry over to the wrapper: say these there. The file has more on what is lost.

If an action has both, the key of its tools counts, which says more exactly what it needs. At most 1000 paths, in at most
100,000 bytes, and the server reads at most 1000 directories to look them up, of 4 MiB together: a test beyond that is refused
with `INVALID_ARGUMENT`. A tool with more than about a thousand files that it runs with, such as an interpreter with its
library, is beyond it, and so are a thousand tools that are each in a directory of its own: name a directory instead, which
counts as one path with all that is in it, or an archive. The variable is read only from a command of at most 1 MiB: a test
with a larger one runs, and has no key of its tools.

`affinity` in `exec_properties` says how a key is to be used: `preferred`, which is also what a key without it means, or
`exclusive`, as above. Without a key it means nothing, and is allowed. Any other value, either property twice, or a variable that names too
much is refused with `INVALID_ARGUMENT`. Both properties count among the 100 properties, of 10,000 bytes, that an action may have.
A worker cannot have either in its `--platform`. [spec/claims/Affinity.lean](spec/claims/Affinity.lean) has what is proved of
this.

With `--log`, the server writes a line to standard error for each call once it is answered, and says of each action that is to run
which kind of key it read, such as `action: a key of its tools, exclusive`. The line of a call has its name, the number of its
status, the bytes of the answer, without what was told before it, and the time, such as `Execute 0 1310B 52ms`, and then the
words of the status if it has any. A
line is cut after 1000 characters, and has a space for each control character, as the words may be a client's. For
`Execute` the status is that of the action, which Bazel gets in an answer that is itself `OK`: an action for which no worker is
there is `Execute 14 …: no worker with the platform properties "pool"="gpu" is there that could run this: …`. A call that the
server does not support has no line, nor has one that it refuses before the request is complete, such as an upload that is too
large. `--log=FILE` adds these lines to that file instead.

Variables whose names begin with `RBE_` are the server's: it sets `RBE_DEVICES`, `RBE_NODE`, `RBE_NODES`, `RBE_NODE_RANK` and
`RBE_NODE_COUNT`, and reads `RBE_AFFINITY`. Do not use others of that kind.

## Licence

MIT, see [LICENSE](LICENSE). The SHA-256 spec in [spec/external/fips/Sha256](spec/external/fips/Sha256) comes from elsewhere, and has
its own [licence](spec/external/fips/Sha256/LICENSE), and the programs in `tools` are
[Bazelisk](https://github.com/bazelbuild/bazelisk), which has the Apache License 2.0.
