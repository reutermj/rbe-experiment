# What is not proved

Every statement about the server that [claims/Claims.lean](claims/Claims.lean) leaves open, in one
list. Each has a name, to refer to it by, and says what is to become of it:

- **prove**: it is about code without threads or files, and only lacks its proof.
- **restructure**: it can be proved once the code is in another shape, which is named.
- **test**: it is about threads, files or processes. It is to be written as a check of what the
  server did, in `spec/tested/`, that tests run against the real server, with events in random order
  and with workers and connections that go away. A test samples: it says nothing of the runs that it
  did not make.
- **assume**: nobody checks it. It is said once, in `spec/assumptions/`.
- **defect**: it is not so, and the code is to change.
- **quality**: it is about how good a choice is, and not whether it is right. A test compares the
  choice with the best one on every small case.

An entry goes from here into `spec/claims/`, `spec/tested/` or `spec/assumptions/` once it is done,
and this file is empty in the end.

## Storage and the cache

| Name | What is not proved | To do |
|---|---|---|
| `cache-calls` | `impl.Cache` calls the proved functions, decodes requests, encodes replies and cuts blobs into the pieces that `Read` sends. | restructure: each call as a function of the request and the store, without the socket |
| `cache-lock` | `Locked` takes each step of `Storage` under a lock, as `Storage.Steps` says. | test: the storage has a lock for each part and one for its ledger, and so no single step. With calls at random on threads, against the model |
| `cache-overlap` | While calls overlap, the storage is some `cas` of the model's, and lookups give what one of them would. Only the limit on memory is proved then. | prove, with calls that overlap in the model first |
| `cache-memory` | Memory for uploads in progress and for replies has a limit. | defect: uploads have none yet |
| `cache-overhead` | An entry takes `Storage.overhead` bytes beside its data. | test: measured, as now, but in the test suite |
| `uses-order` | The calls use blobs in the order that the model's do, where `spec.requirements.Uses` would tell them apart. It allows both today. | prove that what differs is allowed, which is said in words only |
| `messages-mean` | The messages mean what we decode them to, and a client decodes what we encode to what we meant. | prove: encode and decode are each other's inverse, for each message |
| `http2-grpc` | HTTP/2, HPACK and gRPC framing. | test: against Bazel, as now, and with frames in random pieces |
| `sha256-c` | `impl/asm/sha256.c` does what `impl.asm.Sha256.Call` says. | assume, and keep it small |
| `files-sockets-c` | `files.c` and `socket.c` do what `impl.Files` and `impl.Socket` say. | assume, and test each call |
| `hashes` | Hashes do not collide. | assume |
| `evicted-later` | What was stored is there still when the client asks. | none: the storage may evict it, and the client asks again |

## Shards

| Name | What is not proved | To do |
|---|---|---|
| `shard-messages` | The messages between the server and its shards (`impl.Frames`, `impl.Shards`, `impl.ShardServer`). | restructure: both ends as state machines, and prove that they agree |
| `shard-memory` | Memory for blobs that clients are to get from shards has a limit. | prove |
| `shard-unreachable` | While a shard cannot be reached, clients see `UNAVAILABLE`. | test: with shards that are killed |

## Running an action

| Name | What is not proved | To do |
|---|---|---|
| `execute-follows` | `impl.Execution` follows the model's `Execute`: it does so by hand. | restructure: the order of its checks as a function, and prove that it is the model's |
| `inputs-on-disk` | The inputs are made on disk as they are found, in their order, and a second one of the same path fails. | test: the directory that comes of it against what `found` says, for random trees |
| `inputs-errors` | A lookup that fails with an error ends the walk and the action. | prove, with a lookup that can fail in the model |
| `inputs-missing` | Files that are missing count towards the limit, and `refused` has a reason. | prove |
| `inputs-decoded` | `directory_of`, which the model leaves open, is what we decode. | prove, with `messages-mean` |
| `outputs-disk` | `Blobs.disk` says what there is on disk, and nothing that the action left running changes it meanwhile. | test, and assume the second half |
| `outputs-all-stored` | All blobs of an action go through `store`, also its standard output and error, and the server checks the size of what a worker sends. | prove the first, test the second, which has no test yet |
| `outputs-names` | No two entries of a directory have one name. | assume: the file system sees to it |
| `no-sandbox` | A command is kept to its own directory. | defect, and not wanted yet |
| `process` | A command that is run ends, or is ended after its timeout or when told to stop, with all that it started. | test: with commands that do not end, and that start others |
| `kept-inputs-files` | The input files that are kept are as `impl.Shared` knows them, and those that it says to remove are removed. | test: the directory against the state, after random changes |

## Devices and the queue

| Name | What is not proved | To do |
|---|---|---|
| `names-to-numbers` | `Asked.request` and `Platform.shapeOf` say what was asked for and what the worker has. | restructure: the functions that read the text are `partial`, of which Lean proves nothing. Then prove, against a meaning of the text that is to be written down |
| `device-names-order` | `Platform.deviceNames` has the names in the order of the devices in `shapeOf`. | restructure, as `names-to-numbers`, then prove |
| `round-calls-find` | `round` calls `find` with the workers and holds that `one_part_goes_where_groups_stay_whole` is about. | prove, once it is said which workers and holds a start in the middle of a round saw |
| `groups-broken` | Which groups an action breaks if it has to break some, and what one of several parts breaks. | quality |
| `fewest-busy` | What an action holds has the fewest busy devices that there could be. | quality |
| `holds-overlap` | Two actions hold the same devices only if there are no others. | quality |
| `placement-fast` | Finding devices is fast. | test: the times, as now |
| `pool-lock` | `Pool.Site.step` takes each step with the lock, does what is in `out`, and lets nobody in before. | tested: it is `impl.Driver` now, the same for all that use it. [tested/Pool.md](tested/Pool.md) |
| `pool-lines` | A line that is woken looks again, says when it is done, and a worker has as many lines as it can have actions. | tested, as far as it shows in the answers: [tested/Pool.md](tested/Pool.md) |
| `runtime` | The lock, promises and wakers do what Lean and `socket.c` say. | assume |

## Several machines

| Name | What is not proved | To do |
|---|---|---|
| `nodes-shape` | `Nodes.shapeOf` has the places as the machines say them and is a valid shape, and `requestOf` asks for a place of the type that the action names. | prove |
| `nodes-history` | An action has its machines until it is done, over many events: its number is no other's, a machine that is somebody's stays so until it is released, and one that went and came back is not given again before then. | prove, with the release that `impl.Pool` does when a machine goes as part of the step |
| `nodes-whole-machine` | `impl.Pool` asks for the action on each machine with all of that machine's devices, so that nothing else runs there. | restructure, as `names-to-numbers`, then prove that `Asked.all` asks for all. Tested meanwhile: `pool-alone` in [tested/Pool.md](tested/Pool.md) |
| `strikes-counted` | `impl.Pool` counts a machine just if it went away while it ran the action, and asks before each run. | tested: `not-again` in [tested/Pool.md](tested/Pool.md) |
| `nodes-wait-asked` | `impl.Pool` asks `Nodes.State.look` while an action waits for machines, with the time that it is, and answers `UNAVAILABLE` when that says to give up. The clock does not go back. | tested: `nodes-wait` in [tested/Pool.md](tested/Pool.md). The clock is assumed |
| `nodes-stall` | An action that has its machines begins some time. It may not: while it waits for one machine it has the others, and eight older actions may hold devices there. | defect: its machines are to be held whatever others hold |
| `nodes-least-busy` | The machines that an action gets have little else to do. | quality |
| `group-driver` | `impl.Pool` takes each step of `Pool.Group` with a lock and does what the effects say. | tested: `impl.Driver`, as `pool-lock`. [tested/Pool.md](tested/Pool.md) |
| `group-events` | The events are true: the count, that a machine is ready when a line has the action, that `lost` comes for each machine that goes, and what a machine said. A machine `failed` also if the action never got to run there, such as for a missing blob. | restructure: what came of an action as a function to `Said`, and prove that; test the rest |
| `group-machines` | A machine that is told to begin runs the action, one that is told to stop ends it, and each says something in the end. | tested for lines in this process: [tested/Pool.md](tested/Pool.md). Still to test with `process` |
| `combine-reads` | `impl.Combine` reads how the action ended from the results of the machines. | prove |
| `combine-joins` | The logs and what a test left are those of all machines. | restructure: joining as a function of the blobs, and prove it |
| `worker-messages` | The messages between the server and its workers (`impl.Workers`). | restructure: both ends as state machines, and prove that they agree |

## The shared driver

`pool-lock` and `group-driver` say the same of two places: a step is taken with a lock, and what it says is to be done is done before
the next step. `impl.Driver` is the one function for that, about twenty lines, which both use. It stays unproved, as it is about
threads, and is tested for both at once. The machines of a platform (`Gangs` in `impl.Pool`) and the input files that are kept
(`impl.Shared`) have locks of their own still.
