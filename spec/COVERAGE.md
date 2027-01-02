# What each file of the server rests on

Every Lean file of the server, below `impl/` but for its proofs and the assembly, with what stands behind it. The build fails
if a file is not here (`//tests/checks:coverage_test`), so a new file cannot come without somebody saying which it is. The check
has the files of `impl/` and of every package below it but the proofs and the assembly: a new package has to say which its
sources are, as `impl/Pool/BUILD.bazel` does, and the build fails until it does. It checks that the files and tests named are
there, and not that they say or test anything of the file. It also checks that each file but the tests is among those that
`tests/checks/Checks.lean` has looked at for missing proofs. `//tests/checks:coverage_fails_test` shows that it complains.

The assembly, `impl/asm/`, is proved (`spec/claims/Claims.lean`, "SHA-256"), as far as Kraken describes the processor and
`spec/assumptions/LeanObject.lean` compiled Lean. What is made of the system's text about the processor is in
`spec/claims/Hashing.lean`. Reading that text from the system is not proved, and `//impl:sha256_test` runs all of it.

- **proved**: what it decides is stated in the file named, and proved.
- **in part**: some of what it decides is stated in the file of claims named, and proved, and the test named runs the rest. The
  file of claims says at the top of its section what is not proved. The list below the table says for each such file whether the
  rest has to be so, as it is about sockets, files, threads or processes, or decides something without them and is not proved
  yet: that is a debt, as with an unproved file.
- **tested**: it is about threads, sockets, files or processes, or puts the proved parts together. The test named runs it. What
  the test checks is a statement in [tested/](tested) where it says so, and else only what the test's own text says.
- **unproved**: it decides something without threads or files, and no file of claims says anything of it yet: the test named is
  all there is. That is a debt.
- **test**: it is a test.

A file that decides something belongs in the first group.

One of the unproved files has theorems below `impl/proofs/` that no file of claims states, and so they do not count as shown:
`impl/proofs/Bytes.lean` has three lemmas about `impl/Bytes.lean`.

| File | Rests on | Where |
|---|---|---|
| impl/ActionCache.lean | proved | spec/claims/ActionCache.lean, spec/claims/Fetched.lean |
| impl/Affinity.lean | in part | spec/claims/Affinity.lean, //impl:affinity_test |
| impl/Affinity/Key.lean | proved | spec/claims/Affinity.lean, spec/claims/Schedule.lean |
| impl/AffinityTest.lean | test | |
| impl/Bytes.lean | unproved | //impl:messages_test |
| impl/Cache.lean | tested | //impl:cache_test, //impl:room_test, //impl:shards_test, spec/tested/Room.md |
| impl/CacheTest.lean | test | |
| impl/Combine.lean | tested | //impl:combine_test, //tests/e2e:bazel_9_nodes_test |
| impl/CombineTest.lean | test | |
| impl/Driver.lean | tested | //impl:pool_fuzz_test, spec/tested/Pool.md |
| impl/Execution.lean | tested | //impl:execution_test, //impl:progress_test, //impl:shards_test, spec/tested/Progress.md |
| impl/ExecutionMessages.lean | unproved | //impl:execution_test, //impl:progress_test |
| impl/ExecutionTest.lean | test | |
| impl/Files.lean | tested | //impl:execution_test |
| impl/Frames.lean | tested | //impl:shards_test, //impl:workers_test |
| impl/Grpc.lean | in part | spec/claims/Room.lean, //impl:cache_test, //impl:pieces_test, //impl:progress_test, //impl:room_test |
| impl/Hex.lean | proved | spec/claims/Hex.lean |
| impl/Hpack.lean | unproved | //impl:hpack_test, //impl:pieces_test |
| impl/HpackTables.lean | unproved | //impl:hpack_test |
| impl/HpackTest.lean | test | |
| impl/Http2.lean | in part | spec/claims/Room.lean, //impl:http2_test, //impl:pieces_test, //impl:progress_test |
| impl/Http2Test.lean | test | |
| impl/Inputs.lean | proved | spec/claims/Inputs.lean |
| impl/Main.lean | tested | //tests/e2e:bazel_9_cache_test |
| impl/Messages.lean | in part | spec/claims/Hex.lean, //impl:messages_test |
| impl/MessagesTest.lean | test | |
| impl/Nodes.lean | in part | spec/claims/Machines.lean, spec/claims/Waiting.lean, //impl:nodes_test |
| impl/NodesTest.lean | test | |
| impl/Outputs.lean | proved | spec/claims/Outputs.lean |
| impl/OverheadTest.lean | test | |
| impl/PiecesTest.lean | test | |
| impl/Placement.lean | proved | spec/claims/Devices.lean, spec/claims/Schedule.lean |
| impl/PlacementTest.lean | test | |
| impl/Plain.lean | proved | spec/claims/Plain.lean |
| impl/Platform.lean | proved | spec/claims/Platform.lean, spec/claims/Affinity.lean, spec/claims/Queued.lean, spec/claims/Actions.lean, spec/claims/Lines.lean, spec/claims/Admitted.lean |
| impl/Pool.lean | tested | //impl:pool_test, //impl:pool_fuzz_test, //impl:progress_test, spec/tested/Pool.md, spec/tested/Progress.md |
| impl/Pool/Steps.lean | proved | spec/claims/Queued.lean, spec/claims/Actions.lean, spec/claims/Lines.lean, spec/claims/Admitted.lean, spec/claims/Lost.lean, spec/claims/Refused.lean, spec/claims/Statuses.lean, spec/claims/Waiting.lean, spec/claims/WhyNoWorker.lean |
| impl/PoolFuzzTest.lean | test | |
| impl/PoolTest.lean | test | |
| impl/ProgressTest.lean | test | |
| impl/Requested.lean | proved | spec/claims/Requested.lean, spec/claims/Inputs.lean |
| impl/Room.lean | tested | //impl:room_test, spec/tested/Room.md |
| impl/RoomTest.lean | test | |
| impl/Schedule.lean | proved | spec/claims/Schedule.lean |
| impl/ScheduleTest.lean | test | |
| impl/Setup.lean | proved | spec/claims/Listening.lean |
| impl/Sha256.lean | proved | spec/claims/Hashing.lean, spec/claims/Claims.lean |
| impl/Sha256/Blocks.lean | proved | spec/claims/Hashing.lean, spec/claims/Claims.lean |
| impl/Sha256Test.lean | test | |
| impl/ShardServer.lean | tested | //impl:shards_test |
| impl/Shards.lean | in part | spec/claims/Shards.lean, spec/claims/Addresses.lean, spec/claims/Fetched.lean, //impl:shards_test |
| impl/ShardsTest.lean | test | |
| impl/Shared.lean | in part | spec/claims/Shared.lean, //impl:execution_test |
| impl/Socket.lean | tested | //impl:cache_test |
| impl/Storage.lean | proved | spec/claims/Storage.lean |
| impl/Store.lean | proved | spec/claims/Claims.lean |
| impl/Workers.lean | tested | //impl:workers_test |
| impl/WorkersTest.lean | test | |

What is not proved of the files that are proved in part:

- `impl/Affinity.lean`. A debt: that each directory is read once for an action and no more than the limits say, and what is said
  to a caller who has left. Has to be so: that hashes do not collide, and what `impl/Execution.lean` and `impl/Pool.lean` do with
  what it says.
- `impl/Grpc.lean`. A debt: cutting what comes in into messages, and what becomes of a call with each event, so also that it does what
  `Room` in `spec/claims/Room/Rules.lean` decides. None of that needs threads.
  Has to be so: that replies which other threads make are sent, and that what a call holds is free again.
- `impl/Http2.lean`. A debt: all but what `Room` decides of a client's windows, so reading and writing frames, the state of each stream,
  and that the windows are kept to. None of it needs threads or files.
- `impl/Messages.lean`. A debt: all but reading a hash from its 64 digits, so decoding and encoding every message, and writing a
  hash as digits. None of it needs threads or files.
- `impl/Nodes.lean`. Has to be so: what `impl/Pool.lean` does with it on threads, and with which number it has a machine come.
- `impl/Shards.lean`. Has to be so: asking shards over sockets, trying again on another connection, and waiting
  for a turn, which are about sockets, locks and threads.
- `impl/Shared.lean`. Has to be so: that the files are as it knows them, that those are removed that it says, and that it asks after each
  file how much space is free and keeps fewer if what is kept is too much. All are about files.
