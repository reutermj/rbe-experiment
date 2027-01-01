# What each file of the server rests on

Every Lean file of the server, below `impl/` but for its proofs and the assembly, with what stands behind it. The build fails
if a file is not here (`//tests/checks:coverage_test`), so a new file cannot come without somebody saying which it is. The check
knows the directories `impl/`, `impl/Pool/`, `impl/Sha256/` and `impl/Storage/`: a new one is to be added to it by hand. It
checks that the files and tests named are there, and not that they say or test anything of the file.
`//tests/checks:coverage_fails_test` shows that it complains.

- **proved**: what it decides is stated in the file named, and proved.
- **tested**: it is about threads, sockets, files or processes, or puts the proved parts together. The test named runs it. What
  the test checks is a statement in [tested/](tested) where it says so, and else only what the test's own text says.
- **unproved**: it decides something without threads or files, and nothing is proved of it yet: the test named is all there is.
  That is a debt.
- **test**: it is a test.

A file that decides something belongs in the first group.

| File | Rests on | Where |
|---|---|---|
| impl/ActionCache.lean | proved | spec/claims/Claims.lean |
| impl/Affinity.lean | proved | spec/claims/Affinity.lean |
| impl/AffinityTest.lean | test | |
| impl/Bytes.lean | unproved | //impl:messages_test |
| impl/Cache.lean | tested | //impl:cache_test |
| impl/CacheTest.lean | test | |
| impl/Combine.lean | tested | //impl:combine_test, //tests/e2e:bazel_9_nodes_test |
| impl/CombineTest.lean | test | |
| impl/Driver.lean | tested | //impl:pool_fuzz_test, spec/tested/Pool.md |
| impl/Execution.lean | tested | //impl:execution_test |
| impl/ExecutionMessages.lean | unproved | //impl:execution_test |
| impl/ExecutionTest.lean | test | |
| impl/Files.lean | tested | //impl:execution_test |
| impl/Frames.lean | tested | //impl:shards_test, //impl:workers_test |
| impl/Grpc.lean | tested | //impl:cache_test |
| impl/Hex.lean | unproved | //impl:cache_test |
| impl/Hpack.lean | unproved | //impl:hpack_test |
| impl/HpackTables.lean | unproved | //impl:hpack_test |
| impl/HpackTest.lean | test | |
| impl/Http2.lean | unproved | //impl:http2_test |
| impl/Http2Test.lean | test | |
| impl/Inputs.lean | proved | spec/claims/Claims.lean |
| impl/Main.lean | tested | //tests/e2e:bazel_9_cache_test |
| impl/Messages.lean | unproved | //impl:messages_test |
| impl/MessagesTest.lean | test | |
| impl/Nodes.lean | proved | spec/claims/Claims.lean, spec/claims/Waiting.lean |
| impl/NodesTest.lean | test | |
| impl/Outputs.lean | proved | spec/claims/Claims.lean |
| impl/Placement.lean | proved | spec/claims/Claims.lean |
| impl/PlacementTest.lean | test | |
| impl/Platform.lean | unproved | //impl:pool_test |
| impl/Pool.lean | tested | //impl:pool_test, //impl:pool_fuzz_test, spec/tested/Pool.md |
| impl/Pool/Steps.lean | proved | spec/claims/Claims.lean, spec/claims/Lost.lean, spec/claims/Waiting.lean |
| impl/PoolFuzzTest.lean | test | |
| impl/PoolTest.lean | test | |
| impl/Schedule.lean | proved | spec/claims/Claims.lean |
| impl/ScheduleTest.lean | test | |
| impl/Sha256.lean | proved | spec/claims/Claims.lean |
| impl/Sha256/Blocks.lean | proved | spec/claims/Claims.lean |
| impl/Sha256Test.lean | test | |
| impl/ShardServer.lean | tested | //impl:shards_test |
| impl/Shards.lean | proved | spec/claims/Claims.lean |
| impl/ShardsTest.lean | test | |
| impl/Shared.lean | proved | spec/claims/Claims.lean |
| impl/Socket.lean | tested | //impl:cache_test |
| impl/Storage.lean | proved | spec/claims/Claims.lean |
| impl/Storage/Threads.lean | proved | spec/claims/Claims.lean |
| impl/Store.lean | proved | spec/claims/Claims.lean |
| impl/Workers.lean | tested | //impl:workers_test |
| impl/WorkersTest.lean | test | |
