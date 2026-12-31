# rbe-experiment

An exploration of a remote build execution backend for Bazel, written spec first in Lean. The specs
are in C syntax, through [cstyle-lean](https://github.com/reutermj/cstyle-lean), and everything
builds with Bazel and [rules_lean](https://github.com/reutermj/rules_lean).

So far there is a remote cache that Bazel can use. Its storage calls are specified and proved; the
rest of the server is tested, and still to be proved.

## Layout

| Path | What it is |
|---|---|
| [reapi/](reapi) | What the Remote Execution API requires: properties, each quoting the API's text |
| [clients/bazel/](clients/bazel) | What Bazel 9 and 10 require beyond that: properties, each citing Bazel's source |
| [model/service/](model/service) | The server as clients see it: the CAS, the action cache, capabilities, and SHA-256 |
| [server/](server) | What we require ourselves: what REAPI leaves to a server, and what is evicted |
| [model/storage/](model/storage) | What one server keeps in memory, and what it evicts |
| [model/cluster/](model/cluster) | The CAS over several shards, and the proof that clients cannot tell it from one store |
| [grpc/](grpc) | The numbers of gRPC's status codes |
| [protobuf/](protobuf), [model/wire/](model/wire) | Protobuf's wire format: its properties, and the decoder and encoder |
| [impl/](impl) | The server: the store and SHA-256, proved to match the model, then HTTP/2, gRPC and messages |
| [asm/](asm) | SHA-256 with the processor's SHA instructions: the assembly, and the proof that it is right |
| [e2e/](e2e) | Bazel run against the server |
| [checks/](checks) | Fails the build if a proof is missing or relies on anything but Lean's standard axioms |

## Reading it

Start with [model/service/Cas.lean](model/service/Cas.lean), then
[reapi/Cas.lean](reapi/Cas.lean), [model/cluster/Cas.lean](model/cluster/Cas.lean) and
[model/cluster/Cas/Properties.lean](model/cluster/Cas/Properties.lean). The action cache is in
[model/service/ActionCache.lean](model/service/ActionCache.lean) and
[reapi/ActionCache.lean](reapi/ActionCache.lean). What every correct server does is in `reapi/`, and what
only ours promises in `server/`: [server/Cas.lean](server/Cas.lean),
[server/ActionCache.lean](server/ActionCache.lean), [server/Eviction.lean](server/Eviction.lean) and
[server/Uses.lean](server/Uses.lean).

A property is a C function returning `bool`; the build proves that it returns `true` for every
argument. What needs review is the C: whether the properties say what the API's text does, and
whether the model leaves anything out. The proofs, in the files named `Proofs.lean`, are checked by
Lean and can be skipped.

[impl/Claims.lean](impl/Claims.lean) says what is proved of the server's own code, and what is not. Its
statements need the same review. [STYLE.md](STYLE.md) says what belongs where and how much to require, and
[AGENTS.md](AGENTS.md) how to work on it.

## Not modelled yet

- Calls that overlap, messages between hosts, and crashes: a call reaches its shard and returns at
  once.
- What a `Tree`, the listing of an output directory, refers to: the action cache's properties hold for
  any way of decoding it.
- The memory that uploads in progress take, which has no limit yet.
- Compression, instance names, and digest functions other than SHA-256.
- How each message is encoded, and resource names, which the server has all the same.
- Execution, which the server does not have either.

## Building

```sh
./bazel test //...       # check every proof and run the tests
./bazel run //:gazelle   # after adding a file or changing imports
```

The first build compiles Lean itself.

For VS Code, install [elan](https://github.com/leanprover/elan) and the Lean 4 extension, run
`lake build` once, and open this directory as the workspace folder. The Lake files are there for the
editor alone: Bazel is the build, and they pin the same cstyle-lean commit as `MODULE.bazel`.
[editors/vscode](editors/vscode) highlights the C in these files as C.

## Running the server

```sh
./bazel build -c opt //impl:server
bazel-bin/impl/server --log                       # listens on 127.0.0.1:8980
bazel build //... --remote_cache=grpc://127.0.0.1:8980   # in another workspace
```

It is a remote cache, without remote execution. It keeps everything in memory, loses it when it stops, and
has no authentication. `--memory=GIB`, 4 by default, limits what it stores: once that is full, it evicts
what was not used for longest. The process takes up to about a third more, and uploads in progress come on
top. [server/Eviction.lean](server/Eviction.lean) specifies what is evicted, and
[server/Uses.lean](server/Uses.lean) what counts as a use.

Its store, its action cache, its eviction and its SHA-256 are proved to do what the models do, and
what it stores to stay within the limit however its threads interleave. The network and message
layers, and what puts the parts together, are only tested so far.
`./bazel test //e2e:all` has real Bazels, 9 and 10, fill the cache and build from it.
