# rbe-experiment

An exploration of a remote build execution backend for Bazel, written spec first in Lean. The specs
are in C syntax, through [cstyle-lean](https://github.com/reutermj/cstyle-lean), and everything
builds with Bazel and [rules_lean](https://github.com/reutermj/rules_lean).

So far there is a remote cache that Bazel can use. Its storage calls are specified and proved; the
rest of the server is tested, and still to be proved.

## Layout

| Path | What it is |
|---|---|
| [reapi/Cas.lean](reapi/Cas.lean) | What the Remote Execution API requires: properties, each quoting the API's text |
| [model/service/](model/service) | The CAS as clients see it: one store, and SHA-256 |
| [model/cluster/](model/cluster) | The CAS over several shards, and the proof that clients cannot tell it from one store |
| [protobuf/](protobuf), [model/wire/](model/wire) | Protobuf's wire format: its properties, and the decoder and encoder |
| [impl/](impl) | The server: the store and SHA-256, proved to match the model, then HTTP/2, gRPC and messages |
| [asm/](asm) | SHA-256 with the processor's SHA instructions: the assembly, and the proof that it is right |
| [e2e/](e2e) | Bazel run against the server |
| [checks/](checks) | Fails the build if a proof is missing or relies on anything but Lean's standard axioms |

## Reading it

Start with [model/service/Cas.lean](model/service/Cas.lean), then
[reapi/Cas.lean](reapi/Cas.lean), [model/cluster/Cas.lean](model/cluster/Cas.lean) and
[model/cluster/Cas/Properties.lean](model/cluster/Cas/Properties.lean).

A property is a C function returning `bool`; the build proves that it returns `true` for every
argument. What needs review is the C: whether the properties say what the API's text does, and
whether the model leaves anything out. The proofs, in the files named `Proofs.lean`, are checked by
Lean and can be skipped. [AGENTS.md](AGENTS.md) has the rules for changing any of this.

## Not modelled yet

- Calls that overlap, messages between hosts, and crashes: a call reaches its shard and returns at
  once.
- Size limits, running out of space, compression, instance names, and digest functions other than
  SHA-256.
- How each message is encoded, resource names, the action cache and capabilities, which the server
  has all the same.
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

It is a remote cache, without remote execution. It keeps everything in memory until it stops, never
evicts, and has no authentication. Its store and its SHA-256 are proved to do what the model does;
the network and message layers and the action cache are only tested so far.
`./bazel test //e2e:cache_test` has a real Bazel fill the cache and build from it.
