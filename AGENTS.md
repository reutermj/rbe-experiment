# rbe-experiment

A remote build execution backend for Bazel, written spec first in Lean. People review the specs,
which are C ([cstyle-lean](https://github.com/reutermj/cstyle-lean)); Lean checks the proofs.

## Scope

Only the calls Bazel makes, the way it makes them; Bazel's source decides. Anything else answers
`UNIMPLEMENTED`, or is not modelled. The first goal is a remote cache Bazel can use:
`FindMissingBlobs`, `ByteStream`'s `Read` and `Write`, the action cache and `GetCapabilities`. Bazel
never calls `BatchReadBlobs` or `BatchUpdateBlobs`.

Calls, messages and fields have REAPI's names, and so do the properties about them.

## Layout

- `reapi/`: what the Remote Execution API requires, as properties.
- `clients/bazel/`: what Bazel requires beyond REAPI, as properties that cite its source. They hold for
  every version of Bazel we support, now 9 and 10: the table in `Capabilities.lean` says at which
  releases the source was read. The `onboard-bazel-version` skill adds one.
- `server/`: what we require of the server ourselves, as properties: what it evicts, and when.
- `protobuf/`: what protobuf's encoding guide requires of the wire format, as properties.
- `model/wire/`: decoding and encoding messages.
- `model/service/`: the executable model of what clients see, one logical server.
- `model/storage/`: what one server keeps in memory, by name and size, and what it evicts. Clients cannot
  see it, and `model/service/` lets a server evict anything.
- `model/cluster/`: the same calls over several hosts, proved to look like the one server.
- SHA-256 is [cslib-frontier](https://github.com/cslib-community/cslib-frontier)'s spec of it.
  `model/service/Sha256.lean` only converts to and from the C types.
- `Proofs.lean` files, anywhere: proofs. No other file holds a proof.
- `checks/Checks.lean`: runs `#check_api`.
- `asm/`: assembly, written and proved in Lean. `Sha256.lean` is the program, as instructions whose
  meaning `X86.lean` gives; `Sha256/Proofs.lean` proves that running them compresses blocks as
  `impl/Sha256/Blocks.lean` does. The build prints the program to a `.S` file.
  - Trusted: that `X86.lean` describes and prints each instruction as Intel's manual does, and that
    `sha256.c` does what `Sha256/Call.lean` says of it. `//impl:sha256_test` runs both, which is no
    proof. Keep them small, and check every instruction added against the manual.
- `impl/`: the server, plain Lean.
  - Proved: `Store.lean`, the store and joining uploads, gives the model's answers, in parts too
    (`Store/Proofs.lean`), and `Sha256.lean` computes the spec's hash (`Sha256/Proofs.lean`).
    `Storage.lean`, the limit on memory and eviction: what is stored never exceeds the limit, for any
    number of threads and any interleaving (`Storage/Proofs.lean`), and for calls one after another it
    holds what `model/storage/`'s index does, so `server/`'s properties hold (`Storage/Model/Proofs.lean`).
    Not proved: which entries go when calls overlap, and that an upload never fails then because others
    keep taking the room it made. A test with eight threads sees none fail.
    Decoding a hash's digits eight at a time (`Hex.lean`) is decoding each (`Messages/Proofs.lean`).
  - Tested only: HTTP/2 (`Http2.lean`, `Hpack.lean`), gRPC (`Grpc.lean`), the messages
    (`Messages.lean`, whose fast paths a test compares with its general decoder), and the action
    cache (`Cache.lean`). The model has the action cache, but the server is not yet proved
    to be it, and `tree_of` leaves open what a `Tree` refers to.
  - `GetCapabilities` encodes what the model's returns, so there is one place to change it.
  - Trusted: `Cache.lean`'s instance of `Storage.Steps`, that each step runs under its lock as
    `Storage.lean` says. Keep it to that. And what an entry takes besides its data (`overhead`), which
    was measured.
  - Trusted: `socket.c`, which does what the comments in `Socket.lean` say. Each connection has a
    thread, which waits in its calls: Lean's own sockets pass every byte through one thread for all.
  - A connection's thread moves bytes. Work of more than about 10 µs goes to other threads, with
    `Grpc.answering` or a `Task`, and `Waker` tells the connection's thread that a reply is there.
  - Only `Main.lean` does network I/O. Keep it so: the rest can be specified then.
- `e2e/`: tests that run Bazel against the server, one for each major version we support.

## Implementation

- Write the server in Lean, networking and decoding included, and prove that it meets the spec.
- Try 64-bit arithmetic on eight bytes at once before assembly, as in `Hex.lean`: it is about as fast
  for short inputs, works on every processor, and adds nothing to trust.
- Move a part to assembly only once it is both hot, by measurement, and stable, such as SHA-256.
  Prove it equal to the Lean version, or to the spec, so that nothing that calls it changes.
- Give every buffer a limit, and prove that no client can make the server exceed it.
- Call C only for what Lean cannot do, such as a system call its library lacks. Keep such a function
  tiny, and state what the proofs assume of it. Prefer proposing the missing piece to Lean.
- Measure before making something faster.
- Lean never updates in place what several threads can reach, such as a value in a `Mutex`: every
  change copies the array or table it is in. Keep shared tables small, as `Cache.lean`'s parts are.
- Take what all threads share as a borrowed argument (`@&`), and do not put it into objects made for each
  call: counting references to one object from eight threads halved the rate of `FindMissingBlobs`.
- Measure with small blobs, many of them and several connections too, not only with one large blob.
- A proof that takes gigabytes or minutes is a mistake in the proof, usually Lean's kernel computing
  with something large. Split it into lemmas about variables rather than give it more memory.

## Properties

A property is a C function named `prop_…` that returns `true` when a requirement holds. The build
proves that it does for every argument. The proof cannot change that statement, so **the C is what
has to be right**: a property that says too little passes just as well as a good one.

- Quote the API text a property comes from above it, word for word, naming the RPC or message. The
  text is `build/bazel/remote/execution/v2/remote_execution.proto` in
  [bazelbuild/remote-apis](https://github.com/bazelbuild/remote-apis). Then say in a sentence what
  the property adds to the quote, if anything.
- One requirement per property.
- An early `return true` is a case the property says nothing about. Show that real cases get past
  each one, with a `witness_…` function (a concrete case the build runs), or with a property
  without that early return.
- A helper that properties rely on, such as `digest_matches`, needs a property of its own that says
  what it does. Otherwise a broken helper passes along with every property that calls it.
- Together, the properties of a function have to leave only one, and `#pins` proves that they do. Every
  function a property calls is pinned, or is an exception to `#check_pins` in `checks/Checks.lean`.
  Do not add an exception to get a build through: a proof of `#pins` that gets stuck may have found a
  gap. Where the API leaves a choice, use `upto`; what a caller has to see to goes in `when`.
  - Say when input is accepted, and not only what follows when it is.
  - Make every argument an input: a position other than 0, a variable or buffer that held something.
  - Say what stays unchanged, on refusal and outside the bytes written.
  - Write numbers the spec gives, such as limits, into the property. A constant of the model's is
    wrong in both places at once.
- When a bad implementation gets past the properties, close the gap and not the example: a witness
  with 3 messages does not cover 4. Prefer a property for every input, by induction if need be.
- Use an arbitrary history of events where a requirement holds only of states a store can reach.
- Where the API leaves a choice to the server, make the choice an input. Do not require what the
  API only allows.
- Properties, models and the helpers they call are C. A Lean definition among them needs a reason,
  a comment saying what it means, and the same review as a property.

### Surprises

Whatever goes wrong with a real client, or turns out different than we thought, ends up in the spec, and
not in a fix and a test alone. Decide where it belongs:

- REAPI says it, and no property did: a property in `reapi/`.
- Only the client's code says it: a property in `clients/`, citing that code.
- The model cannot express it yet, such as how long blobs are kept: write the requirement down in the
  module it will belong to, as `Not modelled yet`, with its source.
- No proof can see it, such as a copy that costs time and changes no answer: a test, whose comment says
  why it is only a test. Show that the test fails without the fix.

Changing a property, or a model or helper a property uses, needs a review with the
`review-properties` skill before the change is done. That includes a change made to get a proof
through: never weaken a property for that. If a property turns out to be false, stop and say so.

## Proofs

- Prove properties with `#property`, witnesses with `#witness`, and that properties say enough with
  `#pins`, in a `Proofs.lean`.
- No `sorry`, `axiom`, `native_decide` or `bv_decide`: `#check_api` rejects them.
- Add every new module under `reapi/`, `clients/`, `protobuf/`, `model/` and `asm/`, except tests, and those of `impl/`
  that are proved, to `checks/Checks.lean`, both to the imports and
  to `#check_api`. Nothing checks yet that none is missing.
- Witnesses run in Lean's kernel, where one SHA-256 takes seconds. Use digests written out by hand
  where the hash does not matter.
- Assembly and other fast code has to be proved equal to its spec. Tests do not replace the proof.

## Building

- `./bazel test //...` checks everything; it has to pass before a commit.
- `./bazel run //:gazelle` after adding a file or changing imports.
- Lake is for editors, and for pinning Lean packages: Bazel reads them from `lake-manifest.json`.
  `lakefile.toml` and `MODULE.bazel` pin the same cstyle-lean commit.
- After changing a package's version, run `lake update` and `./bazel run @lake_lock//:lock`. Lean,
  rules_lean, cstyle-lean and cslib-frontier have to agree on the Lean version.
- For the editor, download the built Mathlib modules cslib-frontier needs, about 950 of them, which
  otherwise compile for a while, then build the rest:

  ```sh
  lake exe cache get Mathlib.Algebra.BigOperators.Fin Mathlib.Tactic.Ring \
    Mathlib.Data.Fin.Tuple.Take Mathlib.Data.List.Lex Mathlib.Data.Nat.Size
  lake build
  ```

## Skills

Skills are in `.skills/`, which `.claude/skills` and `.agents/skills` link to. `CLAUDE.md` links to
this file. Edit the originals.
