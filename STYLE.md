# Style guide

What the code that people review should look like, section by section. The build checks the proofs, so
what is left to people is whether the statements are the right ones. This guide is about that.

Rules marked *(open)* are not followed everywhere yet: see [the end](#where-we-do-not-follow-this-yet).

## Which code is for review

| | What has to be right | Checked by |
|---|---|---|
| Properties: `prop_` and `witness_` functions | That they say what we require | People |
| What properties call: models, helpers | That a wrong one would show | `#pins`, and people for the exceptions in `checks/Checks.lean` |
| What ties the server to the models: the main theorems of `impl/` and `asm/` | Their statements, above all what they assume | People *(open)* |
| What proofs take for granted: `asm/X86.lean`, C functions, `Cache.lean`'s `Steps` | That it describes the real thing | People, and tests |
| Proofs | Nothing | Lean |

## Where a requirement goes

Ask who would object if a server broke it. The first answer that fits decides:

1. **REAPI's or ByteStream's text does.** `reapi/`, below the quote. The test: *every* correct REAPI
   server satisfies it, and not only ours.
2. **Bazel does**, by its source, though REAPI allows it. `clients/bazel/`, citing the file and
   function. The test: a supported Bazel fails, warns, or does needless work against a server that breaks
   it.
3. **Protobuf's guide does.** `protobuf/`.
4. **Only we do.** `server/`: limits, what is evicted, what we refuse because Bazel never asks for it,
   and our pick where REAPI says MAY.
5. **Two of our models would disagree.** Beside the more detailed one, such as
   `model/cluster/Cas/Properties.lean`: clients cannot tell it from the simpler one.
6. **Nobody, but a property calls it.** That is a helper. What it means goes last in the file that uses
   it, under `What the helpers mean`.
7. **Nobody could tell from any answer**, such as time or copies. A test or a measurement, whose comment
   says why it is no property.
8. **Nobody at all.** Leave it out.

If the models cannot express it yet, write it down in the module it will belong to, under
`Not modelled yet`, with its source.

Whatever goes wrong with a real client, or turns out different than we thought, takes the same way
into the spec. A fix and a test alone are not enough.

## How much to require

Every property gets two questions. Answer each with an example and not with a feeling:

- **Too much?** Describe a server we would gladly run that breaks the property. If there is one, the
  property is too strong, or is in the wrong place: a rule of ours in `reapi/`.
- **Too little?** Describe a server we would not run that satisfies every property. If there is one,
  something is missing. The `review-properties` skill is a search for one.

A property can be both. The words of the source mostly decide:

| The source says | We require |
|---|---|
| MUST | It, in full |
| SHOULD | It, and say "We take that as a MUST"; or leave it out, quote it, and say why |
| MAY | Nothing in `reapi/`. If somebody relies on our pick, that is a rule of `server/` |
| An error, without a code | That the call fails, not with which code |
| A list, without an order | What is in it, not the order or how often |
| "Some time", "large", "if necessary" | What anyone could hold a server to: an order, such as oldest first, and no number |
| Nothing | Nothing, or a rule of `server/` |

Then:

- **A number needs a reason.** Quote it, cite the code, or say that it is our choice. How much is
  evicted at once is tuning, so no property has it.
- **Models are exact, properties are not.** A model gives one answer where REAPI allows many. That is no
  over-specification as long as no property requires that answer.
- **Pin helpers, not freedoms.** `#pins` proves that only one function satisfies the properties. That is
  the goal for a helper such as `semver_at_least`. For a call it would force us to specify what REAPI
  leaves open: use `upto` for that, and never add a requirement only to get a pin through.
- **The server may do less than the model** only where a property allows it. The model never runs out of
  space, and the server can.

## Properties

A property is a C function named `prop_…` that returns `true` when a requirement holds. The build
proves that it does for every argument. The proof cannot change that statement, so **the C is what
has to be right**: a property that says too little passes just as well as a good one.

- One requirement each, in at most about 20 lines.
- Above it, in this order: the source and its words; what we make of them, if that is not the same; what
  each argument that stands for "any" is, such as `i`.
- Quote word for word, naming the RPC or message. The text is
  `build/bazel/remote/execution/v2/remote_execution.proto` in
  [bazelbuild/remote-apis](https://github.com/bazelbuild/remote-apis), and
  `google/bytestream/bytestream.proto` in [googleapis](https://github.com/googleapis/googleapis).
- The name is the requirement, as a sentence: `prop_<call or subject>_<what holds>`. It says what happens,
  such as `prop_Write_rejects_wrong_data`, and not what the property is about.
- An early `return true` is a case the property says nothing about. Show that real cases get past
  each one, with a `witness_…` function (a concrete case the build runs), or with a property
  without that early return.
- Refer to what clients see. Only `server/` and helpers' properties look inside a model.
- Take the state from an arbitrary history of events, where a requirement holds only of states that can be
  reached.
- Make every argument an input: a position other than 0, a variable or buffer that held something.
- Say when input is accepted, and not only what follows when it is. Say what stays unchanged, on refusal
  and outside the bytes written.
- Write numbers the source gives into the property. A constant of the model's is wrong in both places at
  once.
- Where the API leaves a choice to the server, make the choice an input.
- A helper that properties rely on needs a property of its own, best one that pins it.
- Every function a property calls is pinned, or is an exception to `#check_pins` in
  `checks/Checks.lean`. Do not add an exception to get a build through: a proof of `#pins` that gets stuck
  may have found a gap. What a caller has to see to goes in `when`.
- When a bad implementation gets past the properties, close the gap and not the example: a witness
  with 3 messages does not cover 4. Prefer a property for every input, by induction if need be.

Changing a property, or a model or helper a property uses, needs a review with the
`review-properties` skill before the change is done. That includes a change made to get a proof
through: never weaken a property for that. If a property turns out to be false, stop and say so.
Comments and layout need no such review.

### Files of properties

In order: what the file is about, if its name does not say; a `/-! ## … -/` section for each call, in the
order a client makes them; `## What the helpers mean`; the witnesses, each next to the property it is
for. Once helpers take more than a third of a file, they get a file of their own.
*(open)*

## Models

- The simplest C that gives right answers. Speed does not matter, and neither do limits of real machines.
- Calls, messages and fields have REAPI's names. Say which fields are left out, and why that is safe.
- Comments say what a function is for and what it assumes. What REAPI requires is said in `reapi/`,
  once.
- `export` marks what is not a helper: the calls of the API, and what the server does by itself, such as
  evicting.
- Lean only where C cannot say it, such as a map without a layout. Such a definition needs a comment that
  says what it means and why it is not C, and the same review as a property.
- Vocabulary that only properties need, such as `read_whole`, belongs with the properties. *(open)*

## C

- Lines have at most 100 columns. A signature wraps after a comma, with four spaces; an expression wraps
  before `&&`, `||`, `?` and `:`, with four more than its statement.
- Functions of ours are `snake_case`, with the subject first: `index_has`, `cas_evict`. REAPI's keep
  their case. Constants are `UPPER_CASE`.
- The largest value of a type is written in hexadecimal, `0xffffffff`; other numbers as their source does.
- Counts are `uint64_t`, except where REAPI or a message has something else. *(open)*
- A comment says what the code cannot: why, what is assumed, what is left out. It uses plain words and
  whole sentences.

## Proofs

Nobody has to read a proof, but somebody has to repair it.

- Prove properties with `#property`, witnesses with `#witness`, and that properties say enough with
  `#pins`, in a `Proofs.lean`.
- No `sorry`, `axiom`, `native_decide` or `bv_decide`: `#check_api` rejects them.
- For each C function with a loop, one lemma says what it computes, in terms of lists and numbers. Only
  that lemma has invariants and `case vc…`; properties are proved from such lemmas. *(open)*
- A lemma that others build on has a comment saying what it states. Name it after that: `index_has_iff`.
- Over about 60 lines, look for a lemma inside it. *(open)*
- No warnings, and no option set without a comment that says why. *(open)*
- A proof that takes gigabytes or minutes is a mistake in the proof, usually Lean's kernel computing
  with something large. Split it into lemmas about variables rather than give it more memory.
- Witnesses run in Lean's kernel, where one SHA-256 takes seconds. Use digests written out by hand
  where the hash does not matter.
- Assembly and other fast code has to be proved equal to its spec. Tests do not replace the proof.
- Add every new module under `reapi/`, `clients/`, `protobuf/`, `server/`, `model/` and `asm/`, except
  tests, and those of `impl/` that are proved, to `checks/Checks.lean`, both to the imports and to
  `#check_api`. Nothing checks yet that none is missing.

## Where we do not follow this yet

Too strong for where it is:

- `reapi/` has rules of ours, which other correct servers break. `prop_Read_refuses_a_limit` for positive
  limits; `prop_GetCapabilities_lists_only_SHA256` and `…_promises_no_other_version`;
  `prop_UpdateActionResult_returns_the_result`, where REAPI says MAY. They belong in `server/`.
- `prop_bazel_may_upload_large_blobs` in `clients/bazel/` says itself that 1 GiB is our choice.
- `prop_Write_rejects_uploads_that_are_not_whole` requires `INVALID_ARGUMENT`, where ByteStream says only
  that there is an error.
- `prop_Write_can_be_read` and `prop_UpdateActionResult_can_be_read` require success, where REAPI allows
  running out of space, and our server may when calls overlap. Only comments say so.

Too weak:

- No property gives the numbers of `INVALID_ARGUMENT` and `OUT_OF_RANGE`. With wrong ones in
  `model/service/Rpc.lean`, every proof still passes. A test notices the first, and nothing the second.
- Nothing says which calls count as uses, so which blobs stay. REAPI has it twice as a SHOULD, for
  `FindMissingBlobs` and `GetActionResult`. The server does it, and only the second is admitted as left
  out.
- `digest_equal`, `blob_equal`, `digests_contain` and `empty_blob` are not pinned, though the properties
  of nearly every call depend on them. That sizes are part of a digest is quoted in the model, and no
  property says it.
- Calls that overlap are not modelled.

In the wrong place, or missing:

- The main theorems of `impl/` and `asm/`, such as `memory_within_the_limit`, `verdict_eq` and
  `program_correct`, are inside `Proofs.lean` files, which we tell people to skip. Their statements have
  assumptions, such as uploads below 2^63 bytes. They belong together in one short file.
- Nearly half of `reapi/Cas.lean` is about helpers. `read_whole` and `digests_contain`, which only
  properties use, are in `model/service/Cas/History.lean`.
- `cas_run` counts in 32 bits, and `index_run` in 64.

Proofs:

- `server/Eviction/Proofs.lean` proves two properties with loops directly, in 55 and 103 lines.
- `impl/Storage/Model/Proofs.lean` has two theorems of 120 lines and more.
- Unused arguments and variables still give warnings, and nothing turns warnings into errors.
