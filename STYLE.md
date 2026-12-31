# Style guide

What the code that people review should look like, section by section. The build checks the proofs, so
what is left to people is whether the statements are the right ones. This guide is about that.

Rules marked *(open)* are not followed everywhere yet: see [the end](#where-we-do-not-follow-this-yet).

## Which code is for review

| | What has to be right | Checked by |
|---|---|---|
| Properties: `prop_` and `witness_` functions | That they say what we require | People |
| What properties call: models, helpers | That a wrong one would show | `#pins`, and people for the exceptions in `checks/Checks.lean` |
| What ties the server to the models: `impl/Claims.lean` | The statements, above all what they assume | People |
| What proofs take for granted: `asm/X86.lean`, C functions, `Cache.lean`'s `Steps` | That it describes the real thing | People, and tests |
| Proofs | Nothing | Lean |

## Where a requirement goes

Ask who would object if a server broke it. The first answer that fits decides, except that 4 wins over 2
where both fit:

1. **REAPI's or ByteStream's text does**, as a MUST or a plain statement. `reapi/`, below the quote. The
   test: *every* correct REAPI server satisfies it, and not only ours.
2. **Bazel does**, by its source, though REAPI allows it. `clients/bazel/`, citing the file and
   function. The test: a supported Bazel fails, warns, or does needless work against a server that breaks
   it.
3. **Another standard does.** A directory named after it: `protobuf/` for its encoding guide, `grpc/` for
   its status codes.
4. **Only we do.** `server/`: what REAPI says a server SHOULD do, our pick where it says MAY, limits, what
   is evicted, that our calls succeed where REAPI lets them fail, and what we do not support. Where
   Bazel is why we follow a SHOULD, or why a call should succeed, the comment says so.
5. **Two of our models would disagree.** Beside the more detailed one, such as
   `model/cluster/Cas/Properties.lean`: clients cannot tell it from the simpler one.
6. **Nobody, but a property calls it.** That is a helper. What it means goes in `Helpers.lean`, in the
   directory named after the file that uses it, such as `reapi/Cas/Helpers.lean`.
7. **Nobody could tell from any answer**, such as time or copies. A test or a measurement, whose comment
   says why it is no property.
8. **Nobody at all.** Leave it out.

If the models cannot express it yet, write it down in the module it will belong to, under
`Not modelled yet`, with its source.

Whatever goes wrong with a real client, or turns out different than we thought, takes the same way
into the spec. A fix and a test alone are not enough.

## How much to require

Every property gets two questions. Answer each with an example and not with a feeling:

- **Too much?** Describe a good server that breaks the property. If there is one, the property is too
  strong, or is in the wrong place. What a good server is depends on the directory: in `reapi/`, any that
  the text allows; in `clients/bazel/`, one that every version we support works with, without a failure
  or a warning; in `server/`, one we would gladly run.
- **Too little?** Describe a server we would not run that satisfies every property. If there is one,
  something is missing. The `review-properties` skill is a search for one.

A property can be both. The words of the source mostly decide:

| The source says | We require |
|---|---|
| MUST | It, in full |
| SHOULD | It, in `server/`, and say "We take that as a MUST". Or a weaker form, or nothing: then quote it there and say why |
| MAY | Nothing in `reapi/`. If somebody relies on our pick, that is a rule of `server/`; if not, nothing |
| An error, without a code | That the call fails, not with which code |
| A list, without an order | What is in it, not the order or how often |
| "Some time", "large", "if necessary" | What anyone could hold a server to: an order, such as oldest first, and no number |
| Nothing | Nothing, or a rule of `server/` |

Then:

- **`reapi/` says what an answer means, not that there is one.** Any call may fail, for lack of space for
  one. So: "if the call succeeds, then…". It requires success, or one error in particular, only where the
  text promises that, such as for empty blobs. That our calls succeed is a rule of `server/`.
- **What we do not support** is a rule too, in a section of that name in `server/`: quote what REAPI allows,
  say what we answer instead, and how we know that no client notices.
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
  `google/bytestream/bytestream.proto` in [googleapis](https://github.com/googleapis/googleapis). The quotes
  were last compared with the commits
  [034bc98](https://github.com/bazelbuild/remote-apis/tree/034bc9824afeab094f450f8696e9fb133881f918) and
  [376e6be](https://github.com/googleapis/googleapis/tree/376e6be375320fe2b5c3539e2de10752406fff4b).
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
- A number that the source gives is written into one property, such as `grpc/`'s
  `prop_status_codes_have_their_numbers`; all others use its name. If none has it, a wrong constant in the
  model is wrong in every property too, and nothing shows it.
- Where the API leaves a choice to the server, make the choice an input.
- A helper that properties rely on needs a property of its own, best one that pins it. For one with a loop,
  say what it does with nothing, and with one more. One without a loop that decides something, such as `index_key_equal`, is
  pinned too, though its property repeats the body: a change that drops a part, or is wrong for some input
  alone, then has to be made twice. A witness is not enough for that. Only what puts a call or a value
  together, such as `read_whole`, is read instead, and listed in `checks/Checks.lean`.
- Weakening a property for `reapi/` leaves the strict form to be said in `server/`. Look for each server that
  the old one caught.
- Every function a property calls is pinned, or is an exception to `#check_pins` in
  `checks/Checks.lean`. Do not add an exception to get a build through: a proof of `#pins` that gets stuck
  may have found a gap. What a caller has to see to goes in `when`.
- When a bad implementation gets past the properties, close the gap and not the example: a witness
  with 3 messages does not cover 4. Prefer a property for every input, by induction if need be.

Changing a property, or a model or helper a property uses, needs a review with the
`review-properties` skill before the change is done. That includes a change made to get a proof
through: never weaken a property for that. If a property turns out to be false, stop and say so.
So does changing a quote, or a comment that admits what a property leaves out. Other comments and layout
need no such review.

### Files of properties

In order: what the file is about, and what of the text it leaves out; then a `/-! ## … -/` section for each
call, in the order a client makes them. A witness comes right after the property it is for. What helpers
mean is in `Helpers.lean`, as above.

## Models

- The simplest C that gives right answers. Speed does not matter, and neither do limits of real machines.
- Calls, messages and fields have REAPI's names. Say which fields are left out, and why that is safe.
- Comments say what a function is for and what it assumes. What REAPI requires is said in `reapi/`,
  once.
- `export` marks what is not a helper: the calls of the API, and what the server does by itself, such as
  evicting.
- Lean only where C cannot say it, such as a map without a layout. Such a definition needs a comment that
  says what it means and why it is not C, and the same review as a property.
- Vocabulary for properties, such as `read_whole` and histories of events, is in a file of its own beside
  the model, such as `model/service/Cas/History.lean`, as proofs about the model use it too. What only
  properties use, such as `results_agree_at`, is above the first of them.

## C

- Lines have at most 100 columns, in Lean that people review too. Proofs may take about 120. A signature
  wraps after a comma, with four spaces; an expression wraps before `&&`, `||`, `?` and `:`, with four
  more than its statement.
- Functions of ours are `snake_case`, with the subject first: `index_has`, `cas_evict`. REAPI's keep
  their case. Constants are `UPPER_CASE`.
- The largest value of a type is written in hexadecimal, `0xffffffff`; other numbers as their source does.
- Counts are `uint32_t` for lists in messages and histories of calls, and `uint64_t` for bytes and what the
  server stores.
- A comment says what the code cannot: why, what is assumed, what is left out. It uses plain words and
  whole sentences.

## Proofs

Nobody has to read a proof, but somebody has to repair it.

- Prove properties with `#property`, witnesses with `#witness`, and that properties say enough with
  `#pins`, in a `Proofs.lean`.
- No `sorry`, `axiom`, `native_decide` or `bv_decide`: `#check_api` rejects them.
- For each C function with a loop, one lemma says what it computes, in terms of lists and numbers. Only
  that lemma has invariants and `case vc…`; properties are proved from such lemmas. *(open)*
- A second loop of the same shape gets a lemma for both, such as `same_searches`. *(open)*
- A lemma that others build on has a comment saying what it states. Name it after that: `index_has_iff`.
- Over about 60 lines, look for a lemma inside it. *(open)*
- No warnings, and no option set without a comment that says why. *(open)*
- What is proved of the server's code is stated in `impl/Claims.lean`, in words that a reader can follow
  from there alone. A theorem that matters and is not there does not count as shown.
- A proof that takes gigabytes or minutes is a mistake in the proof, usually Lean's kernel computing
  with something large. Split it into lemmas about variables rather than give it more memory.
- Witnesses run in Lean's kernel, where one SHA-256 takes seconds. Use digests written out by hand
  where the hash does not matter.
- Assembly and other fast code has to be proved equal to its spec. Tests do not replace the proof.
- Add every new module under `reapi/`, `clients/`, `protobuf/`, `server/`, `model/` and `asm/`, except
  tests, and those of `impl/` that are proved, to `checks/Checks.lean`, both to the imports and to
  `#check_api`. Nothing checks yet that none is missing.

## Where we do not follow this yet

Too weak:

- Nothing says which calls count as uses, so which blobs stay: `server/Eviction.lean` has the four SHOULDs
  that this is about. It takes a model with both the calls and what is evicted.
- Calls that overlap are not modelled. `server/Cas.lean` says that good uploads succeed. The server's may
  fail when others keep taking the room it made.
- `bazel_common_version` is not pinned: what it leaves in `version` when it fails is open.

Proofs:

- `server/Eviction/Proofs.lean` proves two properties with loops directly, in 55 and 103 lines.
- `impl/Storage/Model/Proofs.lean` has two theorems of 120 lines and more.
- The loops of `cas_has_all`, `cas_has_all_trees`, `digests_contain` and `cas_events_evict` each have a proof
  of their own.
- Unused arguments and variables still give warnings, and nothing turns warnings into errors.
