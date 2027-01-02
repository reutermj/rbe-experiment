# Style guide

What the code that people review should look like, section by section. The build checks the proofs, so
what is left to people is whether the statements are the right ones. This guide is about that.

Rules marked *(open)* are not followed everywhere yet: see [the end](#where-we-do-not-follow-this-yet).

## Which code is for review

| | What has to be right | Checked by |
|---|---|---|
| Properties: `prop_` and `witness_` functions | That they say what we require | People |
| What properties call: definitions, models | That they mean what their names and comments say | People, as they are short. Those that a model uses are also in what is proved of the server, which Bazel runs against |
| What is proved of the server's code: `spec/claims/` | The statements, above all what they assume, and the functions that they call | People |
| What tests check of it: `spec/tested/` | That it says what we want, and that the test checks it | People |
| What proofs take for granted: `spec/assumptions/`, [Kraken](https://github.com/AeneasVerif/kraken)'s model of the processor, C functions, `Cache.lean`'s `Steps` | That it describes the real thing | People, and tests |
| Proofs: all of `impl/proofs/` | Nothing | Lean |
| The server: the rest of `impl/` | That it runs, where no claim covers it | The claims, and tests |

## The order of the spec

| Layer | What it answers | Where |
|---|---|---|
| From outside | What the words and messages of others mean, and then the rules that others make | `spec/external/`, a directory for each source |
| Ours | Our own words, and then the rules that we make | `spec/requirements/` |
| The service | What each call does, in the simplest way | `spec/model/service/` |
| Detailed models | The same for several machines and for memory with a limit, with the rules about that | `spec/model/cluster/`, `spec/model/storage/`, and the files of `spec/requirements/` about them |
| Claims | That the real server does the same | `spec/claims/` |

- A word is defined where its owner's rules are: a `Digest` is REAPI's, so it is in `spec/external/reapi/Digest.lean`. A good upload is a
  word of ours, so it is in `spec/requirements/Upload.lean`, with the same namespace.
- Rules about what calls answer are about any server, or any coder for the wire format. They take one, as
  `bool prop_x(cas_server server, ...)`, and what it is, is a [header](#headers). So they can be read before our model, and do not use it.
- Nothing in `spec/external/` imports a model. So its rules can be used for another server, too.
- An idea that takes more than one condition to say has a definition: a C function with a name, such as `Upload.is_good`. Properties
  call it, and their comments use the same words.
- Names of definitions: a question with the answer yes or no begins with a verb, as in `Upload.is_complete` and `Upload.names_blob`. A
  value is a noun, as in `Digest.of` and `Blob.empty`. Neither has "a" or "the". Properties are sentences, and may.
- Definitions and helpers are in a namespace with the name of their file: `Upload` for `spec/external/reapi/Upload.lean`, and `Cas` also for
  the files in `Cas/`. The name is singular, and that of the type if they are about one: `Digest.is_same` compares two `Digest`s. So two
  files may use the same word, and a reader sees where to look. These have no namespace: types, the calls of a header, such as `Write`,
  properties, and constants in capitals. A file opens its own namespace, and writes the words of other files with theirs.
- What is in which file, in this order:
  1. Whose rule it is decides the folder, as in the table above.
  2. A file is about one thing and named for it, such as `Upload.lean`. Each definition says where it is from, or that it is our choice.
  3. What others need without the rules is in a file of its own: the messages of an API, which a model uses, its [header](#headers), and the
     histories that the rules of more than one file are about, such as `spec/external/reapi/Cas/History.lean`. What only the rules of one
     file need is in that file, above the first rule that uses it, such as `Cas.lists_as_missing` in `spec/external/reapi/Cas.lean`.
     *(open)*
- Where it can be done, say both halves: what happens if the definition holds, and what happens if it does not. Then a definition that
  is too narrow or too wide makes one of them false.

### Headers

What any server is, is a C header, `#header`, in a file of its own, such as `Server.lean`: an incomplete struct and the prototypes of its
calls. `spec/external/reapi/Cas/Server.lean` is an example, and the first to read.

- Between the braces are prototypes, each with a comment that says what the call does, who calls it, and what of a server it leaves as it
  was. What it has to answer is in the rules.
- Calls have the names and the messages of the API. The struct is the first parameter, `const` if a client cannot see that the call
  changes anything.
- What a rule needs and the API does not have is a call, too, if the server alone can do it, such as `evict_blob`. It comes after the
  API's calls, and its comment says that it is none of them, and what it stands for. Everything else that a rule needs is a C function
  above the rules, such as `Cas.read_whole`, which takes a `const cas_server *server` and uses the calls.
- A server that has more calls builds on the header of one that has fewer: `typedef cas_server action_cache_server;`. So a rule for the CAS
  is one for a server with an action cache.
- Our model's functions of the same names are in namespaces, `Cas.Write` and `Cluster.Write`, so that `Write` alone is always that of any
  server. `#provide cas_server with blob_map { ... }` says which functions are the calls of a type, in the model's `Server.lean`.
- Rules are about every value of the type. Where some cannot occur and a rule is false of them, `#provide` says which can, with `where`.
  Ours do not need it. It is not for making a proof easier.
- `#property p of T` proves a rule of one type, and `#check_api ... of T` in `tests/checks/Checks.lean` fails unless all rules are.

## Comments in the spec

A comment on a property or a definition is for someone who reads the file for the first time. In this order, with an empty line between:

1. **What it says**, in plain words and without the reasons. With more than one rule, number them, in the order of the code. Give a small
   example if the idea needs one. Say what an argument that stands for "any" is, such as `i`.
2. **Why.** Who says so, and the quote. For a rule of our own, begin with "Why: our choice" or "Why: Bazel needs it", so that it is plain
   what we could change.
3. **Not covered**, if there is something that a reader could think it says.

- A rule with a name and a quote of its own is a definition of its own. A definition made of several only puts them together, and its
  comment lists them, so that nobody has to look them up. An example that several of them share goes above the first.
- Write "if it is the last, it says so; if it is not, it does not" and not "just if".
- `spec/external/reapi/Upload.lean` and `spec/requirements/Cas.lean` are examples.

## Where a requirement goes

Ask who would object if a server broke it. The first answer that fits decides, except that 4 wins over 2
where both fit:

1. **REAPI's or ByteStream's text does**, as a MUST or a plain statement. `spec/external/reapi/`, below the quote. The
   test: *every* correct REAPI server satisfies it, and not only ours.
2. **Bazel does**, by its source, though REAPI allows it. `spec/external/bazel/`, citing the file and
   function. The test: a supported Bazel fails, warns, or does needless work against a server that breaks
   it.
3. **Another standard does.** A directory named after it: `spec/external/protobuf/` for its encoding guide, `spec/external/grpc/` for
   its status codes.
4. **Only we do.** `spec/requirements/`: what REAPI says a server SHOULD do, our pick where it says MAY, limits, what
   is evicted, that our calls succeed where REAPI lets them fail, and what we do not support. Where
   Bazel is why we follow a SHOULD, or why a call should succeed, the comment says so.
5. **Two of our models would disagree.** Beside the more detailed one, such as
   `spec/model/cluster/Cas/Properties.lean`: clients cannot tell it from the simpler one.
6. **Nobody, but a property calls it.** That is a definition or a helper, and its comment says what it means.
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
  strong, or is in the wrong place. What a good server is depends on the directory: in `spec/external/reapi/`, any that
  the text allows; in `spec/external/bazel/`, one that every version we support works with, without a failure
  or a warning; in `spec/requirements/`, one we would gladly run.
- **Too little?** Describe a server we would not run that satisfies every property. If there is one,
  something is missing. The `review-properties` skill is a search for one.

A property can be both. The words of the source mostly decide:

| The source says | We require |
|---|---|
| MUST | It, in full |
| SHOULD | It, in `spec/requirements/`, and say "We take that as a MUST". Or a weaker form, or nothing: then quote it there and say why |
| MAY | Nothing in `spec/external/reapi/`. If somebody relies on our pick, that is a rule of `spec/requirements/`; if not, nothing |
| An error, without a code | That the call fails, not with which code |
| A list, without an order | What is in it, not the order or how often |
| "Some time", "large", "if necessary" | What anyone could hold a server to: an order, such as oldest first, and no number |
| Nothing | Nothing, or a rule of `spec/requirements/` |

Then:

- **`spec/external/reapi/` says what an answer means, not that there is one.** Any call may fail, for lack of space for
  one. So: "if the call succeeds, then…". It requires success, or one error in particular, only where the
  text promises that, such as for empty blobs. That our calls succeed is a rule of `spec/requirements/`.
- **What we do not support** is a rule too, in a section of that name in `spec/requirements/`: quote what REAPI allows,
  say what we answer instead, and how we know that no client notices.
- **A number needs a reason.** Quote it, cite the code, or say that it is our choice. How much is
  evicted at once is tuning, so no property has it.
- **Models are exact, properties are not.** A model gives one answer where REAPI allows many. That is no
  over-specification as long as no property requires that answer.
- **Say what matters, and no more.** A property is for what a client can see, or what safety rests on: who runs, who is refused
  and with which status, that nothing is forgotten or done twice, that memory has a limit. What is tuning or how it is done
  inside stays free: how often something is looked at, which entry goes first at a limit, the order of a list that nobody reads
  in order, the exact next number where being new is all that counts. A property that a reasonable rewrite of the code would
  break, with no client the worse for it, is too strong. Closing a gap that a review found never means pinning all there is:
  pin what would be seen.
- **A number that is promised is exact.** A limit or a time that the README or `spec/tested` tells users, and that a function of
  the server decides, is what a client sees: who is refused, and how long an action waits. One property states it, as that number,
  and the others use its name: with a range, a server with another number passes every proof. This is not the "exact next number"
  above, which no client is told. What a document gives as a bound that a test measures ("within a second") stays a bound. A
  number that no document promises stays free, or gets a range where safety needs one.
- **The server may do less than the model** only where a property allows it. The model never runs out of
  space, and the server can.

## Properties

A property is a C function named `prop_…` that returns `true` when a requirement holds. The build
proves that it does for every argument. The proof cannot change that statement, so **the C is what
has to be right**: a property that says too little passes just as well as a good one.

- One requirement each, in at most about 20 lines. If the comment would number several, and a server could break one and keep the others,
  they are several properties. What they share, such as the quote, goes above the first.
- The comment above it says first what it says, and then why: see "Comments in the spec".
- Quote word for word, naming the RPC or message. The text is
  `build/bazel/remote/execution/v2/remote_execution.proto` in
  [bazelbuild/remote-apis](https://github.com/bazelbuild/remote-apis), and
  `google/bytestream/bytestream.proto` in [googleapis](https://github.com/googleapis/googleapis). The quotes
  were last compared with the commits
  [034bc98](https://github.com/bazelbuild/remote-apis/tree/034bc9824afeab094f450f8696e9fb133881f918) and
  [376e6be](https://github.com/googleapis/googleapis/tree/376e6be375320fe2b5c3539e2de10752406fff4b).
- The name is the requirement, as a sentence: `prop_<call or subject>_<what holds>`. It says what happens,
  such as `prop_Write_rejects_wrong_data`, and not what the property is about.
- The name says by itself whose rule it is, as errors and the checker print it without its file: `prop_an_action_without_tools_…`, and not
  `prop_else_it_…` or `prop_who_…`, which lean on the property before or on the heading.
- An early `return true` is a case the property says nothing about. Show that real cases get past
  each one, with a `witness_…` function (a concrete case the build runs), or with a property
  without that early return.
- Refer to what clients see. Only `spec/requirements/` looks inside a model.
- Take the state from an arbitrary history of events, where a requirement holds only of states that can be
  reached.
- A rule about what a call leaves behind, or leaves alone, also has to hold after `later` events, as a server may show only then what it
  did. Either the property takes them, as `prop_UpdateActionResult_leaves_other_actions` does, or another one carries the state on, as
  `prop_blobs_are_kept` does. Leave out the events that may change it, such as an eviction of that blob.
- Make every argument an input: a position other than 0, a variable or buffer that held something.
- Say when input is accepted, and not only what follows when it is. Say what stays unchanged, on refusal
  and outside the bytes written.
- A number that the source gives is a constant, defined once with where it is from, such as those of `spec/external/grpc/Status.lean`.
  Properties use its name, and none repeats the number.
- Where the API leaves a choice to the server, make the choice an input.
- No property says a second time what a definition means: the same mistake can be written into both, and it is one more thing to read.
  A definition is right because it is short, and because of what depends on it: the server, tests and Bazel. One that is too long to see
  that it is right is taken apart. The one exception is a number that is promised to users, which one property states: see "A number that
  is promised is exact".
- If a rule of `spec/external/` is loosened, its strict form goes to `spec/requirements/`, unless our server need not keep to it. Look for
  each server that the old one caught.
- When a bad implementation gets past the properties, close the gap and not the example: a witness
  with 3 messages does not cover 4. Prefer a property for every input, by induction if need be.

Changing a property, or a model or helper a property uses, needs a review with the
`review-properties` skill before the change is done. That includes a change made to get a proof
through: never weaken a property for that. If a property turns out to be false, stop and say so.
So does changing a quote, or a comment that admits what a property leaves out. Other comments and layout
need no such review.

### Files of properties

In order: what the file is about, and what of the text it leaves out; then a `/-! ## … -/` section for each
call, in the order a client makes them. A witness comes right after the property it is for.

## Models

- The simplest C that gives right answers. Speed does not matter, and neither do limits of real machines.
- Calls, messages and fields have REAPI's names. Say which fields are left out, and why that is safe.
- Comments say what a function is for and what it assumes. What REAPI requires is said in `spec/external/reapi/`,
  once.
- `export` marks what is not a helper: the calls of the API, and what the server does by itself, such as
  evicting.
- Lean only where C cannot say it, such as a map without a layout. Such a definition needs a comment that
  says what it means and why it is not C, and the same review as a property.

## C

- Lines have at most 140 columns, everywhere. A signature
  wraps after a comma, with four spaces; an expression wraps before `&&`, `||`, `?` and `:`, with four
  more than its statement.
- The case of a name says whose word it is. A type or a call with a capital is REAPI's or ByteStream's word, and their text says what it
  means: the messages `Digest` and `WriteRequest`, the call `Write`, and `Blob`, which has no message. What is ours is `snake_case`: the
  type `cas_event`, the function `Cas.evict`. Namespaces have a capital, as files do.
  Constants are `UPPER_CASE`.
- The largest value of a type is written in hexadecimal, `0xffffffff`; other numbers as their source does.
- Counts are `uint32_t` for lists in messages and histories of calls, and `uint64_t` for bytes and what the
  server stores.
- A comment says what the code cannot: why, what is assumed, what is left out. It uses plain words and
  whole sentences.

## Proofs

Nobody has to read a proof, but somebody has to repair it.

- Prove properties with `#property`, rules about any server with `#property … of` the server, and witnesses with `#witness`, below
  `impl/proofs/`, in the file of the same path as what they are about.
- No `sorry`, `axiom`, `native_decide` or `bv_decide`: `#check_api` rejects them.
- For each C function with a loop, one lemma says what it computes, in terms of lists and numbers. Only
  that lemma has invariants and `case vc…`; properties are proved from such lemmas. *(open)*
- A second loop of the same shape gets a lemma for both, such as `search_loop`.
- A lemma that others build on has a comment saying what it states. Name it after that: `index_has_iff`.
- Over about 60 lines, look for a lemma inside it. *(open)*
- No warnings, and no option set without a comment that says why. *(open)*
- What is proved of the server's code is stated in `spec/claims/`. New statements are properties in C, as in `spec/requirements/`,
  in a file for each part (`Group.lean`, `Combine.lean`), with the functions that say what they ask of the Lean code above them:
  one line each, named for what they say. A property says what is so at first, what one more event does, and what is so after
  any history for that, and each kind has to be there: a wrong start, or a thing told twice, is not seen by the other two. The
  older statements are theorems in `Claims.lean`, in words that a reader can follow
  from there alone. A theorem that matters and is not there does not count as shown.
- A proof that takes gigabytes or minutes is a mistake in the proof, usually Lean's kernel computing
  with something large. Split it into lemmas about variables rather than give it more memory.
- Witnesses run in Lean's kernel, where one SHA-256 takes seconds. Use digests written out by hand
  where the hash does not matter.
- Assembly and other fast code has to be proved equal to its spec. Tests do not replace the proof.
- Add every new module under `spec/external/`, `spec/requirements/`, `spec/model/`, `spec/claims/` and `impl/asm/`, except tests, and
  every module of `impl/` that is no test, to `tests/checks/Checks.lean`, both to the imports and to `#check_api`.
  `//tests/checks:coverage_test` fails if one of the server's files in `spec/COVERAGE.md` is missing there. Nothing checks yet that
  none of the others is, nor of the proofs.

## Where we do not follow this yet

The order of the spec, and comments:

- `Cas.read_whole` and `Cas.can_be_read` are in `spec/external/reapi/Cas.lean`, above its rules, though files without those rules use them.
- The `index_…` helpers of `spec/model/storage/` have no namespace yet, and the calls of `spec/model/storage/Server.lean` are named
  `server_Read` and so on.

Too weak:

- Calls that overlap are not modelled. `spec/requirements/Cas.lean` says that good uploads succeed. The server's may
  fail when others keep taking the room it made.

Proofs:

- Some fifteen proofs have 110 lines and more, most of them in `impl/proofs/Pool.lean`, where `Good.give` has over 220, and others in
  `impl/proofs/Storage/Model.lean`, `impl/proofs/Schedule.lean`, `impl/proofs/Placement.lean`,
  `impl/proofs/Nodes.lean` and `impl/proofs/asm/Sha256.lean`.
- Nothing turns warnings into errors.

Layout:

- Rows of tables in Markdown, and the first lines of skills, have more than 140 columns, as they cannot be wrapped. Nothing checks the
  columns of the rest.
