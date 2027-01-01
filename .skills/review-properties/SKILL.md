---
name: review-properties
description: Review whether properties say what the Remote Execution API requires. Use after adding or changing a `prop_` or `witness_` function, or a model or helper that one uses, and when asked to review a spec.
---

# Review properties

Lean has already checked that each property holds. The question here is whether it is the right
property: whether it means what the API text says, and whether it would catch a server that breaks
the rule. Do not review proofs.

Have an agent that did not write the change do this, with a fresh context. Give it this file and the
names of the functions to review, not your reasons for the change.

## 1. Collect what to review

List each changed `prop_` and `witness_` function, and each property that calls a changed function,
directly or through others. For each property, list every function it reaches, down to the model.

If properties were split, moved, renamed, loosened or deleted, make a table: each old property, and whether it is kept, split into
which, implied by which, or lost. Show "implied" by a proof in a scratch file, or say that you only read it. If a rule of
`spec/external/` was loosened, its strict form has to be in `spec/requirements/`, unless our server need not keep to it.

## 2. Say what the C means, before reading any comment

Read each property, and every function it reaches, with the comments removed. For each file:

    perl -0pe 's{/-.*?-/}{}gs; s{--.*$}{}gm' spec/external/reapi/Cas.lean

For each, write down in plain words:

- what it claims, and for which inputs;
- each early `return true`, and what the property therefore does not cover;
- what each helper it calls does, from the helper's body and not from its name.

## 3. Compare with the API

Now read the quote above the property, and the text around it. Do not work from memory. Fetch
`build/bazel/remote/execution/v2/remote_execution.proto` from
https://github.com/bazelbuild/remote-apis and `google/bytestream/bytestream.proto` from
https://github.com/googleapis/googleapis, and name the commits you read in the report.

- Is the quote word for word, and from the place it names?
- Does your description from step 2 match it? Look for a wrong direction ("if" for "only if"), a
  case left out, and a status code checked where the data matters too.
- Is it in the right place, by `STYLE.md`? Would every correct REAPI server satisfy what is in `spec/external/reapi/`?
- Is it too strong? Describe a good server that breaks it. A SHOULD or MAY, or an error the API allows, must not be ruled out silently.
  Ours follows every rule, so it shows nothing here. Try each rule of `spec/external/` on servers that the text allows and that are
  not like ours:
  - one that lets a client resume an upload, so that the first piece that it sees does not begin at 0;
  - one that evicts at any time, also while it answers a call;
  - one that has no room, or fails for a moment;
  - one that answers with an error and has stored the data all the same;
  - one that alters a result when it takes it, or finds a result only once all of its files are there;
  - for an encoding, the official implementations, by their source.

## 4. Try to cheat

For each property, try to write a bad server, or a broken helper, that breaks the quoted rule and
still satisfies every property. Consider at least:

- a server that rejects or forgets everything, or always answers the same;
- an early return that is always taken, because of the condition or of a helper;
- a helper that always returns `true`, or always `false`;
- a function that applies a history of events, such as `Cas.run`, but ignores them;
- a server that goes wrong only later: after the second upload, after an eviction, or once missing files arrive. A property that looks
  only right after a call does not see it;
- a `#provide` that names another function of the same type, or has two parameters of one type in the other order;
- values the C types allow and nobody means, such as an enum that is none of its names.
- a function that is right for small input alone: up to the largest size any witness has, and no more;
- a function that looks at what an output held before, or leaves a mark outside what it should write;
- input the properties do not mention at all, such as no messages.

Then try the most promising ones: edit the model or helper, see what fails, and undo the edit.
`lake build` answers in seconds; a failed module keeps the ones that import it from building, so it
often shows only a broken lemma. Emptying a function may leave it with an unused or unchanged argument that
cstyle-lean rejects: keep a write that never happens, such as `if (false) *cas = Cas.new();`.

A proof that fails shows only that the proof depended on the code. To tell which it is:

- **Caught**: the property itself is false of the bad server. Give arguments for which it returns
  `false`, and run it on them with `#eval`, which is fast even where hashes are computed. The scratch
  file starts with `module`, and reaches the properties with `meta import all spec.external.reapi.Cas`.
- **Not caught**: every property is still true. Adapt the proofs and their helpers to the bad server
  until the build passes. If that takes too long, say why you believe it, and that it is not shown.

## 5. Check the edges

- Read each definition and helper that the change touches: does it do what its name and its comment say? Nothing checks a definition by
  saying it twice, so this reading counts. One that is too long to see it is a finding.
- Compare each constant that the change touches with the source that its comment names. No property repeats it, so only this reading
  finds a wrong one.
- If the change answers an earlier finding, vary that finding: a larger number, another position. A fix
  that catches only the example reported does not count.
- Each early `return true` has a witness, or a property without it, that gets past it.
- Look for properties that say too much, as hard as for ones that say too little. For each, ask what a client would see, or
  what would become unsafe, if it were false. If the answer is nothing, it is **too strong**: it pins tuning, an order inside,
  or how the code happens to do it (STYLE.md, "Say what matters, and no more"). A limit or a time that the README or
  `spec/tested` tells users is not too strong for being exact (STYLE.md, "A number that is promised is exact"). Report it as a
  finding, with the weaker statement that would do. When you find a wrong version that passes, say what of it a client would
  see: if nothing, it is not a finding.
- Each changed module is in `tests/checks/Checks.lean`, in the imports and in `#check_api`, and each
  property's name starts with `prop_`.
- Each Lean definition the C relies on means what its comment says.
- Does the model accept what Bazel sends, and answer what Bazel expects? Read the client code in
  https://github.com/bazelbuild/bazel, under `src/main/java/com/google/devtools/build/lib/remote`.
- Which MUSTs in the API text for the RPCs under review does no property cover? Also name anything
  the model leaves out that these properties depend on.

## Report

Leave the working tree as you found it. For each property, give:

- what it says, in a sentence or two, from step 2;
- a verdict: **matches**, **too weak**, **too strong**, both of those, or **says nothing**. Say
  separately whether a comment admits the difference, and whether the property only holds its weight
  because of a helper that does not do what it says;
- the reason, with the input or bad server that shows it.

For each witness, say which bad server or empty case it rules out, or that it rules out none.

Then list the MUSTs not covered, and what you tried in step 4 and what happened. Say what you did
not check. A person decides what to change: do not edit the properties.
