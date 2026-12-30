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

## 2. Say what the C means, before reading any comment

Read each property with its comments removed, for instance:

    sed -E 's/--.*$//' reapi/Cas.lean

For each, write down in plain words:

- what it claims, and for which inputs;
- each early `return true`, and what the property therefore does not cover;
- what each helper it calls does, from the helper's body and not from its name.

## 3. Compare with the API

Now read the quote above the property, and the text around it in `remote_execution.proto`. Fetch the
file; do not work from memory.

- Is the quote word for word, and from the place it names?
- Does your description from step 2 match it? Look for a wrong direction ("if" for "only if"), a
  case left out, and a status code checked where the data matters too.
- Is it too strong? A SHOULD or MAY, or an error the API allows, must not be ruled out silently.

## 4. Try to cheat

For each property, try to write a bad server, or a broken helper, that breaks the quoted rule and
still satisfies every property. Consider at least:

- a server that rejects or forgets everything, or always answers the same;
- an early return that is always taken, because of the condition or of a helper;
- a helper that always returns `true`, or always `false`;
- a history that never changes the store.

Then try the most promising ones: edit the model or helper, run `./bazel build -k //...`, read what
fails, and undo the edit. A proof helper that fails shows only that the proof depended on the code.
The change is caught if the property itself is false of it: give arguments for which it returns
`false`, and run it on them in a witness.

## 5. Check the edges

- Each early `return true` has a witness, or a property without it, that gets past it.
- Each changed module is in `checks/Checks.lean`, in the imports and in `#check_api`, and each
  property's name starts with `prop_`.
- Each Lean definition the C relies on means what its comment says.
- Which MUSTs in the API text for the RPCs under review does no property cover? Also name anything
  the model leaves out that these properties depend on.

## Report

Leave the working tree as you found it. For each property, give:

- what it says, in a sentence or two, from step 2;
- a verdict: **matches**, **too weak**, **too strong** or **says nothing**;
- the reason, with the input or bad server that shows it.

Then list the MUSTs not covered, and what you tried in step 4 and what happened. Say what you did
not check. A person decides what to change: do not edit the properties.
