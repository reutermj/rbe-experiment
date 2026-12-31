---
name: review-change
description: Review a change before it is pushed, whatever it touches. Use for every push to main, with a fresh agent that did not write the change. It asks whether what the change decides is proved, tested for real, or only assumed, and finds decisions hidden in code that runs on threads.
---

# Review a change

Every change is reviewed before it is pushed, by an agent that did not write it, with a fresh context. Give it this file, the
range of commits, and the rule that it does not fix anything. Do not give it your reasons for the change: it has to find out
what the change does from the change.

A change that adds or alters properties, models or claims gets the `review-properties` skill as well, for those.

The reviewer works in a copy of its own, never pushes, and reports findings ranked by how much they matter, each with a place and
a reason. Lines may have 140 columns.

## 1. What does the change decide?

List every decision that the change adds or alters: a branch, a comparison, a limit, a choice between answers, an order in which
things happen, when something is given up or tried again. Work from the diff, not from the commit message.

For each, say where it is made:

- **In a function without threads, clock, files or sockets**, whose result is all that it does. Good. Go to 2.
- **In code that takes a lock, waits, reads the clock, or talks to a socket, a file or a process.** That is a finding, unless the
  decision cannot be anywhere else. Ask whether what it needs could be handed to a function as a value: the time that it is, what
  came from the socket, what the lock protects. A timeout is a decision about two times. A table that is kept beside a state,
  with a lock of its own, is state. "It is only glue" is not an answer if the glue has an `if`.

## 2. Is each decision proved, tested, or assumed?

- **Proved**: there are properties in `spec/claims/` that say what it does, and the build proves them. Then:
  - Is there one for what is so at first, one for what each step does, and one for what is so after any number of steps? A set
    without all three lets a wrong function through.
  - Try to cheat: describe, or write, a wrong version of the function of which every property is still true. Check it by running
    the properties on small arguments, or by building with the function changed. Undo it.
  - Do the one-line functions that the properties call say what their names say?
  - Take each field of the state in turn, and name the property that says what a step does to it. A field that no property
    names is free: a step may set it to anything.
  - Read the functions that the properties call. One that only hands on the code's own helper or constant makes the property say
    that the code agrees with itself. A number is written into a property, and a helper is said in other words.
  - Is there a property for what is so after any history, and not only at first and for one more step? What the single steps
    take for granted of a state, such as that no action is there twice, has to be one.
  - For "just if", break each half on its own: once so that it happens too often, once so that it happens too seldom.
  - Then look the other way: does a property say more than a client could see or safety needs? Times between looks, which
    entry goes at a limit, an order that nobody reads, exact numbers where being new is enough: these are to stay free
    (STYLE.md, "Say what matters, and no more"). A property that pins them is a finding, as one that says too little is. A
    wrong version that passes is a finding only if a client would see the difference, or something would be unsafe.
- **Tested**: there is a statement in `spec/tested/`, and a test that checks it of the real code. Then:
  - Would the test fail if the code were wrong? Break the code on purpose, run the test, and undo it. A test that has not been
    seen to fail is not a test of this.
  - Does it run the thing more than once, with what can go wrong going wrong: workers that go away, callers that leave, events in
    another order?
- **Assumed**: it is in `spec/assumptions/`, or said under "Not proved" at the top of the file of claims that it belongs to.
- **None of these**: a finding. A pure function with a test alone is the commonest case.

## 3. Are the lists true?

- `spec/COVERAGE.md` has every file of the server, and the build checks that. Is each file that the change touches in the right
  group still? A file that decides something and is not proved is `unproved` there, and not `tested`.
- Do the "Not proved" lines at the top of the claims say what the change leaves unproved, and no longer what it proved?
- Do the README and the comments say what the code does now? Look for sentences that the change made false.

## 4. What does it do to the rest?

- Behaviour that a client sees: status codes, whether Bazel asks again after them, what waits and for how long, what is cached.
  For each such change, is there a test with Bazel, or a reason why not?
- Limits: every list and table has one. What happens at it?
- What happens when the thing that the change is about goes wrong in the middle: a machine goes, a caller leaves, a call fails?

## Report

For each decision: where it is made, which of proved, tested, assumed or none it is, and what you tried. Then the findings,
ranked. Say what you did not check. Leave the copy as you found it.
