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
  - Read the functions that the properties call, and the constants. A property that only asks whether the code's own helper agrees
    with itself says nothing. The remedy is a definition in `spec/` that is short enough to read, and not a property that says it a
    second time (STYLE.md, "No property says a second time what a definition means"). So do not ask for such properties.
    The one exception is a number that is promised to users: one property states it (STYLE.md, "A number that is promised is exact").
  - Is there a property for what is so after any history, and not only at first and for one more step? What the single steps
    take for granted of a state, such as that no action is there twice, has to be one.
  - Where a property says when something happens and when not, break each half on its own: once so that it happens too often, once
    so that it happens too seldom.
  - Then look the other way: does a property say more than a client could see or safety needs? Times between looks, which
    entry goes at a limit, an order that nobody reads, exact numbers where being new is enough: these are to stay free
    (STYLE.md, "Say what matters, and no more"). A limit or a time that the README or `spec/tested` tells users is not one of
    these: it is stated exactly (STYLE.md, "A number that is promised is exact"). A property that pins what is to stay free is a
    finding, as one that says too little is. A wrong version that passes is a finding only if a client would see the difference,
    or something would be unsafe.
- **Tested**: there is a statement in `spec/tested/`, and a test that checks it of the real code. Then:
  - Would the test fail if the code were wrong? Break the code on purpose, run the test, and undo it. A test that has not been
    seen to fail is not a test of this.
  - Run each test that the change adds or alters yourself, not from the cache and several times
    (`./bazel test --nocache_test_results --runs_per_test=5 <target>`), once alone and once while a build runs beside it: a test
    that measures or waits may pass alone and fail beside a build. A result that Bazel marks `(cached)` is no run. Say which tests
    you saw run, and how often.
  - Does it run the thing more than once, with what can go wrong going wrong: workers that go away, callers that leave, events in
    another order?
- **Assumed**: it is in `spec/assumptions/`, or said under "Not proved" at the top of the file of claims that it belongs to.
- **None of these**: a finding. A pure function with a test alone is the commonest case.

## 3. Why is the rest not proved?

A review is not done before this is. List all that the change leaves without a proof: each "Not proved" line that it adds or
touches at the top of a file of claims, each statement that it adds to `spec/tested/`, each file that it lists as `in part`, `tested`
or `unproved` in `spec/COVERAGE.md`, and each decision of step 1 that is made in code with a lock, a clock, a socket or a file. For
each, say why it has no proof, and judge the reason.

- **It has to be so**, and only then is it acceptable:
  - It is about what Lean proves nothing of: that a thread runs, that a lock is held, what the clock, a socket, a file or a
    process does, what another program such as Bazel or a worker on another host does.
  - It is a fact from outside, which `spec/external/` quotes or `spec/assumptions/` says.
  - The proof exists but the build cannot run the example: a witness that Lean's kernel does not evaluate, with a test that has
    it.
- **It is a shortcut**, and a finding, however honestly the file names it:
  - A choice that code with a lock or a clock makes itself: which of several things to do, whom to answer and with what, when
    to start or stop something, a value that it changes on the way. That is a function to write and prove, and the code calls
    it.
  - A step that exists only in threaded code because adding it to a proved step machine looked like much work. Say where it
    belongs, and look at how much work it is: count the places that go by cases on the steps.
  - A pure function with a test alone, with no reason given but that nobody proved it yet.
  - A property left out because the proof was hard, or weakened until it went through.
  - "Tested" where the test only shows one order of events of several.
- For each shortcut, say what the proved shape would be and what it costs, so that whoever wrote the change can do it, or the
  owner can decide to leave it. A shortcut that stays is said as such under "Not proved", with that reason, and not as if it
  had to be so.
- A shortcut that the change adds means that the change is not ready, even where the file names it honestly. Report it as
  holding the change: whether it stays is for the owner, not for you or for whoever wrote the change. One that was there before,
  and that the change does not add to, is reported and does not hold the change.

## 4. Are the lists true?

- `spec/COVERAGE.md` has every file of the server, and the build checks that. Is each file that the change touches in the right
  group still? A file that decides something and is not proved is `unproved` there, and not `tested`.
- Do the "Not proved" lines at the top of the claims say what the change leaves unproved, and no longer what it proved?
- Do the README and the comments say what the code does now? Look for sentences that the change made false.

## 5. What does it do to the rest?

- Behaviour that a client sees: status codes, whether Bazel asks again after them, what waits and for how long, what is cached.
  For each such change, is there a test with Bazel, or a reason why not?
- Limits: every list and table has one. What happens at it?
- What happens when the thing that the change is about goes wrong in the middle: a machine goes, a caller leaves, a call fails?
- A change to how things are built (`.bazelrc`, a BUILD file's options, a toolchain): what does it do to the server that a user
  builds with `./bazel build -c opt //impl:rbe`? Compare the command lines of its compile and link actions with the change and
  without (`./bazel aquery -c opt 'deps(//impl:rbe)'`). A `build` line in `.bazelrc` holds for every build, the server's too,
  whatever its comment says of tests: only a line under a `--config`, or one that names the files it is for, does not.
- A change that replaces code and says that the new behaves as the old: take the old code from the commit before, run both on the
  same inputs, which you choose so that they would differ if the new were wrong (empty, at a limit, just past it, at random), and
  say how many there were and how many differed. Do not rely on the numbers of whoever wrote the change.

## Report

For each decision: where it is made, which of proved, tested, assumed or none it is, and what you tried. Then all that is left
unproved, each with its reason and whether that reason has to be so or is a shortcut. Then the findings, ranked. Say which tests
you saw run and how often, and for code that was replaced, on how many inputs you ran the old and the new and how many differed.
Say what you did not check. Leave the copy as you found it.
