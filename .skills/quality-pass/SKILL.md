---
name: quality-pass
description: Run an occasional quality pass over this repository. A set of read-only audits asks whether the properties say too much or too little, whether what people review is as simple as it can be, what is unproved or unspecified that should not be, whether the user experience is consistent, what is hard-coded, where build time goes and what slows agents down, and more. The owner picks from the ranked findings before anything is changed. Use when asked for a quality pass, an audit or a clean-up, or whether the repository still follows its own rules.
---

# Quality pass

A quality pass finds what has drifted from this repository's own rules. It is audits first and changes second: nothing is changed
until the owner has read the findings and picked. That keeps it from becoming one large rewrite that nobody reviewed.

The rules that the audits measure against are in `STYLE.md` ("Say what matters, and no more", "A number needs a reason"),
`AGENTS.md` ("Before a push", the layout), and the skills `review-change` and `review-properties`. Read them first. An audit is one
of those reviews, asked of the whole repository instead of one change.

## 1. Set it up

1. Do not start while changes are in flight: findings go stale, and measurements need a quiet machine.
2. Pick the audits from the list below. Leave out what does not apply now, and add what is needed. Say which are your own additions.
3. Record the pass, with one item for each audit, where the project's work is tracked.

## 2. The audits

| Audit | The question |
|---|---|
| Too much or too little | For each property in `spec/claims`, `spec/requirements` and `spec/external`: what would a client see, or what would be unsafe, if it were false? Nothing: it says too much, and gets a weaker statement. And for each function that decides something: is there a wrong version that passes every property and that a client would notice? Then they say too little. Where a step machine is claimed: is there a property for what is so at first, for one more step, and after any history? |
| Any server | The rules of `spec/external` are for every correct server, and ours shows only that one can follow them. For each rule: is it false of a good server that is not like ours (the list in step 3 of `review-properties`), and is there one that breaks the quoted text and follows them all? (One that only fails often is for `spec/requirements`.) Does anything there depend on our model, or say what only we chose? |
| Simple to review | `spec/` is what people review. Can each property be said in a sentence or two without opening its helpers? Count the helpers a reader has to open. Flag early `return true` lines that hide most cases, names that do not say what is claimed, comments that say more or less than the code, and sections of `Claims.lean` that read worse than the properties in C. Propose rewrites of the same strength, old and new side by side for the worst. |
| Unproved or unspecified | Step 3 of `review-change`, for everything: each "Not proved" line, each statement in `spec/tested`, each file that `spec/COVERAGE.md` lists as tested or unproved, each decision in code that takes a lock, reads the clock or talks to a socket or a file. Does the reason have to be so, or was it less work? For a shortcut, the proved shape and its cost. And what the server does that no statement mentions: answers to malformed requests, limits, status codes. |
| User experience | The command line of `impl/Main.lean` (names, units, defaults, what a wrong flag does), every error that a Bazel user can see (status and words: is it asked again where that can help, by `bazel_asks_again_after`, and does it say what to do), the spelling of `exec_properties` and of the `RBE_` variables, attribute names of the rules, and the README. Where a user of Buildbarn or Buildfarm would expect the same word, is it the same? One convention for each, proposed. |
| Configurable | Every limit, time and number for tuning that is written into the code: what depends on its value in a proof, what Buildbarn and Buildfarm let a user set for the same thing and with which default, and whether it stays fixed, becomes a flag, or becomes a parameter of the proof. |
| Build time and agent speed | Measured, not guessed: where a clean and an incremental build spend their time (which modules, elaboration or the kernel or compiling or linking), how long the tests take and why, and what makes the loop of edit, build and test slow for an agent: waiting for another build, a cold cache in a new copy, a review that builds from nothing, timeouts, fixed sleeps in tests, proofs that break on edits elsewhere. Fixes ranked by time saved. This one runs alone. |
| Tests | For each story in `impl/*Test.lean` and `tests/e2e`: the statement it checks, whether it is among those shown to fail in `spec/tested`, whether it passes by timing or by a race, and what its statement says that it does not cover. What the fuzz test cannot reach. |
| Trusted base | All that the proofs and the server rest on unchecked: the axioms behind each theorem, `opaque`, `partial` and foreign definitions, the C and assembly files, `spec/assumptions`, what the C-style library trusts, the kernel and the compiler. Can each go, be checked a second way, or does it have to be stated? |
| Limits | Every place where what a client or a worker sends is stored or walked: its limit, what happens at it, and the property or test that says so. |
| Speed of the server | What is measured, when it was last run, what is not measured, and a few repeatable measurements as `bazel run` targets. |
| Docs | Every sentence that states behaviour in `README.md`, `AGENTS.md`, `STYLE.md`, `spec/tested` and the headers of spec files, against the code and the claims. Has each feature an example that a test runs? |
| Leftovers | Code that nothing uses, names and comments that no longer fit, helpers that exist twice, files in the wrong place for the layout. |
| Pins | The Lean toolchain, the C-style library, the Bazel rules and the Bazel versions under test: the newest of each, what changed that matters, and whether it is a dependency that `AGENTS.md` allows. |

## 3. Run them

- One agent for each audit, which only reads, in a copy of the checkout that it does not change. They can run at the same time, but
  for the one that measures.
- Give each the rules, its question, and what is known already, so that it names the open work that a finding belongs to and does
  not repeat it.
- Ask for findings with file and line, ranked by what a client or a reviewer would notice, each with a proposed change and a rough
  cost: days, a week or two, more. Ask what it could not check. No finding without evidence.
- Each finding says whether it rests on reading alone or on something that was run (a build, a test, Bazel against the server),
  and what that was. An audit changes nothing, but may run what leaves its copy as it was. Reading is more often right about what
  the code is than about what to do with it: what Bazel does with an answer, or whether a test can fail, is known only by running
  it. A finding of that kind that was only read is run before it becomes work (section 4).
- Before a finding says how the server should behave, look at what Buildbarn and Buildfarm do, and say both.

## 4. Bring the findings to the owner

- Keep each report where the project's work is tracked.
- Say across the audits: the ten findings that matter most, what is cheap, what is large, and where two audits pull apart, one
  wanting more said and another less.
- Before a finding is offered as work, look at the code that it names: is it so? For a finding that would make a statement say
  less, look for a wrong version of the code that the weaker statement lets through and that a client would notice. If there is
  one, the finding is dropped, and the report says why. A number that the README or `spec/tested` promises stays exact
  (`STYLE.md`, "A number that is promised is exact").
- The owner picks. Change nothing that was not picked.

## 5. Do what was picked

- Begin in this order: first what makes building and testing faster, as every later change gains from it; then tests that check
  less than they say; then what the docs say; then proofs. Whatever else was picked comes after, in the owner's order.
- Small findings in one file go together. Each change goes through `review-change`. Changes that touch the same file of the
  server, the spec or the proofs go one after the other.
- At most three changes are in work at a time, each in a copy of its own; its reviewers' copies come on top. This cap is for
  changes: the audits of section 3 only read. More than three have run a machine out of memory, and they wait for each other's
  builds.
- Keep one list of which change touches which files. `spec/COVERAGE.md`, `AGENTS.md`, `tests/checks/Checks.lean` and the BUILD
  files are touched by many, and do not make changes wait: rebase a change onto `main` just before its review, so that what is
  reviewed is what is pushed. If `main` moves in those files during the review, rebase again and run `./bazel test //...` before
  the push; if it moves in any other file of the change, the review is done again.
- Whoever writes a change leaves no shortcut (`review-change`, step 3) for the review to find. When you are about to write under
  "Not proved" that something could be proved and was not, stop and prove it. If the proof does not go through, tell the owner
  where it gets stuck, before the review: only the owner leaves a shortcut in. Otherwise the review sends the change back, and
  that is one more round.
- A change that replaces code by code that can be proved, and says that it behaves as before, says in its commit message how the
  old and the new were run on the same inputs, on how many, and that none differed. The reviewer does that again, with inputs of
  its own that are chosen to break it (`review-change`, step 5).
- A change is pushed as commits of which each passes `./bazel test //...` (`AGENTS.md`, "Building").
- Once a change is pushed, remove its copy and the copies of its reviewers. Bazel keeps what it built for a copy outside it, in a
  directory of its own for each copy (`./bazel info output_base` names it), and that is several gigabytes: run
  `./bazel clean --expunge` in the copy first, then delete the copy. The copies of the audits go the same way once their reports
  are kept.
- Where a finding shows that a rule is missing or unclear, propose the words of the rule, and put them into `STYLE.md`, `AGENTS.md`
  or a skill once the owner agrees.
- Say in the end what was found, what was picked, and what was left and why.

## Notes

- A pass is for after a stretch of new features, not for a date in the calendar.
- Keep the reports: the next pass begins by asking which findings of the last one have come back.
