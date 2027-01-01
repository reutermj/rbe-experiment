---
name: onboard-bazel-version
description: Check a new Bazel release against the spec of what Bazel needs (`spec/external/bazel/`), and add it to the supported versions. Use when a new Bazel version is out, when asked whether we support one, and to drop an old one.
---

# Onboard a Bazel version

`spec/external/bazel/` says what Bazel needs of the server beyond REAPI. Each rule there cites the Bazel
source it comes from, so a new version may change a rule, add one, or make a quote out of date. This
finds out which, and leaves the spec saying what the new version does.

A version is supported once its source was read and the end-to-end test ran with it. One without the
other does not count.

## 1. Find what is new

The table at the top of `spec/external/bazel/Capabilities.lean` lists the versions read so far. Compare it
with the releases:

    curl -s https://api.github.com/repos/bazelbuild/bazel/releases?per_page=30 | grep '"tag_name"'
    git ls-remote --tags https://github.com/bazelbuild/bazel '10.*'

Look at both: GitHub lists final releases and candidates (`rc`), and the tags have rolling releases
(`-pre.`) as well. Before a major version is final, take its newest candidate, or a rolling release if
there is none.

- A new minor or patch release of a supported major version: onboard the newest one.
- A new major version, or dropping one: a person decides that. Read it and report, but add or remove it
  only when asked to.
- A major version that we read as a candidate or rolling release: replace that one by each newer
  candidate, and by the release.

## 2. Get the source

Outside this repository, and without the history's files, which are fetched as they are needed:

    git clone --filter=blob:none --no-checkout https://github.com/bazelbuild/bazel bazel-src
    git -C bazel-src fetch --tags        # if it is there already

Read files with `git show TAG:path`. `git grep` over a whole tag fetches the files one at a time and
takes very long, so give it a directory, after a diff of that directory has fetched it.

## 3. Read what changed

`OLD` is the newest version in the table with the same major version, or, for a new major version, the
newest of the one before.

    P=src/main/java/com/google/devtools/build/lib/remote
    git diff --stat OLD NEW -- $P third_party/remoteapis
    git diff OLD NEW -- $P/ApiVersion.java $P/ClientApiVersion.java $P/RemoteServerCapabilities.java

A release changes thousands of lines there. Read all of the diff of the files that `spec/external/bazel/`
cites, and of those that talk to the server: `GrpcCacheClient.java`, `ByteStreamUploader.java`,
`CombinedCache.java`, `RemoteExecutionService.java`, `RemoteExecutionCache.java`, `UploadManifest.java`,
`RemoteRetrier.java`, `chunking/`, `merkletree/MerkleTreeUploader.java` and `options/`. Files move and
split: find where the code went, do not take a missing file for a removed rule.

Answer each of these, with the file and method that show it:

- Which REAPI versions does it speak, and what does it do differently from which one on?
- Which calls does it make with default options? Any that we answer with `UNIMPLEMENTED`, or a new
  field or resource name in one we have? What does it do when a call is `UNIMPLEMENTED`?
- Which fields of `ServerCapabilities` does it read, and what does it warn of or refuse?
- Which status codes does it treat specially, on which call, and which does it retry?
- What does it take for granted: how long blobs stay, what a result refers to, limits on sizes, how
  many calls at once?
- Which options changed their default? A new default can turn on a call nobody made before.
- What else goes into an action's digest? A change makes older results useless, which users notice,
  though it breaks no rule.

## 4. Check the rules we have

For every property in `spec/external/bazel/`:

- Look its quote up in the new version. It has to be there word for word, in the file named. Java splits
  strings over lines. If the text changed, find out whether the rule did.
- Read the code around the quote, and not the quote alone: a condition added before it changes the rule.
- Look at `Not modelled yet` in the comments too.

Also check the calls the model leaves out because "Bazel never" makes them or sets a field:

    grep -rn "Bazel" spec rules AGENTS.md README.md

## 5. Change the spec

- Add the version to the table, and a new major version to `Bazel.is_supported` and `Bazel.client_of`.
- Where versions differ, add a field to `bazel_client`, and set it for each version. Do not compare
  `major` in a property: the property has to read as one rule for all versions.
- Write a new requirement as a property, for every supported version. If it is one that REAPI makes too,
  it goes to `spec/external/reapi/`. If nothing in the model can express it, write it down under `Not modelled yet`.
- If the server breaks a rule, the proof fails. Change the server and the model, never the rule.
- If two versions need opposite things, stop and report it: a person decides.
- Dropping a version: take it out of the table and both functions. Then remove the fields of
  `bazel_client` that are now the same everywhere, and rules that only it needed.

Then review the changed properties with the `review-properties` skill. A new row in the table alone
needs no review, if nothing else changed.

## 6. Run it

In `MODULE.bazel`, point the `http_file` of the major version to the new release, or add one with a test
in `tests/e2e/BUILD.bazel`. Releases come with a checksum:

    https://releases.bazel.build/9.4.0/release/bazel-9.4.0-linux-x86_64.sha256
    https://releases.bazel.build/10.0.0/rc5/bazel-10.0.0rc5-linux-x86_64.sha256
    https://releases.bazel.build/10.0.0/rolling/10.0.0-pre.20261006.3/bazel-10.0.0-pre.20261006.3-linux-x86_64.sha256

Run `./bazel test //tests/e2e:all`, with every version, and then `./bazel test //...`. Everything that goes
wrong, or that surprises, becomes a property, as `STYLE.md` says under "Where a requirement goes".

This repository's own Bazel, in `.bazelversion`, is a separate choice. Leave it, unless asked. `MODULE.bazel`
says which test follows it.

## Report

- The versions read, with their tags, and those the tests ran with.
- Each question of step 3, answered in a line, with what changed since `OLD`.
- Each rule: the same, changed, or new. For a quote that changed, both texts.
- What we do not support that the version can use, and what a user sees then.
- What you did not read.
