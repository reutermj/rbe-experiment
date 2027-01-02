module

import impl.Plain
import impl.Pool

/-! Runs actions without a client: what a command gets and leaves, what is cached, and what the server answers to input that is wrong,
missing or made to break out. -/

open Execution Messages

def check (ok : Bool) (message : String) : IO Unit := do
  if !ok then throw (.userError message)

def field (out : ByteArray) (number : UInt64) (s : String) : ByteArray := putBytes out number s.toUTF8

/-- The nine times of a run, in the order in which an action goes through them. -/
def times (r : Metadata.Readings) : List UInt64 :=
  [r.queued, r.workerStart, r.fetchStart, r.fetchEnd, r.executionStart, r.executionEnd, r.uploadStart, r.uploadEnd, r.workerCompleted]

def inOrder : List UInt64 → Bool
  | a :: b :: rest => a ≤ b && inOrder (b :: rest)
  | _ => true

/-- What to run, and with what. -/
structure Job where
  arguments : List String
  environment : List (String × String) := []
  outputs : List String := []
  /-- As clients named them before API 2.1. -/
  outputFiles : List String := []
  directory : String := ""
  root : Directory := { files := #[], directories := #[], symlinks := #[] }
  /-- In seconds. -/
  timeout : Option UInt64 := none
  nanos : UInt64 := 0
  doNotCache : Bool := false
  platform : List (String × String) := []

def test : IO Unit := do
  let some tmp ← IO.getEnv "TEST_TMPDIR" | throw (.userError "TEST_TMPDIR is not set")
  let directory := System.FilePath.mk tmp / "actions"
  let cache ← Cache.new 1073741824
  let pool ← Pool.new
  pool.work (← Worker.new directory "tester") (return .ofCache cache (← cache.group)) "" "2 cpu, 2 pair(2 gpu)"
  -- What the pool is last given with an action, of the actions that it shares a setup with.
  let given : IO.Ref (Option Affinity.Said) ← IO.mkRef none
  let executor ← Executor.new cache fun caller action said => do
    given.set said
    pool.run caller action said
  let group ← cache.group
  let room ← Room.new 1073741824
  let store (data : ByteArray) : IO Digest := do
    let d := digestOf data
    check (← (Blobs.ofCache cache group).put d data) "no room"
    return d
  let read (d : Digest) : IO String := do
    let some data ← cache.blob? group d | throw (.userError "a blob of a result is not there")
    return String.fromUTF8! data
  let request (j : Job) : IO ExecuteRequest := do
    let command := j.arguments.foldl (field · 1 ·) .empty
    let command := j.environment.foldl (fun out (n, v) => putBytes out 2 (field (field .empty 1 n) 2 v)) command
    let command := field command 6 j.directory
    let command := j.outputs.foldl (field · 7 ·) command
    let command := j.outputFiles.foldl (field · 3 ·) command
    let action := putBytes .empty 1 (putDigest .empty (← store command))
    let action := putBytes action 2 (putDigest .empty (← store (encodeDirectory j.root)))
    let action := match j.timeout with
      | some t => putBytes action 6 (putNumber (putNumber .empty 1 t) 2 j.nanos)
      | none => action
    let action := putNumber action 7 (if j.doNotCache then 1 else 0)
    let action := putBytes action 10 (j.platform.foldl (init := .empty) fun out (n, v) =>
      putBytes out 1 (field (field .empty 1 n) 2 v))
    return { action_digest := ← store action, skip_cache_lookup := false }
  let execute (r : ExecuteRequest) : IO Executed := do
    return (← executor.execute room (← Caller.new) r).1
  let run (j : Job) : IO Executed := do execute (← request j)
  let sh (script : String) : List String := ["/bin/sh", "-c", script]
  -- The standard output, or error if `n` is 8, of a result.
  let log (e : Executed) (n : UInt64 := 6) : IO String := do
    let some d := (do submessage (← fields e.result) n) | return ""
    read (← (decodeDigest d).getDM (throw (.userError "a bad digest")))
  let exit (e : Executed) : UInt64 := ((fields e.result).map (lastVarint · 4)).getD 99
  let empty : Directory := { files := #[], directories := #[], symlinks := #[] }

  -- A command gets its inputs, variables and directory, and no more.
  let script ← store "#!/bin/sh\necho \"$1 $NAME $(cat data) $(cat link) $(basename \"$PWD\")\"\n".toUTF8
  let data ← store "input".toUTF8
  let sub ← store (encodeDirectory { empty with
    files := #[("data", data, false), ("script", script, true)], symlinks := #[("link", "data")] })
  let job : Job := { arguments := ["./script", "argument"], environment := [("NAME", "value")]
                     directory := "sub", root := { empty with directories := #[("sub", sub)] } }
  let first ← run job
  check (first.status == RPC_OK && !first.cached) s!"did not run: {first.status} {first.message}"
  check ((← log first) == "argument value input input sub\n") s!"unexpected output: {← log first}"
  let second ← run job
  check (second.cached && second.result == first.result) "not cached"
  -- A result without what it says of its run, which is the last of it.
  let plain (e : Executed) : ByteArray := match metadataOf e.result with
    | some ran => e.result.extract 0 (e.result.size - (withMetadata .empty ran).size)
    | none => e.result
  let skipped ← execute { ← request job with skip_cache_lookup := true }
  check (!skipped.cached && plain skipped == plain first && plain first != first.result) "cached though told to skip that"

  -- A result says which worker ran the action, and when: the times are the clock's, in order, and the command's are as far apart
  -- as it took. What is cached says the same of that run to whoever asks later.
  let before ← clock
  let napped ← run { arguments := sh "sleep 0.3" }
  let after ← clock
  let some ran := metadataOf napped.result | throw (.userError "a result that says nothing of its run")
  let r := ran.readings
  check (ran.worker == "tester") s!"run by {ran.worker}"
  check (inOrder ([before] ++ times r ++ [after])) s!"times out of order, or not between {before} and {after}: {times r}"
  -- A tenth less than it slept counts: the clock is not the one that `sleep` goes by.
  check (r.executionEnd - r.executionStart ≥ 270000000 && r.executionEnd - r.executionStart < 10000000000)
    s!"the command took {r.executionEnd - r.executionStart} ns"
  let cached ← run { arguments := sh "sleep 0.3" }
  check (cached.cached && metadataOf cached.result == some ran) "what is cached says something else of the run"
  check (exit napped == 0 && plain napped == .empty) "the result has more than its run"
  -- So does the result of a command that failed, or took too long. An action that never ran has no result to say it in.
  let failing ← run { arguments := sh "exit 3" }
  let some failed := metadataOf failing.result | throw (.userError "a failure says nothing of its run")
  check (failed.worker == "tester" && exit failing == 3 && inOrder ([after] ++ times failed.readings ++ [← clock]))
    s!"a failure of {failed.worker} at {times failed.readings}"
  let slow ← run { arguments := sh "echo begun; sleep 100", timeout := some 1 }
  let some slept := metadataOf slow.result | throw (.userError "a timeout says nothing of its run")
  check (slow.status == RPC_DEADLINE_EXCEEDED && inOrder ([after] ++ times slept.readings ++ [← clock])
      && slept.readings.executionEnd - slept.readings.executionStart ≥ 900000000) s!"a timeout of {times slept.readings}"
  -- Getting the inputs and storing what the command left take time, too, which is there.
  let large ← store (ByteArray.mk (Array.replicate 8000000 120))
  let stored ← run { arguments := sh "cat in in > out", outputs := ["out"], root := { empty with files := #[("in", large, false)] } }
  let some kept := metadataOf stored.result | throw (.userError "a result that says nothing of its run")
  let k := kept.readings
  check (stored.status == RPC_OK && inOrder (times k) && k.fetchStart < k.fetchEnd && k.executionStart < k.executionEnd
      && k.uploadStart < k.uploadEnd) s!"inputs, a command or outputs that took no time: {times k}"
  -- Whatever runs actions for the server, a result that says something of a run by itself goes to nobody and is not kept, and
  -- an error without a result gets none from a run that is told.
  let told : Metadata.Ran := { worker := "odd", readings := {} }
  let hands : IO.Ref Performed ← IO.mkRef { executed := {} }
  let odd ← Executor.new cache fun _ _ _ => hands.get
  let asked ← request { arguments := sh "echo odd" }
  hands.set { executed := { result := withMetadata (plain first) told }, succeeded := true, ran := some told }
  for _ in [0:2] do
    let (refused, _) ← odd.execute room (← Caller.new) asked
    check (refused.status == RPC_INTERNAL && refused.result.isEmpty && !refused.cached) s!"own words were believed: {refused.status}"
  hands.set { executed := { status := RPC_UNAVAILABLE, message := "why" } }
  let (bare, _) ← odd.execute room (← Caller.new) asked
  check (bare.status == RPC_UNAVAILABLE && bare.result.isEmpty) "an error of which no run is told has a result"
  hands.set { executed := { result := plain first }, succeeded := true, ran := some told }
  let (believed, _) ← odd.execute room (← Caller.new) asked
  check (believed.status == RPC_OK && ((metadataOf believed.result).map (·.worker)) == some "odd") "a plain result is not believed"
  -- A command that was stopped and wrote nothing has a result all the same, which says when it ran and nothing else, and the
  -- response has it: Bazel reads how long a timeout took from there.
  let mute ← run { arguments := sh "sleep 100", timeout := some 1 }
  let some silent := metadataOf mute.result | throw (.userError "a timeout that wrote nothing says nothing of its run")
  check (mute.status == RPC_DEADLINE_EXCEEDED && plain mute == .empty && silent.worker == "tester"
      && silent.readings.executionEnd - silent.readings.executionStart ≥ 900000000) s!"a silent timeout of {times silent.readings}"
  let sent := (do metadataOf (← submessage (← fields (encodeExecuteResponse mute)) 1))
  check (sent == some silent) "the response to a silent timeout has no result that says when it ran"
  let unknown ← run { arguments := ["/nonexistent"] }
  check (unknown.result.isEmpty) "an action that did not run has a result"
  -- The message has each time in its field, and the name, and gives them back, also next to other fields of a result.
  let sample : Metadata.Ran := { worker := "a worker", readings := {
    queued := 1700000000123456789, workerStart := 2, fetchStart := 3000000000, fetchEnd := 4, executionStart := 5
    executionEnd := 6999999999, uploadStart := 7, uploadEnd := 0, workerCompleted := 18446744073709551615 } }
  check (decodeMetadata (encodeMetadata sample) == some sample) "the message does not give back what it was made of"
  check (metadataOf (withMetadata (plain first) sample) == some sample && metadataOf (plain first) == none)
    "a result does not give back what it says of its run"
  -- A result says it once, and is known to say it: also if what it has there is no message, or of another kind.
  let said (result : ByteArray) : Nat := ((fields result).map fun fs => (fs.fields.filter (·.number == 9)).size).getD 0
  check (said first.result == 1 && said napped.result == 1 && said (plain first) == 0) "a result says it more than once, or never"
  check (saysItself first.result && !saysItself (plain first) && !saysItself .empty && saysItself (putNumber (plain first) 9 1)
    && saysItself (ByteArray.mk #[0xff])) "a result that says something of its run is not known to"
  let some fs := fields (encodeMetadata sample) | throw (.userError "a malformed message")
  let stamp (number : UInt64) : Option (UInt64 × UInt64) := do
    let t ← fields (← submessage fs number)
    return (lastVarint t 1, lastVarint t 2)
  check (lastBytes fs 1 == "a worker".toUTF8 && stamp 2 == some (1700000000, 123456789) && stamp 3 == some (0, 2)
    && stamp 4 == some (18446744073, 709551615) && stamp 5 == some (3, 0) && stamp 6 == some (0, 4) && stamp 7 == some (0, 5)
    && stamp 8 == some (6, 999999999) && stamp 9 == some (0, 7) && stamp 10 == some (0, 0)) "a time in another field, or another time"
  let environment ← run { arguments := ["/usr/bin/env"] }
  let names := ((← log environment).splitOn "\n").filterMap fun l => if l.isEmpty then none else (l.splitOn "=").head?
  check (names.all (["PATH", "TMPDIR", "PWD"].contains ·)) s!"more variables than expected: {names}"

  -- Inputs that are the same take their space once, if they may be used in the same way: also in other actions.
  let same (script : String) (contents := data) : IO Executed := run {
    arguments := sh script, doNotCache := true
    root := { empty with files := #[("a", contents, false), ("b", contents, false), ("program", contents, true)] } }
  let links := "stat -c '%h %a' a b program; cmp a program"
  let held ← store "the same".toUTF8
  for _ in [0:2] do
    let e ← same links held
    check ((← log e) == "3 444\n3 444\n2 555\n" && exit e == 0) s!"unexpected files: {← log e}"
  -- One that an action changed is not given to the next.
  let changed ← same "sleep 0.1; chmod u+w a && echo changed! > a; cat b" held
  check ((← log changed) == "changed!\n") s!"that is another file: {← log changed}"
  let after ← same s!"cat a b program; {links}" held
  check ((← log after) == "the samethe samethe same3 444\n3 444\n2 555\n") s!"changed for others: {← log after}"
  -- Nor is one whose permissions it changed, even if nothing else.
  discard <| same "chmod 755 a; chmod 600 program" held
  let again ← same links held
  check ((← log again) == "3 444\n3 444\n2 555\n") s!"other permissions than before: {← log again}"
  -- If someone removes what is kept, actions do without.
  Files.removeTree (directory / "rbe-shared")
  let without ← same "stat -c %h program" held
  check ((← log without) == "1\n") s!"not without what was kept: {without.message} {← log without}"
  -- A second one in the same directory does without.
  let second ← Worker.new directory
  let alone ← second.perform (.ofCache cache group)
    (← (cache.blob? group (← request { arguments := sh "stat -c %h a", outputs := []
                                       root := { empty with files := #[("a", held, false)] } }).action_digest)).get!
  check (alone.succeeded && (← log alone.executed) == "1\n") s!"not alone: {← log alone.executed}"

  -- Outputs: files, directories, links, and what is not there.
  let outputs ← run { arguments := sh "echo x > a/b/file; chmod +x a/b/file; mkdir -p d/same d/other; echo y > d/same/f; \
      echo y > d/other/f; ln -s nowhere d/l; ln -s f link; echo no > unnamed; echo e >&2"
                      outputs := ["a/b/file", "d", "link", "none"] }
  let some fs := fields outputs.result | throw (.userError "a malformed result")
  check ((repeated fs 2).size == 1 && (repeated fs 3).size == 1 && (repeated fs 12).size == 1) "other outputs than named"
  let some file := fields (repeated fs 2)[0]! | throw (.userError "a malformed file")
  check (lastBytes file 1 == "a/b/file".toUTF8 && lastVarint file 4 == 1) "the file is not as it was"
  check ((← log outputs 8) == "e\n") "no standard error"
  let some tree := (do decodeDigest (← submessage (← fields (repeated fs 3)[0]!) 3)) | throw (.userError "no tree")
  let some tree ← cache.blob? group tree | throw (.userError "the tree is not stored")
  let some tree := fields tree | throw (.userError "a malformed tree")
  -- `same` and `other` are the same directory, so it is there once.
  check ((repeated tree 1).size == 1 && (repeated tree 2).size == 1) "the tree has other directories"
  let some root := decodeDirectory (repeated tree 1)[0]! | throw (.userError "a malformed root")
  check (root.directories.map (·.1) == #["other", "same"] && root.symlinks == #[("l", "nowhere")]) "the root is wrong"

  -- One that cannot be looked at is not the same as none, and errors say where.
  let hidden ← run { arguments := sh "mkdir -p p; echo a > p/a; chmod 0 p", outputs := ["p/a"] }
  check (hidden.status == RPC_INTERNAL) s!"an output that cannot be seen is left out"
  let none ← run { arguments := sh "rmdir f && echo a > f", outputs := ["f/a", "g/a"] }
  check (none.status == RPC_OK && exit none == 0) s!"nothing below a file is an error: {none.message}"
  let pipe ← run { arguments := sh "mkdir -p d/s; mkfifo d/s/p", outputs := ["d"] }
  check (pipe.status == RPC_INVALID_ARGUMENT && pipe.message == "the output 'd/s/p' is no file, directory or link")
      s!"stored a pipe: {pipe.message}"
  let all ← run { arguments := sh "mkfifo p", outputs := [""] }
  check (all.message == "the output 'p' is no file, directory or link") s!"stored a pipe: {all.message}"

  -- Failures are answered as they are, and not kept.
  for _ in [0:2] do
    let failed ← run { arguments := sh "echo why >&2; exit 3" }
    check (failed.status == RPC_OK && !failed.cached && exit failed == 3 && (← log failed 8) == "why\n") "a failure got lost"
  let secret : Job := { arguments := sh "echo once", doNotCache := true }
  for _ in [0:2] do check (!(← run secret).cached) "cached though told not to"

  -- What is missing is named, all of it.
  let absent (n : Nat) : Digest := digestOf (toString n).toUTF8
  let missing ← run { arguments := sh "true", root := { empty with files := #[("a", absent 1, false), ("b", absent 2, false)] } }
  check (missing.status == RPC_FAILED_PRECONDITION && missing.missing.size == 2) "missing inputs are not named"
  -- One that is missing before anything malformed is, too: the client can do something about it.
  let bad ← store "not a directory".toUTF8
  let after ← run { arguments := sh "true", root := { empty with directories := #[("a", absent 1), ("b", bad)] } }
  check (after.status == RPC_FAILED_PRECONDITION && after.missing == #[absent 1]) "a missing directory is not named"
  let before ← run { arguments := sh "true", root := { empty with directories := #[("a", bad), ("b", absent 1)] } }
  check (before.status == RPC_INVALID_ARGUMENT) "accepted a malformed directory"
  -- The first one missing comes first.
  let ordered ← run { arguments := sh "true",
                      root := { empty with files := (Array.range 50).map fun n => (s!"f{100 + n}", absent n, false) } }
  check (ordered.missing == (Array.range 50).map absent) "missing inputs are not named in order"
  -- Those that are missing count, too: else looking for them could take minutes.
  let lost ← store (encodeDirectory { empty with files := (Array.range 100).map fun n => (s!"{n}", absent n, false) })
  let often ← store (encodeDirectory { empty with directories := (Array.range 100).map fun n => (s!"{n}", lost) })
  let lookups ← IO.mkRef 0
  let look (d : Digest) : IO (Option ByteArray) := do lookups.modify (· + 1); cache.blob? group d
  let found ← inputs look look (·.files ≤ 500) often
  check (found.missing == (Array.range 100).map absent && found.refused matches some .tooLarge) "missing inputs do not count"
  -- The root, six directories, and one file more than there may be.
  check ((← lookups.get) == 1 + 6 + 501) s!"looked for {← lookups.get} missing inputs"
  -- A few blobs can stand for many long names.
  let long ← store (encodeDirectory { empty with symlinks := #[("l", String.ofList (List.replicate 4194304 'x'))] })
  let many ← run { arguments := sh "true", root := { empty with directories := (Array.range 70).map fun n => (s!"d{n}", long) } }
  check (many.status == RPC_INVALID_ARGUMENT && many.message == "too many or too large inputs") s!"accepted long names: {many.message}"
  let none ← execute { action_digest := absent 3, skip_cache_lookup := false }
  check (none.status == RPC_FAILED_PRECONDITION && none.missing == #[absent 3]) "a missing action is not named"
  -- An action and a command that are too large by their digests are refused, and not looked for: a missing one is not named. With a
  -- byte less they are.
  let ofSize (size : Int64) : Digest := { absent 3 with size_bytes := size }
  let commanded (command : Digest) : IO ExecuteRequest := do
    let action := putBytes (putBytes .empty 1 (putDigest .empty command)) 2 (putDigest .empty (← store (encodeDirectory empty)))
    return { action_digest := ← store action, skip_cache_lookup := false }
  let rooted (root : Digest) : IO ExecuteRequest := do
    let action := putBytes (putBytes .empty 1 (putDigest .empty (← store (field .empty 1 "true")))) 2 (putDigest .empty root)
    return { action_digest := ← store action, skip_cache_lookup := false }
  let nested (directory : Digest) : IO ExecuteRequest := do
    rooted (← store (encodeDirectory { empty with directories := #[("a", directory)] }))
  for (name, size, ask) in ([("action", 16384, fun d => return { action_digest := d, skip_cache_lookup := false }),
      ("command", 16777216, commanded), ("input directory", 134217728, rooted), ("input directory", 134217728, nested)]
      : List (String × Int64 × (Digest → IO ExecuteRequest))) do
    let largest ← execute (← ask (ofSize size))
    check (largest.status == RPC_FAILED_PRECONDITION && largest.missing == #[ofSize size])
      s!"the largest {name} is not looked for: {largest.status} {largest.message}"
    let larger ← execute (← ask (ofSize (size + 1)))
    check (larger.status == RPC_INVALID_ARGUMENT && larger.missing.isEmpty
        && larger.message.contains s!"{name}, by its digest, is not between 0 and {size} bytes")
      s!"a byte more than the largest {name}: {larger.status} {larger.message}"
  -- Nor is a directory that is too large looked for if it is stored. This storage has an empty blob for every other digest.
  let asked ← IO.mkRef (#[] : Array Digest)
  let (large, within) := (ofSize 134217729, ofSize 134217728)
  let parent := encodeDirectory { empty with directories := #[("a", within), ("b", large)] }
  let has (d : Digest) : IO (Option ByteArray) := do
    asked.modify (·.push d)
    return some (if d == digestOf parent then parent else .empty)
  let found ← inputs has has Size.fits (digestOf parent)
  check (found.refused matches some .largeDirectory && found.missing.isEmpty && (← asked.get) == #[digestOf parent, within])
    s!"{(← asked.get).size} directories were looked for"
  -- An action that is stored is refused, too.
  let padded ← run { arguments := sh "true", platform := [("a", "".pushn 'x' 16384)] }
  check (padded.status == RPC_INVALID_ARGUMENT && padded.message.startsWith "the size of the action") s!"accepted: {padded.message}"

  -- An output that is larger than a blob may be is the action's to mend, and is not read. One for which there is no room now may
  -- be asked for again. The files are made up: one of that size takes long to write.
  let large : Disk IO Unit := {
    look := fun _ => return .file (MAX_CAS_BLOB_SIZE_BYTES.toUInt64 + 1) false
    read := fun _ => throw (.userError "a file that is too large was read"), entries := fun _ => return [], put := fun _ _ => return true }
  let full : Disk IO Unit := { large with look := fun _ => return .file 1 false, read := fun _ => return "x".toUTF8
                                          put := fun _ _ => return false }
  for (name, disk, status) in [("too large", large, RPC_INVALID_ARGUMENT), ("without room", full, RPC_RESOURCE_EXHAUSTED)] do
    match ← (storeOutputs disk [("out", ())] {}).run with
    | .error (code, _) => check (code == status) s!"an output {name} is given up with status {code}"
    | .ok _ => throw (.userError s!"an output {name} was stored")

  -- Nothing is made outside of the action's directory.
  let outside := System.FilePath.mk tmp / "outside"
  IO.FS.createDir outside
  let evil ← store (encodeDirectory { empty with files := #[("file", data, false)] })
  let out := outside.toString
  for (name, root) in [
      ("a link and a directory of one name", { empty with symlinks := #[("d", out)], directories := #[("d", evil)] }),
      ("a link and a file of one name", { empty with symlinks := #[("f", out ++ "/file")], files := #[("f", data, false)] }),
      ("the name ..", { empty with directories := #[("..", evil)] }),
      ("a name with a slash", { empty with files := #[("../../../outside/file", data, false)] }),
      ("an empty name", { empty with files := #[("", data, false)] })] do
    let e ← run { arguments := sh "true", root }
    check (e.status == RPC_INVALID_ARGUMENT) s!"accepted {name}"
  check (← outside.readDir).isEmpty "something was made outside"
  -- Inputs that cannot be made: two of one name are the action's to mend. Whatever else the file system refuses is taken for
  -- the worker's doing, after which a client may ask again: here a name that is longer than a file's may be.
  let twice ← run { arguments := sh "true", root := { empty with symlinks := #[("f", "x")], files := #[("f", data, false)] } }
  check (twice.status == RPC_INVALID_ARGUMENT && twice.message.startsWith "cannot set up the inputs" && twice.result.isEmpty)
    s!"two inputs of one name: {twice.status} {twice.message}"
  let unmade ← run { arguments := sh "true", root := { empty with files := #[("".pushn 'n' 300, data, false)] } }
  check (unmade.status == RPC_INTERNAL && unmade.message.startsWith "cannot set up the inputs" && unmade.result.isEmpty)
    s!"an input that the file system refuses: {unmade.status} {unmade.message}"
  -- A program that cannot be started: one that is not there, may not be run or is a directory is the action's to mend. Whatever
  -- else keeps it from starting is taken for the worker's doing: here arguments that are too long for any program.
  for (name, job) in ([("a program that is not there", { arguments := ["./nothing"] }),
      ("a program that may not be run", { arguments := ["./f"], root := { empty with files := #[("f", data, false)] } }),
      ("a directory for a program", { arguments := ["./d"], root := { empty with directories := #[("d", evil)] } })]
      : List (String × Job)) do
    let e ← run job
    check (e.status == RPC_INVALID_ARGUMENT && e.message.startsWith "cannot run" && e.result.isEmpty)
      s!"{name}: {e.status} {e.message}"
  -- A file that may be run and is no program is run by the shell, as `execvp` has it: it is not refused.
  let script ← store "echo by the shell\n".toUTF8
  let text ← run { arguments := ["./t"], root := { empty with files := #[("t", script, true)] }, doNotCache := true }
  check (text.status == RPC_OK && (← log text) == "by the shell\n") s!"a text that is no program: {text.status} {text.message}"
  let unstarted ← run { arguments := ["/bin/true", "".pushn 'x' 200000] }
  check (unstarted.status == RPC_INTERNAL && unstarted.message.startsWith "cannot run" && unstarted.result.isEmpty)
    s!"arguments that are too long: {unstarted.status} {unstarted.message}"
  for path in ["../x", "/x", "a//b", "a/../b", "a/"] do
    check ((← run { arguments := sh "true", outputs := [path] }).status == RPC_INVALID_ARGUMENT) s!"accepted the output {path}"
  for (name, job) in ([("no arguments", { arguments := [] }), ("a missing program", { arguments := ["/nonexistent"] }),
      ("a missing directory", { arguments := sh "true", directory := "nowhere" }),
      ("output files of API 2.0", { arguments := sh "echo x > y", outputFiles := ["y"] }),
      ("devices that make no sense", { arguments := sh "true", platform := [("devices", "two gpu")] }),
      ("no devices", { arguments := sh "true", platform := [("devices", "0 gpu")] }),
      ("more devices than there are", { arguments := sh "true", platform := [("devices", "5 gpu")] }),
      ("three devices of a pair", { arguments := sh "true", platform := [("devices", "3 gpu in pair")] }),
      ("devices nobody has", { arguments := sh "true", platform := [("devices", "1 tpu")] }),
      ("a timeout of an hour and a nanosecond", { arguments := sh "true", timeout := some 3600, nanos := 1 }),
      ("a timeout of 2 hours", { arguments := sh "true", timeout := some 7200 })] : List (String × Job)) do
    check ((← run job).status == RPC_INVALID_ARGUMENT) s!"accepted {name}"

  -- A command is stopped after its timeout, with all that it started, and what it wrote is there.
  let start ← IO.monoMsNow
  -- The time is enough for the command to say what it started, also on a machine that has much else to do.
  let started := System.FilePath.mk tmp / "started"
  let late ← run {
    arguments := sh s!"echo begun; sleep 100 & echo $! > {started}; sleep 100 & echo $! >> {started}; wait", timeout := some 4 }
  check (late.status == RPC_DEADLINE_EXCEEDED && (← log late) == "begun\n") s!"no timeout: {late.status} {late.message}"
  check (late.message == "stopped after 4 s, the timeout of the action") s!"the timeout is told as: {late.message}"
  check (stoppedAfter 3600000 false == "stopped after 3600 s, the most that an action without a timeout runs here"
    && (stoppedAfter 1050 true).startsWith "stopped after 1.050 s,") "other words for the time"
  -- That the answer came in time does not show it: the server stops listening to a command that is gone, whatever it left. So the
  -- command said what it started, and none of that runs now. Where there is no `/proc`, this passes whatever runs.
  let pids := ((← IO.FS.readFile started).splitOn "\n").filter (!·.isEmpty)
  check (pids.length == 2) s!"the command did not say what it started: {pids}"
  for pid in pids do
    -- What was killed is there until whoever has it now has asked what came of it: its state is `Z` then.
    let runs : IO Bool := do
      match ← (IO.FS.readFile s!"/proc/{pid}/stat").toBaseIO with
      | .error _ => return false
      | .ok stat => return !(((stat.splitOn ") ").getLast!).startsWith "Z")
    let mut left := true
    for _ in [0:500] do
      left ← runs
      if !left then break
      IO.sleep 10
    check (!left) s!"process {pid}, which the command started, runs after the command was stopped"
  -- One that leaves something running is done when it ends itself.
  let left ← run { arguments := sh "sleep 100 & echo left" }
  check (left.status == RPC_OK && (← log left) == "left\n") "waited for what was left running"
  check ((← IO.monoMsNow) - start < 20000) "that took too long"
  let loud ← run { arguments := sh "yes" }
  -- One that writes more than is kept would do so again: it is told so for good, and has no result.
  check (loud.status == RPC_INVALID_ARGUMENT && loud.result.isEmpty && !loud.cached) s!"accepted any amount of output: {loud.status}"
  -- Nor is what fits kept for all of it, if the command is done before we notice.
  -- What a command wrote is there, even if something that it left running holds on to its output.
  let held ← run { arguments := sh "echo hello; setsid sleep 30 & sleep 0.3" }
  check (held.status == RPC_OK && (← log held) == "hello\n") s!"output was lost: {held.status}"
  let cut ← run { arguments := sh "head -c 67200000 /dev/zero; echo tail" }
  check (cut.status == RPC_INVALID_ARGUMENT) s!"output was cut off: {cut.status}"

  -- The log has the status that the client gets: for `Execute` that is in the message, under a call that is `OK`. Its words are
  -- in the same line, whatever is in them: a client's words may have any length, and characters that a terminal obeys.
  let answered : Grpc.Reply := { Grpc.Reply.one (ByteArray.mk #[1, 2, 3]) with
    told := some { code := RPC_UNAVAILABLE, message := "no worker\nis\x1bthere" } }
  let long : Grpc.Reply := { answered with told := some { code := RPC_INVALID_ARGUMENT, message := "".pushn 'x' 100000 } }
  check ((long.logged "Execute" 7).length == Grpc.maxLogged + 3 && (long.logged "Execute" 7).endsWith "xxx...")
    s!"a line of the log has {(long.logged "Execute" 7).length} characters"
  check (answered.logged "Execute" 7 == s!"Execute {RPC_UNAVAILABLE} 8B 7ms: no worker is there")
    s!"logged as: {answered.logged "Execute" 7}"
  let found : Grpc.Reply := { status := { code := RPC_NOT_FOUND } }
  check (found.logged "GetActionResult" 0 == s!"GetActionResult {RPC_NOT_FOUND} 0B 0ms") s!"logged as: {found.logged "GetActionResult" 0}"

  -- An action whose caller has left does not begin.
  let gone ← Caller.new
  gone.leave
  let mark := (System.FilePath.mk tmp / "ran").toString
  let (unwanted, _) ← executor.execute room gone (← request { arguments := sh s!"echo > {mark}" })
  check (unwanted.status == RPC_INTERNAL && !(← System.FilePath.pathExists mark)) "ran for nobody"

  -- An action knows its devices if it asked for some, and is not run where nobody is as it wants.
  let has (devices : String) : IO (List (List String)) := do
    let e ← run { arguments := sh "echo $RBE_DEVICES", platform := [("devices", devices)], doNotCache := true }
    check (e.status == RPC_OK) s!"{devices}: {e.status} {e.message}"
    return ((← log e).trimAscii.toString.splitOn ";").map (·.splitOn " ")
  let pair ← has "2 gpu in pair"
  check (pair == [["gpu0", "gpu1"]] || pair == [["gpu2", "gpu3"]]) s!"that is no pair: {pair}"
  let parts ← has "2 gpu in pair, 1 gpu + 1 cpu"
  check (parts.map List.length == [2, 2] && parts.flatten.eraseDups.length == 4) s!"those are not two parts: {parts}"
  let other ← run { arguments := sh "true", platform := [("os", "other")] }
  -- The server is new, so a worker may still come: whoever asks may ask again.
  check (other.status == RPC_UNAVAILABLE && other.missing.isEmpty && other.result.isEmpty)
    s!"accepted a platform that nobody has, or named a blob: {other.status}"

  -- An action that says which setup it shares runs like any other, on a worker that has neither property, and its command has the
  -- variable that names its tools. So does the second action of a test, which has the variable and not the tools.
  let tool ← store "a tool".toUTF8
  let shares : Job := { arguments := sh "echo $RBE_AFFINITY; cat tool 2> /dev/null", environment := [("RBE_AFFINITY", "tool")]
                        platform := [("affinity", "exclusive"), ("persistentWorkerKey", "5f1a")], doNotCache := true }
  let keyed ← run { shares with root := { empty with files := #[("tool", tool, false)] } }
  check (keyed.status == RPC_OK && (← log keyed) == "tool\na tool") s!"one with a key: {keyed.status} {keyed.message} {← log keyed}"
  check ((← given.get) == some { key := .tools (Sha256.hash (Affinity.hashed [tool])), mode := .exclusive })
    "what was read of the action's tools did not go with it"
  let without ← run shares
  check (without.status == RPC_OK && (← log without) == "tool\n") s!"one without its tools: {without.status} {without.message}"
  check ((← given.get) == some { key := Affinity.sentKey "5f1a", mode := .exclusive }) "Bazel's key did not go with the action"
  -- For a caller who has left, nothing is read of the action: not its tools, which are there, nor Bazel's key.
  let gone ← Caller.new
  gone.leave
  let (left, _) ← executor.execute room gone (← request { shares with root := { empty with files := #[("tool", tool, false)] } })
  check (left.status == RPC_INTERNAL && (← given.get) == Option.none) s!"something was read for a caller who had left: {left.status}"
  -- One that says it wrongly is refused, and told why.
  let wrong ← run { arguments := sh "true", platform := [("affinity", "always")] }
  check (wrong.status == RPC_INVALID_ARGUMENT && wrong.message.contains "affinity") s!"another mode: {wrong.status} {wrong.message}"
  let many ← run { arguments := sh "true", environment := [("RBE_AFFINITY", ":".intercalate (List.replicate 1001 "tool"))] }
  check (many.status == RPC_INVALID_ARGUMENT && many.message.contains "RBE_AFFINITY") s!"too many: {many.status} {many.message}"

  -- Many at once: a program that was only just written can be executed.
  let tasks ← (List.range 200).mapM fun i => IO.asTask (prio := .dedicated) do
    let e ← run { job with arguments := ["./script", toString i] }
    check (e.status == RPC_OK && exit e == 0 && (← log e).startsWith s!"{i} ") s!"action {i}: {e.status} {e.message}"
  for t in tasks do IO.ofExcept (← IO.wait t)

  -- A directory that cannot be written to is removed all the same.
  check (exit (← run { arguments := sh "mkdir -p a/b; touch a/b/c; chmod 0 a/b" }) == 0) "that failed"
  let left := ((← directory.readDir).map (·.fileName)).filter fun n => !n.startsWith "rbe-shared"
  check left.isEmpty s!"left behind: {left}"
  IO.println "all as expected"

public def main : IO UInt32 := do
  -- The pool's threads never end, so the process has to.
  try test; IO.Process.exit 0
  catch e => IO.eprintln e; IO.Process.exit 1
