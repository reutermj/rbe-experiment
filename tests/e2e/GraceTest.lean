module

import tests.e2e.Bazel

/-! What a user of Bazel sees of `--grace`, which says for how long a server waits for a worker that went, and for how long it counts
as new. Three servers, one after the other:

- One that waits for no time. An action for a platform without workers is refused for good at once: Bazel asks for it once, and the rest
  of the build goes on.
- One that waits for 5 seconds. Its only worker is killed while it runs an action, and none comes. After 5 seconds Bazel is told
  `UNAVAILABLE`, asks again, and is told `FAILED_PRECONDITION`.
- One that waits for an hour. Its only worker is killed while it runs an action, and another one comes: that runs the action, and Bazel
  asked once.

Nothing has to happen within the time that `--grace` says. Each wait of the test ends after a minute, so only a machine that is
slower than that fails it.

Run as `grace_test SERVER BAZEL`. -/

/-- An action that runs until the file `go` is there writes a line to `runs` as it begins. If nobody makes the file, it ends by itself. -/
def files (shared : System.FilePath) : List (String × String) := [
  ("MODULE.bazel", ""),
  ("BUILD.bazel", "load(\":defs.bzl\", \"runs\")
runs(name = \"nowhere\", command = \"true\", exec_properties = {\"pool\": \"none\"})
runs(name = \"ready\", command = \"true\")
runs(name = \"fine\", command = \"sleep 2\")
runs(name = \"long\", command = " ++ s!"\"echo >> {shared}/runs; for i in $(seq 600); do [ -e {shared}/go ] && break; sleep 0.1; done\")
"),
  ("defs.bzl", "def _runs_impl(ctx):
    out = ctx.actions.declare_file(ctx.label.name)
    ctx.actions.run_shell(outputs = [out], command = \"%s; echo done > %s\" % (ctx.attr.command, out.path))
    return [DefaultInfo(files = depset([out]))]

runs = rule(implementation = _runs_impl, attrs = {\"command\": attr.string()})
")]

/-- Waits until `done`, for at most a minute. -/
partial def waitFor (what : String) (done : IO Bool) (tries : Nat := 6000) : IO Unit := do
  if ← done then return
  check (tries > 0) s!"waited in vain for {what}"
  IO.sleep 10
  waitFor what done (tries - 1)

/-- The answers to `Execute` in the server's log so far: the status of each, and how many milliseconds it took. -/
def answered (s : Setup) : IO (List (String × Nat)) := do
  return (((← s.errors).splitOn "\n").filter (·.startsWith "Execute ")).map fun line =>
    let words := line.splitOn " "
    (words.getD 1 "", (((words.getD 3 "").takeWhile Char.isDigit).toString.toNat?).getD 0)

/-- The answers after the first `before`, once there are `n`. Another thread reads what the server writes, so a line may come a moment after
Bazel is done. -/
def answers (s : Setup) (n : Nat) (before : Nat := 0) : IO (List (String × Nat)) := do
  waitFor s!"{n} answers in the log" do return (← answered s).length ≥ before + n
  return (← answered s).drop before

def build (s : Setup) (name : String) (args : Array String) : IO Ran :=
  s.run name (#["build", s!"--remote_executor={s.address}", "--spawn_strategy=remote", "--noremote_local_fallback"] ++ args)

/-- Builds the long action on a server whose only worker is killed once it runs that. `andThen` is given what starts another worker, and
waits for the action to have begun there. Also gives how many answers there were before. -/
def withLostWorker (s : Setup) (shared : System.FilePath) (name : String) (andThen : IO Unit → IO Unit) : IO (Ran × Nat) := do
  let address := ((← s.line).trimAscii.toString.splitOn " ").getLast!
  let begun (n : Nat) := waitFor s!"the action to begin, time {n}" do
    if ← (shared / "runs").pathExists then return (← IO.FS.lines (shared / "runs")).size ≥ n else return false
  let start (worker : String) := IO.Process.spawn {
    cmd := s.rbe, args := #["worker", s!"--server={address}", s!"--directory={s.tmp / s!"{name}-{worker}"}", "--jobs=1"] }
  let one ← start "one"
  let first ← IO.mkRef (stop one)
  let others ← IO.mkRef (pure () : IO Unit)
  try
    -- The worker is there once an action has run. Until then Bazel may be told that none is.
    waitFor "the worker to run something" (tries := 10) do return (← build s name #["//:ready"]).exitCode == 0
    waitFor "the answer of that in the log" do return (← answered s).any (·.1 == "0")
    let before := (← answered s).length
    let building ← IO.asTask (prio := .dedicated) (build s name #["//:long"])
    begun 1
    (← first.swap (pure ()))
    andThen do
      let two ← start "two"
      others.set (stop two)
      begun 2
    return (← IO.ofExcept (← IO.wait building), before)
  finally
    -- A command goes on though its worker was killed.
    IO.FS.writeFile (shared / "go") ""
    (← first.get)
    (← others.get)

public def main (args : List String) : IO UInt32 := do
  let some tmp ← IO.getEnv "TEST_TMPDIR" | IO.eprintln "TEST_TMPDIR is not set"; return 2
  let shared (name : String) : IO System.FilePath := do
    let dir := (tmp : System.FilePath) / name
    IO.FS.createDirAll dir
    return dir

  let none ← shared "none"
  let code ← endToEnd args (files none) (fun tmp _ => return #[s!"--execute={tmp / "actions"}", "--log", "--grace=0"]) fun s => do
    let ran ← build s "none" #["--keep_going", "//:nowhere", "//:fine"]
    check (ran.exitCode != 0 && ran.log.contains "no worker with the platform properties \"pool\"=\"none\" is there")
      s!"not refused in the server's words: {ran.exitCode}\n{ran.log}"
    check (ran.log.contains "1 remote") s!"the rest of the build did not go on:\n{ran.log}"
    let all := (← answers s 2).map (·.1)
    check (all.length == 2 && all.contains "9" && all.contains "0") s!"not one answer with FAILED_PRECONDITION and one with OK: {all}"
  if code != 0 then return code

  let few ← shared "few"
  let code ← endToEnd args (files few) (fun _ _ => return #["--workers=127.0.0.1:0", "--log", "--grace=5"]) fun s => do
    let (ran, before) ← withLostWorker s few "few" fun _ => pure ()
    check (ran.exitCode != 0 && ran.log.contains "is there that could run this")
      s!"the build does not fail in the server's words: {ran.exitCode}\n{ran.log}"
    let all ← answers s 2 before
    check (all.map (·.1) == ["14", "9"]) s!"not UNAVAILABLE once, and then FAILED_PRECONDITION: {all}"
    check (all.head!.2 ≥ 5000) s!"the action gave up before the time was over: {all}"
  if code != 0 then return code

  let hour ← shared "hour"
  endToEnd args (files hour) (fun _ _ => return #["--workers=127.0.0.1:0", "--log", "--grace=3600"]) fun s => do
    let (ran, before) ← withLostWorker s hour "hour" fun another => do
      another
      IO.FS.writeFile (hour / "go") ""
    check (ran.exitCode == 0) s!"the build failed though a worker came in time:\n{ran.log}"
    let all ← answers s 1 before
    check (all.map (·.1) == ["0"]) s!"the action was not answered once: {all}"
    IO.println "refused at once without a wait, given up after it, and run by a worker that came in it"
