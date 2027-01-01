module

import tests.e2e.Bazel
import tests.e2e.Workspace

/-! Bazel has our server run all actions of `tests.e2e.Workspace`, forgets everything it has, and builds again. The server's log, on
standard error, has the status that Bazel got for each action. Bazel reads from a result when the action ran, also if the result
is from the cache.

Run as `execution_test SERVER BAZEL`. -/

/-- Runs the program for at most so many milliseconds: whether it ended by itself, with what, and what it wrote to standard output
and to standard error. One that still runs then is ended, so a program that is to refuse its flags and does not is seen, and
does not keep listening. -/
def runFor (ms : Nat) (rbe : String) (args : Array String) : IO (Bool × UInt32 × String × String) := do
  let child ← IO.Process.spawn { cmd := rbe, args, stdout := .piped, stderr := .piped }
  let out ← IO.asTask (prio := .dedicated) child.stdout.readToEnd
  let err ← IO.asTask (prio := .dedicated) child.stderr.readToEnd
  let mut code := none
  for _ in [0:ms / 20] do
    if let some c ← child.tryWait then
      code := some c
      break
    IO.sleep 20
  if code.isNone then stop child
  return (code.isSome, code.getD 0, ← IO.ofExcept out.get, ← IO.ofExcept err.get)

public def main (args : List String) : IO UInt32 :=
  endToEnd args workspace (fun tmp _ => return #[s!"--execute={tmp / "actions"}", "--log"]) fun s => do
    -- The lines of the log about `Execute` that are not for a success, since `logged` last found them as they should be. Another
    -- thread reads what the server writes, so a line may come a moment after Bazel is done: `logged` waits for that, for at most
    -- ten seconds.
    let seen ← IO.mkRef 0
    let refusals : IO (List String) := do
      let all := ((← s.errors).splitOn "\n").filter fun line => line.startsWith "Execute " && !line.startsWith "Execute 0 "
      return all.drop (← seen.get)
    let logged (what : String) (ok : List String → Bool) : IO Unit := do
      for _ in [0:1000] do
        let lines ← refusals
        if ok lines then
          seen.modify (· + lines.length)
          return
        IO.sleep 10
      throw (.userError s!"{what}:\n{← refusals}")
    let bazel (name command : String) (args : Array String) : IO Ran :=
      s.run name (#[command, s!"--remote_executor={s.address}", "--spawn_strategy=remote", "--genrule_strategy=remote",
        "--noremote_local_fallback"] ++ args)
    let build (name : String) : IO Ran := do
      let ran ← bazel name "build" #["//..."]
      check (ran.exitCode == 0) s!"the {name} build failed:\n{ran.log}"
      return ran
    let first ← build "first"
    check (first.log.contains s!"{actions} remote") s!"not every action ran remotely:\n{first.log}"
    let ran := first.outputs.filter fun (path, _) => path.endsWith ".file"
    check (ran.size == 41) s!"only {ran.size} outputs"
    for (path, bytes) in ran do
      check ((String.fromUTF8! bytes).startsWith (s.tmp / "actions").toString) s!"{path} was not made by our server"
    let second ← build "second"
    check (second.log.contains s!"{actions} remote cache hit") s!"not every action was cached:\n{second.log}"
    check (first.outputs == second.outputs) "the outputs differ"
    for _ in [0:1000] do
      if (← s.errors).contains "\nExecute 0 " then break
      IO.sleep 10
    check ((← s.errors).contains "\nExecute 0 " && (← refusals).isEmpty) s!"the log is not of actions that all ran:\n{← refusals}"

    -- No worker has the platform of this one. Bazel shows the server's words, which name the properties and say what to do, and
    -- the log has the status that Bazel got, each time it asked.
    let nowhere ← bazel "second" "build" #["//:pair0"]
    let words := "no worker with the platform properties \"pool\"=\"gpus\" is there that could run this: start one with these in \
      --platform that has the devices that the action asks for, and a --node if it asks for nodes, or change the exec_properties \
      of the action"
    check (nowhere.exitCode != 0 && nowhere.log.contains words) s!"not refused in the server's words:\n{nowhere.log}"
    logged "the log does not have what Bazel got" fun lines =>
      !lines.isEmpty && lines.all fun line => line.startsWith "Execute 14 " && line.endsWith s!": {words}"

    let failed ← bazel "second" "build" #["//:fails"]
    check (failed.exitCode == 1 && failed.log.contains "the reason" && failed.log.contains "Exit 7")
      s!"not the failure we expect: {failed.exitCode}\n{failed.log}"
    let passed ← bazel "second" "test" #["//:passes_test"]
    check (passed.exitCode == 0) s!"the test failed:\n{passed.log}"
    let hung ← bazel "second" "test" #["//:hangs_test", "--test_timeout=3", "--test_output=errors"]
    check (hung.exitCode == 3 && (hung.log ++ hung.out).contains "TIMEOUT") s!"no timeout: {hung.exitCode}\n{hung.log}"
    logged "the log does not have the timeout" (·.any fun line => line.startsWith "Execute 4 " && line.contains ": stopped after ")
    check ((← actionsIn (s.tmp / "actions")) == 0) "directories of actions are left"

    -- Whoever starts the program wrongly reads which flag it is about, and what is wrong with it.
    for (args, code, words) in [
        (#["server", "--job=3"], 2, "--job is no flag here: there are --listen --memory"),
        (#["server", "--memory=16GB"], 2, "--memory is a number of GiB, and at least 2: not 16GB"),
        (#["server", "--log", "--log"], 2, "--log is there twice"),
        (#["worker", "--server=127.0.0.1:1", "--directory=x", "--devices=2 gpu("], 2, "--devices: something is missing at the end"),
        (#["worker", "--server=127.0.0.1:1", "--directory=x", "--platform=pool"], 2, "--platform: a property is a name, = and a value"),
        (#["worker", "--server=127.0.0.1:1", "--directory=x", "--jobs=2000"], 2, "--jobs: that is more than 1024 groups and devices"),
        (#["server", s!"--listen={(s.address.splitOn "//").getLast!}"], 1, "--listen: cannot listen at 127.0.0.1:"),
        -- Flags that make no sense together, or lack what they need, are refused.
        (#["server", "--execute=x", "--workers=127.0.0.1:0"], 2, "either --execute or --workers"),
        (#["server", "--execute="], 2, "--execute needs a directory"),
        (#["server", "--listen=127.0.0.1:0", "--jobs=2"], 2, "--jobs, --devices, --platform and --node go with --execute"),
        (#["server", "--listen=here"], 2, "--listen is an IPv4 address and a port: here"),
        (#["shard", "--memory=4"], 2, "--listen is missing"),
        (#["shard", "--listen=127.0.0.1:0", "--memory=1"], 2, "--memory is a number of GiB, and at least 2: not 1"),
        (#["worker", "--directory=x"], 2, "--server is missing"),
        (#["worker", "--server=127.0.0.1:1", "--directory="], 2, "--directory is missing"),
        -- Where actions run, an address of another machine is refused: nothing else keeps others from running commands.
        (#["server", "--execute=x", "--listen=0.0.0.0:0"], 2, "--listen has to be an address of this machine alone"),
        (#["server", "--workers=127.0.0.1:0", "--listen=192.168.0.1:0"], 2, "--listen has to be an address of this machine alone"),
        (#["server", "--workers=0.0.0.0:0"], 2, "--workers has to be an address of this machine alone"),
        (#["server", "--shards=127.0.0.1:1,10.0.0.1:1"], 2, "--shards has to be an address of this machine alone"),
        (#["shard", "--listen=0.0.0.0:0"], 2, "--listen has to be an address of this machine alone"),
        (#["worker", "--server=10.0.0.1:1", "--directory=x"], 2, "--server has to be an address of this machine alone")] do
      let (ended, exitCode, _, said) ← runFor 5000 s.rbe args
      check ended s!"rbe {args} went on running"
      check (exitCode == code && said.contains words) s!"rbe {args} ended with {exitCode} and said: {said}"

    -- Without flags a server listens at its usual place, on this machine. Its port may be taken where this runs, and then it
    -- says that it cannot listen there: either way it has read the place, and did not refuse its arguments.
    let (ended, exitCode, wrote, said) ← runFor 2000 s.rbe #["server"]
    check ((!ended && wrote.contains "listening on grpc://127.0.0.1:8980")
        || (ended && exitCode == 1 && said.contains "cannot listen at 127.0.0.1:8980"))
      s!"rbe server without flags: ended {ended} with {exitCode}, wrote: {wrote}, and said: {said}"

    -- Bazel gets what a result says of its run: how long the command took, and when it began. From the cache it gets what the
    -- result said when it was stored, so the same beginning.
    let spawns (name : String) : IO String := do
      let log := s.tmp / s!"{name}.json"
      let ran ← bazel name "build" #["//:slow0", s!"--execution_log_json_file={log}"]
      check (ran.exitCode == 0) s!"the {name} build failed:\n{ran.log}"
      IO.FS.readFile log
    let ran ← spawns "third"
    check (spawnsSay ran "runner" == ["remote"] && ranForTwoSeconds ran) s!"Bazel did not get when the action ran:\n{ran}"
    let cached ← spawns "fourth"
    check (spawnsSay cached "runner" == ["remote cache hit"]) s!"the action was not cached:\n{cached}"
    check (spawnsSay cached "startTime" == spawnsSay ran "startTime") s!"what is cached began at another time:\n{ran}\n{cached}"
    IO.println s!"{actions} actions run and cached, {second.outputs.size} outputs the same"
