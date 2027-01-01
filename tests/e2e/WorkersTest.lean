module

import tests.e2e.Bazel
import tests.e2e.Workspace

/-! Bazel has a server run all actions of `tests.e2e.Workspace` on two workers. Then one of the workers is killed while it runs some, and
the build goes on. A third one has devices that the others do not have, and gets the actions that ask for them.

Run as `workers_test RBE BAZEL`. -/

/-- Waits until `done`, for at most a minute. -/
partial def waitFor (what : String) (done : IO Bool) (tries : Nat := 6000) : IO Unit := do
  if ← done then return
  check (tries > 0) s!"waited in vain for {what}"
  IO.sleep 10
  waitFor what done (tries - 1)

public def main (args : List String) : IO UInt32 :=
  endToEnd args workspace (fun _ _ => return #["--workers=127.0.0.1:0"]) fun s => do
    let address := ((← s.line).trimAscii.toString.splitOn " ").getLast!
    let worker (name : String) (has : Array String := #["--jobs=2"]) := IO.Process.spawn {
      cmd := s.rbe, args := #["worker", s!"--server={address}", s!"--directory={s.tmp / name}"] ++ has }
    let bazel (name : String) (args : Array String) : IO Ran := do
      let ran ← s.run name (#["build", s!"--remote_executor={s.address}", "--spawn_strategy=remote",
        "--noremote_local_fallback"] ++ args)
      check (ran.exitCode == 0) s!"the {name} build failed:\n{ran.log}"
      return ran
    /- How many of the outputs with this ending or beginning a worker made. -/
    let madeBy (worker : String) (ran : Ran) (which : String → Bool) : Nat :=
      (ran.outputs.filter fun (path, bytes) => which path &&
        ((String.fromUTF8? bytes).getD "").startsWith (s.tmp / worker).toString).size
    let one ← worker "one"
    let two ← worker "two"
    let three ← worker "three" #["--devices=2 cpu, 2 pair(2 gpu)", "--platform=pool=gpus"]
    -- Two workers that say they are the same machine: the server takes one, and the other says why it is not taken.
    let twin (name : String) : IO (IO.FS.Handle × IO Unit) := do
      let child ← IO.Process.spawn {
        cmd := s.rbe, stderr := .piped
        args := #["worker", s!"--server={address}", s!"--directory={s.tmp / name}", "--jobs=1", "--platform=pool=twins", "--node=twin"] }
      return (child.stderr, stop child)
    let twins ← ["twin-one", "twin-two"].mapM twin
    try
      let says ← twins.mapM fun t => IO.asTask (prio := .dedicated) t.1.getLine
      waitFor "one of two workers of one name to say that it is refused" do says.anyM (IO.hasFinished ·)
      let mut said := ""
      for t in says do if ← IO.hasFinished t then said := said ++ (← IO.ofExcept t.get)
      check (said.contains "no connection to the server: the server does not take this worker: there is a machine called twin already")
        s!"a worker that is refused says: {said}"
    finally
      for t in twins do t.2
    try
      let first ← bazel "first" #["//..."]
      check (first.log.contains s!"{actions} remote") s!"not every action ran remotely:\n{first.log}"
      let byOne := madeBy "one" first (·.endsWith ".file")
      let byTwo := madeBy "two" first (·.endsWith ".file")
      check (byOne > 0 && byTwo > 0 && byOne + byTwo == 41) s!"one made {byOne} of 41, and two {byTwo}"
      let second ← bazel "second" #["//..."]
      check (second.log.contains s!"{actions} remote cache hit") s!"not every action was cached:\n{second.log}"
      check (first.outputs == second.outputs) "the outputs differ"

      let pairs ← bazel "second" ((Array.range 6).map (s!"//:pair{·}"))
      for i in [0:6] do
        let some (_, bytes) := pairs.outputs.find? (·.1.endsWith s!"pair{i}") | throw (.userError s!"no pair{i}")
        let lines := (String.fromUTF8! bytes).splitOn "\n"
        check (lines[0]!.startsWith (s.tmp / "three").toString) s!"pair{i} ran on another worker: {lines}"
        check (lines[1]! == "gpu0 gpu1" || lines[1]! == "gpu2 gpu3") s!"pair{i} got no pair: {lines}"

      -- A test says so with `test.` before each property, and then what builds it runs anywhere.
      let tested ← s.run "second" #["test", s!"--remote_executor={s.address}", "--spawn_strategy=remote",
        "--noremote_local_fallback", "--test_output=errors", "//:pair_test"]
      check (tested.exitCode == 0) s!"the test got no pair:\n{tested.log}\n{tested.out}"

      let slow := (Array.range 12).map (s!"//:slow{·}")
      let spawns := s.tmp / "spawns.json"
      let building ← IO.asTask (prio := .dedicated)
        (bazel "third" (slow ++ #["--jobs=12", s!"--execution_log_json_file={spawns}"]))
      waitFor "the second worker to have two actions" do return (← actionsIn (s.tmp / "two")) == 2
      two.kill
      let third ← IO.ofExcept (← IO.wait building)
      let slowBy (worker : String) := madeBy worker third (·.contains "slow")
      check (slowBy "one" + slowBy "two" == 12 && slowBy "one" > 0) s!"one made {slowBy "one"} of 12, and two {slowBy "two"}"
      check ((← actionsIn (s.tmp / "one")) == 0) "directories of actions are left"
      -- Bazel gets what each result says of its run, from a worker on another connection: how long the command took there,
      -- also for those that ran again after their worker was killed.
      let took := spawnsSay (← IO.FS.readFile spawns) "executionWallTime"
      check (took.length == 12 && took.all fun t => wholeSeconds t ≥ 2 && wholeSeconds t < 600)
        s!"Bazel did not get how long twelve actions ran: {took}"
      IO.println s!"{byOne} and {byTwo} on the two workers; after one was killed, {slowBy "one"} and {slowBy "two"}"
    finally
      stop one
      stop two
      stop three
