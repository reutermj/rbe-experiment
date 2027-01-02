module

import tests.e2e.Bazel
import tests.e2e.Workspace

/-! Bazel has an action, and a test, run on two machines at once, which are in one ultraserver of three machines in two. To Bazel each is
one action: it sees what both machines wrote, and the test fails if it does on one machine.

Run as `nodes_test RBE BAZEL`. -/

public def main (args : List String) : IO UInt32 :=
  endToEnd args workspace (fun _ _ => return #["--workers=127.0.0.1:0"]) fun s => do
    let address := ((← s.line).trimAscii.toString.splitOn " ").getLast!
    let worker (name location : String) := IO.Process.spawn {
      cmd := s.rbe, args := #["worker", s!"--server={address}", s!"--directory={s.tmp / name}", "--jobs=2",
        "--platform=pool=cluster", s!"--node={name}", s!"--address={name}.example", s!"--location=spine1/{location}"] }
    let remote := #[s!"--remote_executor={s.address}", "--spawn_strategy=remote", "--noremote_local_fallback"]
    -- The one that is alone in its ultraserver comes first.
    let a ← worker "a" "ultra1"
    let b ← worker "b" "ultra2"
    let c ← worker "c" "ultra2"
    try
      let spawns := s.tmp / "spawns.json"
      let built ← s.run "first" (#["build", "//:on_nodes", "--remote_print_execution_messages=all",
        s!"--execution_log_json_file={spawns}"] ++ remote)
      check (built.exitCode == 0) s!"the build failed:\n{built.log}"
      -- The one result of both machines says when the command started, which is in our days.
      let began := spawnsSay (← IO.FS.readFile spawns) "startTime"
      check (began.length == 1 && began.all (·.startsWith "20")) s!"Bazel did not get when the action ran: {began}"
      let some (_, bytes) := built.outputs.find? (·.1.endsWith "on_nodes") | throw (.userError "no output")
      -- The two of one ultraserver, whichever came first.
      let wrote := String.fromUTF8! bytes
      let order ← if wrote == "0 of 2: b.example c.example\n" then pure [(0, "b"), (1, "c")]
        else if wrote == "0 of 2: c.example b.example\n" then pure [(0, "c"), (1, "b")]
        else throw (.userError s!"the first machine wrote {wrote}")
      for (machine, name) in order do
        check (built.out.contains s!"==== machine {machine} of 2 ====\nmachine {name} says hello")
          s!"not both wrote:\n{built.log}\n{built.out}"

      let tested ← s.run "first" (#["test", "--test_output=all", "//:nodes_test"] ++ remote)
      check (tested.exitCode == 0) s!"the test failed:\n{tested.log}\n{tested.out}"
      for (machine, name) in order do
        check (tested.out.contains s!"==== machine {machine} of 2 ====") s!"the log is not of both:\n{tested.out}"
        check (tested.out.contains s!"rank {machine} of 2 on {name}") s!"the log is not of both:\n{tested.out}"

      -- What each machine left is there, and listed.
      let logs := s.tmp / "first" / "execroot" / "_main" / "bazel-out" / "k8-fastbuild" / "testlogs" / "nodes_test"
      for (machine, name) in order do
        let who ← IO.FS.readFile (logs / "test.outputs" / s!"machine{machine}" / "who.txt")
        check (who == s!"from {name}\n") s!"machine {machine} left {who}"
      let manifest ← IO.FS.readFile (logs / "test.outputs_manifest" / "MANIFEST")
      check (manifest.contains "machine0/who.txt" && manifest.contains "machine1/who.txt") s!"the list is {manifest}"

      -- One machine of three fails, and so does the test, without waiting for the others, which are stopped.
      let meeting := s.tmp / "meeting"
      IO.FS.createDir meeting
      let before ← IO.monoMsNow
      let failed ← s.run "first" (#["test", "--test_output=all", "//:one_node_fails_test", s!"--test_env=MEETING={meeting}"] ++ remote)
      check (failed.exitCode == 3) s!"the test did not fail: {failed.exitCode}\n{failed.log}\n{failed.out}"
      check ((← IO.monoMsNow) - before < 120000) "the other machines were not stopped"
      -- And the machines are free again.
      let again ← s.run "first" (#["test", "--test_output=all", "//:nodes_test", "--cache_test_results=no",
        "--noremote_accept_cached"] ++ remote)
      check (again.exitCode == 0) s!"the test failed afterwards:\n{again.log}\n{again.out}"
      check (failed.out.contains "rank 0 of 3" && failed.out.contains "rank 2 of 3") s!"not all ran:\n{failed.out}"
    finally
      stop a
      stop b
      stop c
