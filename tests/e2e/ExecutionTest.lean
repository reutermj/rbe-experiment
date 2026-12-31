module

import tests.e2e.Bazel
import tests.e2e.Workspace

/-! Bazel has our server run all actions of `tests.e2e.Workspace`, forgets everything it has, and builds again.

Run as `execution_test SERVER BAZEL`. -/

public def main (args : List String) : IO UInt32 :=
  endToEnd args workspace (fun tmp _ => return #[s!"--execute={tmp / "actions"}"]) fun s => do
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

    let failed ← bazel "second" "build" #["//:fails"]
    check (failed.exitCode == 1 && failed.log.contains "the reason" && failed.log.contains "Exit 7")
      s!"not the failure we expect: {failed.exitCode}\n{failed.log}"
    let passed ← bazel "second" "test" #["//:passes_test"]
    check (passed.exitCode == 0) s!"the test failed:\n{passed.log}"
    let hung ← bazel "second" "test" #["//:hangs_test", "--test_timeout=3", "--test_output=errors"]
    check (hung.exitCode == 3 && (hung.log ++ hung.out).contains "TIMEOUT") s!"no timeout: {hung.exitCode}\n{hung.log}"
    check ((← actionsIn (s.tmp / "actions")) == 0) "directories of actions are left"
    IO.println s!"{actions} actions run and cached, {second.outputs.size} outputs the same"
