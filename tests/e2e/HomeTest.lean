module

import tests.e2e.Bazel

/-! Bazel runs tests that share a key on a server with two workers, and each goes where its key last ran. The first worker has
two cores, and the second a GPU as well. A test that asks for the GPU runs on the second worker, which is the home of its key
from then on. A test with the same tools, and so the same key, that asks for nothing runs there too, though the first worker
comes first and has room. A test with other tools has another key without a home, and runs on the first worker, as one without a
key would. Each test says in which directory it ran, which is below that of its worker.

Run as `home_test SERVER BAZEL RULES`, with the path of `rules/affinity.bzl`. -/

def files : List (String × String) := [
  ("MODULE.bazel", ""),
  ("tool.txt", "a tool\n"),
  ("other.txt", "another tool\n"),
  ("ready.txt", "a tool of the test that shows that a worker is there\n"),
  ("where.sh", "#!/bin/sh\necho \"ran in: $PWD\"\n"),
  ("BUILD.bazel", "load(\":affinity.bzl\", \"affinity_script_test\")

affinity_script_test(name = \"first_test\", src = \"where.sh\", test_tools = [\"tool.txt\"], exec_properties = {\"devices\": \"1 gpu\"})
affinity_script_test(name = \"second_test\", src = \"where.sh\", test_tools = [\"tool.txt\"])
affinity_script_test(name = \"other_test\", src = \"where.sh\", test_tools = [\"other.txt\"])
affinity_script_test(name = \"ready_test\", src = \"where.sh\", test_tools = [\"ready.txt\"])
")]

public def main (args : List String) : IO UInt32 := do
  let [server, bazel, rules] := args | IO.eprintln "usage: SERVER BAZEL RULES"; return 2
  let files := files ++ [("affinity.bzl", ← IO.FS.readFile rules)]
  let server' (tmp : System.FilePath) (_ : String) : IO (Array String) := do
    let may : IO.AccessRight := { read := true, write := true, execution := true }
    IO.setAccessRights (tmp / "workspace" / "where.sh") { user := may, group := may, other := may }
    return #["--workers=127.0.0.1:0", s!"--log={tmp / "server-log"}"]
  endToEnd [server, bazel] files server' fun s => do
    let address := ((← s.line).trimAscii.toString.splitOn " ").getLast!
    let worker (name devices : String) := IO.Process.spawn {
      cmd := s.rbe, args := #["worker", s!"--server={address}", s!"--directory={s.tmp / name}", s!"--devices={devices}"] }
    let test (name : String) : IO Ran := s.run "out" #["test", s!"//:{name}", "--test_output=all",
      s!"--remote_executor={s.address}", "--spawn_strategy=remote", "--noremote_local_fallback"]
    -- Where a test ran: on the worker whose directory its own is below.
    let where_ (name : String) (ran : Ran) : IO String := do
      check (ran.exitCode == 0) s!"{name} failed:\n{ran.log}\n{ran.out}"
      if ran.out.contains s!"ran in: {s.tmp / "one"}" then return "one"
      if ran.out.contains s!"ran in: {s.tmp / "two"}" then return "two"
      throw (.userError s!"{name} does not say where it ran:\n{ran.out}")
    let keys : IO Nat := do
      let lines := (← IO.FS.readFile (s.tmp / "server-log")).splitOn "\n"
      return lines.countP (· == "action: a key of its tools, preferred")
    -- Where a test ran, which has to come with a key of its tools.
    let ranOn (name : String) : IO String := do
      let before ← keys
      let at_ ← where_ name (← test name)
      check ((← keys) > before) s!"{name} had no key of its tools"
      return at_
    -- Runs a test until the server takes it, and not again after a minute: until then the worker that it needs has not come.
    let once (name : String) : IO Ran := do
      let begin ← IO.monoMsNow
      let mut ran ← test name
      while ran.exitCode != 0 && (← IO.monoMsNow) < begin + 60000 do
        IO.sleep 1000
        ran ← test name
      return ran
    -- The worker without a GPU comes first, so that an action that any worker could run goes to it: it is there once a test runs.
    let one ← worker "one" "2 cpu"
    let mut two := none
    try
      discard <| where_ "ready_test" (← once "ready_test")
      two := some (← worker "two" "2 cpu, 1 gpu")
      -- The second worker is there once the test that asks for a GPU is let in.
      check ((← where_ "first_test" (← once "first_test")) == "two") "the test that asks for a GPU ran where there is none"
      check ((← ranOn "second_test") == "two") "a test did not run where its key last ran, though there was room"
      check ((← ranOn "other_test") == "one") "a test with another key did not go where one without a home goes"
      IO.println "a test ran where its key last ran, and one with another key elsewhere"
    finally
      stop one
      if let some second := two then stop second
