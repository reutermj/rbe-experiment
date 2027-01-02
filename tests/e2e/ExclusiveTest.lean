module

import tests.e2e.Bazel

/-! Bazel runs tests that say `exclusive` with the key of their tools, on a server with two workers. The first worker has two
cores and a disk, and the second two cores and a GPU. A test holds the first worker: it runs until a file is there. While it
runs:

- a test that says `exclusive` with another key runs on the second worker, though the first comes first, has a core free, and
  is where it would go otherwise, as that leaves the second worker whole;
- a test that says `exclusive` with the same key runs beside the one that holds, at the home of their key;
- a test that does not say `exclusive` runs beside it too;
- a test that says `exclusive` with a third key and asks for the disk, which the first worker alone has, waits for the one that
  holds to be done: it says whether the file was there when it began.

The test waits for a file or a line of the log to be there, and never for a time to pass, but once: the file is made two seconds
after the server's log has the last test. A server that lets that test start at once has it begin within those, as it has only
to fetch its inputs. A right server does not fail for the wait, however long the test takes to come.

Run as `exclusive_test SERVER BAZEL RULES`, with the path of `rules/affinity.bzl`. -/

def files : List (String × String) := [
  ("MODULE.bazel", ""),
  ("tool.txt", "a tool\n"),
  ("other.txt", "another tool\n"),
  ("third.txt", "a third tool\n"),
  ("beside.txt", "a tool of a test that does not say exclusive\n"),
  ("ready.txt", "a tool of the test that shows that the first worker is there\n"),
  ("joined.txt", "a tool of the test that shows that the second worker is there\n"),
  ("where.sh", "#!/bin/sh\necho \"ran in: $PWD\"\n"),
  ("BUILD.bazel", "load(\":affinity.bzl\", \"affinity_script_test\")

exclusive = {\"affinity\": \"exclusive\"}

affinity_script_test(name = \"ready_test\", src = \"where.sh\", test_tools = [\"ready.txt\"])
affinity_script_test(name = \"joined_test\", src = \"where.sh\", test_tools = [\"joined.txt\"], exec_properties = {\"devices\": \"1 gpu\"})
affinity_script_test(name = \"holding_test\", src = \"hold.sh\", test_tools = [\"tool.txt\"], exec_properties = exclusive)
affinity_script_test(name = \"other_key_test\", src = \"where.sh\", test_tools = [\"other.txt\"], exec_properties = exclusive)
affinity_script_test(name = \"same_key_test\", src = \"where.sh\", test_tools = [\"tool.txt\"], exec_properties = exclusive)
affinity_script_test(name = \"beside_test\", src = \"where.sh\", test_tools = [\"beside.txt\"])
affinity_script_test(
    name = \"third_key_test\",
    src = \"late.sh\",
    test_tools = [\"third.txt\"],
    exec_properties = exclusive | {\"devices\": \"1 disk\"},
)
")]

/-- Waits until something is so, for two minutes at most, and says whether it came to be so. -/
def eventually (so : IO Bool) : IO Bool := do
  let begin ← IO.monoMsNow
  while !(← so) do
    if (← IO.monoMsNow) > begin + 120000 then return false
    IO.sleep 50
  return true

public def main (args : List String) : IO UInt32 := do
  let [server, bazel, rules] := args | IO.eprintln "usage: SERVER BAZEL RULES"; return 2
  let files := files ++ [("affinity.bzl", ← IO.FS.readFile rules)]
  let server' (tmp : System.FilePath) (_ : String) : IO (Array String) := do
    -- The test that holds its worker says that it runs, and goes on until it is released. The late one says whether that was so
    -- when it began.
    IO.FS.writeFile (tmp / "workspace" / "hold.sh") s!"#!/bin/sh\necho \"ran in: $PWD\"\ntouch {tmp / "running"}\n\
      while [ ! -e {tmp / "released"} ]; do sleep 0.05; done\n"
    IO.FS.writeFile (tmp / "workspace" / "late.sh") s!"#!/bin/sh\necho \"ran in: $PWD\"\n\
      if [ -e {tmp / "released"} ]; then echo \"the first key was done: yes\"; else echo \"the first key was done: no\"; fi\n"
    let may : IO.AccessRight := { read := true, write := true, execution := true }
    for script in ["where.sh", "hold.sh", "late.sh"] do
      IO.setAccessRights (tmp / "workspace" / script) { user := may, group := may, other := may }
    return #["--workers=127.0.0.1:0", s!"--log={tmp / "server-log"}"]
  endToEnd [server, bazel] files server' fun s => do
    let address := ((← s.line).trimAscii.toString.splitOn " ").getLast!
    let worker (name devices : String) := IO.Process.spawn {
      cmd := s.rbe, args := #["worker", s!"--server={address}", s!"--directory={s.tmp / name}", s!"--devices={devices}"] }
    -- Each Bazel that runs at the same time as another has an output base of its own.
    let testIn (base name : String) : IO Ran := s.run base #["test", s!"//:{name}", "--test_output=all",
      s!"--remote_executor={s.address}", "--spawn_strategy=remote", "--noremote_local_fallback"]
    let test := testIn "out"
    let where_ (name : String) (ran : Ran) : IO String := do
      check (ran.exitCode == 0) s!"{name} failed:\n{ran.log}\n{ran.out}"
      if ran.out.contains s!"ran in: {s.tmp / "one"}" then return "one"
      if ran.out.contains s!"ran in: {s.tmp / "two"}" then return "two"
      throw (.userError s!"{name} does not say where it ran:\n{ran.out}")
    -- How many actions the server read as saying `exclusive` with a key of their tools.
    let exclusives : IO Nat := do
      let lines := (← IO.FS.readFile (s.tmp / "server-log")).splitOn "\n"
      return lines.countP (· == "action: a key of its tools, exclusive")
    let once (name : String) : IO Ran := do
      let begin ← IO.monoMsNow
      let mut ran ← test name
      while ran.exitCode != 0 && (← IO.monoMsNow) < begin + 60000 do
        IO.sleep 1000
        ran ← test name
      return ran
    let one ← worker "one" "2 cpu, 1 disk"
    let mut two := none
    let mut others : Array (Task (Except IO.Error Ran)) := #[]
    try
      check ((← where_ "ready_test" (← once "ready_test")) == "one") "the first worker is not the only one"
      two := some (← worker "two" "2 cpu, 1 gpu")
      check ((← where_ "joined_test" (← once "joined_test")) == "two") "the test that asks for a GPU ran where there is none"
      -- A test holds the first worker, with the first key.
      let holding ← IO.asTask (prio := .dedicated) (testIn "hold" "holding_test")
      others := others.push holding
      check (← eventually (s.tmp / "running").pathExists) "the test that holds a worker did not begin"
      check ((← exclusives) == 1) "the test that holds a worker did not say exclusive with a key of its tools"
      check ((← where_ "other_key_test" (← test "other_key_test")) == "two")
        "a test ran on the worker that runs another exclusive key"
      check ((← where_ "same_key_test" (← test "same_key_test")) == "one") "a test did not run beside one of its own exclusive key"
      check ((← where_ "beside_test" (← test "beside_test")) == "one") "a test that does not say exclusive did not run beside one"
      check ((← exclusives) == 3) "not each of the three said exclusive with a key of its tools"
      -- The third key can only have the first worker. It is released two seconds after the server has read that test: one that is
      -- started wrongly begins within those, and says that the file was not there.
      let late ← IO.asTask (prio := .dedicated) (testIn "late" "third_key_test")
      others := others.push late
      check (← eventually do return (← exclusives) == 4) "the test of the third key did not come to the server"
      IO.sleep 2000
      IO.FS.writeFile (s.tmp / "released") ""
      check ((← where_ "holding_test" (← IO.ofExcept (← IO.wait holding))) == "one") "the test that holds a worker ran elsewhere"
      let ran ← IO.ofExcept (← IO.wait late)
      check ((← where_ "third_key_test" ran) == "one") "the test that asks for the disk ran where there is none"
      check (ran.out.contains "the first key was done: yes")
        s!"a test began on a worker while a test of another exclusive key ran there:\n{ran.out}"
      IO.println "tests of two exclusive keys did not run on one worker at a time, and others ran beside them"
    finally
      -- A test that still holds would keep its Bazel from ending, and a Bazel that is left would outlive the test.
      IO.FS.writeFile (s.tmp / "released") ""
      for other in others do discard <| IO.wait other
      stop one
      if let some second := two then stop second
