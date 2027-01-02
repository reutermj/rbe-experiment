module

import tests.e2e.Bazel

/-! Bazel runs tests that name their tools, with the rules of `rules/affinity.bzl`, and an action for which it sends a key of its
own. Each has to run on the server like any other action, on a worker that has neither `affinity` nor `persistentWorkerKey`: the
second action of each test too, which has the variable and not the tools. A test with another `affinity` than the two is refused,
and Bazel shows why. Where an action goes by its key is what `tests.e2e.HomeTest` is about. The server's log says of each action which kind
of key was read of it (`Affinity.logged`), and that is read here: each test has a key of its tools, which the server found among
its inputs at the paths that the rules wrote, its second action has none, and the other action has the key that Bazel sent.
`impl.AffinityTest` has that the key is the same for the same tools. A worker that says it has `affinity` is refused.

Run as `affinity_test SERVER BAZEL RULES`, with the path of `rules/affinity.bzl`. -/

def files : List (String × String) := [
  ("MODULE.bazel", ""),
  ("tool.txt", "a tool\n"),
  ("data.txt", "data\n"),
  ("program-data.txt", "what the program runs with\n"),
  ("check.sh", "#!/bin/sh
# Each tool is where the variable says it is, below the directory that the action has.
root=\"${PWD%%/bazel-out/*}\"
[ -n \"$RBE_AFFINITY\" ] || { echo \"RBE_AFFINITY is not set\"; exit 1; }
echo \"tools: $RBE_AFFINITY\"
IFS=:
for path in $RBE_AFFINITY; do
  [ -e \"$root/$path\" ] || { echo \"not there: $path\"; exit 1; }
done
# What the wrapped test has is there, too.
[ -z \"$FROM_INNER\" ] || [ -e data.txt ] || { echo \"no data\"; exit 1; }
echo \"inner: $FROM_INNER\"
"),
  ("work.sh", "#!/bin/sh
# Its one argument is @ and a file that has its arguments, one in each line: the output, and then the inputs.
set -e
arguments=\"${1#@}\"
{ pwd; tail -n +2 \"$arguments\" | xargs cat; } > \"$(head -n 1 \"$arguments\")\"
"),
  ("BUILD.bazel", "load(\":affinity.bzl\", \"affinity_script_test\", \"affinity_test\")
load(\":defs.bzl\", \"plain_test\", \"program\", \"work\")

genrule(name = \"generated\", outs = [\"generated.txt\"], cmd = \"echo made > $@\")
program(name = \"program\", src = \"work.sh\", data = [\"program-data.txt\"])
plain_test(name = \"inner\", src = \"check.sh\", data = [\"data.txt\"], tags = [\"manual\"])
affinity_test(
    name = \"wrapped_test\",
    test = \":inner\",
    test_tools = [\"tool.txt\", \":generated\", \":program\"],
    exec_properties = {\"affinity\": \"exclusive\"},
)
affinity_script_test(name = \"script_test\", src = \"check.sh\", test_tools = [\"tool.txt\"])
affinity_test(
    name = \"wrong_test\",
    test = \":inner\",
    test_tools = [\"tool.txt\"],
    exec_properties = {\"affinity\": \"always\"},
    tags = [\"manual\"],
)
work(name = \"worked\", srcs = [\"tool.txt\"], tags = [\"manual\"])
"),
  ("defs.bzl", "def _plain_test_impl(ctx):
    exe = ctx.actions.declare_file(ctx.label.name)
    ctx.actions.symlink(output = exe, target_file = ctx.file.src, is_executable = True)
    return [
        DefaultInfo(executable = exe, runfiles = ctx.runfiles(files = ctx.files.data)),
        RunEnvironmentInfo(environment = {\"FROM_INNER\": \"yes\"}),
    ]

plain_test = rule(
    implementation = _plain_test_impl,
    test = True,
    attrs = {\"src\": attr.label(allow_single_file = True), \"data\": attr.label_list(allow_files = True)},
)

# A tool that is a program, with a file that it runs with.
def _program_impl(ctx):
    exe = ctx.actions.declare_file(ctx.label.name)
    ctx.actions.symlink(output = exe, target_file = ctx.file.src, is_executable = True)
    return [DefaultInfo(executable = exe, runfiles = ctx.runfiles(files = ctx.files.data))]

program = rule(
    implementation = _program_impl,
    executable = True,
    attrs = {\"src\": attr.label(allow_single_file = True), \"data\": attr.label_list(allow_files = True)},
)

# An action that could use a persistent worker: it says so, has a tool, and takes its arguments from a file.
def _work_impl(ctx):
    out = ctx.actions.declare_file(ctx.label.name + \".out\")
    args = ctx.actions.args()
    args.use_param_file(\"@%s\", use_always = True)
    args.set_param_file_format(\"multiline\")
    args.add(out)
    args.add_all(ctx.files.srcs)
    ctx.actions.run(
        executable = ctx.executable._tool,
        inputs = ctx.files.srcs,
        outputs = [out],
        arguments = [args],
        mnemonic = \"Work\",
        execution_requirements = {\"supports-workers\": \"1\"},
    )
    return [DefaultInfo(files = depset([out]))]

work = rule(
    implementation = _work_impl,
    attrs = {
        \"srcs\": attr.label_list(allow_files = True),
        \"_tool\": attr.label(default = \"//:work.sh\", allow_single_file = True, executable = True, cfg = \"exec\"),
    },
)
")]

public def main (args : List String) : IO UInt32 := do
  let [server, bazel, rules] := args | IO.eprintln "usage: SERVER BAZEL RULES"; return 2
  let files := files ++ [("affinity.bzl", ← IO.FS.readFile rules)]
  let server' (tmp : System.FilePath) (_ : String) : IO (Array String) := do
    -- A test is a link to its script, which has to be a program for that.
    let may : IO.AccessRight := { read := true, write := true, execution := true }
    for script in ["check.sh", "work.sh"] do
      IO.setAccessRights (tmp / "workspace" / script) { user := may, group := may, other := may }
    return #[s!"--execute={tmp / "actions"}", s!"--log={tmp / "server-log"}"]
  endToEnd [server, bazel] files server' fun s => do
    -- What the server's log says of the actions that came since it had `seen` lines about actions, and how many there are then.
    -- The server writes a line before it runs an action, so all are there once Bazel is done.
    let said (seen : Nat) : IO (Array String × Nat) := do
      let all := ((← IO.FS.readFile (s.tmp / "server-log")).splitOn "\n").toArray.filter (·.startsWith "action: ")
      return (all.extract seen all.size, all.size)
    let count (lines : Array String) (line : String) : Nat := (lines.filter (· == line)).size
    let remote := #[s!"--remote_executor={s.address}", "--spawn_strategy=remote", "--genrule_strategy=remote",
      "--noremote_local_fallback"]
    -- Two tests with tools, one through the wrapper. Each is two actions, the second of which makes its `test.xml`: if that
    -- fails, so does the test. With the action that makes one of the tools, that is five.
    let tested ← s.run "first" (#["test", "//:wrapped_test", "//:script_test", "--test_output=all"] ++ remote)
    check (tested.exitCode == 0) s!"the tests failed:\n{tested.log}\n{tested.out}"
    check (tested.log.contains "5 remote") s!"not every action ran remotely:\n{tested.log}"
    let bin := "bazel-out/k8-fastbuild/bin"
    -- A file, a file that an action makes, and a program with the file that it runs with.
    let wrapped := ":".intercalate (["generated.txt", "program", "program-data.txt", "tool.txt"].map fun tool =>
      s!"{bin}/wrapped_test.runfiles/_main/{tool}")
    check (tested.out.contains s!"tools: {wrapped}") s!"the wrapped test does not name its tools:\n{tested.out}"
    check (tested.out.contains s!"tools: {bin}/script_test.runfiles/_main/tool.txt") s!"the other test does not:\n{tested.out}"
    check (tested.out.contains "inner: yes") s!"the wrapped test has not its own variables:\n{tested.out}"
    let logs := s.tmp / "first" / "execroot" / "_main" / "bazel-out" / "k8-fastbuild" / "testlogs"
    for test in ["wrapped_test", "script_test"] do
      check (← (logs / test / "test.xml").pathExists) s!"{test} has no test.xml"
    -- The server found the tools of each test among its inputs: one wants its key used exclusively. The second action of each
    -- has no key, nor has the action that makes a tool.
    let (lines, seen) ← said 0
    check (count lines "action: a key of its tools, exclusive" == 1 && count lines "action: a key of its tools, preferred" == 1)
      s!"not each test has a key of its tools: {lines}"
    check (count lines "action: no key" == 3 && lines.size == 5) s!"other actions than the tests have keys, or are refused: {lines}"

    -- One that says `affinity` wrongly is refused, and Bazel shows the server's words.
    let wrong ← s.run "first" (#["test", "//:wrong_test", "--test_output=errors"] ++ remote)
    check (wrong.exitCode != 0) s!"a test with another affinity ran:\n{wrong.log}\n{wrong.out}"
    check ((wrong.log ++ wrong.out).contains "the property affinity is preferred or exclusive, and not always")
      s!"not refused in the server's words:\n{wrong.log}\n{wrong.out}"
    let (lines, seen) ← said seen
    check (lines == #["action: refused for what it says of its key"]) s!"the log does not say that it was refused: {lines}"
    -- And its call has the status that Bazel got, with the words, though the call itself was answered as a success.
    let calls := ((← IO.FS.readFile (s.tmp / "server-log")).splitOn "\n").filter (·.startsWith "Execute 3 ")
    check (calls.any (·.contains ": the property affinity is preferred or exclusive, and not always"))
      s!"the log does not have the status of the action that was refused: {calls}"

    -- An action for which Bazel sends a key of its own, once it is told to. That it does is seen from the action being another
    -- one then, which is not in the cache: Bazel marks the tools among its inputs and sends the key under the same condition
    -- (`getToolSignature` in remote/RemoteExecutionService.java).
    let work := #["build", "//:worked", "--strategy=Work=remote"] ++ remote
    let plain ← s.run "first" work
    check (plain.exitCode == 0 && plain.log.contains "1 remote") s!"the action without a key did not run:\n{plain.log}"
    let again ← s.run "second" work
    check (again.exitCode == 0 && again.log.contains "1 remote cache hit") s!"the same action is not cached:\n{again.log}"
    let (lines, seen) ← said seen
    check (lines == #["action: no key"]) s!"an action without a key, which ran once, is in the log as: {lines}"
    let built ← s.run "third" (work ++ #["--experimental_remote_mark_tool_inputs"])
    check (built.exitCode == 0) s!"the action with a key failed:\n{built.log}"
    check (built.log.contains "1 remote" && !built.log.contains "remote cache hit")
      s!"Bazel sent no key, or the action did not run remotely:\n{built.log}"
    let some (_, bytes) := built.outputs.find? (·.1.endsWith "worked.out") | throw (.userError "no output")
    let wrote := String.fromUTF8! bytes
    check (wrote.startsWith (s.tmp / "actions").toString && wrote.endsWith "a tool\n") s!"not made by our server: {wrote}"
    let (lines, _) ← said seen
    check (lines == #["action: the key that Bazel sent, preferred"]) s!"the server did not read Bazel's key: {lines}"

    -- A worker cannot say that it has what actions say of their setups.
    let worker ← IO.Process.spawn {
      cmd := s.rbe, args := #["worker", "--server=127.0.0.1:1", s!"--directory={s.tmp / "worker"}", "--platform=affinity=exclusive"]
      stderr := .piped }
    -- It says so at once. One that is not refused would go on, looking for its server.
    let mut exit := none
    for _ in [0:100] do
      exit ← worker.tryWait
      if exit.isSome then break
      IO.sleep 50
    if exit.isNone then stop worker
    let why ← worker.stderr.readToEnd
    check (exit == some 2 && why.contains "affinity and persistentWorkerKey are for actions to say")
      s!"a worker with affinity is not refused: {exit} {why}"
    IO.println "two tests with tools and an action with Bazel's key ran, and a wrong one was refused"
