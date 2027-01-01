module

import tests.e2e.Bazel

/-! What a user of Bazel sees of an action that the server refuses for good, and of one for a platform without workers while the
server is new, and how often Bazel asks for each.

A command that writes more to its output than the server keeps would do so each time: the server answers `INVALID_ARGUMENT`, and
Bazel asks for the action once. An action for a platform that has no worker is `UNAVAILABLE` while the server has been up for
less than a quarter of an hour, as the workers may not have come yet: Bazel asks six times, within about four seconds, and then
ends the build, also with `--keep_going`, so that another action of it, which takes half a minute, does not finish. After that
quarter of an hour the answer is `FAILED_PRECONDITION`, which no test with Bazel has: the server has no option for the time.

The server's log, on standard error, has a line for each answer to `Execute`, with its status. The test prints what Bazel said.

Run as `statuses_test SERVER BAZEL`. -/

def files : List (String × String) := [
  ("MODULE.bazel", ""),
  ("BUILD.bazel", "load(\":defs.bzl\", \"runs\")
runs(name = \"loud\", command = \"head -c 70000000 /dev/zero\")
runs(name = \"nowhere\", command = \"true\", exec_properties = {\"pool\": \"none\"})
runs(name = \"fine\", command = \"sleep 30\")
"),
  ("defs.bzl", "def _runs_impl(ctx):
    out = ctx.actions.declare_file(ctx.label.name)
    ctx.actions.run_shell(outputs = [out], command = \"%s; echo done > %s\" % (ctx.attr.command, out.path))
    return [DefaultInfo(files = depset([out]))]

runs = rule(implementation = _runs_impl, attrs = {\"command\": attr.string()})
")]

public def main (args : List String) : IO UInt32 :=
  endToEnd args files (fun tmp _ => return #[s!"--execute={tmp / "actions"}", "--log"]) fun s => do
    -- The statuses of the answers to `Execute` so far, as the log has them. Another thread reads what the server writes, so a
    -- line may come a moment after Bazel is done: this waits until no more has come for half a second.
    let answers : IO (List String) := do
      let read : IO (List String) := do
        return (((← s.errors).splitOn "\n").filter (·.startsWith "Execute ")).map fun line => (line.splitOn " ").getD 1 ""
      let mut last ← read
      for _ in [0:20] do
        IO.sleep 500
        let now ← read
        if now == last then break
        last := now
      return last
    let build (name : String) (args : Array String) : IO Ran :=
      s.run name (#["build", s!"--remote_executor={s.address}", "--spawn_strategy=remote", "--noremote_local_fallback"] ++ args)

    let loud ← build "loud" #["//:loud"]
    IO.println s!"What Bazel says of a command that writes too much:\n{loud.log}"
    check (loud.exitCode != 0 && loud.log.contains "the command wrote more than 64 MiB to its output")
      s!"not refused in the server's words: {loud.exitCode}\n{loud.log}"
    let first ← answers
    check (first == ["3"]) s!"the action that writes too much was not answered once, with INVALID_ARGUMENT: {first}"

    let nowhere ← build "nowhere" #["--keep_going", "//:nowhere", "//:fine"]
    IO.println s!"What Bazel says of a platform without workers while the server is new, with --keep_going:\n{nowhere.log}"
    check (nowhere.exitCode != 0 && nowhere.log.contains "no worker with the platform properties \"pool\"=\"none\" is there")
      s!"not refused in the server's words: {nowhere.exitCode}\n{nowhere.log}"
    let second := (← answers).drop first.length
    -- Six answers for the platform that nobody has, and none yet for the other action, which Bazel gave up with the build.
    check (second == List.replicate 6 "14") s!"not six answers with UNAVAILABLE and nothing else: {second}"
    check (!nowhere.log.contains "1 remote") s!"Bazel says that the other action ran to its end:\n{nowhere.log}"
    IO.println "what is refused for good was asked for once, and the platform without workers six times, which ended the build"
