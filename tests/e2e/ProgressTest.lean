module

import tests.e2e.Bazel

/-! Bazel is told how far an action is while it waits for the answer. The server runs one action at a time here, and Bazel asks
for three that take two seconds each: so while one runs, the others wait. Bazel shows an action as running once it is told
`EXECUTING`, and so its progress lines say how many of its actions run, and for how long the first of them has. Without
`--curses`, such a line is `[1 / 4] Action slow0.where; 1s remote, remote-cache ... (3 actions, 1 running)`, and Bazel writes one
about a second after something began to run, and one when an action is done.

A server that says nothing before the answer has Bazel count an action as running for the moment in which it gets the outputs:
then the line says `0s`. So the test looks for a line with one action that has run for a second or more while others wait.

Nothing else that Bazel writes has this: its log of what it ran and its build events say what came of an action, and not what it
was told meanwhile.

Run as `progress_test SERVER BAZEL`. -/

def files : List (String × String) := [
  ("MODULE.bazel", ""),
  ("BUILD.bazel", "load(\":defs.bzl\", \"slow\")
[slow(name = \"slow%d\" % i) for i in range(3)]
"),
  ("defs.bzl", "def _slow_impl(ctx):
    out = ctx.actions.declare_file(ctx.label.name + \".where\")
    ctx.actions.run_shell(outputs = [out], command = \"pwd > %s; sleep 2\" % out.path)
    return [DefaultInfo(files = depset([out]))]

slow = rule(implementation = _slow_impl)
")]

/-- For how many seconds a progress line says that its action has run: the number after the first `; `, or 0. -/
def shownFor (line : String) : Nat :=
  match line.splitOn "; " with
  | _ :: rest :: _ => ((rest.takeWhile Char.isDigit).toString.toNat?).getD 0
  | _ => 0

public def main (args : List String) : IO UInt32 :=
  endToEnd args files (fun tmp _ => return #[s!"--execute={tmp / "actions"}", "--jobs=1", "--log"]) fun s => do
    let ran ← s.run "first" #["build", s!"--remote_executor={s.address}", "--spawn_strategy=remote", "--noremote_local_fallback",
      "--jobs=3", "--show_progress_rate_limit=0.2", "//..."]
    check (ran.exitCode == 0 && ran.log.contains "3 remote") s!"the build failed, or not every action ran remotely:\n{ran.log}"
    let lines := (ran.log.splitOn "\n").filter (·.contains "actions")
    -- One runs while others wait: Bazel was told of the one that runs, before its answer, and not so of the others.
    check (lines.any fun line => line.contains "actions, 1 running)" && shownFor line ≥ 1)
      s!"Bazel never showed one action as running for a second while others waited:\n{ran.log}"
    -- One action runs at a time. For a moment Bazel may count one more, whose answer it has and whose outputs it still gets.
    check (!lines.any (·.contains "(3 actions running)"))
      s!"Bazel showed three actions as running at once, and the server runs one:\n{ran.log}"
    -- The log has one line for each call, as before.
    let mut calls := 0
    for _ in [0:1000] do
      calls := (((← s.errors).splitOn "\n").filter (·.startsWith "Execute 0 ")).length
      if calls ≥ 3 then break
      IO.sleep 10
    check (calls == 3) s!"the log has {calls} lines for three calls of Execute"
    IO.println "Bazel showed which action ran while the others waited"
