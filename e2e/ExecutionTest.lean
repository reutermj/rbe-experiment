module

import e2e.Bazel

/-! Bazel has our server run all actions of a workspace, forgets everything it has, and builds again.
Every action writes where it ran, and a random number, into its outputs.

Run as `execution_test SERVER BAZEL`. -/

def workspace : List (String × String) := [
  ("MODULE.bazel", ""),
  ("tool.sh", "#!/bin/sh
# Writes to a file and a directory, and reads what other actions made.
set -e
file=$1; dir=$2; shift 2
{ pwd; cat /proc/sys/kernel/random/uuid \"$@\"; } > \"$file\"
chmod +x \"$file\"
mkdir -p \"$dir/a/b\"
echo deep > \"$dir/a/b/deep\"
: > \"$dir/empty\"
ln -s a/b/deep \"$dir/link\"
echo \"tool ran for $file\"
"),
  ("BUILD.bazel", "load(\":defs.bzl\", \"exits\", \"outputs\", \"waits_test\")
[outputs(name = \"o%d\" % i) for i in range(40)]
outputs(name = \"dependent\", deps = [\":o1\", \":o2\"])
exits(name = \"fails\", tags = [\"manual\"])
waits_test(name = \"passes_test\", seconds = 0, tags = [\"manual\"])
waits_test(name = \"hangs_test\", seconds = 1000, tags = [\"manual\"])
"),
  ("defs.bzl", "def _outputs_impl(ctx):
    file = ctx.actions.declare_file(ctx.label.name + \".file\")
    dir = ctx.actions.declare_directory(ctx.label.name + \".dir\")
    link = ctx.actions.declare_symlink(ctx.label.name + \".link\")
    ctx.actions.run(
        executable = ctx.executable._tool,
        inputs = [f for f in ctx.files.deps if not f.is_directory and not f.is_symlink],
        outputs = [file, dir],
        arguments = [file.path, dir.path] + [f.path for f in ctx.files.deps if not f.is_directory and not f.is_symlink],
    )
    ctx.actions.run_shell(
        outputs = [link],
        command = \"ln -s somewhere/else \" + link.path,
    )
    return [DefaultInfo(files = depset([file, dir, link]))]

outputs = rule(
    implementation = _outputs_impl,
    attrs = {
        \"deps\": attr.label_list(),
        \"_tool\": attr.label(default = \"//:tool.sh\", allow_single_file = True, executable = True, cfg = \"exec\"),
    },
)

def _exits_impl(ctx):
    out = ctx.actions.declare_file(ctx.label.name)
    ctx.actions.run_shell(outputs = [out], command = \"echo the reason >&2; exit 7\")
    return [DefaultInfo(files = depset([out]))]

exits = rule(implementation = _exits_impl)

def _waits_test_impl(ctx):
    out = ctx.actions.declare_file(ctx.label.name + \".sh\")
    ctx.actions.write(out, \"#!/bin/sh\\necho begun in $PWD\\nsleep %d\\n\" % ctx.attr.seconds, is_executable = True)
    return [DefaultInfo(executable = out)]

waits_test = rule(implementation = _waits_test_impl, test = True, attrs = {\"seconds\": attr.int()})
")]

/-- Each of the 41 targets has two. -/
def actions : Nat := 82

public def main (args : List String) : IO UInt32 :=
  endToEnd args workspace (fun tmp => #[s!"--execute={tmp / "actions"}"]) fun s => do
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
    check (← (s.tmp / "actions").readDir).isEmpty "directories of actions are left"
    IO.println s!"{actions} actions run and cached, {second.outputs.size} outputs the same"
