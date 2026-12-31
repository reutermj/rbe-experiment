module

import tests.e2e.Bazel

/-! Bazel builds a workspace with our server as its remote cache, forgets everything it has, and builds it again. Every action writes a
random number into its outputs, so outputs that are the same the second time came from the server.

Run as `cache_test SERVER BAZEL`. -/

def workspace : List (String × String) := [
  ("MODULE.bazel", ""),
  ("BUILD.bazel", "load(\":defs.bzl\", \"outputs\")
[outputs(name = \"small%d\" % i, size = i) for i in range(50)]
[outputs(name = \"large%d\" % i, size = 1000000 + i) for i in range(4)]
outputs(name = \"dependent\", size = 10, deps = [\":small1\", \":large1\"])
"),
  ("defs.bzl", "def _outputs_impl(ctx):
    file = ctx.actions.declare_file(ctx.label.name + \".file\")
    dir = ctx.actions.declare_directory(ctx.label.name + \".dir\")
    ctx.actions.run_shell(
        inputs = ctx.files.deps,
        outputs = [file, dir],
        arguments = [file.path, dir.path, str(ctx.attr.size)],
        command = \"\"\"
random() { cat /proc/sys/kernel/random/uuid; }
{ random; head -c $3 /dev/zero; } > $1
chmod +x $1
mkdir -p $2/a/b
random > $2/top
random > $2/a/b/deep
: > $2/empty
random\"\"\",
    )
    return [DefaultInfo(files = depset([file, dir]))]

outputs = rule(
    implementation = _outputs_impl,
    attrs = {\"deps\": attr.label_list(), \"size\": attr.int()},
)
")]

def actions : Nat := 55

public def main (args : List String) : IO UInt32 :=
  endToEnd args workspace (fun _ _ => return #[]) fun s => do
    let build (name : String) : IO Ran := do
      let ran ← s.run name #["build", "//...", s!"--remote_cache={s.address}", "--spawn_strategy=local"]
      check (ran.exitCode == 0) s!"the {name} build failed:\n{ran.log}"
      return ran
    let first ← build "first"
    check (!first.log.contains "remote cache hit") s!"hits in an empty cache:\n{first.log}"
    check (first.outputs.size ≥ 4 * actions) s!"only {first.outputs.size} outputs"
    let second ← build "second"
    check (second.log.contains s!"{actions} remote cache hit") s!"not every action was cached:\n{second.log}"
    check (first.outputs == second.outputs) "the outputs differ"
    IO.println s!"{actions} actions cached, {second.outputs.size} outputs the same"
