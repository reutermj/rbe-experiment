module

public import Init.System.IO

/-! Bazel builds a workspace with our server as its remote cache, forgets everything it has, and
builds it again. Every action writes a random number into its outputs, so outputs that are the same
the second time came from the server.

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

/-- Every file below `dir` with its contents, by path. -/
partial def files (dir : System.FilePath) : IO (Array (String × ByteArray)) := do
  let mut out := #[]
  for path in ← dir.walkDir do
    if !(← path.isDir) then out := out.push (path.toString, ← IO.FS.readBinFile path)
  return out.qsort (·.1 < ·.1)

def check (ok : Bool) (message : String) : IO Unit := do
  if !ok then throw (.userError message)

public def main (args : List String) : IO UInt32 := do
  let [server, bazel] := args | IO.eprintln "usage: cache_test SERVER BAZEL"; return 2
  let bazel ← IO.FS.realPath bazel
  let some tmp ← IO.getEnv "TEST_TMPDIR" | IO.eprintln "TEST_TMPDIR is not set"; return 2
  let tmp : System.FilePath := tmp
  let dir := tmp / "workspace"
  IO.FS.createDirAll dir
  for (name, text) in workspace do IO.FS.writeFile (dir / name) text

  let server ← IO.Process.spawn { cmd := server, args := #["--listen=127.0.0.1:0"], stdout := .piped }
  try
    let address := ((← server.stdout.getLine).trimAscii.toString.splitOn " ").getLast!
    check (address.startsWith "grpc://") s!"no address from the server: {address}"

    -- Builds with an output base of its own, and gives the outputs and what Bazel printed.
    let build (name : String) : IO (Array (String × ByteArray) × String) := do
      let startup := #["--nohome_rc", "--nosystem_rc", "--noworkspace_rc",
        s!"--output_user_root={tmp / "root"}", s!"--output_base={tmp / name}"]
      let run (args : Array String) := IO.Process.output {
        cmd := bazel.toString, args := startup ++ args, cwd := dir
        env := #[("HOME", tmp.toString), ("BAZELISK_SKIP_WRAPPER", "1")] }
      let result ← run #["build", "//...", s!"--remote_cache={address}", "--spawn_strategy=local",
        "--remote_download_all", "--symlink_prefix=/", "--color=no", "--curses=no"]
      -- Before anything can fail: a Bazel server left behind would outlive the test.
      let bin ← run #["info", "bazel-bin"]
      let outputs ← if result.exitCode == 0 then files bin.stdout.trimAscii.toString else pure #[]
      discard <| run #["shutdown"]
      check (result.exitCode == 0) s!"the {name} build failed:\n{result.stderr}"
      -- Remote cache trouble is only a warning to Bazel.
      check (!result.stderr.contains "Remote Cache:") s!"the {name} build had trouble:\n{result.stderr}"
      let outputs := outputs.map fun (path, bytes) => ((path.splitOn "/bin/").getLast!, bytes)
      return (outputs, result.stderr)

    let (first, log) ← build "first"
    check (!log.contains "remote cache hit") s!"hits in an empty cache:\n{log}"
    check (first.size ≥ 4 * actions) s!"only {first.size} outputs"
    let (second, log) ← build "second"
    check (log.contains s!"{actions} remote cache hit") s!"not every action was cached:\n{log}"
    check (first == second) "the outputs differ"
    check ((← server.tryWait).isNone) "the server stopped"
    IO.println s!"{actions} actions cached, {second.size} outputs the same"
    return 0
  catch e =>
    IO.eprintln e
    return 1
  finally
    try server.kill catch _ => pure ()
