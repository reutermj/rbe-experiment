"""Tests that share a setup on the machine that runs them.

A test names its tools, and the server gives tests with the same tools the same key. A script of the user's makes the setup for a
key on a machine, and does its own locking and cleaning up: the server reads the key, and sends a test to the worker where one
of its key last started, if it can start there. That alone never makes the test wait.

With `exec_properties = {"affinity": "exclusive"}` the test also has its worker to itself among keys: no test that says
`exclusive` with other tools runs on that worker while it runs. Tests that do not say `exclusive` run beside it, and so do those
that say it with the same tools. Such a test may wait, though there is room: for the tests of another exclusive key on a worker
to be done, and for an older test of another exclusive key that waits for a worker which could run both.

The tools are named in the variable RBE_AFFINITY of the test's action: the paths at which they are in the action's input root,
sorted, with ':' between them. The server looks up what is at each path, and the key is the hash of those digests alone, whatever
the paths are and in whatever order. So it is the same for the same tools in any test, and another one once a tool changes.

Load it from where this file is: here that is `//rules:affinity.bzl`.

    load("//rules:affinity.bzl", "affinity_test")

    affinity_test(
        name = "db_test",
        test = ":db_test_inner",           # any test target, tagged "manual"
        test_tools = ["//db:server"],      # what the setup is made of
        exec_properties = {"affinity": "exclusive"},
    )

`affinity_test` runs the test that it wraps, with that test's files and variables. Tag the wrapped test "manual", or
`bazel test //...` runs it twice. What does not carry over:

- What the wrapped test says of itself in `args`, `size`, `timeout`, `tags`, `flaky`, `shard_count` and `exec_properties`: say
  these on the wrapper.
- The variables of a wrapped test whose rule returns no `RunEnvironmentInfo`, which is so of a rule that is built into Bazel and
  has them from its `env` and `env_inherit`: Bazel reads those attributes for that rule alone, and a wrapper cannot see them
  (`computeActionEnvironment` in Bazel's analysis/RunfilesSupport.java). The tests of this repository have a wrapped test that
  returns the provider, whose variables the wrapper has.
- An `env` of the wrapper itself: it has no such attribute, and Bazel reads none of a rule that is written in Starlark (the same
  function). Whether Bazel takes `env = ...` on the wrapper for an error was not checked.

What is not counted among a tool's files: its `symlinks` and `root_symlinks`. And only a tool of the main repository is tested
here: the path of one from another repository was seen to be right with Bazel 9.3.3 and 10.0.0rc5, by hand.

At most 1000 paths, in 100,000 bytes, and the directories that the paths lead through may be 1000 at most, of 4 MiB together: a
test beyond that is refused by the server with INVALID_ARGUMENT. So is a tool with more files than that: name a directory, which
is one path, or an archive. The variable is read only from a command of at most 1 MiB.

A rule of your own does the same with `affinity.tools`: see `affinity_script_test` below.
"""

def _path_in_input_root(ctx, exe, file):
    # Bazel puts a test's files below `<executable>.runfiles`: those of another repository in a directory of its name, and
    # all others in that of the main one, which is `_main`.
    short = file.short_path
    below = short[3:] if short.startswith("../") else ctx.workspace_name + "/" + short
    return exe.path + ".runfiles/" + below

def _tools(ctx, exe, tools = None):
    """Names a test's tools to the server.

    Args:
      ctx: the context of a test rule.
      exe: the test's executable, a File that this rule declares.
      tools: the targets that the setup is made of. By default `ctx.attr.test_tools`.

    Returns:
      A struct with `env`, the variables to add to the test's `RunEnvironmentInfo`, and `runfiles`, to merge into the test's
      own: the tools have to be among the test's files for the server to find them.
    """
    if tools == None:
        tools = ctx.attr.test_tools
    files = []
    runfiles = []
    for tool in tools:
        info = tool[DefaultInfo]
        files.append(info.files)
        if info.files_to_run and info.files_to_run.executable:
            # A program counts with all that it runs with.
            files.append(info.default_runfiles.files)
        runfiles.append(info.default_runfiles)
    all_files = depset(transitive = files)
    paths = sorted([_path_in_input_root(ctx, exe, f) for f in all_files.to_list()])
    return struct(
        env = {"RBE_AFFINITY": ":".join(paths)},
        runfiles = ctx.runfiles(transitive_files = all_files).merge_all(runfiles),
    )

affinity = struct(
    tools = _tools,
    # The attribute that `tools` reads.
    ATTRS = {"test_tools": attr.label_list(allow_files = True)},
)

def _affinity_script_test_impl(ctx):
    exe = ctx.actions.declare_file(ctx.label.name)
    ctx.actions.symlink(output = exe, target_file = ctx.file.src, is_executable = True)
    tools = affinity.tools(ctx, exe)
    return [
        DefaultInfo(executable = exe, runfiles = ctx.runfiles(files = ctx.files.data).merge(tools.runfiles)),
        RunEnvironmentInfo(environment = ctx.attr.env | tools.env),
    ]

affinity_script_test = rule(
    doc = "An example of a test rule with tools: it runs a script.",
    implementation = _affinity_script_test_impl,
    test = True,
    attrs = {
        "src": attr.label(allow_single_file = True, mandatory = True, doc = "The script to run."),
        "data": attr.label_list(allow_files = True),
        "env": attr.string_dict(),
    } | affinity.ATTRS,
)

def _affinity_test_impl(ctx):
    inner = ctx.attr.test
    exe = ctx.actions.declare_file(ctx.label.name)
    ctx.actions.symlink(output = exe, target_file = inner[DefaultInfo].files_to_run.executable, is_executable = True)
    tools = affinity.tools(ctx, exe)
    env = {}
    inherited = []
    if RunEnvironmentInfo in inner:
        env = dict(inner[RunEnvironmentInfo].environment)
        inherited = inner[RunEnvironmentInfo].inherited_environment
    providers = [
        DefaultInfo(executable = exe, runfiles = tools.runfiles.merge(inner[DefaultInfo].default_runfiles)),
        RunEnvironmentInfo(environment = env | tools.env, inherited_environment = inherited),
    ]

    # What the wrapped test asks of where it runs, and what coverage is collected of.
    if testing.ExecutionInfo in inner:
        providers.append(inner[testing.ExecutionInfo])
    if InstrumentedFilesInfo in inner:
        providers.append(inner[InstrumentedFilesInfo])
    return providers

affinity_test = rule(
    doc = "Runs another test, and names its tools to the server.",
    implementation = _affinity_test_impl,
    test = True,
    attrs = {
        "test": attr.label(mandatory = True, executable = True, cfg = "target", doc = "The test to run, tagged \"manual\"."),
    } | affinity.ATTRS,
)
