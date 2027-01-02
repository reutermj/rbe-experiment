module

public import Init

/-! A workspace for Bazel to build remotely. Every action writes where it ran, and a random number, into its outputs. -/

public section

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
  ("BUILD.bazel", "load(\":defs.bzl\", \"devices\", \"exits\", \"outputs\", \"slow\", \"pair_test\", \"waits_test\", \
  \"nodes\", \"nodes_test\")
[outputs(name = \"o%d\" % i) for i in range(40)]
outputs(name = \"dependent\", deps = [\":o1\", \":o2\"])
[slow(name = \"slow%d\" % i, tags = [\"manual\"]) for i in range(12)]
[devices(
    name = \"pair%d\" % i,
    exec_properties = {\"pool\": \"gpus\", \"devices\": \"2 gpu in pair\"},
    tags = [\"manual\"],
) for i in range(6)]
pair_test(
    name = \"pair_test\",
    exec_properties = {\"test.pool\": \"gpus\", \"test.devices\": \"2 gpu in pair, 1 cpu\"},
    tags = [\"manual\"],
)
nodes(
    name = \"on_nodes\",
    exec_properties = {\"pool\": \"cluster\", \"nodes\": \"2\", \"nodes-within\": \"ultra\"},
    tags = [\"manual\"],
)
nodes_test(
    name = \"nodes_test\",
    exec_properties = {\"test.pool\": \"cluster\", \"test.nodes\": \"2\", \"test.nodes-within\": \"ultra\"},
    tags = [\"manual\"],
)
nodes_test(
    name = \"one_node_fails_test\",
    fails_on = \"1\",
    exec_properties = {\"test.pool\": \"cluster\", \"test.nodes\": \"3\"},
    tags = [\"manual\"],
)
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

def _slow_impl(ctx):
    out = ctx.actions.declare_file(ctx.label.name)
    ctx.actions.run_shell(outputs = [out], command = \"pwd > %s; sleep 2\" % out.path)
    return [DefaultInfo(files = depset([out]))]

slow = rule(implementation = _slow_impl)

def _devices_impl(ctx):
    out = ctx.actions.declare_file(ctx.label.name)
    ctx.actions.run_shell(outputs = [out], command = \"{ pwd; echo $RBE_DEVICES; } > %s\" % out.path)
    return [DefaultInfo(files = depset([out]))]

devices = rule(implementation = _devices_impl)

def _pair_test_impl(ctx):
    out = ctx.actions.declare_file(ctx.label.name + \".sh\")
    ctx.actions.write(out, \"\"\"#!/bin/sh
echo \"$RBE_DEVICES\"
case \"$RBE_DEVICES\" in \"gpu0 gpu1;cpu\"?|\"gpu2 gpu3;cpu\"?) ;; *) exit 1;; esac
\"\"\", is_executable = True)
    return [DefaultInfo(executable = out)]

pair_test = rule(implementation = _pair_test_impl, test = True)

def _nodes_impl(ctx):
    out = ctx.actions.declare_file(ctx.label.name)
    ctx.actions.run_shell(
        outputs = [out],
        command = \"echo $RBE_NODE_RANK of $RBE_NODE_COUNT: $RBE_NODES > %s; echo machine $RBE_NODE says hello\" % out.path,
    )
    return [DefaultInfo(files = depset([out]))]

nodes = rule(implementation = _nodes_impl)

def _nodes_test_impl(ctx):
    out = ctx.actions.declare_file(ctx.label.name + \".sh\")
    ctx.actions.write(out, \"\"\"#!/bin/sh
echo \"rank $RBE_NODE_RANK of $RBE_NODE_COUNT on $RBE_NODE\"
echo \"from $RBE_NODE\" > \"$TEST_UNDECLARED_OUTPUTS_DIR/who.txt\"
fails_on=\"%s\"
[ -z \"$fails_on\" ] && exit 0
# All have written once each has its file here. Only then does one fail, or after a minute, and the others would go on for long.
: > \"$MEETING/$RBE_NODE_RANK\"
[ \"$RBE_NODE_RANK\" = \"$fails_on\" ] || sleep 300
for i in $(seq 600); do
  [ $(ls \"$MEETING\" | wc -l) = \"$RBE_NODE_COUNT\" ] && break
  sleep 0.1
done
exit 1
\"\"\" % ctx.attr.fails_on, is_executable = True)
    return [DefaultInfo(executable = out)]

nodes_test = rule(implementation = _nodes_test_impl, test = True, attrs = {\"fails_on\": attr.string()})

def _waits_test_impl(ctx):
    out = ctx.actions.declare_file(ctx.label.name + \".sh\")
    ctx.actions.write(out, \"#!/bin/sh\\necho begun in $PWD\\nsleep %d\\n\" % ctx.attr.seconds, is_executable = True)
    return [DefaultInfo(executable = out)]

waits_test = rule(implementation = _waits_test_impl, test = True, attrs = {\"seconds\": attr.int()})
")]

/-- Each of the 41 targets has two. -/
def actions : Nat := 82

/-- How many actions have a directory below this one now. The others there are for inputs that are kept. -/
def actionsIn (directory : System.FilePath) : IO Nat :=
  return (← directory.readDir).filter (fun e => !e.fileName.startsWith "rbe-shared") |>.size
