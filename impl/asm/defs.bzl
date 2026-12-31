"""Assembly written by a Lean program."""

def _printed_assembly_impl(ctx):
    out = ctx.actions.declare_file(ctx.label.name + ".S")
    args = ctx.actions.args()
    args.add(out)
    ctx.actions.run(
        executable = ctx.executable.printer,
        arguments = [args],
        outputs = [out],
        mnemonic = "PrintAssembly",
        progress_message = "Printing %{output}",
    )
    return [DefaultInfo(files = depset([out]))]

printed_assembly = rule(
    implementation = _printed_assembly_impl,
    doc = "Runs a program that writes an assembly file to the path it is given.",
    attrs = {
        "printer": attr.label(
            mandatory = True,
            executable = True,
            cfg = "exec",
        ),
    },
)
