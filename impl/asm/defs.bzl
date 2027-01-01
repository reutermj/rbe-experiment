"""Sources written by a Lean program."""

def _printed_source_impl(ctx):
    args = ctx.actions.args()
    args.add(ctx.outputs.out)
    ctx.actions.run(
        executable = ctx.executable.printer,
        arguments = [args],
        outputs = [ctx.outputs.out],
        mnemonic = "PrintSource",
        progress_message = "Printing %{output}",
    )

printed_source = rule(
    implementation = _printed_source_impl,
    doc = "Runs a program that writes a source file to the path it is given.",
    attrs = {
        "out": attr.output(mandatory = True),
        "printer": attr.label(
            mandatory = True,
            executable = True,
            cfg = "exec",
        ),
    },
)
