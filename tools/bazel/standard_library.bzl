"""`standard_library_tree`: the standard library laid out beside a `vesper`.

A `vesper` finds its standard library as `share/vesper/std` in a directory
above the executable (packages/vesper-std-path). This rule makes that tree
beside `//:vesper_shipped`'s `shipped/vesper`.
"""

# The package directory of the standard library, in `short_path` form.
STANDARD_LIBRARY_SOURCE = "packages/vesper-std/"

def _standard_library_tree_impl(ctx):
    outputs = []
    for source in ctx.files.srcs:
        relative = source.short_path.removeprefix(STANDARD_LIBRARY_SOURCE)
        if relative == source.short_path:
            fail("%s is not part of the standard library" % source.short_path)
        output = ctx.actions.declare_file("%s/%s" % (ctx.attr.directory, relative))
        ctx.actions.symlink(output = output, target_file = source)
        outputs.append(output)
    return [DefaultInfo(
        files = depset(outputs),
        runfiles = ctx.runfiles(files = outputs),
    )]

standard_library_tree = rule(
    implementation = _standard_library_tree_impl,
    doc = "The standard library's files under `directory`, keeping their layout.",
    attrs = {
        "srcs": attr.label_list(allow_files = True, mandatory = True),
        "directory": attr.string(mandatory = True, doc = "`share/vesper/std` beside the compiler."),
    },
)
