"""`vesper_tool`: a `vesper-<tool>` executable written in Vesper.

Runs the shipped compiler's `vesper build` on the tool's package (an
executable package under packages/vesper-tool-<name>), which links a native
executable with the host C compiler driver. It is the build of the `vesper
build` the tests of crates/vesper-tools/tests/vesper_tools.rs run, as an
action. `_VESPER_TOOLS` (//:BUILD.bazel) lists the tools built this way.

The shipped compiler is `//:vesper_shipped_compiler`, the copy of the Stage 2
`vesper` that `//:vesper_shipped` is, without the tools it carries, so a tool
never depends on itself.
"""

load("//tools/bazel:vesper_port.bzl", "VesperPackageInfo")

# The directory every tool's output sits in: beside `//:vesper_shipped`'s
# compiler (`shipped/vesper`, BUILD.bazel), where `vesper <tool>` looks first
# (packages/vesper-cli-commands/src/tool.ves),
# in the output tree and in runfiles alike. The test launcher also puts it on
# PATH, as the directory of each path binary.
VESPER_TOOLS_DIR = "shipped"

# The `vesper build` flag that names a directory holding a native library.
LINK_SEARCH_FLAG = "--link-search"

# The suffix of an executable file name on Windows.
WINDOWS_EXE_SUFFIX = ".exe"

# The pinned bootstrap compiler represents every named effect as a runtime
# argument. The built-in Alloc marker has no operations or runtime argument
# (place-ir-lower/effect_args.ves). Only the driver that builds the compiler
# needs this ABI view. The compiler CLI acceptance test checks its original
# package, including the heap permissions on the entry and all dependencies.
_BOOTSTRAP_DRIVER = Label("//packages/vesper-stage2-driver:package")
_BOOTSTRAP_ABI = {
    "eff [Alloc, Ffi[Std": "eff [Ffi[Std",
    "eff [Alloc, Fail[IoError]]": "eff [Fail[IoError]]",
}

def _tool_inputs(ctx, package):
    if ctx.attr.package.label != _BOOTSTRAP_DRIVER:
        return package.manifest.dirname, package.files

    # Keep path dependencies, platform overrides and .vsys imports relative
    # to the same manifests as in the checked source tree.
    root = ctx.label.name + "_bootstrap/"
    files = []
    for source in package.files.to_list():
        dest = ctx.actions.declare_file(root + source.short_path)
        if source.extension == "ves":
            ctx.actions.expand_template(
                template = source,
                output = dest,
                substitutions = _BOOTSTRAP_ABI,
            )
        else:
            ctx.actions.symlink(output = dest, target_file = source)
        files.append(dest)
        if source == package.manifest:
            directory = dest.dirname
    return directory, depset(files)

def _vesper_tool_impl(ctx):
    package = ctx.attr.package[VesperPackageInfo]
    # `vesper <tool>` looks for `vesper-<tool>.exe` on Windows
    # (packages/vesper-cli-commands/src/tool.ves `binary_name`).
    windows = ctx.target_platform_has_constraint(ctx.attr._windows[platform_common.ConstraintValueInfo])
    name = ctx.attr.tool + (WINDOWS_EXE_SUFFIX if windows else "")
    out = ctx.actions.declare_file("%s/%s" % (VESPER_TOOLS_DIR, name))
    # The native libraries a package's `.vsys` links (`vesper build
    # --link-search`): the directory of each library file, once.
    libraries = ctx.files.link_libraries
    search_dirs = []
    for library in libraries:
        if library.dirname not in search_dirs:
            search_dirs.append(library.dirname)
    directory, files = _tool_inputs(ctx, package)
    arguments = ["build", directory, "-o", out.path]
    for search_dir in search_dirs:
        arguments += [LINK_SEARCH_FLAG, search_dir]
    ctx.actions.run(
        executable = ctx.file.compiler,
        arguments = arguments,
        inputs = depset(libraries, transitive = [files]),
        outputs = [out],
        mnemonic = "VesperTool",
        progress_message = "Building %s with the shipped compiler" % ctx.attr.tool,
        use_default_shell_env = True,
    )
    return [DefaultInfo(files = depset([out]), executable = out)]

vesper_tool = rule(
    implementation = _vesper_tool_impl,
    doc = "A `vesper-<tool>` executable built from its Vesper package.",
    executable = True,
    attrs = {
        "compiler": attr.label(
            allow_single_file = True,
            mandatory = True,
            doc = "The shipped `vesper` (//:vesper_shipped_compiler).",
        ),
        "package": attr.label(
            providers = [VesperPackageInfo],
            mandatory = True,
            doc = "The tool's package, //packages/vesper-tool-<name>:package.",
        ),
        "link_libraries": attr.label_list(
            allow_files = True,
            doc = "Static libraries the package links, e.g. libvesper_crypto_sys.a for @vesper/crypto; each file's directory is a --link-search directory.",
        ),
        "tool": attr.string(mandatory = True, doc = "The executable's name, `vesper-<name>` (`.exe` is added on Windows)."),
        "_windows": attr.label(default = "@platforms//os:windows"),
    },
)
