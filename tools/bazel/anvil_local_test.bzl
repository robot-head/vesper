"""Host-local Anvil test targets used by the Aspect integration task."""

def _anvil_local_test_impl(ctx):
    runner = ctx.file.runner
    binaries = []
    environment = dict(ctx.attr.test_env)
    for target, variable in ctx.attr.binaries.items():
        binary = target[DefaultInfo].files_to_run.executable
        if not binary or variable in environment:
            fail("Expected a unique executable binding for " + variable)
        environment[variable] = binary.short_path
        binaries.append(binary)
    data = []
    for target, variable in ctx.attr.data_bindings.items():
        files = target[DefaultInfo].files.to_list()
        if len(files) != 1 or variable in environment:
            fail("Expected one data file and a unique key for " + variable)
        data.append(files[0])
        environment[variable] = files[0].short_path
    executable = ctx.actions.declare_file(ctx.label.name)
    ctx.actions.symlink(output = executable, target_file = runner, is_executable = True)
    runfiles = ctx.runfiles(files = [runner] + binaries + data)
    for target in ctx.attr.binaries:
        runfiles = runfiles.merge(target[DefaultInfo].default_runfiles)
    return [
        DefaultInfo(executable = executable, runfiles = runfiles),
        RunEnvironmentInfo(
            environment = environment,
            inherited_environment = [
                "HOME",
                "XDG_RUNTIME_DIR",
                "ANVIL_PODMAN",
                "ANVIL_OCI_LAYOUT",
                "ANVIL_AETHER_VMM",
                "ANVIL_AETHER_KERNEL",
                "ANVIL_AETHER_INITRD",
                "ANVIL_BWRAP",
                "ANVIL_UMOCI",
                "ANVIL_CGROUP_ROOT",
                "ANVIL_VERDICT_CACHE",
            ],
        ),
    ]

anvil_local_test = rule(
    implementation = _anvil_local_test_impl,
    test = True,
    attrs = {
        "binaries": attr.label_keyed_string_dict(doc = "Executable targets and their runfiles path environment keys."),
        "data_bindings": attr.label_keyed_string_dict(allow_files = True, doc = "Single-file targets and their runfiles path environment keys."),
        "runner": attr.label(allow_single_file = True, mandatory = True),
        "test_env": attr.string_dict(),
    },
)
