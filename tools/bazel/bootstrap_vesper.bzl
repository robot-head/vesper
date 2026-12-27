"""Import all bootstrap compilers from one release manifest."""

load("@bazel_tools//tools/build_defs/repo:http.bzl", "http_archive")

_HOSTS = {
    "linux_x86_64": "x86_64-unknown-linux-gnu",
    "macos_aarch64": "aarch64-apple-darwin",
    "windows_x86_64": "x86_64-pc-windows-msvc",
}
_RELEASE = "https://github.com/robot-head/vesper/releases/download/bootstrap-vesper-"
_WINDOWS = "windows_x86_64"

def _bootstrap_vesper(ctx):
    pins = json.decode(ctx.read(Label("//bootstrap:compiler.json")))
    version = pins["version"]
    hosts = pins["hosts"]
    if sorted(hosts) != sorted(_HOSTS.values()):
        fail("Expected one bootstrap archive for each supported host")
    # Release 2 has a fixed, separately checked Windows provenance (bootstrap/README.md).
    if version != "2" and len({pin["source"]: True for pin in hosts.values()}) != 1:
        fail("Build every bootstrap compiler from the same commit")
    prefix = "vesper-bootstrap-" + version
    for host, target in _HOSTS.items():
        archive = prefix + "-" + target + (".zip" if host == _WINDOWS else ".tar.xz")
        http_archive(
            name = "bootstrap_vesper_" + host,
            build_file = Label("//tools/bazel:bootstrap_vesper_windows.BUILD.bazel") if host == _WINDOWS else Label("//tools/bazel:bootstrap_vesper.BUILD.bazel"),
            sha256 = hosts[target]["sha256"],
            strip_prefix = prefix,
            urls = [_RELEASE + version + "/" + archive],
        )

bootstrap_vesper = module_extension(implementation = _bootstrap_vesper)
