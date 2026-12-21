//! Compile one native Vesper consumer per Cargo test binary, or use
//! the executable declared in Bazel runfiles. Keep libtest in charge of
//! case selection, reporting and propagation of failed Vesper verdicts.
use std::io::Write as _;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::OnceLock;

const COMPILER: &str = "VESPER_PORT_COMPILER";
const CASE: &str = "VESPER_TEST_CASE";

const SUITES: &str = "tests/integration";
const STANDARD_ROOT: &str = "../..";

// Cargo runs each test from its manifest directory. Nested packages such as
// crates/vesper-prism-h3/interop share the workspace's native test consumers.
fn workspace() -> PathBuf {
    let manifest = Path::new(option_env!("CARGO_MANIFEST_DIR").unwrap_or("."));
    manifest
        .ancestors()
        .find(|root| root.join(SUITES).join("host/runner.rs").is_file())
        .map(Path::to_owned)
        .unwrap_or_else(|| manifest.join(STANDARD_ROOT))
}

pub fn compiler() -> PathBuf {
    // Only the independently qualified CLI is expected to understand
    // the source of the tests during a SH7 comparison.
    if let Some(path) =
        std::env::var_os("VESPER_SH7_COMPILER").or_else(|| std::env::var_os(COMPILER))
    {
        return PathBuf::from(path);
    }
    let debug = workspace()
        .join(std::env::var_os("CARGO_TARGET_DIR").unwrap_or_else(|| "target".into()))
        .join("debug")
        .join(format!("vesper{}", std::env::consts::EXE_SUFFIX));
    if debug.is_file() {
        return debug;
    }
    PathBuf::from("vesper")
}

pub fn command(prebuilt: &str, suite: &str) -> Command {
    static EXE: OnceLock<PathBuf> = OnceLock::new();
    command_for(prebuilt, suite, &EXE)
}

/// A native harness that checks several independent observers gives
/// each suite its own executable cache.
pub fn command_for(prebuilt: &str, suite: &str, slot: &OnceLock<PathBuf>) -> Command {
    let exe = slot.get_or_init(|| {
        if let Some(path) = std::env::var_os(prebuilt) {
            return PathBuf::from(path);
        }
        let Some(scratch) = option_env!("CARGO_TARGET_TMPDIR") else {
            // Bazel's Cargo launcher puts the declared tool on PATH.
            return PathBuf::from(format!("vesper-{suite}-verdict"));
        };
        std::fs::create_dir_all(scratch).expect("Cargo test scratch directory");
        let name = format!(
            "{suite}-{}{}",
            std::process::id(),
            std::env::consts::EXE_SUFFIX
        );
        let path = Path::new(scratch).join(name);
        let mut package = Path::new(STANDARD_ROOT).join(SUITES).join(suite);
        if !package.is_dir() {
            package = workspace().join(SUITES).join(suite);
        }
        let status = Command::new(compiler())
            .arg("build")
            .arg(package)
            .arg("-o")
            .arg(&path)
            .status()
            .expect("set VESPER_PORT_COMPILER or install vesper");
        assert!(status.success(), "build {suite} test consumer");
        path
    });
    Command::new(exe)
}

pub fn check(mut command: Command, name: &str, input: &[u8]) {
    let mut child = command
        .env(CASE, name)
        .stdin(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("start Vesper tests");
    let sent = child.stdin.take().unwrap().write_all(input);
    let output = child.wait_with_output().unwrap();
    assert!(
        output.status.success(),
        "Vesper rejected {name}\n{}",
        String::from_utf8_lossy(&output.stderr)
    );
    sent.expect("send complete observations");
}
