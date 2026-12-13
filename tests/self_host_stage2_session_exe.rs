//! Stage 2 native Pulse/Source session executable tests.
//! Builds the Stage 2 `packages/vesper-exe-builder` binary and invokes it
//! directly to emit session `.o` files, verify diagnostics, and link & run
//! `pipe.ves` and `ticket_tally.ves` against `libvesper_pulse_rt.a`.
#![cfg(any(
    all(
        target_os = "linux",
        any(target_arch = "x86_64", target_arch = "aarch64")
    ),
    all(target_os = "windows", target_arch = "x86_64", target_env = "msvc"),
    all(target_os = "macos", target_arch = "aarch64")
))]

use object::{Object, ObjectSymbol};
use std::{
    fs,
    io::Write,
    path::{Path, PathBuf},
    process::{Command, Stdio},
    sync::{
        OnceLock,
        atomic::{AtomicU64, Ordering},
    },
};

const STAGE1_COMPILER: &str = env!("CARGO_BIN_EXE_vesper");
const RUNTIME_ENV: &str = "VESPER_PULSE_RT";
const RUNTIME_RUNFILES_DIR: &str = "VESPER_TEST_PULSE_RT_DIR";
const PIPE_SOURCE: &str = include_str!("fixtures/session_exe/pipe.ves");
const TICKET_TALLY_SOURCE: &str = include_str!("../examples/native-pulse/ticket_tally.ves");
const ENTRY: &str = "main";
const SESSION_ENTRY: &str = "vesper_session_main";
const PARK_SYMBOL: &str = "vesper_fiber_park";
const TARGETS: [&str; 4] = [
    "x86_64-unknown-linux-gnu",
    "aarch64-unknown-linux-gnu",
    "aarch64-apple-darwin",
    "x86_64-pc-windows-msvc",
];

static NEXT_DIR: AtomicU64 = AtomicU64::new(0);

fn host_target() -> &'static str {
    if cfg!(all(target_os = "linux", target_arch = "x86_64")) {
        "x86_64-unknown-linux-gnu"
    } else if cfg!(all(target_os = "linux", target_arch = "aarch64")) {
        "aarch64-unknown-linux-gnu"
    } else if cfg!(all(target_os = "macos", target_arch = "aarch64")) {
        "aarch64-apple-darwin"
    } else {
        "x86_64-pc-windows-msvc"
    }
}

fn temp_dir(tag: &str) -> PathBuf {
    let n = NEXT_DIR.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "vesper-stage2-session-{}-{tag}-{n}",
        std::process::id()
    ));
    let _ = fs::remove_dir_all(&dir);
    fs::create_dir_all(&dir).unwrap();
    dir
}

fn repo_root() -> &'static Path {
    Path::new(env!("CARGO_MANIFEST_DIR"))
}

fn compiler_for_bootstrap() -> PathBuf {
    if let Some(p) = std::env::var_os("VESPER_PORT_COMPILER") {
        let p = PathBuf::from(p);
        if p.is_file() {
            return p;
        }
    }
    let port = repo_root().join(format!(
        "target/vesper-port-compiler/{}/port-compiler/vesper",
        host_target()
    ));
    if port.is_file() {
        return port;
    }
    PathBuf::from(STAGE1_COMPILER)
}

fn cargo_profile_dir() -> &'static Path {
    Path::new(STAGE1_COMPILER).parent().unwrap()
}

fn runtime() -> &'static Path {
    static RUNTIME: OnceLock<PathBuf> = OnceLock::new();
    RUNTIME.get_or_init(build_runtime)
}

fn build_runtime() -> PathBuf {
    if let Some(p) = std::env::var_os(RUNTIME_ENV) {
        return PathBuf::from(p);
    }
    let archive = if cfg!(windows) {
        "vesper_pulse_rt.lib"
    } else {
        "libvesper_pulse_rt.a"
    };
    if let Some(dir) = std::env::var_os(RUNTIME_RUNFILES_DIR) {
        return PathBuf::from(dir).join(archive);
    }
    let profile = cargo_profile_dir();
    let mut build = Command::new(std::env::var_os("CARGO").unwrap_or_else(|| "cargo".into()));
    build.args(["build", "--locked", "-p", "vesper-pulse-rt"]);
    if profile.ends_with("release") {
        build.arg("--release");
    }
    assert!(build.status().unwrap().success());
    profile.join(archive)
}

fn stage2_builder() -> &'static Path {
    static STAGE2_BUILDER: OnceLock<PathBuf> = OnceLock::new();
    STAGE2_BUILDER.get_or_init(build_stage2_builder)
}

fn build_stage2_builder() -> PathBuf {
    let profile = cargo_profile_dir();
    let mut build_sys = Command::new(std::env::var_os("CARGO").unwrap_or_else(|| "cargo".into()));
    build_sys.args(["build", "--locked", "-p", "vesper-cranelift-sys"]);
    if profile.ends_with("release") {
        build_sys.arg("--release");
    }
    assert!(
        build_sys.status().unwrap().success(),
        "failed to build vesper-cranelift-sys"
    );

    let out_dir = repo_root().join("target/stage2-session-test");
    fs::create_dir_all(&out_dir).unwrap();
    let bin = out_dir.join(if cfg!(windows) {
        "vesper-exe-builder.exe"
    } else {
        "vesper-exe-builder"
    });
    let compiler = compiler_for_bootstrap();
    let out = Command::new(&compiler)
        .current_dir(repo_root())
        .args(["build", "packages/vesper-exe-builder", "-o"])
        .arg(&bin)
        .env("LIBRARY_PATH", profile)
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "failed to build Stage 2 packages/vesper-exe-builder with {}:\nstdout: {}\nstderr: {}",
        compiler.display(),
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    bin
}

fn write_fixture_pkg(dir: &Path, name: &str, source: &str) -> PathBuf {
    let pkg = dir.join(name);
    let src_dir = pkg.join("src");
    fs::create_dir_all(&src_dir).unwrap();
    fs::write(
        pkg.join("Loom.toml"),
        format!("[package]\nname = \"@test/{name}\"\nversion = \"0.1.0\"\nedition = \"2026\"\n"),
    )
    .unwrap();
    fs::write(src_dir.join("main.ves"), source).unwrap();
    pkg
}

struct Stage2EmitStatus {
    reason: u64,
    diagnostic: String,
}

fn run_stage2_emit_object(
    pkg_dir: &Path,
    target: &str,
    obj: &Path,
    status_path: &Path,
) -> Stage2EmitStatus {
    let out = Command::new(stage2_builder())
        .arg(pkg_dir)
        .arg(target)
        .arg(obj)
        .arg(status_path)
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "Stage 2 exe-builder crashed on {} ({target}):\nstdout: {}\nstderr: {}",
        pkg_dir.display(),
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let text = fs::read_to_string(status_path).unwrap();
    let mut lines = text.lines();
    let first = lines.next().unwrap_or("");
    let reason: u64 = first
        .strip_prefix("object ")
        .unwrap_or_else(|| panic!("unexpected Stage 2 status line: {text:?}"))
        .trim()
        .parse()
        .unwrap_or_else(|e| panic!("invalid Stage 2 reason in {text:?}: {e}"));
    let diagnostic = lines.collect::<Vec<_>>().join("\n");
    Stage2EmitStatus { reason, diagnostic }
}

fn link_session_exe(obj: &Path, runtime_lib: &Path, exe: &Path) {
    let out = if cfg!(windows) {
        Command::new("link.exe")
            .arg(obj)
            .arg(runtime_lib)
            .arg(format!("/OUT:{}", exe.display()))
            .arg("ws2_32.lib")
            .arg("userenv.lib")
            .arg("bcrypt.lib")
            .arg("ntdll.lib")
            .output()
            .unwrap()
    } else if cfg!(target_os = "macos") {
        Command::new("cc")
            .arg(obj)
            .arg(runtime_lib)
            .arg("-o")
            .arg(exe)
            .arg("-lm")
            .arg("-lpthread")
            .output()
            .unwrap()
    } else {
        Command::new("cc")
            .arg(obj)
            .arg(runtime_lib)
            .arg("-o")
            .arg(exe)
            .arg("-lm")
            .arg("-lpthread")
            .arg("-ldl")
            .output()
            .unwrap()
    };
    assert!(
        out.status.success(),
        "linking {} failed:\nstdout: {}\nstderr: {}",
        exe.display(),
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
}

#[test]
fn stage2_session_emit_object_symbols_on_all_four_targets() {
    let dir = temp_dir("symbols");
    let pipe_pkg = write_fixture_pkg(&dir, "pipe", PIPE_SOURCE);
    let tally_pkg = write_fixture_pkg(&dir, "ticket_tally", TICKET_TALLY_SOURCE);

    for target in TARGETS {
        let pipe_obj = dir.join(format!("pipe-{target}.o"));
        let pipe_status = dir.join(format!("pipe-{target}.status"));
        let st = run_stage2_emit_object(&pipe_pkg, target, &pipe_obj, &pipe_status);
        assert_eq!(
            st.reason, 0,
            "{target} pipe Stage 2 emit failed (reason={}): {}",
            st.reason, st.diagnostic
        );
        let pipe_bytes = fs::read(&pipe_obj).unwrap();
        let obj = object::File::parse(pipe_bytes.as_slice()).unwrap();
        for (name, undefined) in [
            (ENTRY, false),
            (SESSION_ENTRY, false),
            (PARK_SYMBOL, true),
            (vesper_fiber_abi::abi::SESSION_RUN_SYMBOL, true),
        ] {
            assert!(
                obj.symbols().any(|sym| sym
                    .name()
                    .is_ok_and(|s| s.trim_start_matches('_') == name)
                    && sym.is_undefined() == undefined),
                "{target}: missing symbol {name} (undefined={undefined})"
            );
        }

        let tally_obj = dir.join(format!("tally-{target}.o"));
        let tally_status = dir.join(format!("tally-{target}.status"));
        let st = run_stage2_emit_object(&tally_pkg, target, &tally_obj, &tally_status);
        assert_eq!(
            st.reason, 0,
            "{target} ticket_tally Stage 2 emit failed (reason={}): {}",
            st.reason, st.diagnostic
        );
        let tally_bytes = fs::read(&tally_obj).unwrap();
        let typed_obj = object::File::parse(tally_bytes.as_slice()).unwrap();
        assert!(
            typed_obj.symbols().any(|sym| sym.is_undefined()
                && sym.name().is_ok_and(
                    |s| s.trim_start_matches('_') == vesper_fiber_abi::abi::TYPED_RUN_SYMBOL
                )),
            "{target}: missing typed run symbol"
        );
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn stage2_session_rejects_unsupported_targets() {
    let dir = temp_dir("unsupported");
    let pipe_pkg = write_fixture_pkg(&dir, "pipe", PIPE_SOURCE);

    for bad_target in ["wasm32-wasip2", "riscv64gc-unknown-linux-gnu"] {
        let obj = dir.join(format!("bad-{bad_target}.o"));
        let status_path = dir.join(format!("bad-{bad_target}.status"));
        let st = run_stage2_emit_object(&pipe_pkg, bad_target, &obj, &status_path);
        assert_ne!(st.reason, 0, "{bad_target} should have been rejected");
        assert!(
            st.diagnostic.contains("unsupported") || st.diagnostic.contains(bad_target),
            "{bad_target}: unexpected diagnostic: {}",
            st.diagnostic
        );
    }

    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn stage2_session_rejects_text_outputs_at_every_depth() {
    const DECLARATIONS: &str = r#"
        copy enum Tick { Ticked, TickFailed(u32), TickCancelled }
        linear effect Pulse { fn pause() -> Tick; }
        struct Details { message: String }
        enum Response { Empty, WithDetails(Details) }
    "#;
    let dir = temp_dir("text-reject");
    let target = host_target();
    for (idx, entry) in [
        "fn main() -> String eff [Pulse] { Pulse::pause(); String::with_capacity(4) }",
        "fn main() -> Response eff [Pulse] { Pulse::pause(); Empty }",
        "fn main() -> u64 eff [Pulse, Fail[Details]] { Pulse::pause(); 0 }",
    ]
    .iter()
    .enumerate()
    {
        let pkg = write_fixture_pkg(
            &dir,
            &format!("text_{idx}"),
            &format!("{DECLARATIONS}\n{entry}\n"),
        );
        let obj = dir.join(format!("text_{idx}.o"));
        let status_path = dir.join(format!("text_{idx}.status"));
        let st = run_stage2_emit_object(&pkg, target, &obj, &status_path);
        assert_ne!(st.reason, 0, "{entry} should have been rejected");
        assert!(
            st.diagnostic.contains("text output String"),
            "{entry}: expected 'text output String', got: {}",
            st.diagnostic
        );
    }
    let _ = fs::remove_dir_all(&dir);
}

#[test]
fn stage2_session_build_and_run_pipe_and_ticket_tally() {
    let dir = temp_dir("e2e");
    let rt = runtime();
    let target = host_target();

    // 1. Emit with Stage 2 exe-builder, link with libvesper_pulse_rt.a, and run `pipe.ves`.
    let pipe_pkg = write_fixture_pkg(&dir, "pipe", PIPE_SOURCE);
    let pipe_obj = dir.join("pipe.o");
    let pipe_status = dir.join("pipe.status");
    let pipe_exe = dir.join(if cfg!(windows) { "pipe.exe" } else { "pipe" });
    let st = run_stage2_emit_object(&pipe_pkg, target, &pipe_obj, &pipe_status);
    assert_eq!(
        st.reason, 0,
        "pipe Stage 2 emit failed (reason={}): {}",
        st.reason, st.diagnostic
    );
    link_session_exe(&pipe_obj, rt, &pipe_exe);

    let mut child = Command::new(&pipe_exe)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    {
        let mut stdin = child.stdin.take().unwrap();
        stdin.write_all(&10u64.to_le_bytes()).unwrap();
        stdin.write_all(&20u64.to_le_bytes()).unwrap();
    }
    let out = child.wait_with_output().unwrap();
    // first = 10 + 8 = 18, second = 20 + 8 = 28, sum = 46 (returned as exit code).
    assert_eq!(
        out.status.code(),
        Some(46),
        "pipe stderr: {}",
        String::from_utf8_lossy(&out.stderr)
    );

    // 2. Emit with Stage 2 exe-builder, link with libvesper_pulse_rt.a, and run `ticket_tally.ves`.
    let tally_pkg = write_fixture_pkg(&dir, "ticket_tally", TICKET_TALLY_SOURCE);
    let tally_obj = dir.join("ticket_tally.o");
    let tally_status = dir.join("ticket_tally.status");
    let tally_exe = dir.join(if cfg!(windows) {
        "ticket_tally.exe"
    } else {
        "ticket_tally"
    });
    let st = run_stage2_emit_object(&tally_pkg, target, &tally_obj, &tally_status);
    assert_eq!(
        st.reason, 0,
        "ticket_tally Stage 2 emit failed (reason={}): {}",
        st.reason, st.diagnostic
    );
    link_session_exe(&tally_obj, rt, &tally_exe);

    let mut child = Command::new(&tally_exe)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    {
        let mut stdin = child.stdin.take().unwrap();
        stdin.write_all(&10u64.to_le_bytes()).unwrap();
        stdin.write_all(&20u64.to_le_bytes()).unwrap();
        stdin.write_all(&30u64.to_le_bytes()).unwrap();
        stdin.write_all(&40u64.to_le_bytes()).unwrap();
    }
    let out = child.wait_with_output().unwrap();
    assert!(
        out.status.success(),
        "ticket_tally run failed: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let stdout = String::from_utf8_lossy(&out.stdout);
    let parsed: serde_json::Value = serde_json::from_str(stdout.trim()).unwrap();
    assert_eq!(parsed["ticket"], 207);
    assert_eq!(parsed["paused"], 1);
    assert_eq!(parsed["tally"]["reads"], 2);
    assert_eq!(parsed["tally"]["bytes"], 32);
    assert_eq!(parsed["tally"]["sum"], 100);
    assert_eq!(parsed["last"]["lo"], 30);
    assert_eq!(parsed["last"]["hi"], 40);

    let _ = fs::remove_dir_all(&dir);
}
