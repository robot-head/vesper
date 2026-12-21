//! End-to-end tests that execute the committed fixture component
//! (`fixtures/guest`, rebuilt by `aspect crate loom-sandbox build`) inside the sandbox.

pub mod verdict;
use std::net::TcpListener;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;
use std::time::Duration;
use verdict::observe;

use sha2::{Digest, Sha256};
use vesper_loom_sandbox::transport::{DefId, Delimiter, Span, TransportViolation};
use vesper_loom_sandbox::{
    Invocation, SandboxError, SandboxHost, StepComponent, StepConfig, StepKind, StepReport, Token,
    TokenKind, TransportLimits, classify,
};

const COMPONENT: &[u8] = include_bytes!("../../fixtures/bin/step.component.wasm");
const PREVIEW1: &[u8] = include_bytes!("../../fixtures/bin/step.preview1.wasm");
const SUMS: &str = include_str!("../../fixtures/bin/SHA256SUMS");

fn host() -> &'static (SandboxHost, StepComponent) {
    static HOST: OnceLock<(SandboxHost, StepComponent)> = OnceLock::new();
    HOST.get_or_init(|| {
        let host = SandboxHost::new().unwrap();
        let step = host.compile(COMPONENT).unwrap();
        (host, step)
    })
}

/// Host layout:
///   root/secret.txt          outside every mount
///   root/proto/schema.txt    mounted read-only at /in/proto
///   root/proto/escape -> ../secret.txt   (symlink, unix only)
///   root/out/                dedicated output, mounted at /out
struct Fixture {
    root: tempfile::TempDir,
}

const SECRET: &str = "TOP-SECRET-HOST-DATA";

impl Fixture {
    fn new() -> Self {
        let root = tempfile::tempdir().unwrap();
        let p = root.path();
        std::fs::write(p.join("secret.txt"), SECRET).unwrap();
        std::fs::create_dir(p.join("proto")).unwrap();
        std::fs::write(p.join("proto/schema.txt"), "id: u64\nname: Str\n").unwrap();
        #[cfg(unix)]
        std::os::unix::fs::symlink("../secret.txt", p.join("proto/escape")).unwrap();
        std::fs::create_dir(p.join("out")).unwrap();
        Self { root }
    }

    fn path(&self, rel: &str) -> PathBuf {
        self.root.path().join(rel)
    }

    fn config(&self) -> StepConfig {
        StepConfig::new(self.path("out")).input(self.path("proto"), "/in/proto")
    }

    fn run(&self, entry: &str, args: &[&str]) -> Result<StepReport, SandboxError> {
        self.run_with(&self.config(), entry, args)
    }

    fn run_with(
        &self,
        cfg: &StepConfig,
        entry: &str,
        args: &[&str],
    ) -> Result<StepReport, SandboxError> {
        let (host, step) = host();
        let inv = Invocation::new(StepKind::BuildScript, entry).with_args(args.iter().copied());
        host.run(step, cfg, &inv)
    }
}

fn ok_strings(r: &StepReport) -> Vec<String> {
    match &r.result {
        Ok(o) => o.tokens.iter().map(|t| t.text.clone()).collect(),
        Err(d) => panic!("guest failed: {d:?}"),
    }
}

fn guest_error(facts: &mut verdict::Trace, r: &StepReport) {
    facts.flag(r.result.is_err());
    if let Err(d) = &r.result {
        facts.count(d.len());
        for diagnostic in d {
            facts.push(diagnostic.severity);
        }
        let msg = d
            .iter()
            .map(|d| d.message.as_str())
            .collect::<Vec<_>>()
            .join("\n");
        facts.bytes(msg.as_bytes());
    }
}

fn tree(dir: &Path) -> Vec<String> {
    let mut v: Vec<String> = std::fs::read_dir(dir)
        .unwrap()
        .map(|e| e.unwrap().file_name().to_string_lossy().into_owned())
        .collect();
    v.sort();
    v
}

// ---- artifact classification ----------------------------------------------

observe!(fixtures_match_recorded_checksums, facts, {
    for (name, bytes) in [
        ("step.component.wasm", COMPONENT),
        ("step.preview1.wasm", PREVIEW1),
    ] {
        let digest: String = Sha256::digest(bytes)
            .iter()
            .map(|b| format!("{b:02x}"))
            .collect();
        let line = format!("{digest}  {name}");
        facts.bytes(line.as_bytes());
        facts.count(SUMS.lines().count());
        for expected in SUMS.lines() {
            facts.bytes(expected.as_bytes());
        }
    }
});

observe!(preview1_module_is_distinguished_and_rejected, facts, {
    facts.push(classify(COMPONENT));
    facts.push(classify(PREVIEW1));
    let (host, _) = host();
    facts.push(host.compile(PREVIEW1).err());
});

observe!(non_wasi_core_module_and_garbage_rejected, facts, {
    let (host, _) = host();
    let core = b"\0asm\x01\0\0\0";
    facts.push(host.compile(core).err());
    facts.push(host.compile(b"not wasm").err());
});

observe!(component_without_step_export_fails_to_link, facts, {
    let (host, _) = host();
    let empty = wasmtime_component_bytes("(component)");
    let step = host.compile(&empty).unwrap();
    let fx = Fixture::new();
    let err = fx_run_component(&fx, &step, "echo").unwrap_err();
    facts.push(err);
});

observe!(shared_memory_threads_are_not_enabled, facts, {
    let (host, _) = host();
    let threaded = wasmtime_component_bytes("(component (core module (memory 1 1 shared)))");
    facts.push(host.compile(&threaded).err());
});

fn wasmtime_component_bytes(wat: &str) -> Vec<u8> {
    wat::parse_str(wat).unwrap()
}

fn fx_run_component(
    fx: &Fixture,
    step: &StepComponent,
    entry: &str,
) -> Result<StepReport, SandboxError> {
    let (host, _) = host();
    host.run(
        step,
        &fx.config(),
        &Invocation::new(StepKind::ProcMacro, entry),
    )
}

// ---- allowed reads and outputs --------------------------------------------

observe!(build_step_reads_input_and_writes_output, facts, {
    let fx = Fixture::new();
    let r = fx
        .run("codegen", &["/in/proto/schema.txt", "/out/generated.vsp"])
        .unwrap();
    facts.push(ok_strings(&r));
    let generated = std::fs::read_to_string(fx.path("out/generated.vsp")).unwrap();
    facts.bytes(generated.as_bytes());
    facts.count(r.outputs.len());
    for file in &r.outputs {
        facts.bytes(file.path.as_bytes());
        facts.num(file.bytes);
    }
    facts.count(generated.len());
    facts.num(r.fuel_consumed);
    facts.count(r.peak_memory_bytes);
});

observe!(input_mount_lists_only_its_own_contents, facts, {
    let fx = Fixture::new();
    let r = fx.run("list-dir", &["/in/proto"]).unwrap();

    facts.flag(cfg!(unix));
    facts.push(ok_strings(&r));
});

observe!(output_scan_reports_relative_paths, facts, {
    let fx = Fixture::new();
    let r = fx.run("write", &["/out/b.txt", "bb"]).unwrap();
    facts.bytes(r.outputs[0].path.as_bytes());
    facts.count(r.outputs[0].bytes);
});

// ---- filesystem denials ----------------------------------------------------

observe!(traversal_out_of_input_mount_is_denied, facts, {
    let fx = Fixture::new();
    for path in [
        "/in/proto/../secret.txt",
        "/in/proto/../../secret.txt",
        "/in/proto/../../../../../../etc/passwd",
        "/out/../secret.txt",
        "/out/../proto/schema.txt",
    ] {
        let r = fx.run("read", &[path]).unwrap();
        guest_error(&mut facts, &r);
    }
});

#[cfg(unix)]
observe!(symlink_escape_from_input_is_denied, facts, {
    let fx = Fixture::new();
    // The host can follow the link; the guest must not.
    facts.bytes(
        std::fs::read_to_string(fx.path("proto/escape"))
            .unwrap()
            .as_bytes(),
    );
    let r = fx.run("read", &["/in/proto/escape"]).unwrap();
    guest_error(&mut facts, &r);
});

observe!(unmounted_absolute_paths_are_denied, facts, {
    let fx = Fixture::new();
    let secret = fx.path("secret.txt");
    for path in ["/etc/passwd", secret.to_str().unwrap(), "secret.txt", "/"] {
        let r = fx.run("read", &[path]).unwrap();
        guest_error(&mut facts, &r);
    }
    let r = fx.run("list-dir", &["/"]).unwrap();
    guest_error(&mut facts, &r);
});

observe!(writes_to_inputs_and_unmounted_paths_are_denied, facts, {
    let fx = Fixture::new();
    let before = std::fs::read(fx.path("proto/schema.txt")).unwrap();
    for path in [
        "/in/proto/schema.txt",
        "/in/proto/new.txt",
        "/tmp/vesper-sandbox-escape",
        "/out/../escape.txt",
        "/out/../proto/new.txt",
    ] {
        let r = fx.run("write", &[path, "pwned"]).unwrap();
        guest_error(&mut facts, &r);

        facts.count(r.outputs.len());
    }
    facts.bytes(&std::fs::read(fx.path("proto/schema.txt")).unwrap());
    facts.bytes(&before);
    facts.flag(cfg!(unix));
    facts.count(tree(&fx.path("proto")).len());
    facts.push(tree(fx.root.path()));
    facts.flag(Path::new("/tmp/vesper-sandbox-escape").exists());
});

observe!(output_directory_must_start_empty, facts, {
    let fx = Fixture::new();
    std::fs::write(fx.path("out/stale"), b"x").unwrap();
    facts.push(fx.run("echo", &[]).err());
});

observe!(output_byte_limit_is_enforced_after_run, facts, {
    let fx = Fixture::new();
    let mut cfg = fx.config();
    cfg.limits.max_output_bytes = 4;
    let err = fx
        .run_with(&cfg, "write", &["/out/big", "0123456789"])
        .unwrap_err();
    facts.push(err);
});

// ---- environment, network, clocks, randomness ------------------------------

observe!(no_ambient_environment_arguments_or_extra_preopens, facts, {
    // Set a host variable that a leaking host would forward.
    // SAFETY: tests in this file do not read the environment concurrently.
    unsafe { std::env::set_var("VESPER_SANDBOX_HOST_SECRET", SECRET) };
    let fx = Fixture::new();
    let r = fx.run("authority", &[]).unwrap();
    let got = ok_strings(&r);
    facts.push(got);
});

observe!(tcp_connect_to_listening_localhost_is_denied, facts, {
    let listener = TcpListener::bind("127.0.0.1:0").unwrap();
    listener.set_nonblocking(true).unwrap();
    let addr = listener.local_addr().unwrap().to_string();
    let fx = Fixture::new();
    let r = fx.run("tcp-connect", &[&addr]).unwrap();
    guest_error(&mut facts, &r);

    std::thread::sleep(Duration::from_millis(50));
    facts.flag(listener.accept().is_ok());
});

observe!(udp_bind_is_denied, facts, {
    let fx = Fixture::new();
    guest_error(&mut facts, &fx.run("udp-bind", &[]).unwrap());
});

observe!(dns_lookup_is_denied, facts, {
    let fx = Fixture::new();
    guest_error(&mut facts, &fx.run("dns", &["localhost"]).unwrap());
    // wasmtime-wasi reports a disabled resolver as a permanent failure.
});

observe!(clocks_and_randomness_are_deterministic, facts, {
    let fx1 = Fixture::new();
    let fx2 = Fixture::new();
    let a = fx1.run("clock-random", &[]).unwrap();
    let b = fx2.run("clock-random", &[]).unwrap();
    let av = ok_strings(&a);
    facts.push(&av);
    facts.push(ok_strings(&b));
    facts.words(&[a.fuel_consumed, b.fuel_consumed]);
    facts.bytes(av[0].as_bytes());
    facts.bytes(av[1].as_bytes());
    facts.bytes(av[3].as_bytes());

    let mut cfg = fx1.config();
    cfg.determinism.random_seed = 7;
    cfg.determinism.wall_clock_ns = 1_700_000_000_123_456_789;
    let c = fx1.run_with(&cfg, "clock-random", &[]).unwrap();
    let cv = ok_strings(&c);
    facts.bytes(cv[0].as_bytes());
    for i in [5, 6, 7, 8] {
        facts.bytes(av[i].as_bytes());
        facts.bytes(cv[i].as_bytes());
    }
});

observe!(full_step_report_is_reproducible, facts, {
    let run = || {
        let fx = Fixture::new();
        fx.run("codegen", &["/in/proto/schema.txt", "/out/g.vsp"])
            .unwrap()
    };
    facts.push(run());
    facts.push(run());
});

// ---- resource limits ------------------------------------------------------

observe!(infinite_loop_exhausts_fuel, facts, {
    let fx = Fixture::new();
    let mut cfg = fx.config();
    cfg.limits.fuel = 5_000_000;
    facts.push(fx.run_with(&cfg, "spin", &[]).unwrap_err());
});

observe!(small_fuel_budget_stops_even_a_trivial_step, facts, {
    // Wasmtime checks fuel at function entries and loop headers, so a budget
    // only slightly below the measured cost may still complete; half of it
    // must not.
    let fx = Fixture::new();
    let full = fx.run("echo", &[]).unwrap();
    let mut cfg = fx.config();
    cfg.limits.fuel = full.fuel_consumed / 2;
    let half = fx.run_with(&cfg, "echo", &[]);
    facts.push(half.err());
    cfg.limits.fuel = full.fuel_consumed;
    facts.flag(fx.run_with(&cfg, "echo", &[]).is_ok());
});

observe!(unbounded_allocation_hits_memory_limit, facts, {
    let fx = Fixture::new();
    let mut cfg = fx.config();
    cfg.limits.max_memory_bytes = 16 << 20;
    cfg.limits.fuel = u64::MAX / 2;
    let memory = fx.run_with(&cfg, "alloc", &[]).err();
    facts.push(&memory);
    if let Some(SandboxError::MemoryLimitExceeded { limit, requested }) = memory {
        facts.count(limit);
        facts.count(requested);
    }
});

observe!(
    memory_limit_below_initial_size_fails_instantiation,
    facts,
    {
        let fx = Fixture::new();
        let mut cfg = fx.config();
        cfg.limits.max_memory_bytes = 4096;
        facts.push(fx.run_with(&cfg, "echo", &[]).err());
    }
);

observe!(blocking_sleep_hits_wall_clock_backstop, facts, {
    let fx = Fixture::new();
    let mut cfg = fx.config();
    cfg.limits.wall_clock_backstop = Duration::from_millis(300);
    facts.push(fx.run_with(&cfg, "sleep", &["3600"]).unwrap_err());
});

observe!(guest_panic_is_a_trap, facts, {
    let fx = Fixture::new();
    facts.push(fx.run("panic", &[]).err());
});

observe!(stdout_is_captured_and_bounded, facts, {
    let fx = Fixture::new();
    let mut cfg = fx.config();
    cfg.limits.max_stdio_bytes = 8 << 10;
    // 4 MiB into an 8 KiB pipe: std's `println!` fails once the pipe is
    // full and the guest panics, which surfaces as a trap rather than as
    // unbounded host memory.
    facts.push(fx.run_with(&cfg, "stdout-flood", &[]).err());
    cfg.limits.max_stdio_bytes = 8 << 20;
    let r = fx.run_with(&cfg, "stdout-flood", &[]).unwrap();
    facts.count(r.stdout.len());
    const PREFIX_BYTES: usize = 3;
    facts.bytes(&r.stdout[..r.stdout.len().min(PREFIX_BYTES)]);
    facts.count(r.stderr.len());
});

// ---- token transport ----------------------------------------------------

fn token(kind: TokenKind, text: &str, scopes: Vec<u32>) -> Token {
    Token {
        kind,
        text: text.into(),
        span: Span {
            file: 3,
            start: 10,
            end: 10 + text.len() as u32,
        },
        scopes,
        pre_resolved: None,
    }
}

observe!(tokens_round_trip_with_spans_scopes_and_def_ids, facts, {
    let mut path = token(TokenKind::Ident, "hash_into", vec![]);
    path.pre_resolved = Some(DefId {
        package: 42,
        item: 7,
    });
    let tokens = vec![
        token(TokenKind::Open(Delimiter::Brace), "{", vec![1]),
        token(TokenKind::Ident, "h", vec![1, 5]),
        path,
        token(TokenKind::StringLiteral, "\"s\"", vec![]),
        token(TokenKind::Close(Delimiter::Brace), "}", vec![1]),
    ];
    let (host, step) = host();
    let fx = Fixture::new();
    let inv = Invocation::new(StepKind::DeriveMacro, "echo").with_tokens(tokens.clone());
    let r = host.run(step, &fx.config(), &inv).unwrap();
    let out = r.result.unwrap();
    facts.push(out.tokens);
    facts.push(tokens);
    facts.bytes(out.diagnostics[0].message.as_bytes());
    facts.push(out.diagnostics[0].severity);
});

observe!(unbalanced_input_tokens_rejected_before_execution, facts, {
    let (host, step) = host();
    let fx = Fixture::new();
    let inv = Invocation::new(StepKind::ProcMacro, "echo").with_tokens(vec![token(
        TokenKind::Open(Delimiter::Paren),
        "(",
        vec![],
    )]);
    facts.push(host.run(step, &fx.config(), &inv).err());
});

observe!(oversized_guest_output_is_rejected, facts, {
    let (host, step) = host();
    let fx = Fixture::new();
    let mut cfg = fx.config();
    cfg.limits.transport.max_tokens = 1;
    let r = host.run(
        step,
        &cfg,
        &Invocation::new(StepKind::BuildScript, "list-dir").with_args(["/in/proto"]),
    );
    facts.flag(cfg!(unix));
    if cfg!(unix) {
        facts.push(r.err());
    }
});

observe!(payload_protocol_version_is_checked_by_guest, facts, {
    let (host, step) = host();
    let fx = Fixture::new();
    let mut inv = Invocation::new(StepKind::ProcMacro, "echo");
    inv.protocol_version = 99;
    let r = host.run(step, &fx.config(), &inv).unwrap();
    guest_error(&mut facts, &r);
});

// ---- hostile packed results -----------------------------------------------

fn output_violation(entry: &str, cfg: Option<StepConfig>) -> Option<SandboxError> {
    let fx = Fixture::new();
    let cfg = cfg.unwrap_or_else(|| fx.config());
    fx.run_with(&cfg, entry, &[]).err()
}

observe!(aliased_text_slices_cannot_amplify_host_allocation, facts, {
    // 100k tokens x 1 MiB each would be ~100 GiB if copied before checking.
    let result = output_violation("alias-bomb", None);
    facts.push(&result);
    if let Some(SandboxError::Transport {
        violation: TransportViolation::TooMuchText { limit, .. },
        ..
    }) = result
    {
        facts.count(limit);
        facts.count(TransportLimits::default().max_text_bytes);
    }
    facts.push(output_violation("alias-bomb-diagnostics", None));
    let fx = Fixture::new();
    let mut cfg = fx.config();
    cfg.limits.transport.max_diagnostics = usize::MAX;
    facts.push(output_violation("alias-bomb-diagnostics", Some(cfg)));
});

observe!(aliased_scope_slices_are_bounded, facts, {
    facts.push(output_violation("scope-bomb", None));
    let fx = Fixture::new();
    let mut cfg = fx.config();
    cfg.limits.transport.max_scopes_per_token = 1 << 16;
    facts.push(output_violation("scope-bomb", Some(cfg)));
});

observe!(malformed_packed_results_are_rejected, facts, {
    facts.push(output_violation("bad-slice", None));
    facts.push(output_violation("bad-utf8", None));
    facts.push(output_violation("error-with-tokens", None));
});

// ---- filesystem metadata determinism ---------------------------------------

fn metadata_run(fx: &Fixture, cfg: &StepConfig) -> Vec<String> {
    ok_strings(&fx.run_with(cfg, "fs-metadata", &[]).unwrap())
}

observe!(filesystem_metadata_is_normalized, facts, {
    use std::time::{Duration, SystemTime};
    // Two layouts with the same contents but different host timestamps and
    // creation order.
    let a = Fixture::new();
    let b = Fixture::new();
    for name in ["c.txt", "a.txt", "b.txt"] {
        std::fs::write(a.path("proto").join(name), name).unwrap();
    }
    for name in ["b.txt", "c.txt", "a.txt"] {
        std::fs::write(b.path("proto").join(name), name).unwrap();
    }
    let old = SystemTime::UNIX_EPOCH + Duration::from_secs(1_000_000_000);
    std::fs::File::options()
        .write(true)
        .open(b.path("proto/schema.txt"))
        .unwrap()
        .set_modified(old)
        .unwrap();
    std::thread::sleep(Duration::from_millis(20));

    let ra = metadata_run(&a, &a.config());
    let rb = metadata_run(&b, &b.config());
    facts.push(&ra);
    facts.push(rb);
    let schema = &ra[0];
    facts.bytes(schema.as_bytes());
    facts.bytes(ra[1].as_bytes());
    // Identities are renumbered, stable within a run, and distinct per object.
    let hash = |key: &str| {
        ra.iter()
            .find_map(|l| l.strip_prefix(key))
            .unwrap()
            .to_string()
    };
    facts.bytes(hash("hash:schema=").as_bytes());
    facts.bytes(hash("hash:schema-again=").as_bytes());
    facts.bytes(hash("hash:probe=").as_bytes());

    facts.flag(cfg!(unix));
    facts.bytes(ra.last().unwrap().as_bytes());

    // The normalized timestamp follows the configured wall clock.
    let c = Fixture::new();
    let mut cfg = c.config();
    cfg.determinism.wall_clock_ns = 5_000_000_007;
    let rc = metadata_run(&c, &cfg);
    facts.bytes(rc[0].as_bytes());
});
