pub mod verdict;
use sha2::{Digest, Sha256};
use std::sync::OnceLock;
use verdict::observe;
use vesper_loom_sandbox::{
    SandboxHost, StepComponent, StepConfig, quote_host::Error, quote_transport as q,
    transport::TokenKind as K,
};
const BYTES: &[u8] = include_bytes!("../../fixtures/quotation/bin/quotation.component.wasm");
fn text(trace: &mut verdict::Trace, item: &q::Item) {
    trace.push(item);
    if let q::Item::Generated(t) = item {
        trace.bytes(t.text.as_bytes());
    }
}
fn runtime() -> &'static (SandboxHost, StepComponent) {
    static HOST: OnceLock<(SandboxHost, StepComponent)> = OnceLock::new();
    HOST.get_or_init(|| {
        let host = SandboxHost::new().unwrap();
        let component = host.compile(BYTES).unwrap();
        (host, component)
    })
}
fn inv(entry: &str) -> q::Invocation {
    q::Invocation {
        protocol_version: 1,
        kind: q::MacroKind::ProcMacro,
        entry: entry.into(),
        args: vec![],
        slots: vec![q::InputSlot {
            category: q::Category::Expr,
            tokens: vec![q::InputToken {
                kind: K::Ident,
                text: "x".into(),
                reported_span: None,
            }],
        }],
    }
}
fn run(entry: &str) -> Result<vesper_loom_sandbox::quote_host::QuotationReport, Error> {
    let dir = tempfile::tempdir().unwrap();
    let cfg = StepConfig::new(dir.path());
    let (h, c) = runtime();
    h.run_quotation(c, &cfg, &inv(entry), q::Limits::default())
}
observe!(
    committed_fixture_checksum_and_actual_structured_run,
    facts,
    {
        let expected = include_str!("../../fixtures/quotation/bin/SHA256SUMS")
            .split_whitespace()
            .next()
            .unwrap();
        let actual = format!("{:x}", Sha256::digest(BYTES));
        facts.bytes(actual.as_bytes());
        facts.bytes(expected.as_bytes());
        facts.count(BYTES.len());
        let report = run("identity").unwrap();
        facts.count(report.fuel_consumed);
        facts.count(report.peak_memory_bytes);
        facts.count(report.outputs.len());
        let out = report.result.unwrap();
        facts.push(out.items);
        facts.bytes(out.diagnostics[0].message.as_bytes());
        facts.push(&run("duplicate").unwrap().result.unwrap().items[1]);
    }
);
observe!(
    actual_hostile_wire_returns_fail_before_typed_approval,
    facts,
    {
        for entry in [
            "forged-slot",
            "bad-kind",
            "bad-utf8",
            "bad-slice",
            "alias-bomb",
            "slot-bomb",
            "failure-items",
        ] {
            facts.push(run(entry).err());
        }
        facts.flag(run("fail").unwrap().result.is_err());
        let out = run("claim").unwrap().result.unwrap();
        facts.push(&out.items[0]);
        if let q::Item::Generated(token) = &out.items[0] {
            facts.push(token.claimed_def.map(|id| id.package));
        }
    }
);
observe!(actual_sandbox_controls_and_determinism_are_shared, facts, {
    let a = run("random").unwrap().result.unwrap();
    let b = run("random").unwrap().result.unwrap();
    facts.push(a);
    facts.push(b);
    let clock = run("clock").unwrap().result.unwrap();
    text(&mut facts, &clock.items[0]);
    let denied = run("authority-denied").unwrap().result.unwrap();
    text(&mut facts, &denied.items[0]);
    let report = run("write-out").unwrap();
    facts.count(report.outputs.len());
    let dir = tempfile::tempdir().unwrap();
    let mut cfg = StepConfig::new(dir.path());
    let (h, c) = runtime();
    cfg.limits.fuel = 100_000;
    facts.push(
        h.run_quotation(c, &cfg, &inv("spin"), q::Limits::default())
            .err(),
    );
    cfg.limits.fuel = 100_000_000;
    cfg.limits.max_memory_bytes = 64 << 20;
    facts.push(
        h.run_quotation(c, &cfg, &inv("memory"), q::Limits::default())
            .err(),
    );
    cfg.limits.max_stdio_bytes = 1024;
    facts.flag(
        h.run_quotation(c, &cfg, &inv("stdio"), q::Limits::default())
            .is_err(),
    );
});
observe!(legacy_component_cannot_link_as_quotation, facts, {
    let dir = tempfile::tempdir().unwrap();
    let (h, _) = runtime();
    let old = h
        .compile(include_bytes!("../../fixtures/bin/step.component.wasm"))
        .unwrap();
    facts.push(
        h.run_quotation(
            &old,
            &StepConfig::new(dir.path()),
            &inv("identity"),
            q::Limits::default(),
        )
        .err(),
    );
});
