const BINARY: &str = "VESPER_CHORUS_HOST";
const SUITE: &str = "chorus-host";

#[path = "../../../../tests/integration/host/verdict.rs"]
mod shared;
pub use shared::Trace;
pub(crate) use shared::observe;

pub fn script(seed: u64, script: &str, expected: &str, output: &std::process::Output) {
    const TRIAL: &str = "chorus_script";
    let mut trial = Trace::default();
    trial.num(seed);
    trial.flag(output.status.success());
    trial.bytes(expected.as_bytes());
    trial.bytes(&output.stdout);
    trial.bytes(&output.stderr);
    trial.bytes(script.as_bytes());
    trial.verdict(TRIAL);
}
