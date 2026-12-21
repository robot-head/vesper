//! Preserve the SH7 selector and supply canonical host paths. Anvil
//! starts the two services, feeds the requests and checks complete replies.
pub mod support;

use std::path::Path;
use vesper_port_harness::COMPILER_ENV;

const CANDIDATE: &str = "VESPER_SH7_NATIVE";
const SOURCE: &str = "../../tests/fixtures/integration_b/fuzz.ves";

fn canonical(path: &Path) -> String {
    let path = path.canonicalize().unwrap();
    let path = path.to_str().unwrap();
    path.strip_prefix(r"\\?\").unwrap_or(path).to_owned()
}

#[test]
#[ignore = "requires the SH7 native executable and the independent Rust compiler"]
fn sh7_native_campaigns_match_rust() {
    let mut command = support::command();
    let work = tempfile::tempdir().unwrap();
    for key in [COMPILER_ENV, CANDIDATE] {
        let binary = std::env::var_os(key).expect(key);
        command.env(key, canonical(Path::new(&binary)));
    }
    command
        .env("VESPER_HARNESS_SOURCE", canonical(Path::new(SOURCE)))
        .env("VESPER_HARNESS_OUTPUT", canonical(work.path()));
    support::runner::check(command, "sh7_native_campaigns_match_rust", &[]);
}
