const BINARY: &str = "VESPER_FORGE_RUNNER_HOST";
const SUITE: &str = "forge-runner-host";

#[path = "../../../../tests/integration/host/verdict.rs"]
mod shared;
pub use shared::Trace;
pub(crate) use shared::observe;

pub fn overwrite(path: &std::path::Path, bytes: &[u8]) {
    let mut perm = std::fs::metadata(path).unwrap().permissions();
    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        const OWNER_WRITE: u32 = 0o200;
        perm.set_mode(perm.mode() | OWNER_WRITE);
    }
    #[cfg(not(unix))]
    perm.set_readonly(false);
    std::fs::set_permissions(path, perm).unwrap();
    std::fs::write(path, bytes).unwrap();
}
