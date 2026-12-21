//! Build one of the two live Linux programs in the test's scratch directory.
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

const COMPILER_ENV: &str = "VESPER_COMPILER";

fn package(name: &str) -> PathBuf {
    for base in [
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../.."),
        PathBuf::from("."),
    ] {
        let dir = base.join(name);
        if dir.is_dir() {
            return fs::canonicalize(dir).unwrap();
        }
    }
    panic!("no {name} beside the test")
}

pub fn executable(scratch: &Path, name: &str) -> PathBuf {
    let compiler = std::env::var_os(COMPILER_ENV)
        .filter(|path| !path.is_empty())
        .unwrap_or_else(|| "vesper".into());
    let exe = scratch.join(Path::new(name).file_name().unwrap());
    let status = Command::new(compiler)
        .arg("build")
        .arg(package(name))
        .arg("-o")
        .arg(&exe)
        .status()
        .expect("start Vesper compiler");
    assert!(status.success(), "build {name}: {status}");
    fs::canonicalize(exe).unwrap()
}
