//! `Option[NonZeroU64]` (#8153): packed into its payload's niche or not, a
//! program that builds, passes, stores and matches one gives the same answer
//! in the evaluator and as a native executable. The packed layout is behind a
//! gate in `@vesper/check-layout`; this test holds both layouts to one result.
mod support;
use std::{
    fs,
    path::PathBuf,
    process::Command,
    sync::atomic::{AtomicU64, Ordering},
};

static NEXT: AtomicU64 = AtomicU64::new(0);

struct Temp(PathBuf);
impl Temp {
    fn new() -> Self {
        let dir = std::env::temp_dir().join(format!(
            "vesper-nonzero-niche-test-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(dir.join("src")).unwrap();
        Self(dir)
    }
}
impl Drop for Temp {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

const MANIFEST: &str =
    "[package]\nname = \"@t/nonzero-niche\"\nversion = \"0.1.0\"\nedition = \"2026\"\n";

/// Builds a value, passes it through calls, keeps it in a struct field and a
/// loop-carried local, and matches it; the sum is 3330.
const PROGRAM: &str = r#"
copy struct NonZeroU64 { value: u64 }
copy struct Slot { id: u64, cur: Option[NonZeroU64] }

fn make(x: u64) -> Option[NonZeroU64] {
    if x == 0 { return None; }
    Some(NonZeroU64 { value: x })
}

fn val(o: Option[NonZeroU64]) -> u64 {
    match o {
        Some(n) => n.value,
        None => 1000,
    }
}

fn pass_through(o: Option[NonZeroU64]) -> Option[NonZeroU64] { o }

fn slot_val(s: Slot) -> u64 {
    match s.cur {
        Some(n) => s.id +% n.value,
        None => s.id,
    }
}

fn main() -> u64 {
    let mut total: u64 = 0;
    total = total +% val(make(5));
    total = total +% val(make(0));
    total = total +% val(pass_through(make(7)));
    total = total +% val(pass_through(make(0)));
    let s1 = Slot { id: 100, cur: make(3) };
    let s2 = Slot { id: 200, cur: None };
    total = total +% slot_val(s1) +% slot_val(s2);
    let mut cur: Option[NonZeroU64] = None;
    let mut i: u64 = 0;
    loop {
        if i >= 6 { break; }
        cur = make(i);
        total = total +% val(cur);
        i = i +% 1;
    }
    return total;
}
"#;

const SUM: u64 = 3330;

fn links() -> bool {
    cfg!(unix)
        && Command::new("cc")
            .arg("--version")
            .output()
            .is_ok_and(|o| o.status.success())
}

#[test]
fn an_option_of_a_nonzero_word_matches_in_the_evaluator_and_natively() {
    let temp = Temp::new();
    fs::write(temp.0.join("Loom.toml"), MANIFEST).unwrap();
    fs::write(temp.0.join("src/main.ves"), PROGRAM).unwrap();
    let ran = support::vesper().arg("run").arg(&temp.0).output().unwrap();
    assert!(
        ran.status.success(),
        "{}",
        String::from_utf8_lossy(&ran.stderr)
    );
    assert_eq!(String::from_utf8_lossy(&ran.stdout).trim(), SUM.to_string());
    if !links() {
        return;
    }
    let exe = temp.0.join("main");
    let built = support::vesper()
        .arg("build")
        .arg(&temp.0)
        .arg("-o")
        .arg(&exe)
        .output()
        .unwrap();
    assert!(
        built.status.success(),
        "{}{}",
        String::from_utf8_lossy(&built.stdout),
        String::from_utf8_lossy(&built.stderr)
    );
    // `main`'s word is the exit status, so only its low byte survives.
    let native = Command::new(&exe).status().unwrap();
    assert_eq!(native.code(), Some((SUM & 0xff) as i32));
}
