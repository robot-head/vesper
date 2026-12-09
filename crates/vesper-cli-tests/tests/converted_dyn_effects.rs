//! Cases converted from tests/dyn_effects.rs that the Vesper test suite (tests/vesper) cannot hold.
//! Programs and expectations are the Rust test's; they run through the `vesper` binary.

mod support;
use std::{
    fs,
    path::PathBuf,
    sync::atomic::{AtomicU64, Ordering},
};

static NEXT: AtomicU64 = AtomicU64::new(0);

/// A scratch directory holding one program.
struct Temp(PathBuf);

impl Temp {
    fn new(source: &str) -> Self {
        let dir = std::env::temp_dir().join(format!(
            "vesper-dyn-effects-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&dir).unwrap();
        fs::write(dir.join("main.ves"), source).unwrap();
        Self(dir)
    }

    fn source(&self) -> PathBuf {
        self.0.join("main.ves")
    }
}

impl Drop for Temp {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// `vesper check` reports `code` for `source`, with `needle` in its message and
/// `help` in its help text; returns the diagnostics with that code.
fn rejects(source: &str, code: &str, needle: &str, help: &str) -> Vec<serde_json::Value> {
    let temp = Temp::new(source);
    let out = support::vesper()
        .arg("check")
        .arg(temp.source())
        .arg("--json")
        .output()
        .unwrap();
    assert!(!out.status.success(), "the checker accepted:\n{source}");
    let diagnostics: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap_or_else(|e| {
        panic!(
            "invalid json ({e}): {}{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        )
    });
    let found: Vec<serde_json::Value> = diagnostics
        .as_array()
        .into_iter()
        .flatten()
        .filter(|d| d["code"] == code)
        .cloned()
        .collect();
    assert!(
        found.iter().any(|d| {
            d["message"].as_str().is_some_and(|m| m.contains(needle))
                && (help.is_empty() || d["help"].as_str().is_some_and(|h| h.contains(help)))
        }),
        "expected {code} ({needle}) for:\n{source}\ngot {diagnostics}"
    );
    found
}

/// From `slot_effects_reach_the_callers_row`.
#[test]
fn dyn_slot_effect_reaches_caller() {
    rejects(
        r#"linear effect Net { fn emit(v: i64) -> i64; }
struct Echo { k: i64 }
struct Count { n: i64 }
trait Transport {
    fn send(inout self, v: i64) -> i64 eff [Net];
    fn peek(in self) -> i64;
}
impl Transport for Echo {
    fn send(inout self, v: i64) -> i64 eff [Net] { Net::emit(wrapping_add(v, self.k)) }
    fn peek(in self) -> i64 { self.k }
}
impl Transport for Count {
    fn send(inout self, v: i64) -> i64 eff [Net] {
        self.n = wrapping_add(self.n, 1);
        wrapping_add(Net::emit(v), wrapping_mul(self.n, 1000))
    }
    fn peek(in self) -> i64 { self.n }
}
fn send_twice(inout t: dyn Transport, v: i64) -> i64 eff [Net] {
    wrapping_add(t.send(v), t.send(v))
}
fn look(in t: dyn Transport) -> i64 { t.peek() }
fn quiet(inout t: dyn Transport) -> i64 { t.send(1) }
"#,
        "E0401",
        "",
        "",
    );
}

/// From `slot_effects_reach_the_callers_row`.
#[test]
fn box_dyn_slot_effect_reaches_caller() {
    rejects(
        r#"linear effect Net { fn emit(v: i64) -> i64; }
struct Echo { k: i64 }
struct Count { n: i64 }
trait Transport {
    fn send(inout self, v: i64) -> i64 eff [Net];
    fn peek(in self) -> i64;
}
impl Transport for Echo {
    fn send(inout self, v: i64) -> i64 eff [Net] { Net::emit(wrapping_add(v, self.k)) }
    fn peek(in self) -> i64 { self.k }
}
impl Transport for Count {
    fn send(inout self, v: i64) -> i64 eff [Net] {
        self.n = wrapping_add(self.n, 1);
        wrapping_add(Net::emit(v), wrapping_mul(self.n, 1000))
    }
    fn peek(in self) -> i64 { self.n }
}
fn send_twice(inout t: dyn Transport, v: i64) -> i64 eff [Net] {
    wrapping_add(t.send(v), t.send(v))
}
fn look(in t: dyn Transport) -> i64 { t.peek() }
fn quiet(inout t: Box[dyn Transport]) -> i64 { t.send(1) }
"#,
        "E0401",
        "",
        "",
    );
}

/// From `slot_effects_reach_the_callers_row`.
#[test]
fn open_row_is_not_object_safe() {
    rejects(
        r#"trait Open { fn go[r: eff](in self) -> i64 eff [r]; }
struct S { }
impl Open for S { fn go[r: eff](in self) -> i64 eff [r] { 1 } }
fn call(in o: dyn Open) -> i64 { o.go() }
"#,
        "E0630",
        "",
        "",
    );
}
