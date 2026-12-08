//! Hybrid deletion, slice E of #6558 (claim #6590): `@vesper/wasm-input`
//! (packages/vesper-wasm-input) builds the input of `@vesper/wasm-backend`
//! from the source alone, in place of the Rust encoding of the Rust checked
//! world and Place IR program (`wasm_input` of tests/common/wasm_words.rs).
//!
//! For every single-file corpus program with a `main`, under each of the four
//! option settings of tests/self_host_wasm_backend.rs, the Vesper backend fed
//! by the package must produce the module (core, WIT, function count and
//! handlers) it produces from the Rust input, or the same error, or the
//! package must decline the program (the checker or the lowering the Vesper
//! chain does not cover). `wasm_input_from_source_matches_rust_input` fails on
//! any difference and reports what the declined programs lack.
#[path = "common/check_harness.rs"]
mod check_harness;
#[path = "common/check_words.rs"]
mod check_words;
#[path = "common/ir_words.rs"]
mod ir_words;
#[path = "common/wasm_words.rs"]
mod wasm_words;

use check_harness::*;
use std::collections::BTreeMap;
use std::sync::OnceLock;
use vesper::wasm_backend::{EffectLowering, WasmOptions};
use wasm_words::*;

/// Checking and compiling the packages recurses deeply.
const COMPILER_STACK_BYTES: usize = 256 << 20;

/// The largest source taken.
const MAX_SOURCE_BYTES: usize = 1 << 20;

/// The entry every case builds from.
const ENTRY: &str = "main";

/// Words before the packed bytes of a written input: the status and the byte
/// count (`wasm_input_case`).
const ANSWER_HEADER_WORDS: usize = 2;

/// `wasm_input_case`'s status for an input it wrote.
const WRITTEN: u64 = 0;

/// Differences listed in the failure message.
const MAX_REPORTED_DIFFS: usize = 40;

/// Programs whose module differs from Rust's by a name symbol that the
/// backend writes as a constant (the owner of a handler's non-local exit is
/// the function name's symbol, and the checker interns names in another order
/// than Rust's encoder). The Rust-free path numbers these as the checker does.
const NAME_NUMBERING_DIFFS: &[&str] = &["tests/fixtures/loops/control.ves"];

fn input_package() -> &'static Package {
    static P: OnceLock<Package> = OnceLock::new();
    P.get_or_init(|| Package::load("packages/vesper-wasm-input"))
}

fn backend_package() -> &'static Package {
    static P: OnceLock<Package> = OnceLock::new();
    P.get_or_init(|| Package::load("packages/vesper-wasm-backend"))
}

/// The option settings of tests/self_host_wasm_backend.rs `configs`.
fn configs() -> [WasmOptions; 4] {
    let mk = |optimize, effects| WasmOptions {
        optimize,
        effects,
        ..WasmOptions::default()
    };
    [
        mk(true, EffectLowering::StackSwitching),
        mk(false, EffectLowering::StackSwitching),
        mk(true, EffectLowering::Portable),
        mk(false, EffectLowering::Portable),
    ]
}

/// The package's input bytes, or a decline: its status and the decline code
/// of the checker or the lowering that came with it.
fn vesper_input(source: &str, o: &WasmOptions) -> Result<Vec<u8>, (u64, u64)> {
    static E: OnceLock<Entry> = OnceLock::new();
    let entry = E.get_or_init(|| input_package().entry("wasm_input_case", true));
    let flag = |on: bool| if on { '1' } else { '0' };
    let case = format!(
        "{}{}\n{ENTRY}\n{source}",
        flag(o.optimize),
        flag(o.effects == EffectLowering::StackSwitching)
    );
    let words = entry.words(case.as_bytes());
    if words[0] != WRITTEN {
        return Err((words[0], words.get(1).copied().unwrap_or_default()));
    }
    let len = words[1] as usize;
    let mut bytes: Vec<u8> = words[ANSWER_HEADER_WORDS..]
        .iter()
        .flat_map(|w| w.to_le_bytes())
        .collect();
    bytes.truncate(len);
    Ok(bytes)
}

/// `WASM_INPUT_DUMP=<dir>` writes both inputs of each compared program there
/// as `<n>.rust.bin`, `<n>.vesper.bin` and the Place IR dump of each as
/// `.txt`, for a diff.
fn dump(name: &str, k: usize, rust: &[u8], vesper: &[u8]) {
    let Some(dir) = std::env::var_os("WASM_INPUT_DUMP") else {
        return;
    };
    static E: OnceLock<Entry> = OnceLock::new();
    let entry =
        E.get_or_init(|| Package::load("packages/vesper-place-ir").entry("place_ir_dump", true));
    let stem = name.replace(['/', '.'], "_");
    let dir = std::path::Path::new(&dir);
    for (which, bytes) in [("rust", rust), ("vesper", vesper)] {
        let base = format!("{stem}.{k}.{which}");
        std::fs::write(dir.join(format!("{base}.bin")), bytes).unwrap();
        std::fs::write(dir.join(format!("{base}.txt")), entry.text(bytes)).unwrap();
    }
}

/// With `WASM_INPUT_DUMP`, the two cores of a program that differs, as
/// `<n>.rust.core.wasm` and `<n>.vesper.core.wasm`.
fn dump_cores(name: &str, k: usize, rust: &Outcome, vesper: &Outcome) {
    let Some(dir) = std::env::var_os("WASM_INPUT_DUMP") else {
        return;
    };
    let stem = name.replace(['/', '.'], "_");
    for (which, out) in [("rust", rust), ("vesper", vesper)] {
        if let Outcome::Module { core, .. } = out {
            let file = format!("{stem}.{k}.{which}.core.wasm");
            std::fs::write(std::path::Path::new(&dir).join(file), core).unwrap();
        }
    }
}

fn backend(input: &[u8]) -> Outcome {
    static E: OnceLock<Entry> = OnceLock::new();
    let entry = E.get_or_init(|| backend_package().entry("wasm_backend_compile", true));
    outcome(&entry.words(input))
}

/// A source that parses and checks cleanly: its world.
fn checked(source: &str) -> Option<vesper::check::World> {
    if source.len() > MAX_SOURCE_BYTES {
        return None;
    }
    let parsed = vesper::parser::parse(source);
    if !parsed.diagnostics.is_empty() {
        return None;
    }
    let checked = quietly(|| {
        std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            vesper::check::check(&parsed.module)
        }))
    })
    .ok()?;
    checked.diagnostics.is_empty().then_some(checked.world)
}

/// The corpus's single source files, in path order and sampled by
/// `CHECK_HARNESS_STRIDE`.
fn corpus_paths() -> Vec<std::path::PathBuf> {
    fn walk(dir: &std::path::Path, files: &mut Vec<std::path::PathBuf>) {
        let Ok(entries) = std::fs::read_dir(dir) else {
            return;
        };
        let mut entries: Vec<_> = entries.flatten().collect();
        entries.sort_by_key(|e| e.path());
        for e in entries {
            let p = e.path();
            let name = e.file_name().to_string_lossy().to_string();
            if p.is_dir() {
                let skipped = matches!(&*name, "target" | ".git" | "node_modules")
                    || name.starts_with("bazel-")
                    || p.join("Loom.toml").exists();
                if !skipped {
                    walk(&p, files);
                }
            } else if p.extension().is_some_and(|e| e == "ves") {
                files.push(p);
            }
        }
    }
    let mut files = vec![];
    for d in ["tests/fixtures", "examples", "packages", "crates"] {
        walk(&repo().join(d), &mut files);
    }
    let stride = std::env::var("CHECK_HARNESS_STRIDE")
        .ok()
        .and_then(|s| s.parse::<usize>().ok())
        .unwrap_or(1)
        .max(1);
    files.into_iter().step_by(stride).collect()
}

/// What the two backends made of one program under one setting.
fn compare(rust: &Outcome, vesper: &Outcome) -> Option<String> {
    match (rust, vesper) {
        (
            Outcome::Module {
                core: a,
                wit: aw,
                functions: af,
                handlers: ah,
            },
            Outcome::Module {
                core: b,
                wit: bw,
                functions: bf,
                handlers: bh,
            },
        ) => {
            if af != bf {
                Some(format!("{af} vs {bf} functions"))
            } else if a != b {
                Some(format!("core differs ({} vs {} bytes)", a.len(), b.len()))
            } else if aw != bw {
                Some("WIT differs".to_owned())
            } else if ah != bh {
                Some(format!("handlers {ah:?} vs {bh:?}"))
            } else {
                None
            }
        }
        (Outcome::Error(a, sa), Outcome::Error(b, sb)) if a == b && sa == sb => None,
        (Outcome::NotPorted(a), Outcome::NotPorted(b)) if a == b => None,
        (a, b) => Some(format!("rust input {a:?} vs vesper input {b:?}")),
    }
}

#[test]
fn wasm_input_from_source_matches_rust_input() {
    on_compiler_stack(differential);
}

fn on_compiler_stack(run: fn()) {
    std::thread::Builder::new()
        .stack_size(COMPILER_STACK_BYTES)
        .spawn(run)
        .unwrap()
        .join()
        .unwrap();
}

/// What the differential saw.
#[derive(Default)]
struct Tally {
    cases: usize,
    compared: usize,
    identical: usize,
    known_diffs: usize,
    declined: BTreeMap<(u64, u64), usize>,
    diffs: Vec<String>,
}

impl Tally {
    /// `source` under each setting: Rust's input against the package's.
    fn run(&mut self, name: &str, source: &str) {
        let Some(world) = checked(source) else {
            return;
        };
        if !world.functions.contains_key(ENTRY) {
            return;
        }
        self.cases += 1;
        for (k, o) in configs().iter().enumerate() {
            let Some(program) = backend_program(&world, o) else {
                continue;
            };
            let Some(rust_input) = wasm_input(&world, &program, ENTRY, o) else {
                continue;
            };
            let vesper_bytes = match vesper_input(source, o) {
                Ok(bytes) => bytes,
                Err(status) => {
                    *self.declined.entry(status).or_default() += 1;
                    continue;
                }
            };
            self.compared += 1;
            if k == 0 {
                dump(name, k, &rust_input, &vesper_bytes);
            }
            let (rust_out, vesper_out) = (backend(&rust_input), backend(&vesper_bytes));
            match compare(&rust_out, &vesper_out) {
                None => self.identical += 1,
                Some(why) if NAME_NUMBERING_DIFFS.iter().any(|p| name.ends_with(p)) => {
                    self.known_diffs += 1;
                    eprintln!("known difference {name} [{k}]: {why}");
                }
                Some(why) => {
                    dump_cores(name, k, &rust_out, &vesper_out);
                    self.diffs.push(format!("{name} [{k}]: {why}"));
                }
            }
        }
    }

    fn finish(&self) {
        eprintln!(
            "programs {}, compared {}, identical {}, known differences {}, declined by (status, code) {:?}",
            self.cases, self.compared, self.identical, self.known_diffs, self.declined
        );
        for d in self.diffs.iter().take(MAX_REPORTED_DIFFS) {
            eprintln!("DIFF {d}");
        }
        assert!(self.diffs.is_empty(), "{} differences", self.diffs.len());
    }
}

fn differential() {
    let _quiet = quiet_panics();
    let mut t = Tally::default();
    // `WASM_INPUT_ONLY=a,b`: only the paths that contain `a` or `b`.
    let only = std::env::var("WASM_INPUT_ONLY").unwrap_or_default();
    for path in corpus_paths() {
        let shown = path.to_string_lossy();
        if !only.split(',').any(|part| shown.contains(part)) {
            continue;
        }
        if let Ok(source) = std::fs::read_to_string(&path) {
            t.run(&path.display().to_string(), &source);
        }
    }
    t.finish();
}

/// Programs that reach each part of the section: arithmetic, data, a closure,
/// a handler with state and a generic call.
const PROGRAMS: &[(&str, &str)] = &[
    (
        "arith",
        "fn main() -> i64 { let a: i64 = 7; let b = wrapping_sub(wrapping_mul(a, 6), 2); b }",
    ),
    (
        "data",
        "enum Shape { Circle(i64), Rect { w: i64, h: i64 }, Dot } \
         fn area(s: Shape) -> i64 { match s { Shape::Circle(r) => wrapping_mul(3, wrapping_mul(r, r)), \
         Shape::Rect { w, h } => wrapping_mul(w, h), Shape::Dot => 0 } } \
         fn main() -> i64 { wrapping_add(area(Shape::Circle(2)), area(Shape::Rect { w: 3, h: 4 })) }",
    ),
    (
        "closure",
        "fn apply(f: fn(i64) -> i64, x: i64) -> i64 { f(x) } \
         fn main() -> i64 { let k: i64 = 5; apply(|x| wrapping_add(x, k), 3) }",
    ),
    (
        "generic",
        "fn first[T: mod copy](a: T, b: T) -> T { a } \
         fn main() -> i64 { first(1, 2) }",
    ),
    (
        "stateful_handler",
        "linear effect Counter { fn next() -> i64; } \
         fn tick(n: i64) -> i64 eff [c: Counter] { wrapping_add(c.next(), n) } \
         fn main() -> i64 { let bias: i64 = 3; \
         handle c: Counter state counter = 5 in { wrapping_add(tick(7), c.next()) } with { \
         return (value, counter) => wrapping_add(value, counter), \
         next(counter, resume) => resume(counter, wrapping_add(counter, bias)), } }",
    ),
];

#[test]
fn wasm_input_programs_match_rust_input() {
    on_compiler_stack(|| {
        let _quiet = quiet_panics();
        let mut t = Tally::default();
        for (name, source) in PROGRAMS {
            t.run(&format!("program {name}"), source);
        }
        t.finish();
    });
}
