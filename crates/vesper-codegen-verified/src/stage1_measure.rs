//! Measure Stage 1 with a Rust-free `vesper` process (#6898): for the corpus
//! and the lexer byte-class probe, build the self-hosted frontend over each
//! program, run it, and write the evidence directory that
//! [`crate::stage1_record`] turns into `bootstrap/stage1.lock`.
//!
//! Nothing here links a compiler: every step is one `vesper` command line.
//! For each program `NAME` the text is the frontend sources, the program's
//! byte adapter (or the probe) and a `main` that returns the entry's result.
//! - `vesper run` gives `NAME.evaluated`, the full word;
//! - `vesper emit --emit object` gives `NAME.object`;
//! - `vesper build` (Cranelift) gives a native executable whose exit status
//!   carries one byte of the result: it must equal the evaluated word's low
//!   byte, and then `NAME.result` records the evaluated word;
//! - `vesper build --codegen verified` with `VESPER_VERIFIED_PROTOCOL=words`
//!   gives `NAME.verified`; running it prints the full word as eight
//!   little-endian bytes (`NAME.verified.result`). A refused build is
//!   `NAME.unavailable`.
use crate::stage1_record::{CORPUS_DIR, FRONTEND, PROBE_NAME, PROBE_SOURCE};
use std::path::Path;
use std::process::Command;

const SOURCE_EXTENSION: &str = "ves";
/// The Cranelift entries the frontend text exposes, by program kind.
const CST_ENTRY: &str = "parse_main";
const PROBE_ENTRY: &str = "byte_class_probe";
/// The effect row of the byte adapter's functions.
const EFFECTS: &str = "eff [Fail[RuntimeError], Fail[ArithOverflow]]";
/// The bounded byte adapter: leaves of this many bytes, internal nodes of
/// this many children.
const LEAF_BYTES: usize = 64;
const NODE_CHILDREN: usize = 8;
/// An exit status keeps one byte of a result.
const EXIT_STATUS_BYTES: u32 = 1;
const BYTE_MASK: i64 = 0xff;
/// A verified Words executable prints a result as this many bytes.
const WORD_BYTES: usize = 8;
/// The environment variable that makes the Stage 2 `build --codegen verified`
/// write the full result.
const PROTOCOL_VARIABLE: &str = "VESPER_VERIFIED_PROTOCOL";
const PROTOCOL_WORDS: &str = "words";

fn tree(group: &[(String, usize)]) -> String {
    if group.len() == 1 {
        return format!("{}(i)", group[0].0);
    }
    let mid = group.len() / 2;
    format!(
        "if i < {} {{ {} }} else {{ {} }}",
        group[mid].1,
        tree(&group[..mid]),
        tree(&group[mid..])
    )
}

/// The byte adapter of `bytes`: `source_len` and `source_byte` over a tree of
/// leaves, without touching the frontend sources.
pub fn source_module(bytes: &[u8]) -> String {
    let mut out = String::from("\n");
    let mut nodes = Vec::new();
    for (k, chunk) in bytes.chunks(LEAF_BYTES).enumerate() {
        let mut values: Vec<_> = chunk.iter().map(u8::to_string).collect();
        values.resize(LEAF_BYTES, "0".into());
        let name = format!("source_leaf_{k}");
        out.push_str(&format!(
            "fn {name}(i: i64) -> i64 {EFFECTS} {{ ({})[i - {}] }}\n",
            values.join(","),
            k * LEAF_BYTES
        ));
        nodes.push((name, k * LEAF_BYTES));
    }
    let mut level = 0;
    while nodes.len() > 1 {
        let mut next = Vec::new();
        for (i, group) in nodes.chunks(NODE_CHILDREN).enumerate() {
            let name = format!("source_node_{level}_{i}");
            out.push_str(&format!(
                "fn {name}(i: i64) -> i64 {EFFECTS} {{ {} }}\n",
                tree(group)
            ));
            next.push((name, group[0].1));
        }
        nodes = next;
        level += 1;
    }
    let top = nodes
        .first()
        .map_or_else(|| "-1".into(), |n| format!("{}(i)", n.0));
    let n = bytes.len();
    out.push_str(&format!(
        "fn source_len() -> i64 {{ {n} }}\n\
         fn source_byte(i: i64) -> i64 {{ if i < 0 || i >= {n} {{ -1 }} else {{ \
         handle Fail[ArithOverflow] in {{ handle Fail[RuntimeError] in {{ {top} }} with {{ \
         return v => v, raise(e, r) => -1, }} }} with {{ return v => v, raise(e, r) => -1, }} }} }}\n"
    ));
    out
}

fn read(path: &Path) -> Result<Vec<u8>, String> {
    std::fs::read(path).map_err(|e| format!("{}: {e}", path.display()))
}

fn text(bytes: Vec<u8>, what: &Path) -> Result<String, String> {
    String::from_utf8(bytes).map_err(|e| format!("{}: {e}", what.display()))
}

/// What one command printed, or why it failed (its status and stderr).
struct Ran {
    ok: bool,
    code: Option<i32>,
    stdout: Vec<u8>,
    stderr: String,
}

fn run(mut command: Command) -> Result<Ran, String> {
    let shown = format!("{command:?}");
    let out = command.output().map_err(|e| format!("{shown}: {e}"))?;
    Ok(Ran {
        ok: out.status.success(),
        code: out.status.code(),
        stdout: out.stdout,
        stderr: String::from_utf8_lossy(&out.stderr).trim().to_owned(),
    })
}

fn vesper(compiler: &Path, work: &Path) -> Command {
    let mut command = Command::new(compiler);
    command.current_dir(work);
    command
}

fn parse_word(stdout: &[u8], what: &str) -> Result<i64, String> {
    let text = String::from_utf8_lossy(stdout);
    text.trim()
        .parse()
        .map_err(|e| format!("{what}: `{}` is not an i64: {e}", text.trim()))
}

/// Every program the lock records: the corpus sources and the probe, with
/// their entry and the text that follows the frontend.
fn programs(root: &Path) -> Result<Vec<(String, &'static str, String)>, String> {
    let mut paths: Vec<_> = std::fs::read_dir(root.join(CORPUS_DIR))
        .map_err(|e| format!("{CORPUS_DIR}: {e}"))?
        .map(|e| e.map(|e| e.path()).map_err(|e| e.to_string()))
        .collect::<Result<_, _>>()?;
    paths.retain(|p| p.extension().is_some_and(|e| e == SOURCE_EXTENSION));
    paths.sort();
    let mut out = Vec::new();
    for path in paths {
        let name = path
            .file_stem()
            .and_then(|s| s.to_str())
            .ok_or("corpus name")?
            .to_owned();
        out.push((name, CST_ENTRY, source_module(&read(&path)?)));
    }
    let probe_path = root.join(PROBE_SOURCE);
    let probe = format!(
        "{}{}",
        source_module(&[]),
        text(read(&probe_path)?, &probe_path)?
    );
    out.push((PROBE_NAME.to_owned(), PROBE_ENTRY, probe));
    Ok(out)
}

/// Writes the evidence directory `work/evidence` for the programs under
/// `root`, building with `compiler` for `target` (a Linux host triple).
pub fn measure(root: &Path, work: &Path, target: &str, compiler: &Path) -> Result<(), String> {
    let evidence = work.join("evidence");
    std::fs::create_dir_all(&evidence).map_err(|e| e.to_string())?;
    let mut frontend = String::new();
    for path in &FRONTEND[1..] {
        if !frontend.is_empty() {
            frontend.push('\n');
        }
        frontend.push_str(&text(read(&root.join(path))?, Path::new(path))?);
    }
    for (name, entry, adapter) in programs(root)? {
        let file = |suffix: &str| evidence.join(format!("{name}.{suffix}"));
        let source = work.join(format!("{name}.{SOURCE_EXTENSION}"));
        std::fs::write(
            &source,
            format!("{frontend}{adapter}\nfn main() -> i64 {{ {entry}() }}\n"),
        )
        .map_err(|e| e.to_string())?;
        let shown = source.to_string_lossy().into_owned();

        let mut evaluate = vesper(compiler, work);
        evaluate.args(["run", &shown]);
        let ran = run(evaluate)?;
        if !ran.ok {
            return Err(format!("{name}: vesper run failed: {}", ran.stderr));
        }
        let evaluated = parse_word(&ran.stdout, &format!("{name}: vesper run"))?;
        std::fs::write(file("evaluated"), evaluated.to_string()).map_err(|e| e.to_string())?;

        let mut emit = vesper(compiler, work);
        emit.args(["emit", &shown, "--emit", "object", "--target", target, "-o"])
            .arg(file("object"));
        let ran = run(emit)?;
        if !ran.ok {
            return Err(format!("{name}: vesper emit failed: {}", ran.stderr));
        }

        let native = work.join(format!("{name}.native"));
        let mut build = vesper(compiler, work);
        build.args(["build", &shown, "-o"]).arg(&native);
        let ran = run(build)?;
        if !ran.ok {
            return Err(format!("{name}: vesper build failed: {}", ran.stderr));
        }
        let ran = run(Command::new(&native))?;
        let expected = i32::try_from(evaluated & BYTE_MASK).map_err(|e| e.to_string())?;
        if ran.code != Some(expected) {
            return Err(format!(
                "{name}: native exit status {:?}, the evaluator's low {EXIT_STATUS_BYTES} byte is {expected}",
                ran.code
            ));
        }
        std::fs::write(file("result"), evaluated.to_string()).map_err(|e| e.to_string())?;

        let verified = work.join(format!("{name}.verified"));
        let mut build = vesper(compiler, work);
        build
            .args([
                "build",
                &shown,
                "--codegen",
                "verified",
                "--target",
                target,
                "-o",
            ])
            .arg(&verified)
            .env(PROTOCOL_VARIABLE, PROTOCOL_WORDS);
        let ran = run(build)?;
        if !ran.ok {
            std::fs::write(file("unavailable"), &ran.stderr).map_err(|e| e.to_string())?;
            println!(
                "{name}: evaluated {evaluated}, verified unavailable: {}",
                ran.stderr
            );
            continue;
        }
        let ran = run(Command::new(&verified))?;
        if !ran.ok || ran.stdout.len() != WORD_BYTES {
            return Err(format!(
                "{name}: invalid verified output ({} bytes, status {:?})",
                ran.stdout.len(),
                ran.code
            ));
        }
        let mut word = [0; WORD_BYTES];
        word.copy_from_slice(&ran.stdout);
        let result = i64::from_le_bytes(word);
        std::fs::copy(&verified, file("verified")).map_err(|e| e.to_string())?;
        std::fs::write(file("verified.result"), result.to_string()).map_err(|e| e.to_string())?;
        println!("{name}: evaluated {evaluated}, verified {result}");
    }
    Ok(())
}
