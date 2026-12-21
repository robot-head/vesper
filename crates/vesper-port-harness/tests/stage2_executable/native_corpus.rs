//! The standalone backend and the native SH7 CLI must support the same
//! required sources on the same five hosted object targets.
use super::{
    EMIT_OBJECT, LINK_MATH, LINKER, OUTPUT_FLAG, TRIPLE, checked, cross_runner, fixtures,
    foreign_object, observation, run,
};
use std::collections::BTreeSet;
use std::path::Path;
use std::process::Command;

const REQUIRED: &str = include_str!("../../../../tests/gate/native-object/data/corpus.list");

const REALTIME_CASES: &[&str] = &["hosted_effect_fmod", "hosted_closure_fmod"];
const FLOAT_RESULT: &str = " -> f64";
const REALTIME_RESULT: &str = " -> f64 eff [Realtime]";
const WRAP_ENTRY: &str = "-Wl,--wrap=main";
const ENTRY_DRIVER: &str = "../../tests/fixtures/stage2_executable/entry.c";
const EFFECT_CLAUSE: &str = "eff";
const ERASED_ALLOC: &str = "Alloc";
// Historical Rust objects can call the handler runtime. This archive must
// match the reference compiler and target and must never supply candidate symbols.
const REFERENCE_FIBER_ABI: &str = "VESPER_REFERENCE_FIBER_ABI";
const ARM_REFERENCE_FIBER_ABI: &str = "VESPER_AARCH64_REFERENCE_FIBER_ABI";

fn emit_command(compiler: &Path, target: &str, source: &Path, output: &Path) -> Command {
    let mut command = Command::new(compiler);
    command
        .args(["emit", "--emit", EMIT_OBJECT, "--target", target])
        .arg(source)
        .arg("-o")
        .arg(output);
    command
}

fn emit(compiler: &Path, target: &str, source: &Path, output: &Path) -> Result<(), String> {
    checked(&mut emit_command(compiler, target, source, output))?;
    let bytes = std::fs::read(output).map_err(|e| format!("{target}: no readable object: {e}"))?;
    foreign_object::require_function(target, &bytes, "main")
}

// Check the publication boundary on the hosted entry path. Its conservative
// refusal currently lacks the module emitter's precise verifier diagnostic.
// The oracle must identify the actual forbidden call. A front-end failure,
// crash or object left on disk is never a successful rejection.
fn check_realtime(
    compiler: &Path,
    reference: &Path,
    scratch: &Path,
    arm: Option<&cross_runner::Tools>,
) -> usize {
    let mut pairs = 0;
    for name in REALTIME_CASES {
        let control = fixtures().join(format!("{name}.ves"));
        let source = std::fs::read_to_string(&control).unwrap();
        let realtime = scratch.join(format!("{name}-realtime.ves"));
        std::fs::write(&realtime, source.replace(FLOAT_RESULT, REALTIME_RESULT)).unwrap();
        for target in foreign_object::HOSTED_TARGETS {
            let output = scratch.join(format!("{name}-{target}.o"));
            let oracle = scratch.join(format!("{name}-{target}-rust.o"));
            for (tool, object) in [(reference, &oracle), (compiler, &output)] {
                emit(tool, target, &control, object).unwrap();
                let bytes = std::fs::read(object).unwrap();
                let interface = foreign_object::inspect(&bytes, target).unwrap();
                let rejected = object.with_extension("rejected.o");
                let result = run(&mut emit_command(tool, target, &realtime, &rejected)).unwrap();
                observation::verdict(
                    "corpus_realtime",
                    &serde_json::to_vec(&serde_json::json!({
                        "candidate":tool == compiler,
                        "imports":interface.imports,
                        "artifact":rejected.try_exists().unwrap(),
                        "status":result.status.code(),
                        "stdout_bytes":result.stdout.len(),
                        "stderr":String::from_utf8_lossy(&result.stderr),
                    }))
                    .unwrap(),
                );
            }
            if target == TRIPLE {
                compare_programs(&control, &output, &oracle, None).unwrap();
            } else if target == foreign_object::ARM_LINUX && arm.is_some() {
                compare_programs(&control, &output, &oracle, arm).unwrap();
            }
            pairs += 1;
        }
    }
    eprintln!("SH7 hosted Realtime: {pairs} controls and {pairs} rejections");
    pairs + pairs
}

// The corpus is made of parameterless functions. Its entries are callable
// objects, including aggregate results returned through a hidden pointer.
// Fail closed on a new signature until it has a matching caller.
fn caller(source: &Path) -> Result<String, String> {
    let text = std::fs::read_to_string(source).map_err(|e| e.to_string())?;
    let raw = text
        .split_once("fn main()")
        .and_then(|(_, rest)| rest.split_once('{'))
        .ok_or("expected a parameterless main")?
        .0;
    // A bare heap permission contributes no ABI parameter. Check the keyword
    // boundary before removing whitespace: u64eff[Alloc] is a type name.
    let result = match raw.rsplit_once(EFFECT_CLAUSE) {
        Some((ty, row))
            if ty.ends_with(char::is_whitespace)
                && row
                    .trim()
                    .strip_prefix('[')
                    .and_then(|list| list.strip_suffix(']'))
                    .is_some_and(|permission| permission.trim() == ERASED_ALLOC) =>
        {
            ty
        }
        _ => raw,
    };
    let mut signature = result.split_whitespace().collect::<String>();
    // The formatter leaves a trailing comma in a multiline result tuple.
    // Preserve singleton tuples and keep the caller whitelist exhaustive.
    if let Some(prefix) = signature.strip_suffix(",)")
        && prefix.contains(',')
    {
        signature = format!("{prefix})");
    }
    let kind = match signature.as_str() {
        "" => "UNIT",
        "->i64" | "->u64" => "WORD",
        "->bool" => "BOOL",
        "->f64" => "FLOAT",
        "->String" => "STRING",
        "->Empty" => "RESULT_WORDS=1",
        "->(i64,i64)" => "RESULT_WORDS=2",
        "->(u32,u64,i64)" => "RESULT_WORDS=3",
        "->(i64,i64,i64,u64)" | "->(i64,i64,i64,bool)" => "RESULT_WORDS=4",
        "->(u8,u8,u64,u64,i64,i64,i64)" => "RESULT_WORDS=7",
        "->(Option[Option[i64]],Option[Option[u8]],i64,i64,i64)"
        | "->(bool,bool,bool,bool,bool,bool,(bool,bool,bool))"
        | "->(i64,bool,u8,Pair[u32],i64,bool,(i64,i64))" => "RESULT_WORDS=9",
        "->(f64,f64,f64,f64,f64,f64,(bool,bool,bool,bool,bool,bool),(bool,bool,bool,bool,bool,bool),bool,f64)"
        | "->((u8,u8),(u16,u16),(u32,u32),(u64,u64),(usize,usize),(i8,i8),(i16,i16),(i32,i32),(i64,i64),(isize,isize))" => {
            "RESULT_WORDS=20"
        }
        _ => return Err(format!("missing native caller for main{signature}")),
    };
    Ok(format!("-D{kind}"))
}

#[test]
fn tuple_caller_accepts_formatting_but_rejects_unknown_layouts() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("entry.ves");
    let mut pairs = Vec::new();
    let mut unknown = Vec::new();
    for result in [
        "(i64, i64)",
        "(\n    i64,\n    i64,\n)",
        "(i64, i64,) eff [Alloc]",
    ] {
        std::fs::write(&path, format!("fn main() -> {result} {{ (0, 0) }}")).unwrap();
        pairs.push(caller(&path).ok());
    }
    std::fs::write(&path, "fn main() -> u64 eff [Alloc] { 42 }").unwrap();
    let word = caller(&path).ok();
    for result in [
        "(i64,)",
        "(i64, f64,)",
        "(i64,) eff [Alloc]",
        "u64eff[Alloc]",
        "u64 eff [Realtime]",
        "u64 eff [heap: Alloc]",
        "u64 eff [Alloc, Fail[RuntimeError]]",
    ] {
        std::fs::write(&path, format!("fn main() -> {result} {{}}")).unwrap();
        unknown.push(caller(&path).is_ok());
    }
    observation::verdict(
        "corpus_callers",
        &serde_json::to_vec(&serde_json::json!({
            "pairs":pairs, "word":word, "unknown":unknown,
        }))
        .unwrap(),
    );
}

fn compare_programs(
    source: &Path,
    candidate: &Path,
    reference: &Path,
    cross: Option<&cross_runner::Tools>,
) -> Result<(), String> {
    let result = caller(source)?;
    let execute = |object: &Path| {
        let program = object.with_extension("exe");
        let mut linker = cross.map_or_else(|| Command::new(LINKER), cross_runner::Tools::linker);
        linker
            .arg(&result)
            .arg(Path::new(env!("CARGO_MANIFEST_DIR")).join(ENTRY_DRIVER))
            .arg(WRAP_ENTRY)
            .arg(object);
        let archive_env = if cross.is_some() {
            ARM_REFERENCE_FIBER_ABI
        } else {
            REFERENCE_FIBER_ABI
        };
        if object == reference
            && let Some(archive) = super::env_path(archive_env)
        {
            if !archive.is_file() {
                return Err(format!(
                    "{archive_env} is not a file: {}",
                    archive.display()
                ));
            }
            linker.arg(archive);
        }
        checked(linker.args([LINK_MATH, OUTPUT_FLAG]).arg(&program))?;
        match cross {
            Some(tools) => tools.run_program(&program),
            None => run(&mut Command::new(program)),
        }
    };
    let expected = execute(reference)?;
    let actual = execute(candidate)?;
    observation::answers(observation::CORPUS, &actual, &expected)
}

pub(super) fn check(compiler: &Path, reference: &Path) -> usize {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let scratch = tempfile::tempdir().expect("SH7 corpus output directory");
    let total = REQUIRED.lines().count();
    let unique = REQUIRED.lines().collect::<BTreeSet<_>>().len();
    let targets = foreign_object::HOSTED_TARGETS;
    let runners = cross_runner::configured().expect("valid corpus cross runners");
    let arm = runners.get(foreign_object::ARM_LINUX);
    let mut passed = [0; foreign_object::HOSTED_TARGETS.len()];
    let mut failures = Vec::new();
    let mut complete = 0;
    let mut linked = 0;
    let mut cross_linked = 0;
    for (index, fixture) in REQUIRED.lines().enumerate() {
        let source = root.join(fixture);
        assert!(source.is_file(), "missing native corpus source {fixture}");
        let before = failures.len();
        for (target, count) in targets.into_iter().zip(&mut passed) {
            // Every invocation gets a new path, even for fixtures with
            // identical basenames. A success without a write must fail.
            let output = scratch.path().join(format!("{index}-{target}.o"));
            let oracle = scratch.path().join(format!("{index}-{target}-rust.o"));
            let compare = || -> Result<(), String> {
                emit(reference, target, &source, &oracle)?;
                emit(compiler, target, &source, &output)?;
                if target == TRIPLE {
                    compare_programs(&source, &output, &oracle, None)?;
                } else if target == foreign_object::ARM_LINUX && arm.is_some() {
                    compare_programs(&source, &output, &oracle, arm)?;
                }
                Ok(())
            };
            match compare() {
                Ok(()) => {
                    *count += 1;
                    linked += usize::from(target == TRIPLE);
                    cross_linked +=
                        usize::from(target == foreign_object::ARM_LINUX && arm.is_some());
                }
                Err(error) => failures.push(format!("{fixture} on {target}: {error}")),
            }
        }
        if failures.len() == before {
            complete += 1;
        }
    }
    let checked: usize = passed.iter().sum();
    let expected = total * targets.len();
    eprintln!("SH7 native CLI: {complete}/{total} on all targets, {checked}/{expected} objects");
    eprintln!("  linked and matched {linked}/{total} on {TRIPLE}");
    for (target, count) in targets.into_iter().zip(passed) {
        eprintln!("  {target}: {count}/{total}");
    }
    for failure in &failures {
        eprintln!("{failure}");
    }
    observation::verdict(
        "corpus_summary",
        &serde_json::to_vec(&serde_json::json!({
            "total":total, "unique":unique, "passed":passed, "complete":complete,
            "linked":linked, "cross": arm.is_some(), "arm": cross_linked,
        }))
        .unwrap(),
    );
    if arm.is_some() {
        eprintln!(
            "  linked and matched {cross_linked}/{total} on {}",
            foreign_object::ARM_LINUX
        );
    }
    checked + check_realtime(compiler, reference, scratch.path(), arm)
}
