use serde::Deserialize;
use vesper_codegen_verified::stage1::*;

const PARENT: &[u8] = include_bytes!("../../../../bootstrap/stage0_seed.lock");
const TARGET: &str = "x86_64-unknown-linux-gnu";
const RESULT: i64 = 42;

/// Sparse JSON objects select the evidence for each API call. A missing
/// field takes its value from the shared one-program specimen.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Sample {
    name: Option<String>,
    source: Option<String>,
    target: Option<String>,
    seed: Option<String>,
    frontend: Option<String>,
    parent: Option<String>,
    parent_suffix: Option<String>,
    result: Option<i64>,
    cranelift: Option<String>,
    cranelift_result: Option<i64>,
    verified: Option<String>,
    verified_result: Option<i64>,
    refusal: Option<String>,
    count: Option<usize>,
}

impl Sample {
    fn with_evidence<R>(&self, f: impl FnOnce(&str, &Stage1Evidence<'_>) -> R) -> R {
        let result = self.result.unwrap_or(RESULT);
        let mut parent = self
            .parent
            .as_deref()
            .map_or(PARENT, str::as_bytes)
            .to_vec();
        if let Some(extra) = &self.parent_suffix {
            parent.extend_from_slice(extra.as_bytes());
        }
        let programs: Vec<_> = (0..self.count.unwrap_or(1))
            .map(|_| ProgramEvidence {
                name: self.name.as_deref().unwrap_or("fib"),
                kind: ResultKind::CstDigest,
                source: self
                    .source
                    .as_deref()
                    .unwrap_or("fn main() -> i64 { 1 }")
                    .as_bytes(),
                seed_result: result,
                cranelift: FrontendOutput {
                    artifact: self.cranelift.as_deref().unwrap_or("cranelift").as_bytes(),
                    result: self.cranelift_result.unwrap_or(result),
                },
                verified: match &self.refusal {
                    Some(reason) => Err(reason.as_str()),
                    None => Ok(FrontendOutput {
                        artifact: self.verified.as_deref().unwrap_or("verified").as_bytes(),
                        result: self.verified_result.unwrap_or(result),
                    }),
                },
            })
            .collect();
        f(
            self.target.as_deref().unwrap_or(TARGET),
            &Stage1Evidence {
                parent_lock: &parent,
                seed_binary: self.seed.as_deref().unwrap_or("seed").as_bytes(),
                frontend_sources: &[(
                    "src/parser.ves",
                    self.frontend.as_deref().unwrap_or("frontend").as_bytes(),
                )],
                programs: &programs,
            },
        )
    }
    fn record(&self) -> Result<Stage1Lock, Stage1Error> {
        self.with_evidence(Stage1Lock::record)
    }
}

fn show(lock: &Stage1Lock, bytes: &[u8]) -> Result<(), Stage1Error> {
    let text = lock.to_toml()?;
    let parsed = Stage1Lock::parse(text.as_bytes())?;
    let cst = lock
        .programs
        .iter()
        .filter(|p| p.kind == ResultKind::CstDigest)
        .count();
    let built = lock
        .programs
        .iter()
        .filter(|p| matches!(p.verified, VerifiedRecord::Built { .. }))
        .count();
    let probe = lock
        .programs
        .iter()
        .find(|p| p.kind == ResultKind::LexerByteClasses)
        .map(|p| p.result);
    println!(
        "roundtrip {} {} parent {} programs {} cst {} built {} probe {probe:?}",
        &parsed == lock,
        text.as_bytes() == bytes,
        lock.parent_seed_lock == digest(PARENT),
        lock.programs.len(),
        cst,
        built
    );
    println!("cross {:?}", lock.require_cross_backend());
    Ok(())
}

fn read(op: &str, bytes: &[u8]) -> Result<(), Stage1Error> {
    if op == "parse" {
        return show(&Stage1Lock::parse(bytes)?, bytes);
    }
    let samples: Vec<Sample> = serde_json::from_slice(bytes).unwrap();
    let lock = samples[0].record()?;
    match op {
        "toml" => print!("{}", lock.to_toml()?),
        "record" => {
            samples[0].with_evidence(|_, e| lock.verify(e))?;
            show(&lock, lock.to_toml()?.as_bytes())?;
        }
        "verify" => println!("{:?}", samples[1].with_evidence(|_, e| lock.verify(e))),
        "compare" => {
            let r = lock.compare_outcome(&samples[1].record()?)?;
            println!(
                "current {} improved {:?} stale {:?}",
                r.is_current(),
                r.improved,
                r.stale
            );
        }
        _ => panic!("unknown stage operation {op}"),
    }
    Ok(())
}

pub(super) fn measure(op: &str, bytes: &[u8]) {
    match read(op, bytes) {
        Ok(()) => (),
        Err(Stage1Error::Syntax(_)) => println!("Syntax"),
        Err(Stage1Error::ParentInvalid(_)) => println!("ParentInvalid"),
        Err(e) => println!("{e:?}"),
    }
}
