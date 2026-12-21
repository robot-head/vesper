//! Executable bindings for the bootstrap auditor's library-only calls.
//! The Anvil consumer owns the fixtures and expected observations.
#![forbid(unsafe_code)]
mod gate;
mod seed;
mod stage;
mod trust;

use vesper_codegen_verified::{source_merkle, stage1_record, verify_rewrite_certificate_chain};

fn files(bytes: &[u8]) -> Vec<(&str, &[u8])> {
    std::str::from_utf8(bytes)
        .unwrap()
        .lines()
        .map(|line| {
            let (name, data) = line.split_once(' ').unwrap();
            (name, data.as_bytes())
        })
        .collect()
}

fn main() {
    let request = std::env::args().nth(1).expect("operation");
    let args: Vec<_> = request.split_ascii_whitespace().collect();
    let data = match std::fs::read("packet") {
        Ok(b) => b,
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => vec![],
        Err(e) => panic!("packet: {e}"),
    };
    match args.as_slice() {
        ["gate", quorum, signers, tee, edits @ ..] => gate::measure(
            quorum.parse().unwrap(),
            signers,
            tee.parse().unwrap(),
            edits,
        ),
        ["gate-lock"] => gate::parse(&data),
        ["rewrite"] => println!("{:?}", verify_rewrite_certificate_chain(&data)),
        ["merkle"] => println!("{:?}", source_merkle(&files(&data))),
        ["seed" | "objects" | "transcript"] => seed::measure(args[0], &data),
        ["stage", op] => stage::measure(op, &data),
        ["checksum"] => println!("{}", stage1_record::byte_class_checksum()),
        ["packages" | "object-ids" | "trust"] => trust::measure(args[0], &data),
        _ => panic!("unknown observation {request}"),
    }
}
