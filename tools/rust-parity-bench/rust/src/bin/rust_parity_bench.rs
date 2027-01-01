//! Standalone Release Rust benchmark binary matching `vesper-parity-bench`'s exact CLI:
//!   rust-parity-bench list
//!   rust-parity-bench <workload> <iterations> <seed>
//! Prints `<elapsed_ns> <checksum_u64>`.

use std::env;
use std::process::ExitCode;
use std::time::Instant;

use vesper_rust_parity::{WORKLOADS, find_workload, run_workload_iterations};

const EXIT_USAGE: u8 = 2;
const EXIT_UNKNOWN_WORKLOAD: u8 = 3;
const MIN_LIST_ARGC: usize = 2;
const RUN_ARGC: usize = 4;

fn main() -> ExitCode {
    let args: Vec<String> = env::args().collect();
    if args.len() < MIN_LIST_ARGC {
        eprintln!("usage: rust-parity-bench <list | workload iterations seed>");
        return ExitCode::from(EXIT_USAGE);
    }
    if args[1] == "list" {
        for spec in WORKLOADS {
            println!("{}", spec.id);
        }
        return ExitCode::SUCCESS;
    }
    if args.len() != RUN_ARGC {
        eprintln!("usage: rust-parity-bench <list | workload iterations seed>");
        return ExitCode::from(EXIT_USAGE);
    }
    let Some(spec) = find_workload(&args[1]) else {
        eprintln!("unknown workload: {}", args[1]);
        return ExitCode::from(EXIT_UNKNOWN_WORKLOAD);
    };
    let Ok(iterations) = args[2].parse::<u64>() else {
        eprintln!("invalid iterations: {}", args[2]);
        return ExitCode::from(EXIT_USAGE);
    };
    let Ok(seed) = args[3].parse::<u64>() else {
        eprintln!("invalid seed: {}", args[3]);
        return ExitCode::from(EXIT_USAGE);
    };
    if iterations == 0 {
        eprintln!("iterations must be >= 1");
        return ExitCode::from(EXIT_USAGE);
    }

    let start = Instant::now();
    let checksum = run_workload_iterations(spec, iterations, seed);
    let elapsed_ns = start.elapsed().as_nanos() as u64;
    println!("{elapsed_ns} {checksum}");
    ExitCode::SUCCESS
}
