//! Host observations for the Anvil CAS suite. The consumer runs one
//! request per scratch directory and checks raw output and metadata.

mod codec;
#[path = "../lower_table.rs"]
mod lower_table;
mod paths;
mod races;
mod records;
mod store;
mod transfer;

use std::io::{self, Write};

const LOWER: &str = include_str!("../../vesper/src/lower.ves");
const INVALID_SCALAR: u32 = u32::MAX;
const MULTIPLE_SCALARS: u32 = u32::MAX - 1;

fn lowercase(start: u32, end: u32) {
    let mut output = Vec::new();
    for point in start..end {
        let mapped = match char::from_u32(point) {
            None => INVALID_SCALAR,
            Some(c) => {
                let mut it = c.to_lowercase();
                let first = it.next().unwrap();
                if it.next().is_some() {
                    MULTIPLE_SCALARS
                } else {
                    first.into()
                }
            }
        };
        output.extend_from_slice(&mapped.to_le_bytes());
    }
    io::stdout().write_all(&output).unwrap();
}

fn main() {
    let request = std::env::args().nth(1).expect("missing request");
    let args: Vec<_> = request.split_ascii_whitespace().collect();
    match args.as_slice() {
        ["codec", section] => codec::observe(section),
        ["store", ops @ ..] => store::observe(ops),
        ["paths", ops @ ..] => paths::observe(ops),
        ["transfer", ops @ ..] => transfer::observe(ops),
        ["records", ops @ ..] => records::observe(ops),
        ["race", ops @ ..] => races::observe(ops),
        ["unix"] => println!("{}", cfg!(unix)),
        ["unicode"] => println!("{}", lower_table::same_unicode(LOWER)),
        ["committed"] => print!("{}", LOWER.replace("\r\n", "\n")),
        ["generated"] => print!("{}", lower_table::generate()),
        ["runs"] => {
            let mut out = io::stdout().lock();
            for (first, last, delta, step) in lower_table::runs() {
                for field in [u64::from(first), u64::from(last), delta, u64::from(step)] {
                    out.write_all(&field.to_le_bytes()).unwrap();
                }
            }
        }
        ["lower", start, end] => lowercase(start.parse().unwrap(), end.parse().unwrap()),
        _ => panic!("unknown CAS observation"),
    }
}
