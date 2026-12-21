//! Expose object-format and unwind observations to the Anvil suites.
//! The binary never executes an input file. Executable code comes only
//! from the fixed machine-code fixtures linked into this observer.

mod elf;
#[cfg(any(
    all(
        target_os = "linux",
        any(target_arch = "x86_64", target_arch = "aarch64")
    ),
    all(target_os = "macos", target_arch = "aarch64"),
    all(target_os = "windows", target_arch = "x86_64")
))]
mod fiber;
mod frames;
#[cfg(all(target_arch = "x86_64", target_os = "linux"))]
mod live;

use std::{env, error::Error, fs};

type Result<T> = std::result::Result<T, Box<dyn Error>>;

fn main() -> Result<()> {
    let request = env::args().nth(1).ok_or("missing observation request")?;
    let args = request.split_ascii_whitespace().collect::<Vec<_>>();
    match args.as_slice() {
        ["object"] => elf::inspect(&fs::read("packet")?),
        #[cfg(any(
            all(
                target_os = "linux",
                any(target_arch = "x86_64", target_arch = "aarch64")
            ),
            all(target_os = "macos", target_arch = "aarch64"),
            all(target_os = "windows", target_arch = "x86_64")
        ))]
        ["fiber", args @ ..] => fiber::inspect(args),
        #[cfg(all(target_arch = "x86_64", target_os = "linux"))]
        ["live", args @ ..] => live::sample(args),
        ["relocate"] => frames::relocate(&fs::read("packet")?),
        ["dwarf", offsets @ ..] => frames::rows(&fs::read("packet")?, offsets),
        ["reference", call] => elf::inspect(&elf::reference(call.parse()?)),
        _ => Err("unknown observation request".into()),
    }
}
