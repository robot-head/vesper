//! Access Rust-only worker and machine-code fixtures from Anvil. One
//! request runs in one process, including any thread-local counters.
#[cfg(vesper_direct_fibers)]
mod context;
mod escrow;
#[cfg(vesper_direct_fibers)]
mod fp;
#[cfg(vesper_direct_fibers)]
mod image;
#[cfg(vesper_direct_fibers)]
mod ownership;
#[cfg(vesper_direct_fibers)]
mod scheduler;
#[cfg(vesper_direct_fibers)]
mod trace;

type Result<T> = std::result::Result<T, Box<dyn std::error::Error>>;

fn main() -> Result<()> {
    let request = std::env::args().nth(1).ok_or("missing request")?;
    let args: Vec<_> = request.split_ascii_whitespace().collect();
    match args.as_slice() {
        ["escrow", rest @ ..] => escrow::inspect(rest),
        #[cfg(vesper_direct_fibers)]
        ["context", rest @ ..] => context::inspect(rest),
        #[cfg(vesper_direct_fibers)]
        ["fp", rest @ ..] => fp::inspect(rest),
        #[cfg(vesper_direct_fibers)]
        ["owner", rest @ ..] => ownership::inspect(rest),
        #[cfg(vesper_direct_fibers)]
        ["schedule", rest @ ..] => scheduler::inspect(rest),
        #[cfg(vesper_direct_fibers)]
        ["trace", rest @ ..] => trace::inspect(rest),
        #[cfg(vesper_direct_fibers)]
        ["image", rest @ ..] => image::inspect(rest),
        _ => Err("unknown fiber observation".into()),
    }
}
