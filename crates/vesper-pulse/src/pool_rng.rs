//! SplitMix64, the pool's seedable stream: the Rust implementation (the differential reference),
//! or the Vesper port (vesper/src/pool_rng.ves) when build.rs sets
//! cfg(vesper_port).
#[cfg_attr(vesper_port, allow(dead_code))]
mod reference;
#[cfg(not(vesper_port))]
pub(crate) use reference::Rng;
#[cfg(vesper_port)]
mod port;
#[cfg(vesper_port)]
pub(crate) use port::Rng;
#[cfg(all(test, vesper_port))]
mod port_differential;
