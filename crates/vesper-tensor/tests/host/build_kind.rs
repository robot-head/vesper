//! Which implementation the package links: the port-backed package
//! `vesper-tensor` forwards to the Vesper package; any other package name
//! that builds these tests is the Rust build.
pub mod verdict;
use verdict::observe;
observe!(each_package_links_its_build, trace, {
    trace.bytes(env!("CARGO_PKG_NAME").as_bytes());
    trace.bytes(vesper_tensor::IMPLEMENTATION.as_bytes());
});
