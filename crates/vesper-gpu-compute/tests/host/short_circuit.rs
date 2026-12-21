//! Installed by the WGSL acceptance task in a private GPU test package.
pub mod verdict;

use verdict::observe;
use vesper_gpu_compute::test_context;

const OUTPUT_WORDS: usize = 8;

observe!(short_circuit_skips_storage_writes, facts, {
    let ctx = test_context().expect("the dispatch test requires Vulkan");
    let shader = include_bytes!("../../src/shaders/spirv/short_circuit.spv");
    // SAFETY: the task validates this compute-only shader with spirv-val.
    // It has one storage binding and no immediate block.
    let kernel = unsafe { ctx.kernel_from_spirv(shader, "short_circuit", 1, 0) }.unwrap();
    let counts = ctx.buffer_from(&[0u32; OUTPUT_WORDS]).unwrap();
    let mut rec = ctx.record().unwrap();
    rec.dispatch(&kernel, &[&counts], &[], [1, 1, 1]).unwrap();
    rec.submit().unwrap().wait().unwrap();
    for value in counts.to_u32().unwrap() {
        facts.num(u64::from(value));
    }
});
