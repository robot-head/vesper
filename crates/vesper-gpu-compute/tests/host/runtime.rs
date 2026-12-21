//! The Vulkan runtime: timeline-ordered submissions, the submission
//! obligation, bounds clamping and typed argument errors. The kernels here
//! are compiled from WGSL by the test support compiler (`tests/host/spirv.rs`
//! covers the interface reader without a device).
pub mod verdict;
use verdict::observe;
#[path = "../support/wgsl.rs"]
mod wgsl;

use vesper_gpu_compute::{Context, GpuError, leaked_submissions, test_context};

/// A pipeline for test modules validated before dispatch.
fn kernel(
    ctx: &Context,
    spirv: &[u8],
    entry: &str,
    bindings: u32,
    immediate_bytes: u32,
) -> Result<vesper_gpu_compute::Kernel, GpuError> {
    // SAFETY: naga validated the WGSL or the Vesper acceptance task checked
    // these compute-only, storage-buffer modules with spirv-val for Vulkan 1.2.
    unsafe { ctx.kernel_from_spirv(spirv, entry, bindings, immediate_bytes) }
}

const ADD: &str = include_str!("../support/add.wgsl");

observe!(
    tensor_transfers_preserve_float_bits_and_reject_out_of_range_batches,
    facts,
    {
        let Some(ctx) = test_context() else {
            facts.flag(false);
            facts.verdict(stringify!(
                tensor_transfers_preserve_float_bits_and_reject_out_of_range_batches
            ));
            return;
        };
        facts.flag(true);
        let patterns = [
            0,
            0x8000_0000,
            1,
            0x7f80_0000,
            0xff80_0000,
            0x7fc1_2345,
            0x7f81_2345,
        ];
        let bits: Vec<u32> = patterns.into_iter().cycle().take(2051).collect();
        let values: Vec<f32> = bits.iter().copied().map(f32::from_bits).collect();
        let mut buffer = ctx.buffer_from_floats(&values).unwrap();
        facts.push(buffer.to_u32().unwrap());
        facts.push(&bits);
        facts.push((buffer.write_floats(1, &values)).err());
        facts.push(buffer.to_u32().unwrap());
        facts.push(&bits);
        let mut actual = vec![1.0; values.len()];
        facts.push((buffer.read_floats(u64::MAX, &mut actual)).err());
        for value in &actual {
            facts.count(f32::to_bits(*value));
        }
        let n = values.len() - 1;
        buffer.write_floats(1, &values[..n]).unwrap();
        buffer.read_floats(1, &mut actual[..n]).unwrap();
        facts.push(
            actual[..n]
                .iter()
                .copied()
                .map(f32::to_bits)
                .collect::<Vec<_>>(),
        );
        facts.push(&bits[..n]);
    }
);

observe!(
    word_readback_matches_bytes_and_refuses_partial_results,
    facts,
    {
        let Some(ctx) = test_context() else {
            facts.flag(false);
            facts.verdict(stringify!(
                word_readback_matches_bytes_and_refuses_partial_results
            ));
            return;
        };
        facts.flag(true);
        let bytes: Vec<u8> = (0..16388).map(|i| (i * 73 + 17) as u8).collect();
        let buffer = ctx.buffer_from(&bytes).unwrap();
        for offset in 0..=3 {
            for len in [0, 1, 1023, 1024, 1025, 4096] {
                let mut words = vec![0; len];
                buffer.read_words(offset as u64, &mut words).unwrap();
                for (word, chunk) in words.iter().zip(bytes[offset..].as_chunks::<4>().0) {
                    facts.count(*word);
                    facts.count(u32::from_le_bytes(*chunk));
                }
            }
        }
        buffer.read_words(buffer.len(), &mut []).unwrap();
        for offset in [5, buffer.len(), u64::MAX] {
            let mut words = vec![u32::MAX; 4096];
            facts.push((buffer.read_words(offset, &mut words)).err());
            for value in words {
                facts.count(value);
            }
        }
    }
);

observe!(rejected_push_constants_leave_the_recorder_usable, facts, {
    let Some(ctx) = test_context() else {
        facts.flag(false);
        facts.verdict(stringify!(
            rejected_push_constants_leave_the_recorder_usable
        ));
        return;
    };
    facts.flag(true);
    let kernel = kernel(&ctx, &wgsl::spirv(ADD, "add"), "add", 2, 8).unwrap();
    let a = ctx.buffer_from(&[0u32, 1]).unwrap();
    let b = ctx.buffer(8).unwrap();
    let mut rec = ctx.record().unwrap();
    for words in [&[][..], &[2], &[2, 1, 0], &[0; 33]] {
        facts.push((rec.dispatch(&kernel, &[&a, &b], words, [1, 1, 1])).err());
    }
    rec.dispatch(&kernel, &[&a, &b], &[2, 0xffff_fffe], [1, 1, 1])
        .unwrap();
    rec.submit().unwrap().wait().unwrap();
    facts.push(b.to_u32().unwrap());
});

observe!(chained_submissions_complete_in_timeline_order, facts, {
    let Some(ctx) = test_context() else {
        facts.flag(false);
        facts.verdict(stringify!(chained_submissions_complete_in_timeline_order));
        return;
    };
    facts.flag(true);
    let kernel = kernel(&ctx, &wgsl::spirv(ADD, "add"), "add", 2, 8).unwrap();
    let n = 1000u32;
    let a = ctx.buffer_from(&(0..n).collect::<Vec<u32>>()).unwrap();
    let b = ctx.buffer((n * 4) as u64).unwrap();
    let c = ctx.buffer((n * 4) as u64).unwrap();
    let start = ctx.issued_value();
    let mut r1 = ctx.record().unwrap();
    r1.dispatch(&kernel, &[&a, &b], &[n, 10], [16, 1, 1])
        .unwrap();
    let s1 = r1.submit().unwrap();
    // Recorded and submitted before s1 is waited for: the timeline wait
    // makes it observe s1's writes.
    let mut r2 = ctx.record().unwrap();
    r2.dispatch(&kernel, &[&b, &c], &[n, 100], [16, 1, 1])
        .unwrap();
    let s2 = r2.submit().unwrap();
    facts.count(start);
    facts.count(s1.value());
    facts.count(s2.value());
    let done2 = s2.wait().unwrap();
    facts.count(done2.value);
    facts.flag(s1.is_complete().unwrap());
    s1.wait().unwrap();
    facts.count(ctx.completed_value().unwrap());
    for value in c.to_u32().unwrap() {
        facts.count(value);
    }
});

observe!(
    a_dropped_submission_is_counted_and_still_completes,
    facts,
    {
        let Some(ctx) = test_context() else {
            facts.flag(false);
            facts.verdict(stringify!(
                a_dropped_submission_is_counted_and_still_completes
            ));
            return;
        };
        facts.flag(true);
        let kernel = kernel(&ctx, &wgsl::spirv(ADD, "add"), "add", 2, 8).unwrap();
        let a = ctx.buffer_from(&[1u32, 2, 3, 4]).unwrap();
        let b = ctx.buffer(16).unwrap();
        let before = leaked_submissions();
        {
            let mut rec = ctx.record().unwrap();
            rec.dispatch(&kernel, &[&a, &b], &[4, 1], [1, 1, 1])
                .unwrap();
            #[allow(unused_must_use)]
            {
                rec.submit().unwrap();
            }
        }
        facts.count(before);
        facts.count(leaked_submissions());
        facts.push(b.to_u32().unwrap());
    }
);

// `mem::forget` on a submission ends its borrows without running its
// destructor. The submission's command buffer still owns references to every
// buffer and kernel it bound, so dropping the Rust handles frees nothing
// the device may use, and host reads wait for the device.
observe!(a_forgotten_submission_keeps_its_resources_alive, facts, {
    let Some(ctx) = test_context() else {
        facts.flag(false);
        facts.verdict(stringify!(a_forgotten_submission_keeps_its_resources_alive));
        return;
    };
    facts.flag(true);
    let kernel = kernel(&ctx, &wgsl::spirv(ADD, "add"), "add", 2, 8).unwrap();
    let n = 1 << 16;
    let a = ctx.buffer_from(&vec![5u32; n as usize]).unwrap();
    let b = ctx.buffer((n * 4) as u64).unwrap();
    let mut rec = ctx.record().unwrap();
    for _ in 0..64 {
        rec.dispatch(&kernel, &[&a, &b], &[n, 1], [n / 64, 1, 1])
            .unwrap();
    }
    std::mem::forget(rec.submit().unwrap());
    // Reading waits for the device instead of racing its writes.
    for value in b.to_u32().unwrap() {
        facts.count(value);
    }
    drop(a);
    drop(kernel);
    drop(b);
    // The context still works.
    let c = ctx.buffer_from(&[1u32]).unwrap();
    facts.push(c.to_u32().unwrap());
});

observe!(out_of_bounds_kernel_accesses_are_clamped, facts, {
    let Some(ctx) = test_context() else {
        facts.flag(false);
        facts.verdict(stringify!(out_of_bounds_kernel_accesses_are_clamped));
        return;
    };
    facts.flag(true);
    let wild = include_str!("../support/clamp.wgsl");
    let kernel = kernel(&ctx, &wgsl::spirv(wild, "m"), "m", 1, 0).unwrap();
    let b = ctx.buffer(16).unwrap();
    let mut rec = ctx.record().unwrap();
    rec.dispatch(&kernel, &[&b], &[], [1, 1, 1]).unwrap();
    rec.submit().unwrap().wait().unwrap();
    // The Restrict policy clamps the index to the last element.
    facts.push(b.to_u32().unwrap());
});

observe!(nested_indices_clamp_before_read_modify_write, facts, {
    let Some(ctx) = test_context() else {
        facts.flag(false);
        facts.verdict(stringify!(nested_indices_clamp_before_read_modify_write));
        return;
    };
    facts.flag(true);
    let shader = wgsl::spirv(include_str!("../support/nested.wgsl"), "nested");
    let kernel = kernel(&ctx, &shader, "nested", 1, 0).unwrap();
    let data = ctx.buffer_from(&[u32::MAX, 0, 11, 7]).unwrap();
    let mut rec = ctx.record().unwrap();
    rec.dispatch(&kernel, &[&data], &[], [1, 1, 1]).unwrap();
    rec.submit().unwrap().wait().unwrap();
    // The same index clamps to 2 in scratch, 1 in pairs and 1 in both
    // dimensions of the storage array. The first record is still distinct.
    facts.push(data.to_u32().unwrap());
});

// A module with no bounds checks of its own, as a caller may supply: the
// device's `robustBufferAccess` discards the out-of-bounds write, so a
// buffer next to the target keeps its contents.
observe!(unchecked_out_of_bounds_writes_are_discarded, facts, {
    let Some(ctx) = test_context() else {
        facts.flag(false);
        facts.verdict(stringify!(unchecked_out_of_bounds_writes_are_discarded));
        return;
    };
    facts.flag(true);
    let wild = "@group(0) @binding(0) var<storage, read_write> b: array<u32>;
        @compute @workgroup_size(1) fn m() { b[1000000u] = 7u; b[4u] = 9u; }";
    let kernel = kernel(&ctx, &wgsl::spirv_unbounded(wild, "m"), "m", 1, 0).unwrap();
    let b = ctx.buffer(16).unwrap();
    let next = ctx.buffer_from(&[1u32, 2, 3, 4]).unwrap();
    let mut rec = ctx.record().unwrap();
    rec.dispatch(&kernel, &[&b], &[], [1, 1, 1]).unwrap();
    rec.submit().unwrap().wait().unwrap();
    facts.push(b.to_u32().unwrap());
    facts.push(next.to_u32().unwrap());
});

observe!(runtime_arguments_are_validated, facts, {
    let Some(ctx) = test_context() else {
        facts.flag(false);
        facts.verdict(stringify!(runtime_arguments_are_validated));
        return;
    };
    facts.flag(true);
    let info = ctx.info().clone();
    eprintln!("device: {info:?}");
    let (major, minor, patch) = info.api_version;
    facts.count(major);
    facts.count(minor);
    facts.count(patch);
    facts.push(ctx.buffer(0).unwrap_err());
    facts.push(ctx.buffer(1 << 40).unwrap_err());
    let mut b = ctx.buffer(6).unwrap();
    facts.count(b.len());
    facts.flag(b.write(4, &[1u32, 2]).is_err());
    let mut two = [0u32; 3];
    facts.flag(b.read(0, &mut two).is_err());
    facts.push((kernel(&ctx, &wgsl::spirv(ADD, "add"), "add", 3, 8)).err());
    facts.push((kernel(&ctx, &wgsl::spirv(ADD, "add"), "add", 2, 4)).err());
    facts.push((kernel(&ctx, &wgsl::spirv(ADD, "add"), "missing", 2, 8)).err());
    let kernel = kernel(&ctx, &wgsl::spirv(ADD, "add"), "add", 2, 8).unwrap();
    let other = Context::new().unwrap();
    let foreign = other.buffer(16).unwrap();
    let a = ctx.buffer(16).unwrap();
    let mut rec = ctx.record().unwrap();
    facts.push(rec.dispatch(&kernel, &[&a, &foreign], &[4, 1], [1, 1, 1]));
    facts.flag(rec.dispatch(&kernel, &[&a], &[4, 1], [1, 1, 1]).is_err());
    facts.flag(rec.dispatch(&kernel, &[&a, &b], &[4], [1, 1, 1]).is_err());
    facts.flag(
        rec.dispatch(&kernel, &[&a, &b], &[4, 1], [0, 1, 1])
            .is_err(),
    );
    facts.flag(
        rec.dispatch(&kernel, &[&a, &b], &[4, 1], [70_000, 1, 1])
            .is_err(),
    );
    facts.count(rec.dispatches());
    // An unsubmitted recording is simply dropped.
    drop(rec);
    b.write(0, &[1u32, 2]).unwrap();
});
