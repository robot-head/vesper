//! Walk across both stacks without ever dereferencing the stale scheduler SP.
#![cfg(vesper_direct_fibers)]
use vesper_fiber_abi::{Fiber, Parked, Resumption, evidence::EvidenceRegistry, unwind::Stop};
use vesper_fiber_codegen::prototype::{self, JitPrototype, OptLevel};

const FRAME_LIMIT: usize = 32;

// These two calls take place in the same activation. The scheduler's
// callers must have identical return addresses across both stack walks.
#[inline(never)]
fn scheduler_boundary(fiber: Fiber) -> (Parked, Vec<u64>) {
    #[cfg(any(windows, target_env = "gnu", target_os = "macos"))]
    let reference = {
        let mut pcs = [std::ptr::null_mut(); FRAME_LIMIT];
        #[cfg(unix)]
        // SAFETY: the array holds FRAME_LIMIT writable pointer slots.
        let count = unsafe { libc::backtrace(pcs.as_mut_ptr(), FRAME_LIMIT as i32) as usize };
        #[cfg(windows)]
        // SAFETY: the array has the declared capacity. The hash is optional.
        let count = unsafe {
            windows_sys::Win32::System::Diagnostics::Debug::RtlCaptureStackBackTrace(
                0,
                FRAME_LIMIT as u32,
                pcs.as_mut_ptr(),
                std::ptr::null_mut(),
            ) as usize
        };
        pcs[..count].iter().map(|&p| p as u64).collect()
    };
    #[cfg(not(any(windows, target_env = "gnu", target_os = "macos")))]
    let reference = Vec::new();
    let parked = fiber.start().parked().unwrap();
    std::hint::black_box((parked, reference))
}

#[inline(never)]
fn start_from_host(fiber: Fiber) -> (Parked, Vec<u64>) {
    std::hint::black_box(scheduler_boundary(fiber))
}

#[test]
fn parked_backtrace_crosses_the_real_switch_once() {
    let jit = JitPrototype::new(OptLevel::Speed).unwrap();
    let table = jit.cfi().clone().with_host().unwrap();
    let evidence = prototype::pulse_read_evidence(&mut EvidenceRegistry::new())
        .unwrap()
        .0;
    let mut fiber = jit.spawn_deep(7, evidence).unwrap();
    fiber.capture_scheduler(true);
    let (parked, reference) = start_from_host(fiber);
    let trace = parked.backtrace(&table, FRAME_LIMIT).unwrap();
    assert_eq!(
        &trace.functions()[..3],
        &[
            prototype::DEEP_LEAF_SYMBOL,
            prototype::DEEP_MID_SYMBOL,
            prototype::DEEP_ENTRY_SYMBOL
        ]
    );
    let local = vesper_fiber_abi::unwind::unwind(
        &parked.stack_image(),
        &parked.register_frame(),
        &table,
        FRAME_LIMIT,
    )
    .unwrap();
    assert!(local.frames.len() > 3, "{local:#?}");
    assert_eq!(local.stop, Stop::End);
    assert!(trace.frames.len() > local.frames.len(), "{trace:#?}");
    assert_eq!(&trace.frames[..local.frames.len()], &local.frames);
    // The first native PC points inside scheduler_boundary, before start.
    // The next pair belongs to start_from_host and this test, including
    // when executable symbols have been stripped.
    if !reference.is_empty() {
        let expected = &reference[1..3];
        let actual: Vec<_> = trace.frames[local.frames.len()..]
            .iter()
            .map(|f| f.pc)
            .collect();
        assert!(
            actual.windows(expected.len()).any(|pcs| pcs == expected),
            "scheduler PCs {actual:x?}, native PCs {reference:x?}"
        );
    }
    assert_eq!(trace.frames[0].vector, parked.register_frame().vector);
    for frame in &trace.frames {
        assert!(frame.sp < frame.cfa);
        assert_eq!(frame.vector.len(), trace.vector.len());
    }
    #[cfg(target_os = "linux")]
    if trace
        .functions()
        .iter()
        .any(|s| !s.starts_with("host+") && s.contains("fiber_main"))
    {
        assert!(
            trace
                .functions()
                .iter()
                .any(|s| s.contains("scheduler_boundary")),
            "{trace:#?}"
        );
    }
    let limited = parked.backtrace(&table, local.frames.len() + 1).unwrap();
    assert_eq!(limited.stop, Stop::FrameLimit);
    assert_eq!(limited.frames, &trace.frames[..limited.frames.len()]);
    let id = parked.request().evidence;
    assert!(
        parked
            .resume(Resumption::value(id, 1))
            .unwrap()
            .exited()
            .unwrap()
            .completed()
    );
}
