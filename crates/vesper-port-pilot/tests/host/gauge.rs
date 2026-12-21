//! Observe snapshots, storage identities and allocator events on both implementations.
mod verdict;
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use verdict::{Trace, observe};
use vesper_port_pilot::gauge::*;

/// Counts allocations per thread, to show the calls lend storage instead of
/// copying it (other tests run on other threads).
struct Counting;

thread_local! {
    static ALLOCATIONS: Cell<usize> = const { Cell::new(0) };
}

fn allocations() -> usize {
    ALLOCATIONS.with(Cell::get)
}

// SAFETY: forwards to the system allocator.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let _ = ALLOCATIONS.try_with(|n| n.set(n.get() + 1));
        // SAFETY: forwarded.
        unsafe { System.alloc(layout) }
    }
    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        // SAFETY: forwarded.
        unsafe { System.dealloc(ptr, layout) }
    }
}

#[global_allocator]
static GLOBAL: Counting = Counting;

/// Readings at every width's edges, then a deterministic stream.
fn readings(n: usize) -> Vec<Sample> {
    let mut out = vec![
        Sample {
            at: u64::MAX,
            level: i32::MAX,
            weight: u8::MAX,
        },
        Sample {
            at: 0,
            level: i32::MIN,
            weight: 0,
        },
        Sample {
            at: 1 << 63,
            level: -1,
            weight: 128,
        },
        Sample {
            at: 65_535,
            level: 0,
            weight: 127,
        },
    ];
    const SEED: u64 = 0x9e37_79b9_7f4a_7c15;
    const SHIFT_LEFT: u32 = 13;
    const SHIFT_RIGHT: u32 = 7;
    const FINAL_SHIFT: u32 = 17;
    const LEVEL_SHIFT: u32 = 16;
    const WEIGHT_SHIFT: u32 = 3;
    let mut x = SEED;
    while out.len() < n {
        x ^= x << SHIFT_LEFT;
        x ^= x >> SHIFT_RIGHT;
        x ^= x << FINAL_SHIFT;
        out.push(Sample {
            at: x,
            level: (x >> LEVEL_SHIFT) as i32,
            weight: (x >> WEIGHT_SHIFT) as u8,
        });
    }
    out
}

fn reading(t: &mut Trace, s: Sample) {
    t.push(s.at);
    t.push(s.level as u64);
    t.push(s.weight);
}

fn snapshot(t: &mut Trace, g: Gauge) {
    for value in [
        g.count,
        g.total as u64,
        g.last as u64,
        g.small as u64,
        u64::from(g.wide),
        u64::from(g.flags),
        u64::from(g.seen),
        g.phase as u64,
        u64::from(g.peak.is_some()),
        g.peak.unwrap_or_default(),
        g.span.lo as u64,
        g.span.hi as u64,
        g.ratio.to_bits(),
        g.index as u64,
        g.delta as u64,
    ] {
        t.push(value);
    }
}

observe!(every_cell_round_trips, trace, {
    let mut meter = Meter::new(-7);
    snapshot(&mut trace, meter.snapshot());
    for s in readings(40) {
        reading(&mut trace, s);
        meter.record(s);
        snapshot(&mut trace, meter.snapshot());
        trace.push(meter.phase() as u64);
        trace.push(meter.count());
    }
});

observe!(slices_are_read_in_place, trace, {
    let mut samples = Samples::with_capacity(64);
    for s in readings(64) {
        reading(&mut trace, s);
        samples.push(s);
    }
    let mut meter = Meter::new(0);
    trace.push(meter.scan(&samples));
    snapshot(&mut trace, meter.snapshot());
    trace.push(meter.scan(&Samples::new()));
});

observe!(slices_are_updated_in_place, trace, {
    let all = readings(16);
    let mut samples = Samples::with_capacity(all.len());
    for s in &all {
        samples.push(*s);
    }
    trace.push(samples.as_ptr() as usize);
    samples.shift(-3);
    trace.push(samples.as_ptr() as usize);
    for (i, s) in all.into_iter().enumerate() {
        reading(&mut trace, s);
        reading(&mut trace, samples.get(i).unwrap());
    }
});

observe!(in_and_sink_parameters_leave_the_caller_alone, trace, {
    let s = Sample {
        at: 9,
        level: i32::MAX,
        weight: 200,
    };
    for _ in 0..3 {
        trace.push(sample_score(s));
    }
    trace.push(span_width(Span { lo: -5, hi: 7 }));
    trace.push(span_width(Span {
        lo: i64::MIN,
        hi: 0,
    }));
});

observe!(calls_do_not_allocate, trace, {
    const ROUNDS: usize = 1000;
    let all = readings(32);
    let mut samples = Samples::with_capacity(all.len());
    for s in &all {
        samples.push(*s);
    }
    let mut meter = Meter::new(1);
    let before = allocations();
    for round in 0..ROUNDS {
        meter.record(all[round % all.len()]);
        let _ = meter.scan(&samples);
        samples.shift(1);
        let _ = meter.phase();
    }
    let during = allocations() - before;
    trace.push(during);
});

/// The Vesper build's mirrors: canonical narrow words written by Vesper,
/// and storage updated where it lives.
#[cfg(feature = "vesper-port")]
mod mirrors {
    use super::*;
    use vesper_port_pilot::gauge::binding::{self, repr};

    observe!(vesper_writes_canonical_words, trace, {
        let mut meter = Meter::new(0);
        meter.record(Sample {
            at: 3,
            level: -2,
            weight: 200,
        });
        let state = meter.raw();
        trace.push(state.last.get());
        trace.push(state.last.bits());
        trace.push(state.small.get());
        trace.push(state.small.bits());
        trace.push(state.seen.bits());
        trace.push(state.phase.get());
        trace.push(state.peak.get());
        trace.push(state.span.lo);
        trace.push(state.delta);
    });

    observe!(rust_writes_reach_vesper_in_place, trace, {
        let mut state = binding::gauge_new(0);
        state.last.set(i32::MAX);
        state.count = 41;
        state.span.hi = 1000;
        state.peak.set(Some(u64::MAX));
        binding::gauge_record(
            &mut state,
            &repr::Sample::from_value(&Sample {
                at: 1,
                level: 5,
                weight: 1,
            }),
        );
        trace.push(state.count);
        trace.push(state.phase.get());
        trace.push(state.span.hi);
        trace.push(state.peak.get());
    });

    observe!(in_mirrors_are_not_written, trace, {
        // `local.level = ..` in `sample_score` works on a copy: the caller's
        // mirror, lent in place, is unchanged.
        let s = repr::Sample::from_value(&Sample {
            at: 9,
            level: -4,
            weight: 7,
        });
        let before = s;
        trace.push(binding::sample_score(&s));
        trace.push(s);
        trace.push(before);
        let all = [s, s, s];
        let mut state = binding::gauge_new(0);
        trace.push(binding::gauge_scan(&mut state, &all));
        trace.push(all);
        trace.push([before; 3]);
    });

    observe!(mirrors_convert_both_ways, trace, {
        let g = Gauge {
            count: 1,
            total: -1,
            last: i32::MIN,
            small: i8::MIN,
            wide: u16::MAX,
            flags: u32::MAX,
            seen: true,
            phase: Phase::Rising,
            peak: None,
            span: Span { lo: -1, hi: 1 },
            ratio: -0.25,
            index: usize::MAX,
            delta: isize::MIN,
        };
        let m = repr::Gauge::from_value(&g);
        trace.push(m.to_value());
        trace.push(g);
        trace.push(binding::gauge_phase(&m));
        const SMALL_CELL: usize = 3;
        trace.push(vesper_port_abi::mirror_words(&m)[SMALL_CELL]);
    });
}
