//! Expose Rust mirror storage and converted values as separate observations.
#![cfg(feature = "vesper-port")]
mod verdict;
use verdict::{Trace, observe};
use vesper_port_abi::{Mirror, mirror_words};
use vesper_port_pilot::arrays::{self, Report, repr};

fn report(trace: &mut Trace, r: &Report) {
    trace.push(r.id);
    for byte in r.hash {
        trace.push(byte);
    }
    for word in r.words {
        trace.push(word);
    }
    trace.push(r.pair.0);
    trace.push(r.pair.1);
}

observe!(array_fields_are_element_cells_in_order, trace, {
    trace.push(<repr::Report as Mirror>::WORDS);
    trace.push(core::mem::size_of::<repr::Report>());
    trace.push(core::mem::offset_of!(repr::Report, words));
    let r = arrays::report_new(7, 250);
    report(&mut trace, &r.to_value());
    trace.push(r.hash[5].get());
    trace.push(r.hash[6].get());
    for word in mirror_words(&r) {
        trace.push(word);
    }
});

observe!(array_fields_are_read_and_written_in_place, trace, {
    for (id, seed) in [(0, 0), (7, 250), (u64::MAX, 255), (1 << 40, 3)] {
        let mut r = arrays::report_new(id, seed);
        trace.push(arrays::report_sum(&r));
        for at in [0, 15, 16, 31, 33, 1000] {
            arrays::report_bump(&mut r, at);
            report(&mut trace, &r.to_value());
        }
        trace.push(arrays::report_sum(&r));
        let lent = repr::Report::from_value(&r.to_value());
        trace.push(arrays::report_sum(&lent));
    }
});

observe!(an_unproved_index_raises_index_out_of_bounds, trace, {
    let mut r = arrays::report_new(1, 1);
    trace.push(arrays::report_set(&mut r, 15, 99));
    trace.push(r.words[15]);
    trace.push(mirror_words(&r));
    trace.push(arrays::report_set(&mut r, 16, 5));
    trace.push(arrays::report_set(&mut r, u64::MAX, 5));
    trace.push(mirror_words(&r));
});

observe!(whole_arrays_cross_as_parameters_and_results, trace, {
    let xs: [u64; 16] = core::array::from_fn(|i| (i as u64 + 1) * 1000);
    trace.push(arrays::words_total(xs));
    trace.push(arrays::words_reversed(xs));
    trace.push(arrays::words_total([u64::MAX; 16]));
});

observe!(an_array_of_mirrors_is_a_sack_scoreboard, trace, {
    const SEED: u64 = 0x9e37_79b9;
    const MULTIPLIER: u64 = 6364136223846793005;
    const INCREMENT: u64 = 1442695040888963407;
    const START_SHIFT: u32 = 33;
    const WIDTH_SHIFT: u32 = 20;
    const RANGE: u64 = 4000;
    const STEP: u64 = 50;
    const WIDTH: u64 = 40;
    const STEPS: u64 = 200;
    let mut b = arrays::board_new();
    trace.push(b.to_value().len);
    trace.push(<repr::Board as Mirror>::WORDS);
    let mut x = SEED;
    for step in 0..STEPS {
        x = x.wrapping_mul(MULTIPLIER).wrapping_add(INCREMENT);
        let lo = (x >> START_SHIFT) % RANGE + step * STEP;
        let hi = lo + (x >> WIDTH_SHIFT) % WIDTH;
        trace.push(lo);
        trace.push(hi);
        trace.push(arrays::board_add(&mut b, lo, hi));
        let snapshot = b.to_value();
        trace.push(snapshot.len);
        for block in snapshot.blocks {
            trace.push(block.lo);
            trace.push(block.hi);
        }
    }
    trace.push(arrays::board_covered(&b));
    trace.push(b.blocks[3].lo);
});
