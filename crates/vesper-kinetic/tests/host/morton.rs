//! Publish scalar, reference, and (when available) BMI2 outputs for the
//! independent Vesper checks. Each transcript fits the host's input bound.
#[path = "../../../../tests/integration/host/trace.rs"]
mod trace;

use trace::Trace;
use vesper_kinetic::morton::{
    AXIS_MAX, CODE_MASK, compact, decode, decode_fast, decode_masked, encode, encode_fast,
    encode_masked, spec_encode, spread,
};

const BINARY: &str = "VESPER_KINETIC_TEST";
const SUITE: &str = "kinetic";
const PROPERTY_SAMPLES: u64 = 1_000_000;
const BATCH: u64 = 125_000;
const AXIS_BITS: u32 = 10;
const HIGH_HALF: u32 = 32;
const FIRST_RESERVED: u32 = 1 << (3 * AXIS_BITS);

mod samples;
use samples::SplitMix;

fn coordinate(bits: u64) -> u16 {
    (bits as u16) & AXIS_MAX
}

fn point(t: &mut Trace, (x, y, z): (u16, u16, u16)) {
    t.words(&[x.into(), y.into(), z.into()]);
}

#[test]
fn every_axis_value_matches_the_bitwise_specification() {
    let mut t = Trace::default();
    for v in 0..=AXIS_MAX {
        for (x, y, z) in [(v, 0, 0), (0, v, 0), (0, 0, v)] {
            t.words(&[encode(x, y, z).unwrap().into(), spec_encode(x, y, z).into()]);
        }
        t.words(&[
            compact(spread(v.into())).into(),
            encode_masked(v, 0, 0).into(),
        ]);
    }
    t.verdict("every_axis_value_matches_the_bitwise_specification");
}

#[test]
fn encoding_is_the_or_of_its_axes_and_round_trips() {
    let mut rng = SplitMix(0x6b69_6e65);
    for batch in 0..PROPERTY_SAMPLES / BATCH {
        let mut t = Trace::default();
        t.words(&[batch]);
        for _ in 0..BATCH {
            let r = rng.next();
            let (x, y, z) = (
                coordinate(r),
                coordinate(r >> AXIS_BITS),
                coordinate(r >> (2 * AXIS_BITS)),
            );
            let code = encode(x, y, z).unwrap();
            t.words(&[
                code.into(),
                encode_masked(x, 0, 0).into(),
                encode_masked(0, y, 0).into(),
                encode_masked(0, 0, z).into(),
                spec_encode(x, y, z).into(),
            ]);
            point(&mut t, decode(code).unwrap());
            let (a, b, c) = decode_masked((r >> HIGH_HALF) as u32 & CODE_MASK);
            t.words(&[encode(a, b, c).unwrap().into()]);
        }
        t.verdict("encoding_is_the_or_of_its_axes_and_round_trips");
    }
}

#[test]
fn z_order_is_monotone_in_each_axis() {
    let mut t = Trace::default();
    for v in 0..AXIS_MAX {
        for (lo, hi) in [
            (encode_masked(v, 5, 9), encode_masked(v + 1, 5, 9)),
            (encode_masked(5, v, 9), encode_masked(5, v + 1, 9)),
            (encode_masked(5, 9, v), encode_masked(5, 9, v + 1)),
        ] {
            t.words(&[lo.into(), hi.into()]);
        }
    }
    t.verdict("z_order_is_monotone_in_each_axis");
}

#[test]
fn out_of_range_inputs_are_typed_errors() {
    let mut t = Trace::default();
    t.bytes(format!("{:?}", encode(AXIS_MAX + 1, 0, 0)).as_bytes());
    t.bytes(format!("{:?}", encode(0, 0, u16::MAX)).as_bytes());
    t.bytes(format!("{:?}", decode(FIRST_RESERVED)).as_bytes());
    t.bytes(format!("{:?}", encode_fast(0, 2000, 0)).as_bytes());
    t.bytes(format!("{:?}", decode_fast(u32::MAX)).as_bytes());
    t.words(&[encode(AXIS_MAX, AXIS_MAX, AXIS_MAX).unwrap().into()]);
    t.verdict("out_of_range_inputs_are_typed_errors");
}

#[test]
fn arch_path_equals_scalar_path() {
    #[cfg(target_arch = "x86_64")]
    let have = vesper_kinetic::morton::arch::bmi2_available();
    #[cfg(not(target_arch = "x86_64"))]
    let have = false;
    if !have {
        eprintln!("BMI2 not available: encode_fast uses the scalar path");
    }
    let mut t = Trace::default();
    t.words(&[have.into()]);
    let mut rng = SplitMix(0xb312);
    for v in 0..=AXIS_MAX {
        let w = coordinate(rng.next());
        let u = coordinate(rng.next());
        for (x, y, z) in [(v, w, u), (w, v, u), (u, w, v)] {
            let code = encode_fast(x, y, z).unwrap();
            t.words(&[code.into(), encode_masked(x, y, z).into()]);
            point(&mut t, decode_fast(code).unwrap());
            #[cfg(target_arch = "x86_64")]
            if have {
                use vesper_kinetic::morton::arch;
                t.words(&[arch::encode_bmi2(x, y, z).into()]);
                point(&mut t, arch::decode_bmi2(code));
                point(&mut t, decode_masked(code));
            }
        }
    }
    t.verdict("arch_path_equals_scalar_path");
}
