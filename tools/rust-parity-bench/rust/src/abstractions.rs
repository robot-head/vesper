//! Domain 5: Closures, Traits, Named Models & Streams (optimal Rust baseline).
//! Uses monomorphized generic closures (`impl Fn` / `impl FnMut`), zero-sized
//! strategy markers for trait models, and fused `Iterator` chains.

use crate::common::{mix_checksum, mix_word, next_u64};

const CLOSURE_ITEMS: usize = 4096;
const CLOSURE_PASSES: u64 = 4;
const CLOSURE_BIAS_STEP: u64 = 0x9e37_79b9;

const MODEL_VECTORS: u64 = 4096;
const COORD_MASK: u64 = 0x7fff;
const COORD_CENTER: i64 = 16_384;
const WEIGHT_EUCLID_SQ: i64 = 3;
const WEIGHT_MANHATTAN: i64 = 5;
const WEIGHT_CHEBYSHEV: i64 = 7;

const STREAM_COUNT: u64 = 4096;
const STREAM_STRIDE: usize = 2;
const STREAM_PAIR_LIMIT: usize = 1024;
const STREAM_EMIT_COUNT: u64 = 1024;
const VOUCHER_FACTOR: u64 = 13;
const EVEN_MASK: u64 = 1;

#[inline(always)]
fn fold_with_combinators(
    items: &[u64],
    map_fn: impl Fn(u64, u64) -> u64,
    keep_fn: impl Fn(u64) -> bool,
    mut fold_fn: impl FnMut(&mut u64, u64),
) -> u64 {
    let mut acc = 0u64;
    for (idx, &raw) in items.iter().enumerate() {
        let mapped = map_fn(raw, idx as u64);
        if keep_fn(mapped) {
            fold_fn(&mut acc, mapped);
        }
    }
    acc
}

pub fn bench_closures_higher_order(seed: u64) -> u64 {
    let mut rng = seed;
    let mut values = [0u64; CLOSURE_ITEMS];
    for slot in &mut values {
        *slot = next_u64(&mut rng);
    }

    let mut total = 0u64;
    for pass in 0..CLOSURE_PASSES {
        let salt = seed ^ pass.wrapping_mul(CLOSURE_BIAS_STEP);
        let gate_bit = pass & EVEN_MASK;
        let round_out = fold_with_combinators(
            &values,
            |v, idx| mix_word(v.wrapping_add(salt) ^ idx),
            |candidate| (candidate & EVEN_MASK) == gate_bit,
            |running, accepted| {
                *running = mix_checksum(*running, accepted ^ salt);
            },
        );
        total = mix_checksum(total, round_out);
    }
    total
}

#[derive(Clone, Copy)]
struct Vec3i {
    x: i64,
    y: i64,
    z: i64,
}

trait MetricModel<T> {
    type Out: Copy;
    fn evaluate(item: &T) -> Self::Out;
}

struct CanonicalEuclidSq;
struct ManhattanMetric;
struct ChebyshevMetric;

#[inline(always)]
fn abs_i64(v: i64) -> i64 {
    if v < 0 { 0i64.wrapping_sub(v) } else { v }
}

impl MetricModel<Vec3i> for CanonicalEuclidSq {
    type Out = i64;
    #[inline(always)]
    fn evaluate(v: &Vec3i) -> i64 {
        let xx = v.x.wrapping_mul(v.x);
        let yy = v.y.wrapping_mul(v.y);
        let zz = v.z.wrapping_mul(v.z);
        xx.wrapping_add(yy).wrapping_add(zz)
    }
}

impl MetricModel<Vec3i> for ManhattanMetric {
    type Out = i64;
    #[inline(always)]
    fn evaluate(v: &Vec3i) -> i64 {
        abs_i64(v.x)
            .wrapping_add(abs_i64(v.y))
            .wrapping_add(abs_i64(v.z))
    }
}

impl MetricModel<Vec3i> for ChebyshevMetric {
    type Out = i64;
    #[inline(always)]
    fn evaluate(v: &Vec3i) -> i64 {
        abs_i64(v.x).max(abs_i64(v.y)).max(abs_i64(v.z))
    }
}

#[inline(always)]
fn score_vector(v: &Vec3i) -> i64 {
    let euclid_sq = CanonicalEuclidSq::evaluate(v);
    let manhattan = ManhattanMetric::evaluate(v);
    let chebyshev = ChebyshevMetric::evaluate(v);
    euclid_sq
        .wrapping_mul(WEIGHT_EUCLID_SQ)
        .wrapping_add(manhattan.wrapping_mul(WEIGHT_MANHATTAN))
        .wrapping_add(chebyshev.wrapping_mul(WEIGHT_CHEBYSHEV))
}

pub fn bench_traits_named_models(seed: u64) -> u64 {
    let mut rng = seed;
    let mut acc = 0u64;
    for _ in 0..MODEL_VECTORS {
        let rx = ((next_u64(&mut rng) & COORD_MASK) as i64).wrapping_sub(COORD_CENTER);
        let ry = ((next_u64(&mut rng) & COORD_MASK) as i64).wrapping_sub(COORD_CENTER);
        let rz = ((next_u64(&mut rng) & COORD_MASK) as i64).wrapping_sub(COORD_CENTER);
        let pt = Vec3i {
            x: rx,
            y: ry,
            z: rz,
        };
        acc = mix_checksum(acc, score_vector(&pt) as u64);
    }
    acc
}

struct LinearVoucher {
    points: u64,
}

pub fn bench_stream_transducers(seed: u64) -> u64 {
    let mut skipped = 0u64;
    let fused_acc = (0..STREAM_COUNT)
        .filter_map(|idx| {
            let val = mix_word(seed.wrapping_add(idx));
            if (val & EVEN_MASK) == 0 {
                skipped = skipped.wrapping_add(1);
                None
            } else {
                Some(LinearVoucher {
                    points: val.wrapping_mul(VOUCHER_FACTOR),
                })
            }
        })
        .fold(0u64, |running, item| mix_checksum(running, item.points));

    let start_i64 = (seed & COORD_MASK) as i64;
    let mut stepped_iter = (0i64..)
        .map(|offset| start_i64.wrapping_add(offset))
        .step_by(STREAM_STRIDE)
        .take(STREAM_PAIR_LIMIT);

    let mut pair_acc = 0u64;
    if let Some(mut prev) = stepped_iter.next() {
        for next_item in stepped_iter {
            pair_acc = mix_checksum(pair_acc, prev.wrapping_mul(next_item) as u64);
            prev = next_item;
        }
    }

    let emitted_acc = (0..STREAM_EMIT_COUNT)
        .map(|k| mix_word((seed ^ k).wrapping_add(VOUCHER_FACTOR)))
        .fold(0u64, mix_checksum);

    mix_checksum(mix_checksum(fused_acc, skipped ^ pair_acc), emitted_acc)
}
