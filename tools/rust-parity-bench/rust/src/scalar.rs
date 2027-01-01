//! Domain 1: Scalar, Arithmetic & Control Flow (optimal Rust baseline).

use crate::common::{mix_checksum, next_u64};

const CHECKED_STEPS: u64 = 4096;
const CHECKED_MASK: u64 = 0x7fff;
const CHECKED_SCALE: u64 = 37;
const CHECKED_BIAS: u64 = 1021;
const CHECKED_SUB: u64 = 511;
const CHECKED_DIV_BIAS: u64 = 3;
const CHECKED_DIV_MASK: u64 = 63;
const CHECKED_MOD_BASE: u64 = 997;
const CHECKED_PROBE_MASK: u64 = 63;
const CHECKED_HUGE_A: u64 = 0x1_0000_0001;
const CHECKED_HUGE_B: u64 = 0x2_0000_0000;
const CHECKED_OVERFLOW_SCALE: u64 = 8;
const CHECKED_HIGH_SHIFT: u32 = 16;
const OVERFLOW_FALLBACK: u64 = 0x5bd1_e995;

const BITMIX_ROUNDS: u64 = 16384;
const SIP_INIT_V0: u64 = 0x736f_6d65_7073_6575;
const SIP_INIT_V1: u64 = 0x646f_7261_6e64_6f6d;
const SIP_INIT_V2: u64 = 0x6c79_6765_6e65_7261;
const SIP_INIT_V3: u64 = 0x7465_6462_7974_6573;
const SIP_ROT_A: u32 = 13;
const SIP_ROT_B: u32 = 16;
const SIP_ROT_C: u32 = 32;
const SIP_ROT_D: u32 = 17;
const SIP_ROT_E: u32 = 21;

const TAK_X_BASE: i64 = 18;
const TAK_Y_BASE: i64 = 12;
const TAK_Z_BASE: i64 = 6;
const TAK_SEED_MASK: u64 = 1;
const BSEARCH_LEN: usize = 512;
const BSEARCH_QUERIES: u64 = 2048;
const BSEARCH_STEP_MASK: u64 = 15;
const BSEARCH_STEP_BASE: u64 = 3;
const BSEARCH_MISS_TAG: u64 = 0xffff;
const BSEARCH_TARGET_MASK: u64 = 0x1fff;

#[inline(always)]
fn checked_pipeline(raw: u64, step: u64) -> Option<u64> {
    if (step & CHECKED_PROBE_MASK) == CHECKED_PROBE_MASK {
        let big_a = CHECKED_HUGE_A.checked_add(raw & CHECKED_MASK)?;
        let high_part = (raw >> CHECKED_HIGH_SHIFT) & CHECKED_MASK;
        let big_b = CHECKED_HUGE_B
            .checked_add(high_part)?
            .checked_add(CHECKED_HUGE_B)?;
        let scaled_b = big_b.checked_mul(CHECKED_OVERFLOW_SCALE)?;
        return big_a.checked_mul(scaled_b);
    }
    let small = (raw & CHECKED_MASK).checked_add(CHECKED_BIAS)?;
    let scaled = small.checked_mul(CHECKED_SCALE)?.checked_sub(CHECKED_SUB)?;
    let denom = (step & CHECKED_DIV_MASK).checked_add(CHECKED_DIV_BIAS)?;
    let quot = scaled.checked_div(denom)?;
    let rem = scaled.checked_rem(CHECKED_MOD_BASE)?;
    quot.checked_add(rem)
}

pub fn bench_checked_arith(seed: u64) -> u64 {
    let mut rng = seed;
    let mut acc = 0u64;
    for step in 0..CHECKED_STEPS {
        let draw = next_u64(&mut rng);
        let val = checked_pipeline(draw, step).unwrap_or(OVERFLOW_FALLBACK);
        acc = mix_checksum(acc, val);
    }
    acc
}

pub fn bench_modular_bitmix(seed: u64) -> u64 {
    let k0 = seed ^ SIP_INIT_V0;
    let k1 = seed.rotate_left(SIP_ROT_D) ^ SIP_INIT_V1;
    let mut v0 = SIP_INIT_V0 ^ k0;
    let mut v1 = SIP_INIT_V1 ^ k1;
    let mut v2 = SIP_INIT_V2 ^ k0;
    let mut v3 = SIP_INIT_V3 ^ k1;
    for round in 0..BITMIX_ROUNDS {
        v3 ^= round;
        v0 = v0.wrapping_add(v1);
        v1 = v1.rotate_left(SIP_ROT_A) ^ v0;
        v0 = v0.rotate_left(SIP_ROT_C);
        v2 = v2.wrapping_add(v3);
        v3 = v3.rotate_left(SIP_ROT_B) ^ v2;
        v0 = v0.wrapping_add(v3);
        v3 = v3.rotate_left(SIP_ROT_E) ^ v0;
        v2 = v2.wrapping_add(v1);
        v1 = v1.rotate_left(SIP_ROT_D) ^ v2;
        v2 = v2.rotate_left(SIP_ROT_C);
        v0 ^= round;
    }
    (v0 ^ v1) ^ (v2 ^ v3)
}

fn tak(x: i64, y: i64, z: i64) -> i64 {
    if y < x {
        tak(
            tak(x.wrapping_sub(1), y, z),
            tak(y.wrapping_sub(1), z, x),
            tak(z.wrapping_sub(1), x, y),
        )
    } else {
        z
    }
}

pub fn bench_branch_recursion(seed: u64) -> u64 {
    let jitter = (seed & TAK_SEED_MASK) as i64;
    let tak_res = tak(
        TAK_X_BASE.wrapping_add(jitter),
        TAK_Y_BASE.wrapping_add(jitter),
        TAK_Z_BASE.wrapping_add(jitter),
    ) as u64;

    let mut rng = seed;
    let mut table = [0u64; BSEARCH_LEN];
    let mut running = 0u64;
    for slot in &mut table {
        let delta = (next_u64(&mut rng) & BSEARCH_STEP_MASK).wrapping_add(BSEARCH_STEP_BASE);
        running = running.wrapping_add(delta);
        *slot = running;
    }
    let mut acc = tak_res;
    for _ in 0..BSEARCH_QUERIES {
        let target = next_u64(&mut rng) & BSEARCH_TARGET_MASK;
        let idx = match table.binary_search(&target) {
            Ok(found) => found as u64,
            Err(insertion) => BSEARCH_MISS_TAG.wrapping_add(insertion as u64),
        };
        acc = mix_checksum(acc, idx);
    }
    acc
}
