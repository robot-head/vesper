//! Deterministic SplitMix64 PRNG, bit-rotation, IEEE-754 bit construction,
//! and checksum mixing shared identically between Vesper and Rust workloads.

pub const SPLITMIX_GAMMA: u64 = 0x9e37_79b9_7f4a_7c15;
pub const SPLITMIX_MUL_A: u64 = 0xbf58_476d_1ce4_e5b9;
pub const SPLITMIX_MUL_B: u64 = 0x94d0_49bb_1331_11eb;
pub const MIX_SHIFT_A: u32 = 30;
pub const MIX_SHIFT_B: u32 = 27;
pub const MIX_SHIFT_C: u32 = 31;

pub const F64_EXP_ONE_BITS: u64 = 0x3ff0_0000_0000_0000;
pub const F64_MANTISSA_SHIFT: u32 = 12;
pub const F64_CENTER_BIAS: f64 = 1.5;

#[inline(always)]
pub fn next_u64(state: &mut u64) -> u64 {
    *state = state.wrapping_add(SPLITMIX_GAMMA);
    let z0 = (*state ^ (*state >> MIX_SHIFT_A)).wrapping_mul(SPLITMIX_MUL_A);
    let z1 = (z0 ^ (z0 >> MIX_SHIFT_B)).wrapping_mul(SPLITMIX_MUL_B);
    z1 ^ (z1 >> MIX_SHIFT_C)
}

#[inline(always)]
pub fn mix_word(x: u64) -> u64 {
    let z0 = (x ^ (x >> MIX_SHIFT_A)).wrapping_mul(SPLITMIX_MUL_A);
    let z1 = (z0 ^ (z0 >> MIX_SHIFT_B)).wrapping_mul(SPLITMIX_MUL_B);
    z1 ^ (z1 >> MIX_SHIFT_C)
}

#[inline(always)]
pub fn mix_checksum(acc: u64, value: u64) -> u64 {
    let mixed = (acc ^ value).wrapping_mul(SPLITMIX_MUL_A);
    mixed ^ (mixed >> MIX_SHIFT_B)
}

#[inline(always)]
pub fn next_signed_f64(state: &mut u64) -> f64 {
    let raw = next_u64(state);
    let bits = F64_EXP_ONE_BITS | (raw >> F64_MANTISSA_SHIFT);
    f64::from_bits(bits) - F64_CENTER_BIAS
}

#[inline(always)]
pub fn next_positive_f64(state: &mut u64) -> f64 {
    let raw = next_u64(state);
    let bits = F64_EXP_ONE_BITS | (raw >> F64_MANTISSA_SHIFT);
    f64::from_bits(bits)
}
