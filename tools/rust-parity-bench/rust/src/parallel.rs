//! Domain 8: SIMD Vectorization & Multi-Core Concurrency (optimal Rust baseline).
//! Uses 4-lane autovectorized u64 strip-mining, explicit 128-bit AArch64 NEON
//! delimiter+XOR scanning (`vld1q_u8`, `vceqq_u8`, `veorq_u8`), and 4-thread
//! `std::thread::scope` fork-join parallel reductions with `AtomicU64`.

use std::sync::atomic::{AtomicU64, Ordering};

use crate::common::{mix_checksum, mix_word, next_u64};

const SIMD_WORDS: usize = 2048;
const SIMD_PASSES: u64 = 8;
const SIMD_BYTES: usize = 16_384;
const SIMD_SCAN_PASSES: u64 = 16;
const DELIM_NEWLINE: u8 = 10;
const DELIM_COMMA: u8 = 44;
const DELIM_PIPE: u8 = 124;
const DELIM_INJECT_MASK: usize = 15;
const BYTE_MASK: u64 = 0xff;
/// Chunks a NEON byte lane can count before it must be summed.
#[cfg(target_arch = "aarch64")]
const LANE_COUNT_BATCH: usize = u8::MAX as usize;

const PAR_ITEMS: usize = 16_384;
const PAR_INNER_ROUNDS: u64 = 32;
const PAR_QUAD_DIVISOR: usize = 4;

#[repr(align(64))]
struct AlignedWords([u64; SIMD_WORDS]);

#[repr(align(64))]
struct AlignedBytes([u8; SIMD_BYTES]);

#[cfg(target_arch = "aarch64")]
#[inline(always)]
fn scan_record_delimiters_fast(bytes: &[u8], delim: u8) -> (u64, u8) {
    // SAFETY: NEON is mandatory on AArch64; `chunks_exact(16)` guarantees
    // every `vld1q_u8(chunk.as_ptr())` reads 16 valid initialized bytes.
    unsafe {
        use core::arch::aarch64::{
            vaddlvq_u8, vceqq_u8, vdupq_n_u8, veorq_u8, vgetq_lane_u64, vld1q_u8,
            vreinterpretq_u64_u8, vsubq_u8,
        };

        let needle = vdupq_n_u8(delim);
        let mut xor_vec = vdupq_n_u8(0);
        let mut total_matches = 0u64;

        let (vec_chunks, vec_rem) = bytes.as_chunks::<16>();
        let mut sub_counts = vdupq_n_u8(0);
        let mut batch_len = 0usize;

        for chunk in vec_chunks {
            let v = vld1q_u8(chunk.as_ptr());
            xor_vec = veorq_u8(xor_vec, v);
            let cmp_mask = vceqq_u8(v, needle);
            // In NEON, `vceqq_u8` sets matching lanes to 0xFF (-1 in two's complement),
            // so subtracting `cmp_mask` increments each matching byte lane by 1.
            sub_counts = vsubq_u8(sub_counts, cmp_mask);
            batch_len += 1;
            if batch_len == LANE_COUNT_BATCH {
                total_matches += u64::from(vaddlvq_u8(sub_counts));
                sub_counts = vdupq_n_u8(0);
                batch_len = 0;
            }
        }
        if batch_len > 0 {
            total_matches += u64::from(vaddlvq_u8(sub_counts));
        }

        let wide = vreinterpretq_u64_u8(xor_vec);
        let mut folded = vgetq_lane_u64(wide, 0) ^ vgetq_lane_u64(wide, 1);
        folded ^= folded >> 32;
        folded ^= folded >> 16;
        folded ^= folded >> 8;
        let mut xor_byte = (folded & BYTE_MASK) as u8;

        for &b in vec_rem {
            if b == delim {
                total_matches += 1;
            }
            xor_byte ^= b;
        }
        (total_matches, xor_byte)
    }
}

#[cfg(not(target_arch = "aarch64"))]
#[inline(always)]
fn scan_record_delimiters_fast(bytes: &[u8], delim: u8) -> (u64, u8) {
    let mut matches = 0u64;
    let mut xor_byte = 0u8;
    for &b in bytes {
        matches += u64::from(b == delim);
        xor_byte ^= b;
    }
    (matches, xor_byte)
}

pub fn bench_simd_lanes_scan(seed: u64) -> u64 {
    let mut rng = seed;
    let mut words = AlignedWords([0u64; SIMD_WORDS]);
    for slot in &mut words.0 {
        *slot = next_u64(&mut rng);
    }

    let mut acc = 0u64;
    for pass in 0..SIMD_PASSES {
        let gain = [
            pass.wrapping_add(3),
            pass.wrapping_add(5),
            pass.wrapping_add(7),
            pass.wrapping_add(11),
        ];
        let bias = [seed, seed ^ 1, seed ^ 2, seed ^ 3];
        let mut lane_acc = [0u64; 4];

        let (chunks, rem_slice) = words.0.as_chunks::<4>();
        for chunk in chunks {
            lane_acc[0] =
                lane_acc[0].wrapping_add(chunk[0].wrapping_mul(gain[0]).wrapping_sub(bias[0]));
            lane_acc[1] =
                lane_acc[1].wrapping_add(chunk[1].wrapping_mul(gain[1]).wrapping_sub(bias[1]));
            lane_acc[2] =
                lane_acc[2].wrapping_add(chunk[2].wrapping_mul(gain[2]).wrapping_sub(bias[2]));
            lane_acc[3] =
                lane_acc[3].wrapping_add(chunk[3].wrapping_mul(gain[3]).wrapping_sub(bias[3]));
        }
        let mut tail_acc = 0u64;
        for &rem in rem_slice {
            tail_acc = tail_acc.wrapping_add(rem);
        }
        let vec_sum = lane_acc[0]
            .wrapping_add(lane_acc[1])
            .wrapping_add(lane_acc[2].wrapping_add(lane_acc[3]));
        acc = mix_checksum(acc, vec_sum.wrapping_add(tail_acc));
    }

    let mut buffer = AlignedBytes([0u8; SIMD_BYTES]);
    for (idx, slot) in buffer.0.iter_mut().enumerate() {
        let b = (next_u64(&mut rng) & BYTE_MASK) as u8;
        *slot = if (idx & DELIM_INJECT_MASK) == 0 {
            DELIM_NEWLINE
        } else if (idx & DELIM_INJECT_MASK) == 7 {
            DELIM_COMMA
        } else {
            b
        };
    }

    for pass in 0..SIMD_SCAN_PASSES {
        let delim = if (pass & 2) == 0 {
            if (pass & 1) == 0 {
                DELIM_NEWLINE
            } else {
                DELIM_COMMA
            }
        } else {
            DELIM_PIPE
        };
        let (matches, xor_byte) = scan_record_delimiters_fast(&buffer.0, delim);
        acc = mix_checksum(acc, (matches << 8) | u64::from(xor_byte));
    }
    acc
}

#[inline(always)]
fn heavy_element_kernel(x: u64, seed: u64) -> u64 {
    let mut cur = x ^ seed;
    for round in 0..PAR_INNER_ROUNDS {
        cur = mix_word(cur.wrapping_add(round));
    }
    cur
}

fn reduce_slice_range(slice: &[u64], seed: u64, atomic_tally: &AtomicU64) -> u64 {
    let mut local_acc = 0u64;
    let mut local_xor = 0u64;
    for &item in slice {
        let v = heavy_element_kernel(item, seed);
        local_acc = mix_checksum(local_acc, v);
        local_xor ^= v;
    }
    atomic_tally.fetch_add(local_xor, Ordering::SeqCst);
    local_acc
}

pub fn bench_parallel_pulse_reduce(seed: u64) -> u64 {
    let mut rng = seed;
    let mut items = vec![0u64; PAR_ITEMS];
    for slot in &mut items {
        *slot = next_u64(&mut rng);
    }

    let quarter = PAR_ITEMS / PAR_QUAD_DIVISOR;
    let (left_half, right_half) = items.split_at(quarter * 2);
    let (s0, s1) = left_half.split_at(quarter);
    let (s2, s3) = right_half.split_at(quarter);

    let atomic_tally = AtomicU64::new(0);
    let (r0, r1, r2, r3) = std::thread::scope(|scope| {
        let h1 = scope.spawn(|| reduce_slice_range(s1, seed, &atomic_tally));
        let h2 = scope.spawn(|| reduce_slice_range(s2, seed, &atomic_tally));
        let h3 = scope.spawn(|| reduce_slice_range(s3, seed, &atomic_tally));
        let r0 = reduce_slice_range(s0, seed, &atomic_tally);
        let r1 = h1.join().unwrap_or(0);
        let r2 = h2.join().unwrap_or(0);
        let r3 = h3.join().unwrap_or(0);
        (r0, r1, r2, r3)
    });
    let scoped_out = mix_checksum(mix_checksum(r0, r1), mix_checksum(r2, r3));
    let tally_out = atomic_tally.load(Ordering::SeqCst);

    let par_sum = std::thread::scope(|scope| {
        let h1 = scope.spawn(|| s1.iter().copied().fold(0u64, u64::wrapping_add));
        let h2 = scope.spawn(|| s2.iter().copied().fold(0u64, u64::wrapping_add));
        let h3 = scope.spawn(|| s3.iter().copied().fold(0u64, u64::wrapping_add));
        let p0 = s0.iter().copied().fold(0u64, u64::wrapping_add);
        p0.wrapping_add(h1.join().unwrap_or(0))
            .wrapping_add(h2.join().unwrap_or(0))
            .wrapping_add(h3.join().unwrap_or(0))
    });

    mix_checksum(mix_checksum(scoped_out, tally_out), par_sum)
}
