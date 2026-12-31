//! Domain 2: Floating-Point & Numerical Kernels (optimal Rust baseline).
//! Uses 64-byte aligned stack arrays, split slice borrows for autovectorization,
//! and hardware fused multiply-add (`f64::mul_add`).

use crate::common::{mix_checksum, next_positive_f64, next_signed_f64};

const NBODY_COUNT: usize = 8;
const NBODY_STEPS: usize = 256;
const NBODY_DT: f64 = 0.01;
const NBODY_SOFTENING: f64 = 0.0625;
const RSQRT_HALF: f64 = 0.5;
const RSQRT_THREE_HALVES: f64 = 1.5;
const RSQRT_MAGIC_U64: u64 = 0x5fe6_eb50_c7b5_37a9;

const MAT_DIM: usize = 32;
const MAT_CELLS: usize = 1024;
const MAT_TILE: usize = 4;

const STENCIL_LEN: usize = 512;
const STENCIL_LAST: usize = 511;
const STENCIL_STEPS: usize = 128;
const STENCIL_CENTER_W: f64 = 0.5;
const STENCIL_NEIGHBOR_W: f64 = 0.25;

#[repr(align(64))]
struct AlignedMat([f64; MAT_CELLS]);

#[repr(align(64))]
struct AlignedGrid([f64; STENCIL_LEN]);

#[inline(always)]
fn det_rsqrt(x: f64) -> f64 {
    let half_x = RSQRT_HALF * x;
    let guess_bits = RSQRT_MAGIC_U64.wrapping_sub(x.to_bits() >> 1);
    let y0 = f64::from_bits(guess_bits);
    let y1 = y0 * (RSQRT_THREE_HALVES - (half_x * (y0 * y0)));
    let y2 = y1 * (RSQRT_THREE_HALVES - (half_x * (y1 * y1)));
    y2 * (RSQRT_THREE_HALVES - (half_x * (y2 * y2)))
}

pub fn bench_f64_nbody(seed: u64) -> u64 {
    let mut rng = seed;
    let mut px = [0.0f64; NBODY_COUNT];
    let mut py = [0.0f64; NBODY_COUNT];
    let mut pz = [0.0f64; NBODY_COUNT];
    let mut vx = [0.0f64; NBODY_COUNT];
    let mut vy = [0.0f64; NBODY_COUNT];
    let mut vz = [0.0f64; NBODY_COUNT];
    let mut mass = [0.0f64; NBODY_COUNT];

    for i in 0..NBODY_COUNT {
        px[i] = next_signed_f64(&mut rng);
        py[i] = next_signed_f64(&mut rng);
        pz[i] = next_signed_f64(&mut rng);
        vx[i] = next_signed_f64(&mut rng);
        vy[i] = next_signed_f64(&mut rng);
        vz[i] = next_signed_f64(&mut rng);
        mass[i] = next_positive_f64(&mut rng);
    }

    for _ in 0..NBODY_STEPS {
        for i in 0..NBODY_COUNT {
            let xi = px[i];
            let yi = py[i];
            let zi = pz[i];
            let mi = mass[i];
            let mut vxi = vx[i];
            let mut vyi = vy[i];
            let mut vzi = vz[i];

            for j in (i + 1)..NBODY_COUNT {
                let dx = xi - px[j];
                let dy = yi - py[j];
                let dz = zi - pz[j];
                let dist_sq = ((dx * dx) + (dy * dy)) + ((dz * dz) + NBODY_SOFTENING);
                let inv_d = det_rsqrt(dist_sq);
                let inv_d3 = inv_d * (inv_d * inv_d);
                let mag = NBODY_DT * inv_d3;
                let mj = mass[j];

                let scale_i = mj * mag;
                vxi -= dx * scale_i;
                vyi -= dy * scale_i;
                vzi -= dz * scale_i;

                let scale_j = mi * mag;
                vx[j] += dx * scale_j;
                vy[j] += dy * scale_j;
                vz[j] += dz * scale_j;
            }
            vx[i] = vxi;
            vy[i] = vyi;
            vz[i] = vzi;
        }

        for i in 0..NBODY_COUNT {
            px[i] += NBODY_DT * vx[i];
            py[i] += NBODY_DT * vy[i];
            pz[i] += NBODY_DT * vz[i];
        }
    }

    let mut acc = 0u64;
    for i in 0..NBODY_COUNT {
        acc = mix_checksum(acc, px[i].to_bits());
        acc = mix_checksum(acc, py[i].to_bits());
        acc = mix_checksum(acc, pz[i].to_bits());
        acc = mix_checksum(acc, vx[i].to_bits());
        acc = mix_checksum(acc, vy[i].to_bits());
        acc = mix_checksum(acc, vz[i].to_bits());
    }
    acc
}

pub fn bench_f64_matmul_fma(seed: u64) -> u64 {
    let mut rng = seed;
    let mut mat_a = AlignedMat([0.0; MAT_CELLS]);
    let mut mat_b = AlignedMat([0.0; MAT_CELLS]);
    let mut mat_c = AlignedMat([0.0; MAT_CELLS]);

    for idx in 0..MAT_CELLS {
        mat_a.0[idx] = next_signed_f64(&mut rng);
        mat_b.0[idx] = next_signed_f64(&mut rng);
    }

    let tiles = MAT_DIM / MAT_TILE;
    for ti in 0..tiles {
        let row_base = ti * MAT_TILE;
        for tj in 0..tiles {
            let col_base = tj * MAT_TILE;
            for r in 0..MAT_TILE {
                let row_off = (row_base + r) * MAT_DIM;
                let a_row = &mat_a.0[row_off..row_off + MAT_DIM];
                let mut c0 = 0.0f64;
                let mut c1 = 0.0f64;
                let mut c2 = 0.0f64;
                let mut c3 = 0.0f64;
                for (k, &a_ik) in a_row.iter().enumerate() {
                    let b_off = k * MAT_DIM + col_base;
                    let b_tile = &mat_b.0[b_off..b_off + MAT_TILE];
                    c0 = a_ik.mul_add(b_tile[0], c0);
                    c1 = a_ik.mul_add(b_tile[1], c1);
                    c2 = a_ik.mul_add(b_tile[2], c2);
                    c3 = a_ik.mul_add(b_tile[3], c3);
                }
                let out_tile = &mut mat_c.0[row_off + col_base..row_off + col_base + MAT_TILE];
                out_tile[0] = c0;
                out_tile[1] = c1;
                out_tile[2] = c2;
                out_tile[3] = c3;
            }
        }
    }

    let mut acc = 0u64;
    for &cell in &mat_c.0 {
        acc = mix_checksum(acc, cell.to_bits());
    }
    acc
}

#[inline(always)]
fn relax_pass(src: &[f64; STENCIL_LEN], dst: &mut [f64; STENCIL_LEN]) {
    dst[0] = src[0];
    for i in 1..STENCIL_LAST {
        let left = src[i - 1];
        let center = src[i];
        let right = src[i + 1];
        dst[i] = STENCIL_NEIGHBOR_W.mul_add(left + right, STENCIL_CENTER_W * center);
    }
    dst[STENCIL_LAST] = src[STENCIL_LAST];
}

pub fn bench_jacobi_stencil_1d(seed: u64) -> u64 {
    let mut rng = seed;
    let mut grid_a = AlignedGrid([0.0; STENCIL_LEN]);
    let mut grid_b = AlignedGrid([0.0; STENCIL_LEN]);
    for i in 0..STENCIL_LEN {
        let v = next_signed_f64(&mut rng);
        grid_a.0[i] = v;
        grid_b.0[i] = v;
    }

    let pairs = STENCIL_STEPS / 2;
    for _ in 0..pairs {
        relax_pass(&grid_a.0, &mut grid_b.0);
        relax_pass(&grid_b.0, &mut grid_a.0);
    }

    let mut acc = 0u64;
    for &v in &grid_a.0 {
        acc = mix_checksum(acc, v.to_bits());
    }
    acc
}
