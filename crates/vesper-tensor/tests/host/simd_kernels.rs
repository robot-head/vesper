//! `std::arch` kernels against their scalar references: the SIMD dot product
//! equals the portable eight-lane emulation bit for bit, element-wise kernels
//! equal the scalar loops bit for bit, and every matrix format's SIMD
//! matvec/matmul equals the emulation over its dequantized rows.
pub mod verdict;
use verdict::observe;
#[path = "../common/mod.rs"]
mod common;

use vesper_tensor::attention::{AttentionMode, AttentionShape, paged_gqa_attention_with};
use vesper_tensor::kv::{KvConfig, KvFormat, KvPool};
use vesper_tensor::quant::{Matrix, WeightFormat};
use vesper_tensor::simd::{self, ByteElements, DotAcc, Kernel};

observe!(
    simd_dot_equals_the_lane_emulation_and_scalar_is_sequential,
    trace,
    {
        eprintln!("SIMD ISA on this host: {:?}", simd::simd_isa());
        let mut rng = common::Rng(11);
        for len in 0..=300 {
            let a = rng.vec(len, 3.0);
            let b = rng.vec(len, 3.0);
            let simd_dot = simd::dot(Kernel::Simd, &a, &b);
            trace.floats(&a);
            trace.floats(&b);
            trace.count(simd_dot.to_bits());
            trace.count(simd::lanes_reference_dot(&a, &b).to_bits());
            trace.count(simd::dot(Kernel::Scalar, &a, &b).to_bits());
            // Feeding the same accumulator in pieces of multiples of eight is
            // identical to one call.
            if len >= 16 {
                let mut acc = DotAcc::ZERO;
                simd::dot_acc(Kernel::Simd, &mut acc, &a[..8], &b[..8]);
                simd::dot_acc(Kernel::Simd, &mut acc, &a[8..16], &b[8..16]);
                simd::dot_acc(Kernel::Simd, &mut acc, &a[16..], &b[16..]);
                trace.count(acc.finish(Kernel::Simd).to_bits());
            }
            // Byte operands: little-endian FP32 and BF16.
            let f32_bytes: Vec<u8> = b.iter().flat_map(|v| v.to_le_bytes()).collect();
            let bf16: Vec<u16> = b.iter().map(|v| (v.to_bits() >> 16) as u16).collect();
            let bf16_bytes: Vec<u8> = bf16.iter().flat_map(|v| v.to_le_bytes()).collect();
            let bf16_vals: Vec<f32> = bf16
                .iter()
                .map(|v| f32::from_bits(u32::from(*v) << 16))
                .collect();
            for kernel in [Kernel::Scalar, Kernel::Simd] {
                let mut acc = DotAcc::ZERO;
                simd::dot_acc_bytes(kernel, &mut acc, &a, &f32_bytes, ByteElements::F32Le);
                trace.count(acc.finish(kernel).to_bits());
                trace.count(simd::dot(kernel, &a, &b).to_bits());
                let mut acc = DotAcc::ZERO;
                simd::dot_acc_bytes(kernel, &mut acc, &a, &bf16_bytes, ByteElements::Bf16Le);
                trace.count(acc.finish(kernel).to_bits());
                trace.count(simd::dot(kernel, &a, &bf16_vals).to_bits());
            }
            // AXPY and scale: one rounding per element, so identical.
            for (bytes, vals, e) in [
                (&f32_bytes, &b, ByteElements::F32Le),
                (&bf16_bytes, &bf16_vals, ByteElements::Bf16Le),
            ] {
                let mut x = a.clone();
                let mut y = a.clone();

                simd::axpy(Kernel::Simd, &mut x, 0.37, vals);
                simd::axpy_bytes(Kernel::Simd, &mut y, 0.37, bytes, e);

                trace.floats(&x);
                trace.floats(&y);
            }
        }
    }
);

observe!(
    every_format_simd_matvec_and_matmul_follow_their_references,
    trace,
    {
        let mut rng = common::Rng(5);
        let rows = 9;
        for (format, cols) in [
            (WeightFormat::F32, 300),
            (WeightFormat::F16, 77),
            (WeightFormat::Bf16, 64),
            (WeightFormat::Q8_0, 96),
            (WeightFormat::Q4_0, 64),
            (WeightFormat::Q4K, 512),
            (WeightFormat::Mxfp4, 128),
            (WeightFormat::F8E4M3, 270),
            (WeightFormat::F8E5M2, 33),
        ] {
            let m = Matrix::f32(rows, cols, rng.vec(rows * cols, 1.0))
                .unwrap()
                .quantize(format)
                .unwrap();
            let n = 5;
            let xs = rng.vec(n * cols, 2.0);
            let dense = m.to_f32().unwrap();
            for kernel in [Kernel::Scalar, Kernel::Simd] {
                let mut accs = vec![DotAcc::ZERO; n];
                let mut batched = vec![0.0; n * rows];
                m.matmul_with(kernel, &xs, &mut batched, &mut accs).unwrap();
                for t in 0..n {
                    let x = &xs[t * cols..(t + 1) * cols];
                    let mut out = vec![0.0; rows];
                    m.matvec_with(kernel, x, &mut out).unwrap();
                    trace.floats(&out);
                    trace.floats(&batched[t * rows..(t + 1) * rows]);
                    for r in 0..rows {
                        let w = &dense[r * cols..(r + 1) * cols];
                        let reference = match kernel {
                            Kernel::Simd => simd::lanes_reference_dot(w, x),
                            Kernel::Scalar => simd::dot(Kernel::Scalar, w, x),
                        };
                        trace.count(reference.to_bits());
                    }
                }
            }
            let mut accs = vec![DotAcc::ZERO; 2];
            trace.flag(
                m.matmul_with(Kernel::Simd, &xs, &mut [0.0; 3], &mut accs)
                    .is_err(),
            );
            trace.flag(
                m.matmul_with(Kernel::Simd, &xs[..0], &mut [], &mut [])
                    .is_err(),
            );
        }
    }
);

observe!(
    simd_paged_attention_is_close_to_scalar_and_causal_limits_are_exact,
    trace,
    {
        let mut rng = common::Rng(3);
        let shape = AttentionShape {
            query_heads: 8,
            kv_heads: 2,
            head_dim: 24,
        };
        for format in [KvFormat::F32, KvFormat::Bf16] {
            let config = KvConfig {
                heads: 2,
                head_dim: 24,
                pages: 8,
                max_sequences: 2,
                max_tokens_per_sequence: 64,
                max_bytes: 1 << 20,
            };
            let mut pool = KvPool::with_format(config, format).unwrap();
            let mut short = pool.begin().unwrap();
            let mut long = pool.begin().unwrap();
            let steps: Vec<(Vec<f32>, Vec<f32>)> = (0..40)
                .map(|_| (rng.vec(48, 1.0), rng.vec(48, 1.0)))
                .collect();
            for (i, (k, v)) in steps.iter().enumerate() {
                let encode = |x: &[f32]| -> Vec<u8> {
                    x.iter()
                        .flat_map(|v| vesper_tensor::quant::encode_bf16(*v).to_le_bytes())
                        .collect()
                };
                for (seq, limit) in [(&mut short, 21), (&mut long, 40)] {
                    if i < limit {
                        match format {
                            KvFormat::F32 => pool.append_f32(seq, i, k, v).unwrap(),
                            KvFormat::Bf16 => {
                                let (k, v) = (encode(k), encode(v));
                                let step = |bytes| vesper_tensor::kv::Bf16Step {
                                    heads: 2,
                                    head_dim: 24,
                                    bytes,
                                };
                                pool.append(seq, i, step(&k), step(&v)).unwrap();
                            }
                        }
                    }
                }
            }
            let q = rng.vec(8 * 24, 1.0);
            let mut scores = vec![0.0; 8 * 64];
            for mode in [AttentionMode::TwoPass, AttentionMode::Online] {
                let run = |seq, kernel, visible| {
                    let mut out = vec![0.0; 8 * 24];
                    let mut scores = scores.clone();
                    paged_gqa_attention_with(
                        &pool,
                        seq,
                        shape,
                        &q,
                        &mut scores,
                        &mut out,
                        mode,
                        kernel,
                        visible,
                    )
                    .unwrap();
                    out
                };
                for kernel in [Kernel::Scalar, Kernel::Simd] {
                    // Attending the first 21 of 40 tokens equals a 21-token sequence.
                    trace.floats(&run(&long, kernel, Some(21)));
                    trace.floats(&run(&short, kernel, None));
                    trace.floats(&run(&long, kernel, Some(40)));
                    trace.floats(&run(&long, kernel, None));
                }
                let scalar = run(&long, Kernel::Scalar, None);
                let simd = run(&long, Kernel::Simd, None);

                trace.floats(&scalar);
                trace.floats(&simd);
                let mut out = vec![0.0; 8 * 24];
                trace.flag(
                    paged_gqa_attention_with(
                        &pool,
                        &long,
                        shape,
                        &q,
                        &mut scores,
                        &mut out,
                        mode,
                        Kernel::Simd,
                        Some(41),
                    )
                    .is_err(),
                );
                trace.flag(
                    paged_gqa_attention_with(
                        &pool,
                        &long,
                        shape,
                        &q,
                        &mut scores,
                        &mut out,
                        mode,
                        Kernel::Simd,
                        Some(0),
                    )
                    .is_err(),
                );
            }
            pool.release(short).unwrap();
            pool.release(long).unwrap();
        }
    }
);
