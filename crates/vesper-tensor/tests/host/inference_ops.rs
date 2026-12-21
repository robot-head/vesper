//! Exercise each kernel and send inputs, outputs and typed errors to Vesper.
pub mod verdict;
use verdict::observe;
use vesper_tensor::attention::{paged_gqa_attention, AttentionMode, AttentionShape};
use vesper_tensor::host::decode_fp16;
use vesper_tensor::kv::{KvConfig, KvFormat, KvPool};
use vesper_tensor::ops::{argmax, rms_norm, rope, silu, softmax, swiglu, swiglu_matvec};
use vesper_tensor::quant::{
    decode_bf16, encode_bf16, encode_fp16, quantize_q4_0, quantize_q8_0, Matrix, WeightFormat,
};

/// Deterministic xorshift values in [-1, 1).
fn values(seed: u64, n: usize) -> Vec<f32> {
    let mut s = seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1;
    (0..n)
        .map(|_| {
            s ^= s << 13;
            s ^= s >> 7;
            s ^= s << 17;
            ((s >> 40) as f32 / (1u64 << 23) as f32) - 1.0
        })
        .collect()
}

observe!(rms_norm_hand_value_and_f64_reference, trace, {
    // x = [3, 4]: mean square 12.5, so x / sqrt(12.5 + eps).
    let mut out = [0.0f32; 2];
    rms_norm(&mut out, &[3.0, 4.0], &[1.0, 2.0], 1e-5).unwrap();
    trace.floats(&out);
    for n in [1, 7, 64, 172] {
        let x = values(n as u64, n);
        let w = values(n as u64 + 99, n);
        trace.floats(&x);
        trace.floats(&w);
        let mut out = vec![0.0; n];
        rms_norm(&mut out, &x, &w, 1e-5).unwrap();
        trace.floats(&out);
    }
    let mut out = [0.0f32; 2];
    trace.push(rms_norm(&mut out, &[1.0], &[1.0], 1e-5));
    trace.push(rms_norm(&mut out, &[1.0, 1.0], &[1.0, 1.0], 0.0));
});

observe!(rope_matches_f64_rotation_and_rejects_odd_widths, trace, {
    // Position 0 is the identity.
    let mut x = values(1, 16);
    let original = x.clone();
    rope(&mut x, 8, 0, 10_000.0).unwrap();
    trace.floats(&x);
    trace.floats(&original);
    // Hand value: head_dim 2, pair 0 has frequency 1, angle = position.
    let mut x = [1.0f32, 0.0];
    rope(&mut x, 2, 1, 10_000.0).unwrap();
    trace.floats(&x);
    for (head_dim, pos) in [(8, 3), (16, 100), (8, 511)] {
        let mut x = values(head_dim as u64 * 7 + pos as u64, head_dim * 3);
        trace.floats(&x);
        rope(&mut x, head_dim, pos, 10_000.0).unwrap();
        trace.floats(&x);
    }
    trace.flag(rope(&mut [0.0; 6], 3, 1, 10_000.0).is_err());
    trace.flag(rope(&mut [0.0; 6], 4, 1, 10_000.0).is_err());
});

observe!(silu_swiglu_softmax_argmax, trace, {
    trace.count(silu(0.0).to_bits());
    for v in [-6.0f32, -1.0, 0.5, 2.0, 9.0] {
        trace.count(silu(v).to_bits());
    }
    let mut gate = vec![1.0f32, -2.0, 3.0];
    swiglu(&mut gate, &[2.0, 0.5, -1.0]).unwrap();
    trace.floats(&gate);

    let mut x = vec![1.0f32, 2.0, 3.0, 1000.0, -1000.0];
    softmax(&mut x).unwrap();
    trace.floats(&x);
    let mut x = vec![0.0f32, 1.0f32.ln(), 2.0f32.ln()];
    softmax(&mut x).unwrap();
    trace.floats(&x);
    trace.push(softmax(&mut []));
    trace.push(softmax(&mut [f32::NAN]));
    trace.push(softmax(&mut [0.0, f32::NAN]));
    trace.push(softmax(&mut [f32::INFINITY, 0.0]));

    trace.count(argmax(&[1.0, 5.0, 5.0, -1.0]).unwrap());
    trace.push(argmax(&[f32::NAN]));
});

observe!(fused_swiglu_matvec_is_bit_identical_to_unfused, trace, {
    for format in [WeightFormat::F32, WeightFormat::Q8_0, WeightFormat::Q4_0] {
        let w1 = Matrix::f32(5, 64, values(11, 320))
            .unwrap()
            .quantize(format)
            .unwrap();
        let w3 = Matrix::f32(5, 64, values(12, 320))
            .unwrap()
            .quantize(format)
            .unwrap();
        let x = values(13, 64);
        let (mut a, mut b, mut fused) = (vec![0.0; 5], vec![0.0; 5], vec![0.0; 5]);
        w1.matvec(&x, &mut a).unwrap();
        w3.matvec(&x, &mut b).unwrap();
        swiglu(&mut a, &b).unwrap();
        swiglu_matvec(&w1, &w3, &x, &mut fused).unwrap();
        trace.floats(&a);
        trace.floats(&fused);
    }
});

observe!(
    fp16_encoder_round_trips_and_rounds_midpoints_to_even,
    trace,
    {
        for bits in 0..=u16::MAX {
            let v = decode_fp16(bits);
            let encoded = encode_fp16(v);
            trace.count(encoded);
            trace.count(decode_fp16(encoded).to_bits());
        }
        // Every midpoint between adjacent positive finite halves is exact in f32;
        // it must round to the even neighbour, and one f32 ulp either side to the
        // nearer neighbour.
        for low in 0u16..0x7bff {
            let (a, b) = (decode_fp16(low), decode_fp16(low + 1));
            let mid = ((f64::from(a) + f64::from(b)) / 2.0) as f32;
            trace.count(mid.to_bits());
            trace.count(encode_fp16(mid));
            trace.count(encode_fp16(f32::from_bits(mid.to_bits() - 1)));
            trace.count(encode_fp16(f32::from_bits(mid.to_bits() + 1)));
            trace.count(encode_fp16(-mid));
        }
        trace.count(encode_fp16(65_520.0)); // rounds past the largest half
        trace.count(encode_fp16(65_519.0));
        trace.count(encode_fp16(1e-9));
        trace.count(encode_fp16(f32::NEG_INFINITY));
    }
);

observe!(bf16_round_to_nearest_even, trace, {
    trace.count(encode_bf16(1.0));
    // 1 + 2^-8 is exactly halfway between 1 and 1 + 2^-7: ties to even (1.0).
    trace.count(encode_bf16(1.0 + 2f32.powi(-8)));
    trace.count(encode_bf16(1.0 + 3.0 * 2f32.powi(-8)));
    trace.count(encode_bf16(f32::from_bits(0x3f80_8001)));
    trace.count(decode_bf16(encode_bf16(f32::NAN)).to_bits());
    trace.count(encode_bf16(f32::MAX)); // overflow rounds to infinity
    for v in values(5, 1000) {
        trace.count(v.to_bits());
        trace.count(decode_bf16(encode_bf16(v)).to_bits());
    }
});

observe!(q8_0_and_q4_0_blocks_dequantize_to_hand_values, trace, {
    // Q8_0: scale 0.5 (0x3800), q = [-128, -1, 0, 1, 127, 2, ...].
    let mut block = vec![0x00, 0x38];
    let qs: Vec<i8> = (0..32).map(|i| [-128, -1, 0, 1, 127][i % 5]).collect();
    block.extend(qs.iter().map(|q| *q as u8));
    let m = Matrix::quantized(WeightFormat::Q8_0, 1, 32, block).unwrap();
    let mut row = vec![0.0; 32];
    m.dequantize_row(0, &mut row).unwrap();
    trace.floats(&row);
    // Q4_0: scale -2 (0xc000); byte j = low nibble (element j) | high (j+16).
    let mut block = vec![0x00, 0xc0];
    block.extend((0..16u8).map(|j| j | ((15 - j) << 4)));
    let m = Matrix::quantized(WeightFormat::Q4_0, 1, 32, block).unwrap();
    m.dequantize_row(0, &mut row).unwrap();
    trace.floats(&row);
    // Typed rejections.
    trace.flag(Matrix::quantized(WeightFormat::Q4_0, 1, 33, vec![0; 18]).is_err());
    trace.flag(Matrix::quantized(WeightFormat::Q8_0, 1, 32, vec![0; 33]).is_err());
    let mut nan_scale = vec![0x00, 0x7e];
    nan_scale.extend([0u8; 16]);
    trace.push(Matrix::quantized(WeightFormat::Q4_0, 1, 32, nan_scale));
    trace.flag(quantize_q8_0(&[0.0; 31], 31).is_err());
    trace.push(quantize_q4_0(&[f32::INFINITY; 32], 32));
});

observe!(quantizers_follow_the_ggml_reference_rules, trace, {
    let x: Vec<f32> = (0..32).map(|i| (i as f32 - 12.0) / 4.0).collect(); // max |x| = 19/4
    let q8 = quantize_q8_0(&x, 32).unwrap();
    trace.bytes(&q8);
    trace.count(encode_fp16(4.75 / 127.0));
    let q4 = quantize_q4_0(&x, 32).unwrap();
    trace.bytes(&q4);
    trace.count(encode_fp16(4.75 / -8.0));
    let m = Matrix::quantized(WeightFormat::Q4_0, 1, 32, q4).unwrap();
    let mut row = vec![0.0; 32];
    m.dequantize_row(0, &mut row).unwrap();
    trace.floats(&row);
});

observe!(
    quantized_matvec_matches_f64_reference_over_dequantized_weights,
    trace,
    {
        for format in [WeightFormat::Q8_0, WeightFormat::Q4_0] {
            for (rows, cols) in [(1, 32), (3, 64), (17, 96)] {
                let w = Matrix::f32(
                    rows,
                    cols,
                    values(rows as u64 * 31 + cols as u64, rows * cols),
                )
                .unwrap()
                .quantize(format)
                .unwrap();
                let x = values(77, cols);
                let mut out = vec![0.0; rows];
                w.matvec(&x, &mut out).unwrap();
                let mut row = vec![0.0; cols];
                trace.floats(&x);
                trace.floats(&out);
                for r in 0..rows {
                    w.dequantize_row(r, &mut row).unwrap();
                    trace.floats(&row);
                }
            }
        }
        let w = Matrix::f32(2, 32, vec![0.0; 64]).unwrap();
        trace.flag(w.matvec(&[0.0; 31], &mut [0.0; 2]).is_err());
    }
);

observe!(
    paged_gqa_attention_matches_contiguous_reference_across_pages,
    trace,
    {
        let shape = AttentionShape {
            query_heads: 8,
            kv_heads: 2,
            head_dim: 4,
        };
        for format in [KvFormat::F32, KvFormat::Bf16] {
            let mut pool = KvPool::with_format(
                KvConfig {
                    heads: 2,
                    head_dim: 4,
                    pages: 3,
                    max_sequences: 1,
                    max_tokens_per_sequence: 48,
                    max_bytes: 1 << 16,
                },
                format,
            )
            .unwrap();
            let mut seq = pool.begin().unwrap();
            for pos in 0..48 {
                let mut k = values(1000 + pos as u64, 8);
                let mut v = values(2000 + pos as u64, 8);
                if format == KvFormat::Bf16 {
                    // The reference sees exactly the stored (rounded) values.
                    for x in k.iter_mut().chain(v.iter_mut()) {
                        *x = decode_bf16(encode_bf16(*x * 3.0));
                    }
                    let enc = |xs: &[f32]| -> Vec<u8> {
                        xs.iter()
                            .flat_map(|x| encode_bf16(*x).to_le_bytes())
                            .collect()
                    };
                    let (kb, vb) = (enc(&k), enc(&v));
                    let step = |bytes| vesper_tensor::kv::Bf16Step {
                        heads: 2,
                        head_dim: 4,
                        bytes,
                    };
                    trace.push(pool.append_f32(&mut seq, pos, &k, &v));
                    pool.append(&mut seq, pos, step(&kb), step(&vb)).unwrap();
                } else {
                    for x in k.iter_mut() {
                        *x *= 3.0;
                    }
                    pool.append_f32(&mut seq, pos, &k, &v).unwrap();
                }
                trace.floats(&k);
                trace.floats(&v);
                let tokens = pos + 1;
                if ![1, 15, 16, 17, 32, 33, 48].contains(&tokens) {
                    continue;
                }
                let q = values(3000 + pos as u64, 32);
                trace.floats(&q);
                for mode in [AttentionMode::TwoPass, AttentionMode::Online] {
                    let mut scores = vec![0.0; 8 * 48];
                    let mut out = vec![0.0; 32];
                    paged_gqa_attention(&pool, &seq, shape, &q, &mut scores, &mut out, mode)
                        .unwrap();
                    trace.floats(&out);
                }
            }
            trace.count(pool.page_count(&seq).unwrap());
            let mut out = vec![0.0; 32];
            let bad = AttentionShape {
                query_heads: 3,
                ..shape
            };
            trace.flag(
                paged_gqa_attention(
                    &pool,
                    &seq,
                    bad,
                    &[0.0; 12],
                    &mut [],
                    &mut out[..12],
                    AttentionMode::Online,
                )
                .is_err(),
            );
            let wrong_kv = AttentionShape {
                kv_heads: 4,
                head_dim: 2,
                ..shape
            };
            trace.flag(
                paged_gqa_attention(
                    &pool,
                    &seq,
                    wrong_kv,
                    &[0.0; 16],
                    &mut [],
                    &mut out[..16],
                    AttentionMode::Online,
                )
                .is_err(),
            );
            // TwoPass needs score scratch for every head and token.
            trace.flag(
                paged_gqa_attention(
                    &pool,
                    &seq,
                    shape,
                    &[0.0; 32],
                    &mut [0.0; 10],
                    &mut out,
                    AttentionMode::TwoPass,
                )
                .is_err(),
            );
            pool.release(seq).unwrap();
            trace.count(pool.stats().allocated_pages);
        }
    }
);

observe!(
    attention_rejects_empty_sequences_and_foreign_handles,
    trace,
    {
        let config = KvConfig {
            heads: 1,
            head_dim: 2,
            pages: 1,
            max_sequences: 1,
            max_tokens_per_sequence: 16,
            max_bytes: 1024,
        };
        let shape = AttentionShape {
            query_heads: 1,
            kv_heads: 1,
            head_dim: 2,
        };
        let pool = KvPool::with_format(config, KvFormat::F32).unwrap();
        let mut other = KvPool::with_format(config, KvFormat::F32).unwrap();
        let mut seq = other.begin().unwrap();
        let mut out = [0.0; 2];
        trace.flag(
            paged_gqa_attention(
                &other,
                &seq,
                shape,
                &[1.0, 1.0],
                &mut [],
                &mut out,
                AttentionMode::Online,
            )
            .is_err(),
        );
        other
            .append_f32(&mut seq, 0, &[1.0, 2.0], &[3.0, 4.0])
            .unwrap();
        trace.push(paged_gqa_attention(
            &pool,
            &seq,
            shape,
            &[1.0, 1.0],
            &mut [],
            &mut out,
            AttentionMode::Online,
        ));
        paged_gqa_attention(
            &other,
            &seq,
            shape,
            &[1.0, 1.0],
            &mut [],
            &mut out,
            AttentionMode::Online,
        )
        .unwrap();
        trace.floats(&out);
        trace.push(other.append_f32(&mut seq, 1, &[1.0], &[1.0]));
        other.release(seq).unwrap();
    }
);
