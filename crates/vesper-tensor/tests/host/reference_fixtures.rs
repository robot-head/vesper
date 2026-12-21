//! Feed the native tensor APIs and report raw outputs alongside the checked
//! vectors in fixtures/reference. Vesper evaluates the reference arithmetic.
pub mod verdict;
use verdict::observe;
use vesper_tensor::formats::{quantize_q4_k, Fp8};
use vesper_tensor::host::decode_fp16;
use vesper_tensor::quant::{quantize_q4_0, quantize_q8_0};

macro_rules! fixture {
    ($name:literal) => {
        include_bytes!(concat!("../../fixtures/reference/", $name)).as_slice()
    };
}

const COLS: usize = 1536;

fn f32s(b: &[u8]) -> Vec<f32> {
    b.as_chunks::<4>()
        .0
        .iter()
        .map(|c| f32::from_le_bytes(*c))
        .collect()
}

fn smollm_rows() -> Vec<f32> {
    fixture!("q4k-smollm-blk11-ffn_down.bf16")
        .as_chunks::<2>()
        .0
        .iter()
        .map(|c| f32::from_bits(u32::from(u16::from_le_bytes(*c)) << 16))
        .collect()
}

observe!(q4_k_bytes_equal_llama_cpp, trace, {
    let x = smollm_rows();
    trace.count(x.len());
    trace.bytes(&quantize_q4_k(&x, COLS).unwrap());
    trace.bytes(fixture!("q4k-smollm-blk11-ffn_down.q4k"));
});

observe!(q8_0_and_q4_0_weights_equal_gguf_py, trace, {
    let x = smollm_rows();
    trace.bytes(&quantize_q8_0(&x, COLS).unwrap());
    trace.bytes(fixture!("q8-weights.q8_0"));
    trace.bytes(&quantize_q4_0(&x, COLS).unwrap());
    trace.bytes(fixture!("q8-weights.q4_0"));
});

observe!(q8_activation_dots_match_ggml_generic, trace, {
    let raw = fixture!("q8-activations.f32");
    trace.bytes(raw);
    trace.bytes(fixture!("q8-activations.q8_k"));
    trace.bytes(fixture!("q8-activations.q8_0"));
    for activation in f32s(raw).chunks(COLS) {
        trace.bytes(&quantize_q8_0(activation, COLS).unwrap());
    }
    trace.bytes(fixture!("q4k-smollm-blk11-ffn_down.q4k"));
    trace.bytes(fixture!("q8-dots-q4_k_q8_k.f32"));
    trace.bytes(fixture!("q8-weights.q8_0"));
    trace.bytes(fixture!("q8-dots-q8_0_q8_0.f32"));
    trace.bytes(fixture!("q8-weights.q4_0"));
    trace.bytes(fixture!("q8-dots-q4_0_q8_0.f32"));
    for bits in 0..=u16::MAX {
        trace.count(decode_fp16(bits).to_bits());
    }
});

observe!(gpt2_case_file_is_well_formed, trace, {
    trace.bytes(fixture!("gpt2-cases.bin"));
    trace.bytes(fixture!("gpt2-tokenizer.json"));
});

fn fp8_kinds() -> [(Fp8, &'static str, i32); 2] {
    [(Fp8::E4M3, "e4m3", 8), (Fp8::E5M2, "e5m2", 15)]
}

fn amax(v: impl Iterator<Item = f32>) -> f32 {
    v.fold(0.0f32, |m, x| m.max(x.abs()))
}

observe!(fp8_channel_block_and_mxfp8_codes_equal_ml_dtypes, trace, {
    let x = f32s(fixture!("fp8-input.f32"));
    const BLOCK: usize = 128;
    let n = 2 * BLOCK;
    let file = |kind: &str, what: &str| -> Vec<u8> {
        match (kind, what) {
            ("e4m3", "channel.scales") => fixture!("fp8-channel-e4m3.scales"),
            ("e4m3", "channel.codes") => fixture!("fp8-channel-e4m3.codes"),
            ("e5m2", "channel.scales") => fixture!("fp8-channel-e5m2.scales"),
            ("e5m2", "channel.codes") => fixture!("fp8-channel-e5m2.codes"),
            ("e4m3", "block.scales") => fixture!("fp8-block128-e4m3.scales"),
            ("e4m3", "block.codes") => fixture!("fp8-block128-e4m3.codes"),
            ("e5m2", "block.scales") => fixture!("fp8-block128-e5m2.scales"),
            ("e5m2", "block.codes") => fixture!("fp8-block128-e5m2.codes"),
            ("e4m3", "mx.scales") => fixture!("mxfp8-e4m3.e8m0"),
            ("e4m3", "mx.codes") => fixture!("mxfp8-e4m3.codes"),
            ("e5m2", "mx.scales") => fixture!("mxfp8-e5m2.e8m0"),
            ("e5m2", "mx.codes") => fixture!("mxfp8-e5m2.codes"),
            _ => unreachable!("no fixture {kind} {what}"),
        }
        .to_vec()
    };
    for (fp8, kind, emax) in fp8_kinds() {
        let mx = fp8.max_finite();
        let scale_of = |a: f32| if a > 0.0 { a / mx } else { 1.0 };

        let mut scales = Vec::new();
        let mut codes = Vec::new();
        for row in x.chunks_exact(n) {
            let s = scale_of(amax(row.iter().copied()));
            scales.push(s);
            for &v in row {
                codes.push(fp8.encode_saturating(v / s));
            }
        }
        trace.floats(&scales);
        trace.bytes(&file(kind, "channel.scales"));
        trace.bytes(&codes);
        trace.bytes(&file(kind, "channel.codes"));

        scales.clear();
        for bi in 0..2 {
            for bj in 0..2 {
                let at = |r: usize, c: usize| x[(bi * BLOCK + r) * n + bj * BLOCK + c];
                let s = scale_of(amax((0..BLOCK * BLOCK).map(|i| at(i / BLOCK, i % BLOCK))));
                scales.push(s);
                for i in 0..BLOCK * BLOCK {
                    let (r, c) = (bi * BLOCK + i / BLOCK, bj * BLOCK + i % BLOCK);
                    codes[r * n + c] = fp8.encode_saturating(at(i / BLOCK, i % BLOCK) / s);
                }
            }
        }
        trace.floats(&scales);
        trace.bytes(&file(kind, "block.scales"));
        trace.bytes(&codes);
        trace.bytes(&file(kind, "block.codes"));

        const MICRO_BLOCK: usize = 32;
        const BIAS: i32 = 127;
        let mut maxima = Vec::new();
        let mut exponents = Vec::new();
        let mut decoded = Vec::new();
        codes.clear();
        for blk in x.chunks(MICRO_BLOCK) {
            let a = amax(blk.iter().copied());
            maxima.push(a);
            let e = if a == 0.0 {
                -BIAS
            } else {
                (((a.to_bits() >> (f32::MANTISSA_DIGITS - 1)) & u32::from(u8::MAX)) as i32
                    - BIAS
                    - emax)
                    .clamp(-BIAS, BIAS)
            };
            exponents.push((e + BIAS) as u8);
            let unit = 2f64.powi(e);
            for &v in blk {
                let code = fp8.encode_saturating((f64::from(v) / unit) as f32);
                codes.push(code);
                decoded.push(f64::from(fp8.decode(code)) * unit);
            }
        }
        trace.floats(&maxima);
        trace.bytes(&exponents);
        trace.bytes(&file(kind, "mx.scales"));
        trace.bytes(&codes);
        trace.bytes(&file(kind, "mx.codes"));
        for x in decoded {
            trace.num(x.to_bits());
        }
    }
});
