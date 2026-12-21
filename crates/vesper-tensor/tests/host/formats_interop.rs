//! Q4_K, MXFP4, FP8, F16/BF16, Q8_0 and Q4_0 against independent
//! implementations: the fixtures in fixtures/ were written by gguf-py 0.19.0
//! (llama.cpp's Python package), safetensors 0.8.0 and ml_dtypes 0.6.0.
//! `aspect crate tensor make-interop` reproduces the fixtures from the
//! independently generated inputs in fixtures/interop-source.json.
pub mod verdict;
use verdict::observe;
use vesper_tensor::formats::{self, Fp8};
use vesper_tensor::gguf::{GgmlType, Gguf, Value};
use vesper_tensor::quant::{self, Matrix, WeightFormat};
use vesper_tensor::safetensors::SafeTensors;

const INTEROP: &[u8] = include_bytes!("../../fixtures/interop.gguf");
const EXPECTED: &[u8] = include_bytes!("../../fixtures/interop-expected.safetensors");

fn expected() -> SafeTensors {
    SafeTensors::from_vec(EXPECTED.to_vec()).unwrap()
}
fn f32s(trace: &mut verdict::Trace, st: &SafeTensors, name: &str) -> Vec<f32> {
    let info = st.get(name).unwrap_or_else(|| panic!("{name}"));
    trace.push(info.dtype);
    st.bytes(info)
        .as_chunks::<4>()
        .0
        .iter()
        .map(|b| f32::from_le_bytes(*b))
        .collect()
}
fn u8s(trace: &mut verdict::Trace, st: &SafeTensors, name: &str) -> Vec<u8> {
    let info = st.get(name).unwrap_or_else(|| panic!("{name}"));
    trace.push(info.dtype);
    st.bytes(info).to_vec()
}

observe!(gguf_py_metadata_parses_exactly, trace, {
    let g = Gguf::from_vec(INTEROP.to_vec()).unwrap();
    trace.count(g.version());
    trace.count(g.alignment());
    trace.push(g.get("general.architecture").and_then(Value::as_str));
    trace.push(g.get("interop.string").and_then(Value::as_str));
    trace.push(g.get("interop.u32"));
    trace.push(g.get("interop.i32"));
    trace.push(g.get("interop.f32"));
    trace.push(g.get("interop.bool"));
    trace.push(g.get("interop.u64"));
    let strings: Vec<&str> = g
        .get("interop.strings")
        .and_then(Value::as_array)
        .unwrap()
        .iter()
        .map(|v| v.as_str().unwrap())
        .collect();
    trace.push(strings);
    let ints: Vec<u64> = g
        .get("interop.ints")
        .and_then(Value::as_array)
        .unwrap()
        .iter()
        .map(|v| v.as_u64().unwrap())
        .collect();
    trace.push(ints);
    let types: Vec<(String, GgmlType)> =
        g.tensors().iter().map(|t| (t.name.clone(), t.ty)).collect();
    trace.push(types);
});

observe!(
    every_gguf_py_tensor_dequantizes_bit_identically_to_gguf_py,
    trace,
    {
        let g = Gguf::from_vec(INTEROP.to_vec()).unwrap();
        let st = expected();
        for name in ["f32", "f16", "bf16", "q8_0", "q4_0", "mxfp4", "q4_k"] {
            let m = g.matrix(name).unwrap();
            let ours = m.to_f32().unwrap();
            let golden = f32s(&mut trace, &st, &format!("dequant.{name}"));
            trace.floats(&ours);
            trace.floats(&golden);
            // Row-wise decoding agrees with whole-matrix decoding.
            let mut row = vec![0.0; m.cols()];
            m.dequantize_row(m.rows() - 1, &mut row).unwrap();
            trace.floats(&row);
            trace.floats(&ours[(m.rows() - 1) * m.cols()..]);
        }
        let golden = f32s(&mut trace, &st, "dequant.vec");
        trace.floats(&g.vector("vec").unwrap());
        trace.floats(&golden);
        trace.push(g.matrix("mxfp4").unwrap().format());
        trace.push(g.matrix("q4_k").unwrap().format());
    }
);

observe!(our_quantizers_produce_gguf_py_bytes, trace, {
    let st = expected();
    for (name, format, cols) in [
        ("q8_0", WeightFormat::Q8_0, 64),
        ("q4_0", WeightFormat::Q4_0, 64),
        ("mxfp4", WeightFormat::Mxfp4, 64),
        ("bf16", WeightFormat::Bf16, 8),
    ] {
        let source = f32s(&mut trace, &st, &format!("source.{name}"));
        let rows = source.len() / cols;
        let ours = Matrix::f32(rows, cols, source)
            .unwrap()
            .quantize(format)
            .unwrap();
        let golden = u8s(&mut trace, &st, &format!("bytes.{name}"));
        trace.bytes(ours.raw_bytes().unwrap());
        trace.bytes(&golden);
    }
});

observe!(fp8_codes_match_ml_dtypes, trace, {
    let st = expected();
    for (fp8, name) in [(Fp8::E4M3, "e4m3"), (Fp8::E5M2, "e5m2")] {
        let table = f32s(&mut trace, &st, &format!("fp8.{name}.decoded"));
        for code in 0..=255u8 {
            let ours = fp8.decode(code);
            let theirs = table[code as usize];
            trace.count(ours.to_bits());
            trace.count(theirs.to_bits());
        }
        let inputs = f32s(&mut trace, &st, &format!("fp8.{name}.inputs"));
        let encoded = u8s(&mut trace, &st, &format!("fp8.{name}.encoded"));
        trace.count(inputs.len());
        trace.bytes(
            &inputs
                .iter()
                .map(|x| fp8.encode_saturating(*x))
                .collect::<Vec<_>>(),
        );
        trace.bytes(&encoded);
        // A tensor that safetensors itself stored with the FP8 dtype.
        let info = st.get(&format!("fp8.{name}.as_dtype")).unwrap();
        trace.push(info.dtype);
        trace.bytes(st.bytes(info));
        trace.bytes(&encoded[..16]);
    }
    trace.count(Fp8::E4M3.encode_saturating(1e6));
    trace.count(Fp8::E4M3.encode_saturating(-1e6));
    trace.count(Fp8::E5M2.encode_saturating(f32::INFINITY));
    trace.count(
        Fp8::E4M3
            .decode(Fp8::E4M3.encode_saturating(f32::NAN))
            .to_bits(),
    );
});

observe!(q4_k_quantizer_reconstructs_within_its_stored_step, trace, {
    let mut seed = 7u64;
    let mut next = || {
        seed = seed
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        ((seed >> 40) as f32 / (1u64 << 24) as f32) * 2.0 - 1.0
    };
    let data: Vec<f32> = (0..4 * 512)
        .map(|i| next() * (1.0 + (i % 7) as f32))
        .collect();
    let m = Matrix::f32(4, 512, data.clone()).unwrap();
    let q = m.quantize(WeightFormat::Q4K).unwrap();
    trace.count(q.payload_bytes());
    let back = q.to_f32().unwrap();
    trace.floats(&data);
    trace.floats(&back);
    // Rejections: alignment and non-finite block scales.
    trace.push(
        Matrix::f32(1, 32, vec![0.0; 32])
            .unwrap()
            .quantize(WeightFormat::Q4K),
    );
    let mut bad = q.raw_bytes().unwrap().to_vec();
    bad[0..2].copy_from_slice(&0x7c00u16.to_le_bytes());
    trace.push(Matrix::quantized(WeightFormat::Q4K, 4, 512, bad));
});

observe!(mxfp4_and_fp8_round_trips_and_rejections, trace, {
    // MXFP4 represents E2M1 values times a power of two exactly.
    let exact: Vec<f32> = (0..32)
        .map(|i| {
            [0.0, 0.5, 1.0, 1.5, 2.0, 3.0, 4.0, 6.0][i % 8] * if i % 3 == 0 { -1.0 } else { 1.0 }
        })
        .collect();
    let m = Matrix::f32(1, 32, exact.clone()).unwrap();
    let q = m.quantize(WeightFormat::Mxfp4).unwrap();
    trace.count(q.raw_bytes().unwrap()[0]); // amax 6: floor(log2) - 2 + 127
    trace.floats(&q.to_f32().unwrap());
    trace.floats(&exact);
    let mut nan = q.raw_bytes().unwrap().to_vec();
    nan[0] = 0xff;
    trace.push(Matrix::quantized(WeightFormat::Mxfp4, 1, 32, nan));
    trace.count(formats::e8m0_half(0).to_bits()); // 2^-128
    trace.count(formats::e8m0_half(1).to_bits()); // 2^-127
    trace.count(formats::e8m0_half(254).to_bits()); // 2^126

    for format in [WeightFormat::F8E4M3, WeightFormat::F8E5M2] {
        let data: Vec<f32> = (0..96).map(|i| (i as f32 - 40.0) * 0.37).collect();
        let q = Matrix::f32(3, 32, data.clone())
            .unwrap()
            .quantize(format)
            .unwrap();
        trace.floats(&data);
        trace.floats(&q.to_f32().unwrap());
        trace.count(q.scale().to_bits());
        // NaN and infinity codes, zero or non-finite scales are rejected.
        let bytes = q.raw_bytes().unwrap().to_vec();
        let mut nan = bytes.clone();
        nan[5] = 0x7f;
        trace.push(Matrix::from_bytes(
            format,
            3,
            32,
            vesper_tensor::mmap::WeightBytes::Owned(nan),
            1.0,
        ));
        for scale in [0.0, -1.0, f32::NAN, f32::INFINITY] {
            trace.push(Matrix::from_bytes(
                format,
                3,
                32,
                vesper_tensor::mmap::WeightBytes::Owned(bytes.clone()),
                scale,
            ));
        }
    }
    trace.push(Matrix::from_bytes(
        WeightFormat::Q8_0,
        1,
        32,
        vesper_tensor::mmap::WeightBytes::Owned(vec![0; 34]),
        2.0,
    ));
    trace.count(Fp8::E5M2.decode(0x7c).to_bits());
    trace.flag(Fp8::E5M2.is_finite_code(0x7c));
});

observe!(
    every_format_rejects_misaligned_and_wrong_length_rows,
    trace,
    {
        for format in [
            WeightFormat::Q8_0,
            WeightFormat::Q4_0,
            WeightFormat::Q4K,
            WeightFormat::Mxfp4,
        ] {
            let cols = format.block_elements() + 1;
            trace.push(Matrix::quantized(format, 1, cols, vec![0; 1024]));
        }
        for format in [
            WeightFormat::F32,
            WeightFormat::F16,
            WeightFormat::Bf16,
            WeightFormat::F8E4M3,
            WeightFormat::Q4K,
        ] {
            let cols = format.block_elements();
            let n = format.row_bytes(cols).unwrap();
            trace.push(Matrix::quantized(format, 2, cols, vec![0; n]));
            trace.flag(Matrix::quantized(format, 2, cols, vec![0; 2 * n]).is_ok());
        }
        // Existing Q4_0 layout helpers still agree with the generic decoder.
        let mut block = [0u8; quant::Q4_0_BYTES];
        block[0..2].copy_from_slice(&quant::encode_fp16(0.5).to_le_bytes());
        block[2] = 0x9f;
        let mut out = [0.0f32; 32];
        quant::dequantize_q4_0_block(&block, &mut out);
        let m = Matrix::quantized(WeightFormat::Q4_0, 1, 32, block.to_vec()).unwrap();
        trace.floats(&m.to_f32().unwrap());
        trace.floats(&out);
    }
);
