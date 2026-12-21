//! End-to-end greedy generation with the public stories260K checkpoint
//! (see models/README.md for provenance and licence).
pub mod verdict;
use verdict::observe;
use vesper_tensor::attention::AttentionMode;
use vesper_tensor::kv::KvFormat;
use vesper_tensor::llama::{generate_greedy, leaked_sessions, KvCache, Model, Tokenizer, BOS};
use vesper_tensor::quant::WeightFormat;

const MODEL: &[u8] = include_bytes!("../../models/stories260K.bin");
const TOKENIZER: &[u8] = include_bytes!("../../models/tok512.bin");
/// llama2.c `test_all.py` `expected_stdout`: `run.c -t 0.0 -n 200` output.
const EXPECTED: &[u8] = include_bytes!("../../models/stories260K-greedy-200.txt");

fn load() -> (Model, Tokenizer) {
    let model = Model::from_llama2c(MODEL).unwrap();
    let tokenizer = Tokenizer::from_llama2c(TOKENIZER, model.config().vocab).unwrap();
    (model, tokenizer)
}

fn generate(
    trace: &mut verdict::Trace,
    model: &Model,
    format: KvFormat,
    mode: AttentionMode,
) -> Vec<u32> {
    let mut cache = KvCache::new(model.config(), format, 1).unwrap();
    let mut session = cache.begin().unwrap();
    let tokens = generate_greedy(model, &mut cache, &mut session, &[BOS], 200, mode).unwrap();
    cache.release(session).map_err(|(e, _)| e).unwrap();
    for pool in cache.pools() {
        trace.count(pool.stats().allocated_pages);
    }
    tokens
}

observe!(config_matches_published_header, trace, {
    let (model, tokenizer) = load();
    let c = model.config();
    trace.push((
        c.dim,
        c.hidden_dim,
        c.layers,
        c.heads,
        c.kv_heads,
        c.vocab,
        c.seq_len,
    ));
    trace.flag(c.shared_classifier);
    trace.count(tokenizer.vocab());
});

observe!(fp32_two_pass_matches_llama2c_reference_text, trace, {
    let (model, tokenizer) = load();
    let tokens = generate(&mut trace, &model, KvFormat::F32, AttentionMode::TwoPass);
    let text = tokenizer.decode_all(BOS, &tokens).unwrap();
    trace.bytes(&text);
    trace.bytes(EXPECTED);
    trace.count(tokens.len());
});

observe!(online_paged_attention_matches_reference_text, trace, {
    let (model, tokenizer) = load();
    let tokens = generate(&mut trace, &model, KvFormat::F32, AttentionMode::Online);
    let text = tokenizer.decode_all(BOS, &tokens).unwrap();
    trace.bytes(&text);
    trace.bytes(EXPECTED);
});

observe!(bf16_kv_cache_keeps_the_reference_prefix, trace, {
    let (model, tokenizer) = load();
    let reference = generate(&mut trace, &model, KvFormat::F32, AttentionMode::TwoPass);
    // Measured on x86_64 Linux: all 200 tokens agree. Assert a prefix that
    // tolerates platform `exp`/`sin`/`cos` differences.
    for mode in [AttentionMode::TwoPass, AttentionMode::Online] {
        let tokens = generate(&mut trace, &model, KvFormat::Bf16, mode);
        trace.tokens(&tokens);
        trace.tokens(&reference);
        let text = tokenizer.decode_all(BOS, &tokens[..20]).unwrap();
        trace.bytes(&text);
        trace.bytes(EXPECTED);
    }
});

observe!(quantized_weights_track_the_fp32_generation, trace, {
    let (model, _) = load();
    let reference = generate(&mut trace, &model, KvFormat::F32, AttentionMode::TwoPass);
    // w2 has 172 input columns (not a multiple of 32) and stays FP32 in each
    // of the 5 layers. Measured agreement on x86_64 Linux: Q8_0 114 tokens,
    // Q4_0 27 tokens; the asserted floors leave slack for libm differences.
    for format in [WeightFormat::Q8_0, WeightFormat::Q4_0] {
        let (quantized, kept) = model.quantized(format).unwrap();
        trace.count(kept);
        trace.count(quantized.weight_bytes());
        trace.count(model.weight_bytes());
        let tokens = generate(&mut trace, &quantized, KvFormat::F32, AttentionMode::Online);
        trace.tokens(&tokens);
        trace.tokens(&reference);
    }
});

fn matrix(trace: &mut verdict::Trace, m: &vesper_tensor::quant::Matrix) {
    let mut row = vec![0.0; m.cols()];
    let mut weights = Vec::new();
    for r in 0..m.rows() {
        m.dequantize_row(r, &mut row).unwrap();
        weights.extend_from_slice(&row);
    }
    trace.floats(&weights);
}

observe!(forward_logits_match_an_independent_f64_reference, trace, {
    let (model, _) = load();
    let (q8, _) = model.quantized(WeightFormat::Q8_0).unwrap();
    for model in [&model, &q8] {
        matrix(&mut trace, model.embedding());
        for layer in model.layers() {
            trace.floats(&layer.rms_attention);
            for m in [&layer.wq, &layer.wk, &layer.wv, &layer.wo] {
                matrix(&mut trace, m);
            }
            trace.floats(&layer.rms_ffn);
            for m in [&layer.w1, &layer.w3, &layer.w2] {
                matrix(&mut trace, m);
            }
        }
        trace.floats(model.rms_final());
        matrix(&mut trace, model.classifier());
        let mut cache = KvCache::new(model.config(), KvFormat::F32, 1).unwrap();
        let mut session = cache.begin().unwrap();
        let mut token = BOS as usize;
        for _ in 0..40 {
            trace.count(token);
            let logits = model
                .forward(
                    &mut cache,
                    &mut session,
                    token as u32,
                    AttentionMode::Online,
                )
                .unwrap();
            trace.floats(logits);
            token = vesper_tensor::ops::argmax(logits).unwrap();
        }

        cache.release(session).map_err(|(e, _)| e).unwrap();
    }
});

observe!(
    sessions_are_explicitly_released_and_leaks_are_counted,
    trace,
    {
        let (model, _) = load();
        let mut cache = KvCache::new(model.config(), KvFormat::F32, 2).unwrap();
        let mut other = KvCache::new(model.config(), KvFormat::F32, 1).unwrap();
        let mut session = cache.begin().unwrap();
        for _ in 0..17 {
            model
                .forward(&mut cache, &mut session, BOS, AttentionMode::Online)
                .unwrap();
        }
        trace.count(session.position());
        for p in cache.pools() {
            trace.count(p.stats().allocated_pages);
        }
        // A foreign cache refuses both decoding and release, returning the owner.
        trace.push(
            model
                .forward(&mut other, &mut session, BOS, AttentionMode::Online)
                .unwrap_err(),
        );
        let (error, session) = other.release(session).unwrap_err();
        trace.push(error);
        trace.push(
            generate_greedy(
                &model,
                &mut cache,
                &mut { session },
                &[BOS],
                1,
                AttentionMode::Online,
            )
            .unwrap_err(),
        );
        // (the block above moved and dropped the session: one counted leak)
        trace.count(leaked_sessions());
        for p in cache.pools() {
            trace.count(p.stats().allocated_pages);
        }

        let mut fresh = cache.begin().unwrap();
        trace.flag(
            generate_greedy(
                &model,
                &mut cache,
                &mut fresh,
                &[2],
                4,
                AttentionMode::Online,
            )
            .is_err(),
        );
        trace.flag(
            generate_greedy(
                &model,
                &mut cache,
                &mut fresh,
                &[BOS],
                513,
                AttentionMode::Online,
            )
            .is_err(),
        );
        trace.push(
            model
                .forward(&mut cache, &mut fresh, 512, AttentionMode::Online)
                .unwrap_err(),
        );
        cache.release(fresh).map_err(|(e, _)| e).unwrap();
        // Both slots are now in use (one leaked) so a third sequence is refused.
        let _held = cache.begin().unwrap();
        trace.push(cache.begin().unwrap_err());
        std::mem::forget(_held);
    }
);

observe!(cache_rejects_invalid_public_configs, trace, {
    let (model, _) = load();
    let good = model.config();
    let cases = [
        vesper_tensor::llama::Config { heads: 0, ..good },
        vesper_tensor::llama::Config {
            kv_heads: 3,
            ..good
        },
        vesper_tensor::llama::Config { dim: 60, ..good },
        vesper_tensor::llama::Config { dim: 24, ..good },
        vesper_tensor::llama::Config { seq_len: 0, ..good },
        vesper_tensor::llama::Config {
            layers: 1000,
            ..good
        },
    ];
    for config in cases {
        trace.flag(KvCache::new(config, KvFormat::F32, 1).is_err());
    }
    trace.flag(KvCache::new(good, KvFormat::F32, 0).is_err());
});

observe!(sequence_length_limit_is_a_typed_error, trace, {
    let (model, _) = load();
    let mut cache = KvCache::new(model.config(), KvFormat::F32, 1).unwrap();
    let mut session = cache.begin().unwrap();
    // Generation from BOS emits BOS (stops) after 345 tokens; feed tokens
    // directly to fill all 512 positions (32 pages per layer).
    for _ in 0..512 {
        model
            .forward(&mut cache, &mut session, 400, AttentionMode::Online)
            .unwrap();
    }
    for p in cache.pools() {
        trace.count(p.stats().allocated_pages);
    }
    trace.push(
        model
            .forward(&mut cache, &mut session, BOS, AttentionMode::Online)
            .unwrap_err(),
    );
    trace.count(session.position());
    cache.release(session).map_err(|(e, _)| e).unwrap();
});

fn header(fields: [i32; 7]) -> Vec<u8> {
    fields.iter().flat_map(|v| v.to_le_bytes()).collect()
}

observe!(malformed_checkpoints_are_typed_errors, trace, {
    trace.push(Model::from_llama2c(&MODEL[..MODEL.len() - 1]).unwrap_err());
    let mut extra = MODEL.to_vec();
    extra.push(0);
    trace.push(Model::from_llama2c(&extra).unwrap_err());
    let mut nan = MODEL.to_vec();
    nan[28..32].copy_from_slice(&f32::NAN.to_le_bytes());
    trace.push(Model::from_llama2c(&nan).unwrap_err());
    trace.push(Model::from_llama2c(&[]).unwrap_err());
    trace.push(Model::from_llama2c(&header([0, 1, 1, 1, 1, 1, 1])).unwrap_err());
    trace.push(Model::from_llama2c(&header([64, 1, 1, 8, 3, 1, 1])).unwrap_err());
    trace.push(Model::from_llama2c(&header([63, 1, 1, 8, 8, 1, 1])).unwrap_err());
    trace.push(Model::from_llama2c(&header([24, 1, 1, 8, 8, 1, 1])).unwrap_err());
    trace.push(Model::from_llama2c(&header([64, 1, 1, 8, 8, i32::MIN, 1])).unwrap_err());
    trace.push(Model::from_llama2c(&header([1 << 20, 1, 1, 1, 1, 1, 1])).unwrap_err());
    // Huge but individually bounded dimensions overflow or truncate, never panic.
    trace.flag(
        Model::from_llama2c(&header([8192, 32768, 256, 8192, 8192, 1 << 20, 65536])).is_err(),
    );
});

observe!(malformed_tokenizers_are_typed_errors, trace, {
    trace.flag(Tokenizer::from_llama2c(&TOKENIZER[..TOKENIZER.len() - 1], 512).is_err());
    trace.push(Tokenizer::from_llama2c(TOKENIZER, 511).unwrap_err());
    let mut long = TOKENIZER.to_vec();
    long[8..12].copy_from_slice(&1000i32.to_le_bytes()); // first piece longer than max
    trace.push(Tokenizer::from_llama2c(&long, 512).unwrap_err());
    let tokenizer = Tokenizer::from_llama2c(TOKENIZER, 512).unwrap();
    trace.flag(tokenizer.decode(BOS, 512).is_err());
});
