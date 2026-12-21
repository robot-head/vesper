//! Batched prefill and multi-sequence batching: one forward call gives every
//! sequence exactly the logits of running its tokens one at a time, for both
//! kernels, both attention schedules, both K/V formats and every weight
//! format. Greedy decoding with the SIMD kernel and with batched prefill is
//! token-for-token equal to the scalar path and to llama2.c's reference text.
pub mod verdict;
use verdict::observe;
#[path = "../common/mod.rs"]
mod common;

use vesper_tensor::attention::AttentionMode;
use vesper_tensor::kv::KvFormat;
use vesper_tensor::llama::{
    BOS, BatchItem, KvCache, Model, RunOptions, Tokenizer, generate, generate_greedy,
    greedy_sampler,
};
use vesper_tensor::quant::WeightFormat;
use vesper_tensor::simd::Kernel;

const TOKENIZER: &[u8] = include_bytes!("../../models/tok512.bin");
const EXPECTED: &[u8] = include_bytes!("../../models/stories260K-greedy-200.txt");

/// Debug builds (as `cargo test` runs in CI) cover a representative subset;
/// release builds run every combination.
const FULL: bool = !cfg!(debug_assertions);

fn bits(v: &[f32]) -> Vec<u32> {
    v.iter().map(|x| x.to_bits()).collect()
}
fn options() -> impl Iterator<Item = RunOptions> {
    [Kernel::Scalar, Kernel::Simd]
        .into_iter()
        .flat_map(|kernel| {
            [AttentionMode::TwoPass, AttentionMode::Online]
                .into_iter()
                .map(move |attention| RunOptions { attention, kernel })
        })
}
fn tokens(seed: u64, n: usize, vocab: usize) -> Vec<u32> {
    let mut rng = common::Rng(seed);
    (0..n)
        .map(|_| (rng.next_u64() % vocab as u64) as u32)
        .collect()
}

/// Logits after each item's tokens, fed one at a time.
fn sequential(model: &Model, format: KvFormat, prompt: &[u32], opts: RunOptions) -> Vec<u32> {
    let mut cache = KvCache::new(model.config(), format, 1).unwrap();
    let mut s = cache.begin().unwrap();
    let mut last = Vec::new();
    for &t in prompt {
        last = bits(model.forward_with(&mut cache, &mut s, t, opts).unwrap());
    }
    cache.release(s).map_err(|(e, _)| e).unwrap();
    last
}

observe!(
    prefill_logits_are_bit_identical_to_one_token_steps,
    trace,
    {
        trace.flag(FULL);
        let stories = common::stories();
        let synthetic = common::synthetic();
        let mut models = vec![("stories f32", stories.clone())];
        models.push((
            "stories q8_0",
            stories.quantized(WeightFormat::Q8_0).unwrap().0,
        ));
        for format in [
            WeightFormat::F32,
            WeightFormat::Q4K,
            WeightFormat::Mxfp4,
            WeightFormat::F8E4M3,
            WeightFormat::Bf16,
            WeightFormat::Q4_0,
        ] {
            let (m, kept) = synthetic.quantized(format).unwrap();
            trace.count(kept);
            models.push(("synthetic", m));
        }
        for (name, model) in &models {
            let vocab = model.config().vocab;
            let lens: &[usize] = if FULL { &[1, 15, 16, 17, 40] } else { &[1, 17] };
            let kv_formats: &[KvFormat] = if FULL || *name == "stories f32" {
                &[KvFormat::F32, KvFormat::Bf16]
            } else {
                &[KvFormat::F32]
            };
            for opts in options() {
                for &format in kv_formats {
                    for &len in lens {
                        let prompt = tokens(len as u64 * 31 + 7, len, vocab);
                        let mut cache = KvCache::new(model.config(), format, 1).unwrap();
                        let mut s = cache.begin().unwrap();
                        let mut scratch = model.batch_scratch(64, 1).unwrap();
                        model
                            .forward_batch(
                                &mut cache,
                                &mut [BatchItem {
                                    session: &mut s,
                                    tokens: &prompt,
                                }],
                                &mut scratch,
                                opts,
                            )
                            .unwrap();
                        trace.count(s.position());
                        trace.tokens(&bits(s.logits()));
                        trace.tokens(&sequential(model, format, &prompt, opts));
                        cache.release(s).map_err(|(e, _)| e).unwrap();
                    }
                }
            }
        }
    }
);

observe!(several_sequences_in_one_call_match_their_own_runs, trace, {
    let model = common::synthetic().quantized(WeightFormat::Q4K).unwrap().0;
    let vocab = model.config().vocab;
    for opts in options() {
        let prompts = [
            tokens(1, 5, vocab),
            tokens(2, 17, vocab),
            tokens(3, 1, vocab),
        ];
        let mut cache = KvCache::new(model.config(), KvFormat::F32, 3).unwrap();
        let mut sessions: Vec<_> = (0..3).map(|_| cache.begin().unwrap()).collect();
        let mut scratch = model.batch_scratch(32, 3).unwrap();
        {
            let [a, b, c] = sessions.as_mut_slice() else {
                unreachable!()
            };
            let mut items = [
                BatchItem {
                    session: a,
                    tokens: &prompts[0],
                },
                BatchItem {
                    session: b,
                    tokens: &prompts[1],
                },
                BatchItem {
                    session: c,
                    tokens: &prompts[2],
                },
            ];
            model
                .forward_batch(&mut cache, &mut items, &mut scratch, opts)
                .unwrap();
        }
        for (s, p) in sessions.iter().zip(&prompts) {
            trace.tokens(&bits(s.logits()));
            trace.tokens(&sequential(&model, KvFormat::F32, p, opts));
        }
        // Decode 24 greedy rounds, all three sequences per call, crossing
        // page boundaries at different steps, against separate runs.
        let mut histories: Vec<Vec<u32>> = prompts.to_vec();
        for _ in 0..24 {
            let next: Vec<[u32; 1]> = sessions
                .iter()
                .map(|s| [vesper_tensor::ops::argmax(s.logits()).unwrap() as u32])
                .collect();
            for (h, n) in histories.iter_mut().zip(&next) {
                h.push(n[0]);
            }
            let mut items: Vec<BatchItem<'_>> = sessions
                .iter_mut()
                .zip(&next)
                .map(|(session, n)| BatchItem {
                    session,
                    tokens: n.as_slice(),
                })
                .collect();
            model
                .forward_batch(&mut cache, &mut items, &mut scratch, opts)
                .unwrap();
        }
        for (s, h) in sessions.iter().zip(&histories) {
            trace.count(s.position());
            trace.tokens(&bits(s.logits()));
            trace.tokens(&sequential(&model, KvFormat::F32, h, opts));
        }
        // A prefill and a decode step together in one call.
        let extra = tokens(9, 6, vocab);
        let one = [histories[0][0]];
        {
            let [a, b, _] = sessions.as_mut_slice() else {
                unreachable!()
            };
            model
                .forward_batch(
                    &mut cache,
                    &mut [
                        BatchItem {
                            session: a,
                            tokens: &extra,
                        },
                        BatchItem {
                            session: b,
                            tokens: &one,
                        },
                    ],
                    &mut scratch,
                    opts,
                )
                .unwrap();
        }
        histories[0].extend_from_slice(&extra);
        histories[1].push(one[0]);
        for (s, h) in sessions.iter().zip(&histories).take(2) {
            trace.tokens(&bits(s.logits()));
            trace.tokens(&sequential(&model, KvFormat::F32, h, opts));
        }
        for s in sessions {
            cache.release(s).map_err(|(e, _)| e).unwrap();
        }
        for pool in cache.pools() {
            trace.count(pool.stats().allocated_pages);
        }
    }
});

observe!(
    simd_and_batched_greedy_decoding_reproduce_the_scalar_reference,
    trace,
    {
        let model = common::stories();
        let tokenizer = Tokenizer::from_llama2c(TOKENIZER, 512).unwrap();
        let mut cache = KvCache::new(model.config(), KvFormat::F32, 1).unwrap();
        let mut s = cache.begin().unwrap();
        let scalar = generate_greedy(
            &model,
            &mut cache,
            &mut s,
            &[BOS],
            200,
            AttentionMode::TwoPass,
        )
        .unwrap();
        cache.release(s).map_err(|(e, _)| e).unwrap();
        trace.flag(FULL);
        trace.bytes(&tokenizer.decode_all(BOS, &scalar).unwrap());
        trace.bytes(EXPECTED);
        eprintln!("SIMD ISA: {:?}", vesper_tensor::simd::simd_isa());
        for opts in options() {
            for format in [KvFormat::F32, KvFormat::Bf16] {
                let in_subset =
                    (opts.attention == AttentionMode::TwoPass) == (format == KvFormat::F32);
                if !(FULL || opts.kernel == Kernel::Simd && in_subset) {
                    continue;
                }
                let mut cache = KvCache::new(model.config(), format, 1).unwrap();
                let mut s = cache.begin().unwrap();
                let mut sampler = greedy_sampler(&model).unwrap();
                let out =
                    generate(&model, &mut cache, &mut s, &[BOS], 200, &mut sampler, opts).unwrap();
                cache.release(s).map_err(|(e, _)| e).unwrap();
                trace.tokens(&out);
                trace.tokens(&scalar);
            }
        }
        // With a prompt: batched prefill + sampled decode equals token-at-a-time
        // greedy decoding, including prompts longer than `steps`.
        let encoder = tokenizer.encoder();
        let prompt = encoder
            .encode(b"Once upon a time, Lily", true, false)
            .unwrap();
        let steps_list = if FULL {
            vec![3, prompt.len(), prompt.len() + 1, 120]
        } else {
            vec![3, prompt.len() + 1, 48]
        };
        for steps in steps_list {
            for opts in options() {
                if !FULL
                    && (opts.kernel == Kernel::Scalar) != (opts.attention == AttentionMode::TwoPass)
                {
                    continue;
                }
                let mut cache = KvCache::new(model.config(), KvFormat::F32, 2).unwrap();
                let mut a = cache.begin().unwrap();
                let mut b = cache.begin().unwrap();
                let expected =
                    generate_greedy(&model, &mut cache, &mut a, &prompt, steps, opts.attention)
                        .unwrap();
                let mut sampler = greedy_sampler(&model).unwrap();
                let got = generate(
                    &model,
                    &mut cache,
                    &mut b,
                    &prompt,
                    steps,
                    &mut sampler,
                    opts,
                )
                .unwrap();
                if opts.kernel == Kernel::Scalar {
                    trace.tokens(&got);
                    trace.tokens(&expected);
                } else {
                    // SIMD reassociates dot products; the text is still identical.
                    trace.bytes(&tokenizer.decode_all(BOS, &got).unwrap());
                    trace.bytes(&tokenizer.decode_all(BOS, &expected).unwrap());
                }
                cache.release(a).map_err(|(e, _)| e).unwrap();
                cache.release(b).map_err(|(e, _)| e).unwrap();
            }
        }
    }
);

observe!(invalid_batches_fail_before_any_mutation, trace, {
    let model = common::stories();
    let c = model.config();
    let mut cache = KvCache::new(c, KvFormat::F32, 2).unwrap();
    let mut other = KvCache::new(c, KvFormat::F32, 1).unwrap();
    let mut a = cache.begin().unwrap();
    let mut foreign = other.begin().unwrap();
    let mut scratch = model.batch_scratch(8, 2).unwrap();
    let opts = RunOptions::SCALAR;
    let stats = |cache: &KvCache| cache.pools().iter().map(|p| p.stats()).collect::<Vec<_>>();
    let before = stats(&cache);
    let mut run = |cache: &mut KvCache, session: &mut _, tokens: &[u32]| {
        model.forward_batch(
            cache,
            &mut [BatchItem { session, tokens }],
            &mut scratch,
            opts,
        )
    };
    trace.push(run(&mut cache, &mut foreign, &[BOS]));
    trace.push(run(&mut cache, &mut a, &[]));
    trace.push(run(&mut cache, &mut a, &[BOS, 512]));
    trace.push(run(&mut cache, &mut a, &[BOS; 9]));
    trace.push(stats(&cache));
    trace.push(&before);
    trace.count(a.position());
    // Context limit: fill to 510, then 3 more tokens would exceed 512.
    let mut big = model.batch_scratch(512, 1).unwrap();
    model
        .forward_batch(
            &mut cache,
            &mut [BatchItem {
                session: &mut a,
                tokens: &[BOS; 510],
            }],
            &mut big,
            opts,
        )
        .unwrap();
    let before = stats(&cache);
    trace.push(model.forward_batch(
        &mut cache,
        &mut [BatchItem {
            session: &mut a,
            tokens: &[BOS; 3],
        }],
        &mut big,
        opts,
    ));
    trace.push(stats(&cache));
    trace.push(&before);
    trace.count(a.position());
    // Scratch for another model shape, too many items, bad capacities.
    let synthetic = common::synthetic();
    let mut wrong = synthetic.batch_scratch(4, 1).unwrap();
    trace.push(model.forward_batch(
        &mut cache,
        &mut [BatchItem {
            session: &mut a,
            tokens: &[BOS],
        }],
        &mut wrong,
        opts,
    ));
    trace.push(model.batch_scratch(0, 1).unwrap_err());
    trace.push(model.batch_scratch(2, 3).unwrap_err());
    trace.push(model.batch_scratch(1 << 20, 1).unwrap_err());
    let mut b = cache.begin().unwrap();
    let mut one = model.batch_scratch(2, 1).unwrap();
    trace.push(model.forward_batch(
        &mut cache,
        &mut [
            BatchItem {
                session: &mut a,
                tokens: &[BOS],
            },
            BatchItem {
                session: &mut b,
                tokens: &[BOS],
            },
        ],
        &mut one,
        opts,
    ));
    cache.release(a).map_err(|(e, _)| e).unwrap();
    cache.release(b).map_err(|(e, _)| e).unwrap();
    other.release(foreign).map_err(|(e, _)| e).unwrap();
});

observe!(numerical_failures_after_kv_appends_leave_no_trace, trace, {
    // stories260K with every layer-0 Q weight at f32::MAX: the finite-weight
    // loader accepts it, and the queries overflow after K/V were appended.
    const MODEL: &[u8] = include_bytes!("../../models/stories260K.bin");
    let mut bytes = MODEL.to_vec();
    let (dim, vocab, layers) = (64usize, 512usize, 5usize);
    let wq = 28 + 4 * (vocab * dim + layers * dim);
    for w in bytes[wq..wq + 4 * dim * dim].chunks_mut(4) {
        w.copy_from_slice(&f32::MAX.to_le_bytes());
    }
    let model = Model::from_llama2c(&bytes).unwrap();
    let c = model.config();
    for opts in options() {
        let mut cache = KvCache::new(c, KvFormat::F32, 1).unwrap();
        let stats = |cache: &KvCache| cache.pools().iter().map(|p| p.stats()).collect::<Vec<_>>();
        let mut a = cache.begin().unwrap();
        let before = stats(&cache);
        let mut scratch = model.batch_scratch(20, 1).unwrap();
        let prompt = [BOS; 20];
        for _ in 0..2 {
            let r = model.forward_batch(
                &mut cache,
                &mut [BatchItem {
                    session: &mut a,
                    tokens: &prompt,
                }],
                &mut scratch,
                opts,
            );
            trace.push(r);
            trace.push(stats(&cache));
            trace.push(&before);
            trace.count(a.position());
            trace.flag(model.forward_with(&mut cache, &mut a, BOS, opts).is_err());
            trace.push(stats(&cache));
            trace.push(&before);
            trace.count(a.position());
        }
        cache.release(a).unwrap();
    }
});

observe!(
    prompts_longer_than_one_batch_are_prefilled_in_chunks,
    trace,
    {
        use vesper_tensor::llama::MAX_BATCH_TOKENS;
        // A tiny model whose context exceeds one batch.
        let seq_len = MAX_BATCH_TOKENS + 64;
        let model = Model::from_llama2c(&common::synthetic_checkpoint(
            [8, 8, 1, 2, 1, 16, seq_len],
            77,
        ))
        .unwrap();
        let c = model.config();
        let prompt: Vec<u32> = std::iter::once(BOS)
            .chain(
                tokens(9, MAX_BATCH_TOKENS + 9, 16)
                    .into_iter()
                    .map(|t| t.max(3)),
            )
            .collect();
        let steps = prompt.len() + 8;
        let mut cache = KvCache::new(c, KvFormat::F32, 2).unwrap();
        let mut a = cache.begin().unwrap();
        let mut b = cache.begin().unwrap();
        let mut sampler = greedy_sampler(&model).unwrap();
        let sampled = generate(
            &model,
            &mut cache,
            &mut a,
            &prompt,
            steps,
            &mut sampler,
            RunOptions::SCALAR,
        )
        .unwrap();
        let greedy = generate_greedy(
            &model,
            &mut cache,
            &mut b,
            &prompt,
            steps,
            AttentionMode::TwoPass,
        )
        .unwrap();
        trace.count(sampled.len());
        trace.count(prompt.len());
        trace.tokens(&sampled);
        trace.tokens(&greedy);
        cache.release(a).unwrap();
        cache.release(b).unwrap();
    }
);
