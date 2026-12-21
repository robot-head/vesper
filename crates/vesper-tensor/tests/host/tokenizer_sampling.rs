//! Report native tokenizer pieces, outputs and sampler histograms.
pub mod verdict;
use verdict::observe;
#[path = "../common/mod.rs"]
mod common;

use vesper_tensor::kv::KvFormat;
use vesper_tensor::llama::{BOS, KvCache, RunOptions, Tokenizer, generate};
use vesper_tensor::sampling::{Rng, Sampler, SamplerConfig, sample_mult, sample_top_p};

const TOKENIZER: &[u8] = include_bytes!("../../models/tok512.bin");

fn tok512() -> Tokenizer {
    Tokenizer::from_llama2c(TOKENIZER, 512).unwrap()
}

observe!(encoder_matches_run_c_and_round_trips, trace, {
    let t = tok512();
    let e = t.encoder();
    trace.count(t.vocab());
    for i in 0..t.vocab() as u32 {
        trace.bytes(t.piece(i).unwrap());
        trace.count(t.score(i).unwrap().to_bits());
    }
    // Byte fallback ids in tok512 sit at 3 + byte, as run.c assumes.
    for b in 0..=255u8 {
        trace.count(e.id(format!("<0x{b:02X}>").as_bytes()).unwrap());
    }
    trace.push(e.encode(b"", true, false).unwrap());
    trace.push(e.encode(b"", true, true).unwrap());
    trace.push(e.encode(b"", false, false).unwrap());
    let samples: Vec<&[u8]> = vec![
        b"Once upon a time, there was a little girl named Lily.",
        b"She liked to play outside.  Tom said: \"Hi!\"\n\nThe end.",
        "caf\u{e9} na\u{ef}ve \u{1f600} \u{4e2d}\u{6587}".as_bytes(),
        b"\xff\xfe stray \x80\x80 bytes \xe2\x82",
        b"aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa bbbb ab ba",
        b" ",
        b"\x00",
    ];
    let mut rng = common::Rng(99);
    let mut generated = Vec::new();
    let alphabet = b"abcdefghijklmnopqrstuvwxyz        .,!?'\nLTS";
    for _ in 0..150 {
        let n = (rng.next_u64() % 60) as usize;
        let mut s: Vec<u8> = (0..n)
            .map(|_| alphabet[(rng.next_u64() % alphabet.len() as u64) as usize])
            .collect();
        if rng.next_u64().is_multiple_of(4) {
            s.extend_from_slice("\u{e9}\u{2014}".as_bytes());
        }
        generated.push(s);
    }
    for text in samples
        .iter()
        .copied()
        .chain(generated.iter().map(Vec::as_slice))
    {
        let ours = e.encode(text, true, false).unwrap();
        trace.bytes(text);
        trace.count(ours.len());
        for &id in &ours {
            trace.count(id);
        }
        // Decoding (which drops the dummy-prefix space after BOS) restores
        // the text, byte-fallback tokens included.
        if !text.is_empty() && !text.contains(&0) {
            let mut decoded = Vec::new();
            let mut prev = BOS;
            for &tok in &ours[1..] {
                let piece = t.piece(tok).unwrap();
                let raw = piece
                    .strip_prefix(b"<0x")
                    .and_then(|h| h.strip_suffix(b">"))
                    .map(|h| {
                        vec![u8::from_str_radix(std::str::from_utf8(h).unwrap(), 16).unwrap()]
                    });
                let mut piece = raw.unwrap_or_else(|| piece.to_vec());
                if prev == BOS && piece.first() == Some(&b' ') {
                    piece.remove(0);
                }
                decoded.extend(piece);
                prev = tok;
            }
            trace.bytes(&decoded);
        }
    }
    trace.push(e.encode(
        &vec![b'a'; vesper_tensor::tokenizer::MAX_PROMPT_BYTES + 1],
        true,
        false,
    ));
});

observe!(
    llama2c_test_c_vectors_when_the_llama2_vocabulary_is_available,
    trace,
    {
        let path = std::env::var("VESPER_LLAMA2C_TOKENIZER");
        trace.flag(path.is_ok());
        if let Ok(path) = path {
            let t = Tokenizer::from_llama2c(&std::fs::read(path).unwrap(), 32_000).unwrap();
            let e = t.encoder();
            for text in [
                "",
                "I believe the meaning of life is",
                "Simply put, the theory of relativity states that ",
                "A brief message congratulating the team on the launch:\n\n        Hi everyone,\n\n        I just ",
                "Translate English to French:\n\n        sea otter => loutre de mer\n        peppermint => menthe poivrée\n        plush girafe => girafe peluche\n        cheese =>",
            ] {
                trace.push(e.encode(text.as_bytes(), true, false).unwrap());
            }
        } else {
            eprintln!("VESPER_LLAMA2C_TOKENIZER unset; llama2.c test.c vectors skipped");
        }
    }
);

observe!(rng_matches_run_c_xorshift, trace, {
    // Values of run.c's random_u32() from state 42 (independently computed).
    let mut rng = Rng(42);
    let got: Vec<u32> = (0..5).map(|_| rng.next_u32()).collect();
    for item in got {
        trace.count(item);
    }
    let mut rng = Rng(42);
    trace.count(rng.next_f32().to_bits());
});

observe!(sampling_follows_the_distribution_and_the_nucleus, trace, {
    let probs = [0.5f32, 0.25, 0.125, 0.0625, 0.0625];
    // sample_mult: inverse CDF.
    trace.count(sample_mult(&probs, 0.0));
    trace.count(sample_mult(&probs, 0.49));
    trace.count(sample_mult(&probs, 0.5));
    trace.count(sample_mult(&probs, 0.99));
    trace.count(sample_mult(&[0.3, 0.3], 0.99)); // CDF below 1

    // top-p 0.7 keeps {0, 1} (0.5 + 0.25 > 0.7) and rescales by 0.75.
    let mut scratch = Vec::new();
    for coin in [0.0, 0.66, 0.67, 0.999] {
        trace.count(sample_top_p(&probs, 0.7, coin, &mut scratch));
    }
    // Ties sort by ascending id.
    trace.count(sample_top_p(&[0.25; 4], 0.3, 0.9, &mut scratch));
    trace.count(sample_top_p(&[1.0], 0.5, 0.5, &mut scratch));
    // top_p below 1/n prunes every token (cutoff 0.9 here); the nucleus is
    // still the most likely token, whatever the coin.
    for coin in [0.0, 0.5, 0.9, 0.999_999] {
        trace.count(sample_top_p(&[0.6, 0.4], 0.1, coin, &mut scratch));
        trace.count(sample_top_p(&[0.3, 0.4, 0.3], 0.01, coin, &mut scratch));
    }

    // Empirical frequencies at temperature 1 match softmax(logits).
    let logits: Vec<f32> = probs.iter().map(|p| p.ln()).collect();
    let mut sampler = Sampler::new(
        5,
        SamplerConfig {
            temperature: 1.0,
            top_p: 1.0,
            seed: 7,
        },
    )
    .unwrap();
    let n = 40_000;
    let mut counts = [0usize; 5];
    for _ in 0..n {
        counts[sampler.sample(&logits).unwrap() as usize] += 1;
    }
    for x in counts {
        trace.count(x);
    } // p ~ 0.001 at 4 dof

    // Top-p never leaves the nucleus; temperature sharpens.
    let mut nucleus = Sampler::new(
        5,
        SamplerConfig {
            temperature: 1.0,
            top_p: 0.7,
            seed: 9,
        },
    )
    .unwrap();
    let mut seen = [0usize; 5];
    for _ in 0..5000 {
        seen[nucleus.sample(&logits).unwrap() as usize] += 1;
    }
    for x in seen {
        trace.count(x);
    }

    let mut cold = Sampler::new(
        5,
        SamplerConfig {
            temperature: 0.25,
            top_p: 1.0,
            seed: 3,
        },
    )
    .unwrap();
    let zeros = (0..2000)
        .filter(|_| cold.sample(&logits).unwrap() == 0)
        .count();
    trace.count(zeros);
    trace.floats(cold.probabilities());
    // Greedy and rejections.
    let mut greedy = Sampler::new(5, SamplerConfig::GREEDY).unwrap();
    trace.count(greedy.sample(&[0.0, 3.0, 3.0, 1.0, -1.0]).unwrap());
    trace.flag(greedy.sample(&[0.0; 4]).is_err());
    trace.flag(greedy.sample(&[f32::NAN; 5]).is_err());
    for config in [
        SamplerConfig {
            temperature: -1.0,
            ..SamplerConfig::GREEDY
        },
        SamplerConfig {
            temperature: f32::NAN,
            ..SamplerConfig::GREEDY
        },
        SamplerConfig {
            top_p: f32::INFINITY,
            ..SamplerConfig::GREEDY
        },
        SamplerConfig {
            seed: 0,
            ..SamplerConfig::GREEDY
        },
    ] {
        trace.flag(Sampler::new(5, config).is_err());
    }
    trace.flag(Sampler::new(0, SamplerConfig::GREEDY).is_err());
});

observe!(prompted_sampled_generation_is_reproducible, trace, {
    let model = common::stories();
    let t = tok512();
    let prompt = t
        .encoder()
        .encode(b"Once upon a time", true, false)
        .unwrap();
    let config = SamplerConfig {
        temperature: 0.8,
        top_p: 0.9,
        seed: 1234,
    };
    let run = || {
        let mut cache = KvCache::new(model.config(), KvFormat::F32, 1).unwrap();
        let mut s = cache.begin().unwrap();
        let mut sampler = Sampler::new(512, config).unwrap();
        let out = generate(
            &model,
            &mut cache,
            &mut s,
            &prompt,
            64,
            &mut sampler,
            RunOptions::SCALAR,
        )
        .unwrap();
        cache.release(s).map_err(|(e, _)| e).unwrap();
        out
    };
    let a = run();
    trace.push(&a);
    trace.push(run());
    trace.count(a.len());
    for &id in &a {
        trace.count(id);
    }
    trace.count(prompt.len());
    for &id in &prompt {
        trace.count(id);
    }
    let text = String::from_utf8(t.decode_all(BOS, &a).unwrap()).unwrap();
    trace.bytes(text.as_bytes());
    eprintln!("{text}");
});
