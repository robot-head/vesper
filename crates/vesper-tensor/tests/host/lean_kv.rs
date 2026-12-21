pub mod verdict;
use std::path::PathBuf;
use verdict::observe;

use vesper_tensor::kv::{Checkpoint, KvConfig, KvFormat, KvPool, Sequence};

fn root() -> PathBuf {
    let dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let up = if dir.ends_with("seed") {
        "../../../lean"
    } else {
        "../../lean"
    };
    dir.join(up)
}

observe!(
    lean_source_has_no_escape_hatches_and_audits_every_theorem,
    trace,
    {
        trace.bytes(&std::fs::read(root().join("TensorKv.lean")).expect("read model"));
    }
);

observe!(lean_model_compiles_with_only_standard_axioms, trace, {
    let Ok(lean) = std::env::var("VESPER_LEAN") else {
        eprintln!("VESPER_LEAN unset; Lean compilation skipped");
        return;
    };
    let nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .expect("clock")
        .as_nanos();
    let dir = std::env::temp_dir().join(format!("vesper-tensor-{}-{nanos}", std::process::id()));
    std::fs::create_dir(&dir).expect("private Lean output directory");
    let compiled = std::process::Command::new(&lean)
        .current_dir(root())
        .arg("-o")
        .arg(dir.join("TensorKv.olean"))
        .arg("TensorKv.lean")
        .output()
        .expect("spawn Lean");
    let _ = std::fs::remove_dir_all(&dir);
    trace.num(u64::from(compiled.status.success()));
    trace.bytes(&compiled.stdout);
    trace.bytes(&compiled.stderr);
});

observe!(
    rust_pool_page_counts_follow_the_lean_step_function,
    trace,
    {
        let pages = 12;
        let config = KvConfig {
            heads: 1,
            head_dim: 2,
            pages,
            max_sequences: 4,
            max_tokens_per_sequence: 96,
            max_bytes: 1 << 20,
        };
        let mut state = 0x7e45_0aa1u64;
        let mut next = |n: u64| {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            (state % n) as usize
        };
        for _round in 0..200 {
            let mut pool = KvPool::with_format(config, KvFormat::F32).unwrap();
            type Live = Option<(Sequence, Option<(Checkpoint, usize)>)>;
            let mut live: Vec<Live> = (0..4).map(|_| None).collect();
            for _ in 0..300 {
                let id = next(4);
                let action = next(10);
                trace.count(id);
                trace.count(action);
                match action {
                    0 => {
                        let ok = live[id].is_none()
                            && pool.begin().map(|s| live[id] = Some((s, None))).is_ok();
                        trace.num(u64::from(ok));
                    }
                    1..=6 => {
                        let ok = match &mut live[id] {
                            Some((s, _)) => {
                                let n = pool.len(s).unwrap();
                                pool.append_f32(s, n, &[1.0, 2.0], &[3.0, 4.0]).is_ok()
                            }
                            None => false,
                        };
                        trace.num(u64::from(ok));
                    }
                    7 => {
                        if let Some((s, mark)) = &mut live[id] {
                            let len = pool.len(s).unwrap();
                            *mark = pool.checkpoint(s).ok().map(|c| (c, len));
                            trace.num(u64::from(mark.is_some()));
                        }
                    }
                    8 => {
                        let ok = match &mut live[id] {
                            Some((s, mark @ Some(_))) => {
                                let (m, keep) = mark.take().unwrap();
                                pool.rollback(s, &m).unwrap();
                                Some(keep)
                            }
                            _ => None,
                        };
                        trace.num(u64::from(ok.is_some()));
                        if let Some(keep) = ok {
                            trace.count(keep);
                        }
                    }
                    _ => {
                        if let Some((s, _)) = live[id].take() {
                            pool.release(s).unwrap();
                        }
                    }
                }
                let stats = pool.stats();
                trace.count(stats.free_pages);
                trace.count(stats.allocated_pages);
                for slot in &live {
                    trace.num(u64::from(slot.is_some()));
                    if let Some((sequence, _)) = slot {
                        trace.count(pool.len(sequence).unwrap());
                        trace.count(pool.page_count(sequence).unwrap());
                    }
                }
            }
            for slot in live.iter_mut() {
                if let Some((s, _)) = slot.take() {
                    pool.release(s).unwrap();
                }
            }
            trace.count(pool.stats().free_pages);
        }
    }
);
