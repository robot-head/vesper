pub mod verdict;
use verdict::{observe, Trace};
use vesper_tensor::kv::*;
fn config(pages: usize, sequences: usize) -> KvConfig {
    KvConfig {
        heads: 2,
        head_dim: 3,
        pages,
        max_sequences: sequences,
        max_tokens_per_sequence: pages * 16,
        max_bytes: 64 * 1024,
    }
}
fn payload(token: usize, salt: u16) -> Vec<u8> {
    (0..6)
        .flat_map(|i| (salt.wrapping_add((token * 7 + i) as u16)).to_le_bytes())
        .collect()
}
fn step(bytes: &[u8]) -> Bf16Step<'_> {
    Bf16Step {
        heads: 2,
        head_dim: 3,
        bytes,
    }
}
fn append(pool: &mut KvPool, seq: &mut Sequence, token: usize, salt: u16) -> Result<(), KvError> {
    let k = payload(token, salt);
    let v = payload(token, salt ^ 0xffff);
    pool.append(seq, token, step(&k), step(&v))
}
fn observe_sequence(
    trace: &mut Trace,
    pool: &KvPool,
    seq: &Sequence,
    len: usize,
) -> Result<(), KvError> {
    trace.count(pool.len(seq)?);
    for token in 0..len {
        let data = pool.read(seq, token)?;
        trace.bytes(data.key);
        trace.bytes(data.value);
        let head = pool.read_head(seq, token, 1)?;
        trace.bytes(head.key);
        trace.bytes(head.value);
    }
    trace.push(pool.read(seq, len).unwrap_err());
    Ok(())
}
observe!(
    real_bf16_payloads_span_pages_and_independent_sequences,
    trace,
    Box<dyn std::error::Error>,
    {
        let mut pool = KvPool::new(config(6, 2))?;
        let mut a = pool.begin()?;
        let mut b = pool.begin()?;
        for i in 0..33 {
            append(&mut pool, &mut a, i, 0x7f80)?;
        }
        for i in 0..17 {
            append(&mut pool, &mut b, i, 0xff80)?;
        }
        observe_sequence(&mut trace, &pool, &a, 33)?;
        observe_sequence(&mut trace, &pool, &b, 17)?;
        trace.count(pool.stats().allocated_pages);
        trace.push(pool.read_head(&a, 0, 2).unwrap_err());
        pool.release(a)?;
        observe_sequence(&mut trace, &pool, &b, 17)?;
        pool.release(b)?;
        trace.count(pool.stats().active_sequences);
        trace.count(pool.stats().free_pages);
        Ok(())
    }
);
observe!(
    rollback_within_across_and_at_page_boundaries_then_reappend,
    trace,
    Box<dyn std::error::Error>,
    {
        for prefix in [0, 1, 15, 16, 17, 31, 32] {
            let mut pool = KvPool::new(config(4, 1))?;
            let mut seq = pool.begin()?;
            for i in 0..prefix {
                append(&mut pool, &mut seq, i, 0x3f80)?;
            }
            let checkpoint = pool.checkpoint(&seq)?;
            for i in prefix..49 {
                append(&mut pool, &mut seq, i, 0x3f80)?;
            }
            pool.rollback(&mut seq, &checkpoint)?;
            observe_sequence(&mut trace, &pool, &seq, prefix)?;
            trace.count(pool.stats().allocated_pages);
            let stale = pool.rollback(&mut seq, &checkpoint);
            trace.push(stale);
            for i in prefix..prefix + 2 {
                append(&mut pool, &mut seq, i, 0xbc00)?;
            }
            for i in prefix..prefix + 2 {
                trace.bytes(pool.read(&seq, i)?.key);
            }
            pool.release(seq)?;
        }
        Ok(())
    }
);
observe!(
    oom_shape_position_and_foreign_owner_leave_owners_and_bytes_intact,
    trace,
    Box<dyn std::error::Error>,
    {
        let mut pool = KvPool::new(config(1, 2))?;
        let mut a = pool.begin()?;
        let mut b = pool.begin()?;
        for i in 0..16 {
            append(&mut pool, &mut a, i, 0x1234)?;
        }
        trace.push(append(&mut pool, &mut b, 0, 0x4321));
        trace.count(pool.len(&b)?);
        observe_sequence(&mut trace, &pool, &a, 16)?;
        let bytes = payload(0, 0);
        trace.push(pool.append(&mut a, usize::MAX, step(&bytes), step(&bytes)));
        // Shape/length failures on a sequence with committed tokens precede mutation.
        let mut roomy = KvPool::new(config(2, 1))?;
        let mut seq = roomy.begin()?;
        append(&mut roomy, &mut seq, 0, 0x1234)?;
        for wrong in [
            Bf16Step {
                heads: 1,
                head_dim: 6,
                bytes: &bytes,
            },
            Bf16Step {
                heads: 2,
                head_dim: 3,
                bytes: &bytes[..10],
            },
        ] {
            trace.push(roomy.append(&mut seq, 1, wrong, step(&bytes)));
            trace.push(roomy.append(&mut seq, 1, step(&bytes), wrong));
        }
        observe_sequence(&mut trace, &roomy, &seq, 1)?;
        trace.push(pool.append(&mut seq, 1, step(&bytes), step(&bytes)));
        trace.push(pool.read(&seq, 0).unwrap_err());
        let failure = pool.release(seq).unwrap_err();
        trace.push(failure.error);
        let seq = failure.sequence;
        observe_sequence(&mut trace, &roomy, &seq, 1)?;
        roomy.release(seq)?;
        pool.release(a)?;
        append(&mut pool, &mut b, 0, 0x4321)?;
        observe_sequence(&mut trace, &pool, &b, 1)?;
        pool.release(b)?;
        Ok(())
    }
);
observe!(
    cancellation_reuse_and_checkpoints_cannot_cross_sequences,
    trace,
    Box<dyn std::error::Error>,
    {
        let mut pool = KvPool::new(config(2, 2))?;
        let mut old = pool.begin()?;
        append(&mut pool, &mut old, 0, 0xffff)?;
        let old_checkpoint = pool.checkpoint(&old)?;
        pool.release(old)?; // explicit cancellation
        let mut new = pool.begin()?;
        trace.flag(pool.is_empty(&new)?);
        trace.push(pool.read(&new, 0).unwrap_err());
        append(&mut pool, &mut new, 0, 0x0000)?;
        trace.push(pool.rollback(&mut new, &old_checkpoint));
        observe_sequence(&mut trace, &pool, &new, 1)?;
        let mut another = pool.begin()?;
        append(&mut pool, &mut another, 0, 0x8000)?;
        let foreign = pool.checkpoint(&another)?;
        trace.push(pool.rollback(&mut new, &foreign));
        observe_sequence(&mut trace, &pool, &new, 1)?;
        observe_sequence(&mut trace, &pool, &another, 1)?;
        trace.push(pool.begin().unwrap_err());
        pool.release(new)?;
        pool.release(another)?;
        Ok(())
    }
);
observe!(
    config_products_limits_and_exact_bf16_lengths_are_checked,
    trace,
    KvError,
    {
        let base = config(2, 2);
        for bad in [
            KvConfig { heads: 0, ..base },
            KvConfig {
                head_dim: 0,
                ..base
            },
            KvConfig {
                heads: usize::MAX,
                head_dim: 2,
                ..base
            },
            KvConfig { pages: 0, ..base },
            KvConfig {
                max_bytes: 1,
                ..base
            },
            KvConfig {
                max_tokens_per_sequence: 33,
                ..base
            },
            KvConfig {
                max_sequences: 1025,
                ..base
            },
            KvConfig {
                head_dim: usize::MAX / 2,
                heads: 1,
                ..base
            },
        ] {
            trace.flag(KvPool::new(bad).is_err());
        }
        let mut pool = KvPool::new(KvConfig {
            max_tokens_per_sequence: 1,
            ..base
        })?;
        let mut seq = pool.begin()?;
        append(&mut pool, &mut seq, 0, 0x7fc1)?;
        trace.push(append(&mut pool, &mut seq, 1, 0x7fc1));
        observe_sequence(&mut trace, &pool, &seq, 1)?;
        pool.release(seq).map_err(|e| e.error)?;
        Ok(())
    }
);
