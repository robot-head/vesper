pub mod verdict;
use verdict::observe;
use vesper_tensor::{Error, shape::*};

observe!(
    canonical_products_are_checked_and_keep_runtime_obligations,
    trace,
    Error,
    {
        let mut d = Dimensions::new(64, 16, 16)?;
        let batch = d.symbol("Batch")?;
        let heads = d.symbol("Heads")?;
        let two = d.constant(2)?;
        let left_pair = d.multiply(batch, two)?;
        let left = d.multiply(left_pair, heads)?;
        let right_pair = d.multiply(heads, batch)?;
        let right = d.multiply(two, right_pair)?;
        let env = Environment::new();
        trace.push(d.normalize(left, &env)?);
        trace.push(d.normalize(right, &env)?);
        let checked = d.unify(left, right, &env)?;
        trace.flag(checked.is_resolved());
        trace.push(checked.discharge(&d, &env));
        let mut env = Environment::from([("Batch".into(), 4), ("Heads".into(), 8)]);
        checked.discharge(&d, &env)?;
        trace.num(d.value(left, &env)?);
        env.insert("Batch".into(), u64::MAX);
        trace.push(checked.discharge(&d, &env));
        Ok(())
    }
);

observe!(
    ambiguous_equality_never_infers_a_factor_or_cancels_zero,
    trace,
    Error,
    {
        let mut d = Dimensions::new(32, 16, 16)?;
        let a = d.symbol("A")?;
        let b = d.symbol("B")?;
        let ab = d.multiply(a, b)?;
        let twelve = d.constant(12)?;
        let pending = d.unify(ab, twelve, &Environment::new())?;
        trace.count(pending.obligations().len());
        for term in pending.obligations() {
            trace.push(term);
        }
        for (a, b) in [(3, 4), (2, 6), (4, 4), (0, 12)] {
            let result =
                pending.discharge(&d, &Environment::from([("A".into(), a), ("B".into(), b)]));
            trace.num(a);
            trace.num(b);
            trace.flag(result.is_ok());
        }
        let zero = d.constant(0)?;
        let za = d.multiply(zero, a)?;
        trace.flag(d.unify(za, zero, &Environment::new())?.is_resolved());
        let max = d.constant(u64::MAX)?;
        let two = d.constant(2)?;
        let overflowing = d.multiply(max, two)?;
        let zero_overflow = d.multiply(zero, overflowing)?;
        trace.push(d.normalize(zero_overflow, &Environment::new()));
        Ok(())
    }
);

observe!(
    matmul_checks_contraction_zero_block_overflow_and_output_budget,
    trace,
    Error,
    {
        let mut d = Dimensions::new(64, 16, 16)?;
        let m = d.constant(3)?;
        let k = d.symbol("K")?;
        let rk = d.constant(64)?;
        let n = d.symbol("N")?;
        let axes = [m, k, rk, n];
        let pending = d.matmul(axes, Some(32), &Environment::new())?;
        trace.flag(pending.is_resolved());
        let env = Environment::from([("K".into(), 64), ("N".into(), 7)]);
        pending.discharge(&d, &env)?;
        trace.push(d.resolved_matmul(axes, Some(32), &env, 21)?);
        trace.push(d.resolved_matmul(axes, Some(32), &env, 20).err());
        trace.push(d.matmul(axes, Some(0), &env).err());
        let mismatch = Environment::from([("K".into(), 32), ("N".into(), 7)]);
        trace.push(d.matmul(axes, Some(32), &mismatch).err());
        let bad_align = d.constant(33)?;
        trace.flag(
            d.matmul([m, bad_align, bad_align, m], Some(32), &env)
                .is_err(),
        );
        let zero = d.constant(0)?;
        trace.flag(d.matmul([zero, rk, rk, m], None, &env).is_err());
        let max = d.constant(u64::MAX)?;
        trace.push(d.matmul([max, rk, rk, m], None, &env));
        let overflow_env = Environment::from([("K".into(), 64), ("N".into(), u64::MAX)]);
        trace.push(pending.discharge(&d, &overflow_env));
        Ok(())
    }
);

observe!(
    gqa_and_rope_reject_all_zero_ratios_and_odd_widths,
    trace,
    Error,
    {
        for q in 0..20 {
            for kv in 0..12 {
                let ratio = gqa_ratio(q, kv);
                trace.flag(ratio.is_ok());
                if ratio.is_ok() {
                    for head in 0..q {
                        trace.num(gqa_kv_head(q, kv, head)?);
                    }
                    trace.flag(gqa_kv_head(q, kv, q).is_err());
                }
            }
        }
        let mut d = Dimensions::new(16, 8, 8)?;
        let q = d.symbol("QueryHeads")?;
        let kv = d.symbol("KvHeads")?;
        let w = d.symbol("HeadDim")?;
        let pending = d.gqa_rope(q, kv, w, &Environment::new())?;
        for (query, kv, width) in [
            (32, 8, 128),
            (0, 8, 128),
            (32, 0, 128),
            (32, 8, 0),
            (32, 8, 3),
            (31, 8, 128),
        ] {
            let env = Environment::from([
                ("QueryHeads".into(), query),
                ("KvHeads".into(), kv),
                ("HeadDim".into(), width),
            ]);
            trace.num(query);
            trace.num(kv);
            trace.num(width);
            trace.flag(pending.discharge(&d, &env).is_ok());
        }
        Ok(())
    }
);

observe!(
    expression_limits_and_foreign_ids_fail_without_recursion,
    trace,
    Error,
    {
        trace.flag(Dimensions::new(4097, 2, 2).is_err());
        let mut d = Dimensions::new(8, 3, 2)?;
        let a = d.symbol("Seq")?;
        trace.flag(d.symbol("").is_err());
        trace.flag(d.symbol(&"x".repeat(129)).is_err());
        let aa = d.multiply(a, a)?;
        let aaa = d.multiply(aa, a)?;
        trace.push(d.normalize(aaa, &Environment::new()).err());
        trace.push(d.multiply(aaa, a).err());
        let mut foreign = Dimensions::new(8, 8, 8)?;
        let f = foreign.constant(4)?;
        trace.push(d.value(f, &Environment::new()));
        trace.push(d.multiply(a, f));
        let mut tiny = Dimensions::new(1, 1, 1)?;
        tiny.constant(1)?;
        trace.push(tiny.constant(2).err());
        Ok(())
    }
);

observe!(
    input_matmul_products_are_checked_even_with_small_output,
    trace,
    Error,
    {
        let mut d = Dimensions::new(8, 8, 8)?;
        let large = d.constant(u64::MAX)?;
        let two = d.constant(2)?;
        let one = d.constant(1)?;
        trace.push(d.matmul([two, large, large, one], None, &Environment::new()));
        let symbolic = d.symbol("K")?;
        let pending = d.matmul([two, symbolic, symbolic, one], None, &Environment::new())?;
        trace.push(pending.discharge(&d, &Environment::from([("K".into(), u64::MAX)])));
        Ok(())
    }
);

observe!(
    final_bindings_recheck_predicates_previously_proven_by_an_environment,
    trace,
    Error,
    {
        let mut d = Dimensions::new(8, 8, 8)?;
        let k = d.symbol("K")?;
        let fixed = d.constant(32)?;
        let one = d.constant(1)?;
        let env = Environment::from([("K".into(), 32)]);
        let checked = d.matmul([one, k, fixed, one], Some(32), &env)?;
        trace.flag(checked.is_resolved());
        checked.discharge(&d, &env)?;
        trace.push(checked.discharge(&d, &Environment::new()));
        trace.flag(
            checked
                .discharge(&d, &Environment::from([("K".into(), 64)]))
                .is_err(),
        );
        Ok(())
    }
);
