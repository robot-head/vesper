pub mod sample;

use vesper_bench::{MAX_WALSH_PAIRS, walsh_pseudomedian};

#[test]
fn ties_zeros_and_even_medians_keep_full_multiplicity() {
    crate::sample::collect(
        "walsh/ties_zeros_and_even_medians_keep_full_multiplicity",
        || {
            let zeros = walsh_pseudomedian(&[0, 0, 0]).unwrap();
            crate::sample::sample(
                "zero differences",
                &(zeros.pairs, zeros.walsh_averages, zeros.estimate_times_four),
            );
            // Walsh averages are [1, 1, 1, 1.5, 1.5, 2], with median 1.25.
            let tied = walsh_pseudomedian(&[1, 1, 2]).unwrap();
            crate::sample::sample(
                "tied differences",
                &(tied.walsh_averages, tied.estimate_times_four),
            );
            let reordered = walsh_pseudomedian(&[2, 1, 1]).unwrap();
            crate::sample::pair("permuted input", &(reordered), &(tied));
            let shifted = walsh_pseudomedian(&[11, 11, 12]).unwrap();
            crate::sample::sample("shifted estimate", &(shifted.estimate_times_four));
        },
    )
}

#[test]
fn limits_and_signed_extremes_are_exact() {
    crate::sample::collect("walsh/limits_and_signed_extremes_are_exact", || {
        crate::sample::sample("empty input", &(walsh_pseudomedian(&[])));
        crate::sample::sample(
            "too many pairs",
            &(walsh_pseudomedian(&[0; MAX_WALSH_PAIRS + 1])),
        );
        let extreme = walsh_pseudomedian(&[i64::MIN, i64::MAX]).unwrap();
        crate::sample::sample("extreme estimate", &(extreme.estimate_times_four));
        let maximum = walsh_pseudomedian(&[i64::MAX; MAX_WALSH_PAIRS]).unwrap();
        crate::sample::sample("maximum averages", &(maximum.walsh_averages));
        crate::sample::sample("maximum estimate", &(maximum.estimate_times_four));
    })
}
