//! Bazel corpus sharding. Without Bazel's shard variables, Cargo runs everything.
use std::{env, fs, path::PathBuf};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Shard {
    pub index: usize,
    pub total: usize,
}

impl Shard {
    fn parse(index: Option<&str>, total: Option<&str>) -> Self {
        match (index, total) {
            (None, None) => Self { index: 0, total: 1 },
            (Some(index), Some(total)) => {
                let index = index.parse().expect("TEST_SHARD_INDEX must be an integer");
                let total = total.parse().expect("TEST_TOTAL_SHARDS must be an integer");
                assert!(
                    total > 0 && index < total,
                    "invalid corpus shard {index}/{total}"
                );
                Self { index, total }
            }
            _ => panic!("TEST_SHARD_INDEX and TEST_TOTAL_SHARDS must be set together"),
        }
    }

    pub fn from_environment() -> Self {
        let index = env::var("TEST_SHARD_INDEX").ok();
        let total = env::var("TEST_TOTAL_SHARDS").ok();
        let shard = Self::parse(index.as_deref(), total.as_deref());
        if let Some(status) = env::var_os("TEST_SHARD_STATUS_FILE") {
            fs::File::create(PathBuf::from(status)).expect("acknowledge Bazel sharding support");
        }
        shard
    }

    /// The items of `items` this shard owns, by position (four-item blocks,
    /// as `contains`).
    #[allow(dead_code)]
    pub fn keep<T>(self, items: impl IntoIterator<Item = T>) -> impl Iterator<Item = T> {
        items
            .into_iter()
            .enumerate()
            .filter(move |(i, _)| self.contains(*i))
            .map(|(_, item)| item)
    }

    /// A lower bound `n` on a count over the whole corpus, as this shard's
    /// share of it.
    #[allow(dead_code)]
    pub fn share(self, n: usize) -> usize {
        n / self.total
    }

    pub fn contains(self, corpus_index: usize) -> bool {
        // The corpus JIT-samples every fourth index. Assign four-case blocks
        // so each shard receives those samples, rather than concentrating all
        // of them on shard zero when total == 4.
        (corpus_index / 4) % self.total == self.index
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::decision::accepted;
    use serde_json::json;

    const CORPUS: usize = 465;
    const JIT_STEP: usize = 4;

    #[test]
    fn unsharded_runs_every_case() {
        let shard = Shard::parse(None, None);
        let visits: Vec<_> = (0..CORPUS)
            .map(|i| usize::from(shard.contains(i)))
            .collect();
        accepted("shard_visits", json!([visits]));
    }

    #[test]
    fn shards_partition_corpus_exactly_once() {
        let mut rows = Vec::new();
        for total in [1, 2, 4, 7, 16] {
            let mut visits = vec![0; CORPUS];
            for index in 0..total {
                let shard = Shard::parse(Some(&index.to_string()), Some(&total.to_string()));
                for (i, count) in visits.iter_mut().enumerate() {
                    if shard.contains(i) {
                        *count += 1;
                    }
                }
            }
            rows.push(visits);
        }
        accepted("shard_partition", json!(rows));
    }

    #[test]
    fn jit_samples_are_balanced_across_shards() {
        let mut rows = Vec::new();
        for total in [2, 3, 4, 7] {
            let counts: Vec<_> = (0..total)
                .map(|index| {
                    let shard = Shard { index, total };
                    (0..CORPUS)
                        .step_by(JIT_STEP)
                        .filter(|i| shard.contains(*i))
                        .count()
                })
                .collect();
            rows.push(counts);
        }
        accepted("shard_samples", json!(rows));
    }

    #[test]
    fn keep_partitions_items_exactly_once() {
        let mut seen = vec![];
        for index in 0..3 {
            seen.extend(Shard { index, total: 3 }.keep(0..50));
        }
        seen.sort();
        let count = Shard { index: 0, total: 1 }.keep(0..7).count();
        let share = Shard { index: 1, total: 4 }.share(21);
        accepted(
            "shard_keep",
            json!({"seen":seen,"count":count,"share":share}),
        );
    }

    fn observed_panic(index: Option<&str>, total: Option<&str>) -> Option<String> {
        let error = std::panic::catch_unwind(|| Shard::parse(index, total)).err()?;
        error
            .downcast_ref::<String>()
            .cloned()
            .or_else(|| error.downcast_ref::<&str>().map(|s| (*s).to_owned()))
    }

    #[test]
    fn rejects_out_of_range_index() {
        accepted(
            "shard_invalid",
            json!({"panic":observed_panic(Some("4"),Some("4"))}),
        );
    }

    #[test]
    fn rejects_zero_shards() {
        accepted(
            "shard_invalid",
            json!({"panic":observed_panic(Some("0"),Some("0"))}),
        );
    }

    #[test]
    fn rejects_partial_configuration() {
        accepted(
            "shard_partial",
            json!({"panic":observed_panic(None,Some("4"))}),
        );
    }
}
