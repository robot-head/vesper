//! The host supplies ordered iterators from both the production tree and
//! the standard library. Summarize comparisons without sampling or hashing.
use crate::{Request, counts::count};
use std::cmp::Ordering;
use std::collections::BTreeMap;
use vesper_alloc::{CacheBTree, CacheBTreeConfig, Canonical, ReverseOrder};

pub(super) struct Rng(pub u64);
impl Rng {
    pub(super) fn next(&mut self) -> u64 {
        const LEFT: u32 = 13;
        const RIGHT: u32 = 7;
        const FINAL: u32 = 17;
        self.0 ^= self.0 << LEFT;
        self.0 ^= self.0 >> RIGHT;
        self.0 ^= self.0 << FINAL;
        self.0
    }
}

#[derive(Default)]
struct Comparisons {
    less: usize,
    equal: usize,
    greater: usize,
}

impl Comparisons {
    fn record(&mut self, order: Ordering) {
        match order {
            Ordering::Less => self.less += 1,
            Ordering::Equal => self.equal += 1,
            Ordering::Greater => self.greater += 1,
        }
    }

    fn write(&self) {
        println!("{} {} {}", self.less, self.equal, self.greater);
    }
}

pub(super) fn observe(request: &mut Request<'_>) {
    match request.word() {
        "random" => random(request),
        "bounds" => ranges(request),
        "reverse" => {
            let mut tree = CacheBTree::<i32, (), ReverseOrder<Canonical>>::new();
            for word in &mut request.0 {
                tree.insert(word.parse().unwrap(), ()).unwrap();
            }
            let keys: Vec<_> = tree.iter().map(|(key, _)| *key).collect();
            println!("{keys:?} {:?}", tree.check_invariants());
        }
        "limits" => limits(request),
        "move" => relocate(request.size() as u64, request.size() as u64),
        "churn" => churn(request),
        _ => panic!("unknown tree operation"),
    }
}

fn random(request: &mut Request<'_>) {
    const PERCENT: u64 = 100;
    let mut rng = Rng(request.size() as u64);
    let rounds = request.size();
    let keys = request.size() as u64;
    let pivot = request.size();
    let grow = request.size() as u64;
    let shrink = request.size() as u64;
    let interval = request.size();
    let mut tree = CacheBTree::<u32, u64>::new();
    let mut model = BTreeMap::new();
    let mut maximum = 0;
    let mut ops = Comparisons::default();
    let mut walks = Comparisons::default();
    let mut checks = 0;
    for round in 0..rounds {
        let k = (rng.next() % keys) as u32;
        let rate = if round < pivot { grow } else { shrink };
        if rng.next() % PERCENT < rate {
            let value = rng.next();
            ops.record(tree.insert(k, value).unwrap().cmp(&model.insert(k, value)));
        } else {
            ops.record(tree.remove(&k).cmp(&model.remove(&k)));
        }
        if round % interval == 0 {
            checks += usize::from(tree.check_invariants().is_ok());
            walks.record(tree.iter().cmp(model.iter()));
        }
        maximum = maximum.max(tree.stats().height);
    }
    let mut drain = Comparisons::default();
    for (key, value) in model {
        drain.record(tree.remove(&key).cmp(&Some(value)));
    }
    ops.write();
    walks.write();
    drain.write();
    println!(
        "{checks} {maximum} {} {:?}",
        tree.len(),
        tree.check_invariants()
    );
}

fn ranges(request: &mut Request<'_>) {
    let mut tree = CacheBTree::<u64, u64>::new();
    let mut model = BTreeMap::new();
    let count = request.size() as u64;
    let stride = request.size() as u64;
    let modulus = request.size() as u64;
    for i in 0..count {
        let key = i.wrapping_mul(stride) % modulus;
        tree.insert(key, i).unwrap();
        model.insert(key, i);
    }
    let mut walks = Comparisons::default();
    while let Some(first) = request.0.next() {
        let a = first.parse::<u64>().unwrap();
        let b = request.size() as u64;
        walks.record(tree.range(a..b).cmp(model.range(a..b)));
        walks.record(tree.range(a..=b).cmp(model.range(a..=b)));
        walks.record(tree.range(a..).cmp(model.range(a..)));
        walks.record(tree.range(..b).cmp(model.range(..b)));
    }
    walks.record(tree.first().cmp(&model.first_key_value()));
    walks.record(tree.last().cmp(&model.last_key_value()));
    walks.write();
    *tree.get_mut(model.keys().next().unwrap()).unwrap() = 7;
    println!("{}", tree.first().unwrap().1);
}

fn limits(request: &mut Request<'_>) {
    for word in &mut request.0 {
        let config = CacheBTreeConfig {
            max_len: word.parse().unwrap(),
        };
        match CacheBTree::<u8, String>::with_config(config) {
            Err(error) => println!("{error:?}"),
            Ok(mut tree) => {
                for (key, value) in [(1, "a"), (2, "b"), (2, "c"), (3, "d")] {
                    println!("{:?}", tree.insert(key, value.to_owned()));
                }
            }
        }
    }
}

fn relocate(count: u64, extra: u64) {
    let mut tree = CacheBTree::<u64, u64>::new();
    for i in 0..count {
        tree.insert(i, i * 2).unwrap();
    }
    let boxed = Box::new(tree);
    let mut moved = *boxed;
    let copy = moved.clone();
    moved.insert(extra, 1).unwrap();
    println!(
        "{} {:?} {:?}",
        copy.len(),
        moved.get(&(count - 1)),
        copy.check_invariants()
    );
}

fn churn(request: &mut Request<'_>) {
    let mut rng = Rng(request.size() as u64);
    let capacity = request.size();
    let mut tree = CacheBTree::<u64, u64>::new();
    tree.reserve(capacity).unwrap();
    let mut live = Vec::with_capacity(capacity);
    for _ in 0..request.size() {
        let key = rng.next();
        if tree.insert(key, key).unwrap().is_none() {
            live.push(key);
        }
    }
    let mut removed = Comparisons::default();
    let mut inserted = Comparisons::default();
    let mut cycle = |tree: &mut CacheBTree<u64, u64>, live: &mut [u64], rounds: usize| {
        for _ in 0..rounds {
            let i = (rng.next() % live.len() as u64) as usize;
            let old = live[i];
            removed.record(tree.remove(&old).cmp(&Some(old)));
            let key = rng.next();
            inserted.record(tree.insert(key, key).unwrap().cmp(&None));
            live[i] = key;
        }
    };
    cycle(&mut tree, &mut live, request.size());
    let rounds = request.size();
    let (lookups, n) = count(|| {
        cycle(&mut tree, &mut live, rounds);
        live.iter()
            .map(|key| *tree.get(key).unwrap() & 1)
            .sum::<u64>()
    });
    std::hint::black_box(lookups);
    removed.write();
    inserted.write();
    println!("{n} {:?}", tree.check_invariants());
}
