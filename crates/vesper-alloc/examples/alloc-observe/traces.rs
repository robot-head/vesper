//! Standard library trace generation and raw CacheBTree observations.
use super::Request;
use std::collections::{BTreeMap, HashMap};
use std::fmt::Write as _;
use vesper_alloc::CacheBTree;

pub(super) fn observe(request: &mut Request<'_>) {
    let kind = request.word();
    if kind == "replay" {
        replay_map(&std::fs::read_to_string("packet").unwrap());
        return;
    }
    let seed = request.word().parse().unwrap();
    let ops = request.size();
    let trace = match kind {
        "seq" => gen_seq_trace(seed, ops),
        "map" => {
            let keys = match request.word() {
                "ascending" => Keys::Ascending,
                "descending" => Keys::Descending,
                "random" => Keys::Random,
                _ => panic!("unknown key pattern"),
            };
            gen_map_trace(seed, ops, request.word().parse().unwrap(), keys)
        }
        _ => panic!("unknown trace kind"),
    };
    print!("{trace}");
}

const GAMMA: u64 = 0x9e37_79b9_7f4a_7c15;
const MIX_A: u64 = 0xbf58_476d_1ce4_e5b9;
const MIX_B: u64 = 0x94d0_49bb_1331_11eb;
const SHIFT_A: u32 = 30;
const SHIFT_B: u32 = 27;
const SHIFT_C: u32 = 31;
const FNV_OFFSET: u64 = 0xcbf2_9ce4_8422_2325;
const FNV_PRIME: u64 = 0x0000_0100_0000_01b3;
const VALUES: u64 = 1 << u32::BITS;
const PERCENT: u64 = 100;
const EXTRA_INDICES: u64 = 2;

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        // splitmix64
        self.0 = self.0.wrapping_add(GAMMA);
        let mut z = self.0;
        z = (z ^ (z >> SHIFT_A)).wrapping_mul(MIX_A);
        z = (z ^ (z >> SHIFT_B)).wrapping_mul(MIX_B);
        z ^ (z >> SHIFT_C)
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

fn opt(v: Option<u64>) -> String {
    v.map_or("none".to_string(), |v| v.to_string())
}

// ----- CacheBTree -----------------------------------------------------------

#[derive(Clone, Copy)]
enum Keys {
    Random,
    Ascending,
    Descending,
}

const STRIDE: u64 = 3;
const DESCENDING_START: u64 = 1_000_000;
const ORDERED_PHASES: usize = 2;
const ORDERED_REMOVE: u64 = 70;
const INSERT: u64 = 45;
const REMOVE: u64 = 75;
const GET: u64 = 90;
const RANGE: u64 = 97;
const RANGE_DIVISOR: u64 = 8;
const RANGE_LIMIT: usize = 8;

fn gen_map_trace(seed: u64, ops: usize, space: u64, keys: Keys) -> String {
    let mut rng = Rng(seed);
    let mut oracle = BTreeMap::<u64, u64>::new();
    let mut out = String::new();
    writeln!(
        out,
        "# CacheBTree conformance trace (oracle: BTreeMap<u64, u64>)"
    )
    .unwrap();
    writeln!(
        out,
        "# seed {seed}, {ops} ops; regenerate with VESPER_BLESS=1"
    )
    .unwrap();
    let mut seq = 0u64;
    for _ in 0..ops {
        let key = |rng: &mut Rng, seq: &mut u64| match keys {
            Keys::Random => rng.below(space),
            Keys::Ascending => {
                *seq += 1;
                *seq * STRIDE
            }
            Keys::Descending => {
                *seq += 1;
                DESCENDING_START - *seq * STRIDE
            }
        };
        let roll = rng.below(PERCENT);
        // Ascending/descending traces insert in order, then remove most keys
        // in the same order in their second half.
        let removing = !matches!(keys, Keys::Random) && seq as usize >= ops / ORDERED_PHASES;
        let bound = space.max(seq * STRIDE + 1);
        if removing && roll < ORDERED_REMOVE {
            let k = *oracle
                .keys()
                .nth(rng.below(oracle.len().max(1) as u64) as usize)
                .unwrap_or(&0);
            writeln!(out, "remove {k} => {}", opt(oracle.remove(&k))).unwrap();
        } else if roll < INSERT || (!matches!(keys, Keys::Random) && !removing) {
            let k = key(&mut rng, &mut seq);
            let v = rng.below(VALUES);
            writeln!(out, "insert {k} {v} => {}", opt(oracle.insert(k, v))).unwrap();
        } else if roll < REMOVE {
            let k = if matches!(keys, Keys::Random) {
                rng.below(space)
            } else {
                rng.below(seq * STRIDE + 1)
            };
            writeln!(out, "remove {k} => {}", opt(oracle.remove(&k))).unwrap();
        } else if roll < GET {
            let k = rng.below(bound);
            writeln!(out, "get {k} => {}", opt(oracle.get(&k).copied())).unwrap();
        } else if roll < RANGE {
            let a = rng.below(bound);
            let b = a + rng.below(bound / RANGE_DIVISOR + EXTRA_INDICES);
            let hits: Vec<String> = oracle
                .range(a..b)
                .take(RANGE_LIMIT)
                .map(|(k, v)| format!("{k}={v}"))
                .collect();
            writeln!(out, "range {a} {b} {RANGE_LIMIT} => {}", hits.join(",")).unwrap();
        } else {
            let first = oracle.first_key_value().map(|(k, v)| format!("{k}={v}"));
            let last = oracle.last_key_value().map(|(k, v)| format!("{k}={v}"));
            writeln!(
                out,
                "bounds => {} {} {}",
                oracle.len(),
                first.unwrap_or("none".into()),
                last.unwrap_or("none".into())
            )
            .unwrap();
        }
    }
    let all: Vec<String> = oracle.iter().map(|(k, v)| format!("{k}={v}")).collect();
    writeln!(out, "len => {}", oracle.len()).unwrap();
    writeln!(out, "hash => {:016x}", fnv(&all.join(","))).unwrap();
    out
}

fn fnv(s: &str) -> u64 {
    s.bytes()
        .fold(FNV_OFFSET, |h, b| (h ^ b as u64).wrapping_mul(FNV_PRIME))
}

fn replay_map(text: &str) {
    let mut t = CacheBTree::<u64, u64>::new();
    for line in text.lines() {
        if line.starts_with('#') || line.is_empty() {
            println!("{line}");
            continue;
        }
        let (op, _) = line.split_once(" => ").expect("op => result");
        let mut words = op.split_ascii_whitespace();
        let command = words.next().unwrap();
        let mut number = || words.next().unwrap().parse::<u64>().unwrap();
        let got = match command {
            "insert" => {
                let r = opt(t.insert(number(), number()).expect("insert"));
                t.check_invariants().unwrap();
                r
            }
            "remove" => {
                let r = opt(t.remove(&number()));
                t.check_invariants().unwrap();
                r
            }
            "get" => opt(t.get(&number()).copied()),
            "range" => t
                .range(number()..number())
                .take(number() as usize)
                .map(|(k, v)| format!("{k}={v}"))
                .collect::<Vec<_>>()
                .join(","),
            "bounds" => format!(
                "{} {} {}",
                t.len(),
                t.first().map_or("none".into(), |(k, v)| format!("{k}={v}")),
                t.last().map_or("none".into(), |(k, v)| format!("{k}={v}"))
            ),
            "len" => t.len().to_string(),
            "hash" => {
                let all: Vec<String> = t.iter().map(|(k, v)| format!("{k}={v}")).collect();
                format!("{:016x}", fnv(&all.join(",")))
            }
            other => panic!("unknown op {other}"),
        };
        println!("{op} => {got}");
    }
}

// ----- ChunkSeq -------------------------------------------------------------

const PUSH: u64 = 45;
const POP: u64 = 60;
const SET: u64 = 75;
const READ: u64 = 88;
const FREEZE: u64 = 93;
const THAW: u64 = 96;
const BURST_CHANCE: u64 = 10;
const BURST_SIZE: usize = 40;
const SNAPSHOTS: u64 = 4;

/// `ChunkSeq` semantics pinned by the trace: a transient sequence mutated in
/// place, `freeze NAME` taking an O(1) persistent snapshot, `thaw NAME`
/// replacing the transient with a mutable copy of a snapshot, and `snap NAME`
/// reading a snapshot back (later edits never show through).
fn gen_seq_trace(seed: u64, ops: usize) -> String {
    let mut rng = Rng(seed);
    let mut cur: Vec<u64> = Vec::new();
    let mut snaps: HashMap<String, Vec<u64>> = HashMap::new();
    let mut out = String::new();
    writeln!(
        out,
        "# ChunkSeq conformance trace (oracle: Vec<u64> + snapshots)"
    )
    .unwrap();
    writeln!(
        out,
        "# seed {seed}, {ops} ops; regenerate with VESPER_BLESS=1"
    )
    .unwrap();
    let summary = |v: &[u64]| format!("{} {:016x}", v.len(), fnv(&format!("{v:?}")));
    for _ in 0..ops {
        let roll = rng.below(PERCENT);
        let len = cur.len() as u64;
        if roll < PUSH {
            // Bursts cross 32-element chunk and 1024-element level boundaries.
            let burst = if rng.below(BURST_CHANCE) == 0 {
                BURST_SIZE
            } else {
                1
            };
            for _ in 0..burst {
                let v = rng.below(VALUES);
                cur.push(v);
                writeln!(out, "push {v} => {}", cur.len()).unwrap();
            }
        } else if roll < POP {
            writeln!(out, "pop => {}", opt(cur.pop())).unwrap();
        } else if roll < SET {
            let i = rng.below(len + EXTRA_INDICES);
            let v = rng.below(VALUES);
            let r = match cur.get_mut(i as usize) {
                Some(slot) => {
                    *slot = v;
                    "ok"
                }
                None => "oob",
            };
            writeln!(out, "set {i} {v} => {r}").unwrap();
        } else if roll < READ {
            let i = rng.below(len + EXTRA_INDICES);
            writeln!(out, "get {i} => {}", opt(cur.get(i as usize).copied())).unwrap();
        } else if roll < FREEZE {
            let name = format!("s{}", rng.below(SNAPSHOTS));
            snaps.insert(name.clone(), cur.clone());
            writeln!(out, "freeze {name} => {}", cur.len()).unwrap();
        } else if roll < THAW {
            let name = format!("s{}", rng.below(SNAPSHOTS));
            match snaps.get(&name) {
                Some(s) => {
                    cur = s.clone();
                    writeln!(out, "thaw {name} => {}", cur.len()).unwrap();
                }
                None => writeln!(out, "thaw {name} => missing").unwrap(),
            }
        } else {
            let name = format!("s{}", rng.below(SNAPSHOTS));
            let r = snaps.get(&name).map_or("missing".into(), |s| summary(s));
            writeln!(out, "snap {name} => {r}").unwrap();
        }
    }
    writeln!(out, "all => {}", summary(&cur)).unwrap();
    out
}
