pub mod verdict;
use std::collections::BTreeMap;
use verdict::{Trace, observe};
use vesper_quarry::Value;
use vesper_quarry::device::{CrashChoice, FileId, SimDevice};
use vesper_quarry::store::{Store, StoreErrorKind, StoreLimits, StoreRecovery, Txn};

// Tags distinguish variable-length observations from interleaved workloads.
const COMMIT: u64 = 1;
const FAILURE: u64 = 2;
const PINS: u64 = 3;
const APPENDED: u64 = 4;
const RECOVERED: u64 = 5;
const BOUNDARIES: u64 = 6;
const CRASH: u64 = 7;
const CHECKED: u64 = 8;
const ATOMIC: u64 = 9;
const SCANS: &str = "recovered_indexes";
const FRAME_HEADER: usize = 16;
const LENGTH_BYTES: usize = size_of::<u32>();

type State = BTreeMap<(String, u64), Vec<Value>>;

fn limits() -> StoreLimits {
    StoreLimits {
        pool_frames: 6,
        log_region_bytes: 512 << 10,
        btree_fanout: 3,
        leaf_max_versions: 4,
        checkpoint_step_pages: 2,
        max_group_pages: 256,
        ..StoreLimits::default()
    }
}

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

/// What the workload observed before it stopped.
#[derive(Clone, Debug, Default)]
struct Observed {
    /// Committed logical state after each commit timestamp (0: empty).
    states: BTreeMap<u64, State>,
    /// Newest timestamp acknowledged durable.
    acked: u64,
    /// Newest timestamp appended to the log.
    appended: u64,
}

fn random_row(rng: &mut Rng, table: &str) -> Vec<Value> {
    if table == "a" {
        let len = [0usize, 5, 40, 300, 1200][rng.below(5) as usize];
        let text: String = (0..len)
            .map(|i| (b'a' + ((i as u64 + rng.0) % 26) as u8) as char)
            .collect();
        vec![
            Value::U64(rng.next()),
            if rng.below(4) == 0 {
                Value::Null
            } else {
                Value::Text(text)
            },
            if rng.below(3) == 0 {
                Value::Null
            } else {
                Value::F64((rng.below(1_000_000) as f64) / 7.0)
            },
        ]
    } else {
        vec![
            Value::I64(rng.next() as i64),
            if rng.below(3) == 0 {
                Value::Null
            } else {
                Value::Bool(rng.below(2) == 1)
            },
        ]
    }
}

struct Active {
    txn: Txn,
    view: State,
    writes: State,
    deletes: Vec<(String, u64)>,
}

/// Runs the workload; stops at the first `Crashed`/`Io` error.
fn workload(trace: &mut Trace, dev: &mut SimDevice, seed: u64, steps: usize, obs: &mut Observed) {
    obs.states.insert(0, State::new());
    let Ok((mut s, _)) = Store::open(&mut *dev, limits()) else {
        return;
    };
    if s.execute_ddl(
        "CREATE TABLE a (k U64 NOT NULL, v TEXT NULL, f F64 NULL); \
             CREATE TABLE b (k I64 NOT NULL, flag BOOL NULL)",
    )
    .is_err()
    {
        return;
    }
    // Secondary indexes are maintained in the same commit groups.
    if s.create_index("a_v", "a", "v").is_err() || s.create_index("b_k", "b", "k").is_err() {
        return;
    }
    let mut rng = Rng(seed);
    let mut active: Vec<Active> = Vec::new();
    let latest = |obs: &Observed| obs.states.values().next_back().cloned().unwrap_or_default();
    for _ in 0..steps {
        let r: Result<(), vesper_quarry::store::StoreError> = (|| {
            match rng.below(100) {
                0..=14 if active.len() < 2 => {
                    let txn = s.begin()?;
                    let view = obs.states[&txn.snapshot()].clone();
                    active.push(Active {
                        txn,
                        view,
                        writes: State::new(),
                        deletes: Vec::new(),
                    });
                }
                0..=49 if !active.is_empty() => {
                    let i = rng.below(active.len() as u64) as usize;
                    let a = &mut active[i];
                    let table = if rng.below(3) == 0 { "b" } else { "a" };
                    let visible: Vec<u64> = a
                        .view
                        .keys()
                        .filter(|(t, _)| t == table)
                        .map(|(_, r)| *r)
                        .collect();
                    let op = rng.below(10);
                    if op < 5 || visible.is_empty() {
                        let row = random_row(&mut rng, table);
                        let id = s.insert(&mut a.txn, table, &row)?;
                        a.view.insert((table.into(), id), row.clone());
                        a.writes.insert((table.into(), id), row);
                    } else {
                        let id = visible[rng.below(visible.len() as u64) as usize];
                        let key = (table.to_string(), id);
                        if op < 8 {
                            let row = random_row(&mut rng, table);
                            match s.update(&mut a.txn, table, id, &row) {
                                Ok(()) => {
                                    a.view.insert(key.clone(), row.clone());
                                    a.writes.insert(key, row);
                                }
                                Err(e) if e.kind == StoreErrorKind::Conflict => {}
                                Err(e) => return Err(e),
                            }
                        } else {
                            match s.delete(&mut a.txn, table, id) {
                                Ok(()) => {
                                    a.view.remove(&key);
                                    a.writes.remove(&key);
                                    a.deletes.push(key);
                                }
                                Err(e) if e.kind == StoreErrorKind::Conflict => {}
                                Err(e) => return Err(e),
                            }
                        }
                    }
                }
                50..=69 if !active.is_empty() => {
                    let a = active.remove(rng.below(active.len() as u64) as usize);
                    let deferred = rng.below(3) == 0;
                    let empty = a.writes.is_empty() && a.deletes.is_empty();
                    let mut next = latest(obs);
                    for k in &a.deletes {
                        next.remove(k);
                    }
                    next.extend(a.writes);
                    let r = if deferred {
                        s.commit_deferred(a.txn)
                    } else {
                        s.commit(a.txn)
                    };
                    let c = match r {
                        Ok(c) => c,
                        Err(e) => {
                            // In flight: it may or may not survive.
                            if !empty {
                                obs.appended += 1;
                                obs.states.insert(obs.appended, next);
                            }
                            return Err(e);
                        }
                    };
                    if !empty {
                        trace.num(COMMIT);
                        trace.num(c.ts);
                        trace.num(obs.appended);
                        obs.states.insert(c.ts, next);
                        obs.appended = c.ts;
                    }
                    if c.durable && !empty {
                        obs.acked = c.ts;
                    }
                }
                70..=74 if !active.is_empty() => {
                    let a = active.remove(0);
                    s.abort(a.txn)?;
                }
                75..=79 => {
                    s.flush()?;
                    obs.acked = obs.appended;
                }
                80..=86 => {
                    if s.stats().checkpoint_running {
                        s.checkpoint_step(1 + rng.below(3) as usize)?;
                    } else {
                        s.checkpoint_begin()?;
                    }
                }
                87..=89 => {
                    s.vacuum()?;
                    // Vacuum flushes the log.
                    obs.acked = obs.appended;
                }
                _ => {}
            }
            Ok(())
        })();
        if let Err(e) = r {
            trace.num(FAILURE);
            trace.push(e.kind);
            for a in active {
                std::mem::forget(a.txn);
            }
            return;
        }
    }
    for a in active.drain(..) {
        let _ = s.abort(a.txn);
    }
    trace.num(PINS);
    trace.count(s.stats().pinned);
}

fn contents(s: &mut Store<&mut SimDevice>) -> State {
    let t = s.begin().unwrap();
    let mut out = State::new();
    for table in ["a", "b"] {
        if s.columns(table).is_err() {
            continue;
        }
        for (id, row) in s.scan(&t, table).unwrap() {
            out.insert((table.to_string(), id), row);
        }
    }
    s.commit(t).unwrap();
    out
}

/// Stream both the full recovered state and the independent transaction model.
fn recover(batch: &mut Trace, medium: &mut SimDevice, obs: &Observed, what: &str) -> StoreRecovery {
    let (mut s, report) = Store::open(&mut *medium, limits())
        .unwrap_or_else(|e| panic!("{what}: recovery failed: {e}"));
    s.check()
        .unwrap_or_else(|e| panic!("{what}: invalid store: {e}"));
    let ts = s.stats().last_ts;
    batch.num(ts);
    batch.num(obs.acked);
    batch.num(obs.appended);
    let got = contents(&mut s);
    batch.push(&got);
    batch.push(&obs.states[&ts]);
    // Index lookups over the whole domain equal filtered scans.
    let t = s.begin().unwrap();
    let ix = s.indexes();
    for (name, table, col, lo, hi) in [
        (
            "a_v",
            "a",
            1,
            Value::Text(String::new()),
            Value::Text("{".into()),
        ),
        ("b_k", "b", 0, Value::I64(i64::MIN), Value::I64(i64::MAX)),
    ] {
        batch.num(u64::from(ix.contains_key(name)));
        if !ix.contains_key(name) {
            continue;
        }
        let scan = s.scan(&t, table).unwrap();
        batch.count(scan.len());
        for item in scan {
            batch.push(&item.1[col]);
            batch.push(item);
        }
        let found = s.lookup_range(&t, name, &lo, &hi).unwrap();
        batch.count(found.len());
        for item in found {
            batch.push(item);
        }
    }
    s.commit(t).unwrap();
    batch.count(s.stats().pinned);
    batch.flush(SCANS, false);
    drop(s);
    report
}

fn record(trace: &mut Trace, r: &StoreRecovery) {
    trace.num(RECOVERED);
    trace.count(r.images_restored);
    trace.count(r.redone);
    trace.count(r.incomplete);
    trace.num(u64::from(r.previous_region));
}

/// Frame boundaries inside a log write (which always starts at a frame).
fn frame_boundaries(data: &[u8]) -> Vec<usize> {
    let mut out = vec![0];
    let mut at = 0;
    while at + FRAME_HEADER <= data.len() {
        let len = u32::from_le_bytes(data[at..at + LENGTH_BYTES].try_into().unwrap()) as usize;
        at += FRAME_HEADER + len;
        if at > data.len() {
            break;
        }
        out.push(at);
    }
    out
}

fn enumerate(seed: u64, steps: usize, trace: &mut Trace, batch: &mut Trace, boundaries: &mut u64) {
    let mut full = SimDevice::new();
    let mut obs = Observed::default();
    workload(trace, &mut full, seed, steps, &mut obs);
    let total = full.stats().ops;
    eprintln!(
        "seed {seed}: {} ops, appended ts {}, acked {}",
        total, obs.appended, obs.acked
    );
    trace.num(APPENDED);
    trace.num(obs.appended);
    for n in 0..total {
        let mut dev = SimDevice::new();
        dev.crash_after(n);
        let mut obs = Observed::default();
        workload(trace, &mut dev, seed, steps, &mut obs);

        for (i, choice) in [
            CrashChoice::LoseUnsynced,
            CrashChoice::KeepUnsynced,
            CrashChoice::Subset { seed: n },
            CrashChoice::Subset { seed: n ^ 0xabcdef },
        ]
        .into_iter()
        .enumerate()
        {
            let mut medium = dev.crash(choice);
            let r = recover(
                batch,
                &mut medium,
                &obs,
                &format!("seed {seed} op {n} choice {i}"),
            );
            record(trace, &r);
        }
        if let Some((_, data)) = dev.last_pending_write(FileId::Wal) {
            if data.len() >= FRAME_HEADER {
                for b in frame_boundaries(data) {
                    let mut medium = dev.crash_tearing(FileId::Wal, b);
                    let r = recover(
                        batch,
                        &mut medium,
                        &obs,
                        &format!("seed {seed} op {n} WAL cut at frame boundary {b}"),
                    );
                    record(trace, &r);
                    *boundaries += 1;
                }
            }
        }
    }
}

observe!(
    every_crash_point_and_wal_record_boundary_recovers_a_committed_prefix,
    trace,
    {
        let mut batch = Trace::default();
        let mut boundaries = 0;
        for seed in [11, 12] {
            enumerate(seed, 300, &mut trace, &mut batch, &mut boundaries);
        }
        batch.flush(SCANS, true);
        trace.num(BOUNDARIES);
        trace.num(boundaries);
    }
);

observe!(crashes_during_recovery_recover_the_same_state, trace, {
    let seed = 13;
    let mut full = SimDevice::new();
    let mut obs = Observed::default();
    workload(&mut trace, &mut full, seed, 60, &mut obs);
    let total = full.stats().ops;
    let mut checked = 0;
    for n in [total / 3, total / 2, total - 2] {
        let mut dev = SimDevice::new();
        dev.crash_after(n);
        let mut obs = Observed::default();
        workload(&mut trace, &mut dev, seed, 60, &mut obs);
        let crashed = dev.crash(CrashChoice::KeepUnsynced);
        // Count recovery's own device operations, then crash at each.
        let mut probe = crashed.clone();
        let before = probe.stats().ops;
        drop(Store::open(&mut probe, limits()).unwrap());
        let ops = probe.stats().ops - before;
        let mut reference = crashed.clone();
        let (mut s, _) = Store::open(&mut reference, limits()).unwrap();
        let expect = contents(&mut s);
        drop(s);
        for k in 0..ops {
            for choice in [CrashChoice::LoseUnsynced, CrashChoice::Subset { seed: k }] {
                let mut medium = crashed.clone();
                medium.crash_after(k);
                trace.num(CRASH);
                trace.num(u64::from(Store::open(&mut medium, limits()).is_err()));
                let mut again = medium.crash(choice);
                let (mut s, _) = Store::open(&mut again, limits())
                    .unwrap_or_else(|e| panic!("op {n} recovery crash {k}: {e}"));
                s.check().unwrap();
                trace.push(contents(&mut s));
                trace.push(&expect);
                checked += 1;
            }
        }
    }
    trace.num(CHECKED);
    trace.count(checked);
});

observe!(
    creation_crashes_at_every_operation_leave_a_usable_store,
    trace,
    {
        for n in 0..40 {
            let mut dev = SimDevice::new();
            dev.crash_after(n);
            let mut obs = Observed::default();
            workload(&mut trace, &mut dev, 99, 3, &mut obs);
            for choice in [
                CrashChoice::LoseUnsynced,
                CrashChoice::KeepUnsynced,
                CrashChoice::Subset { seed: n },
            ] {
                let mut medium = dev.crash(choice);
                let (mut s, _) =
                    Store::open(&mut medium, limits()).unwrap_or_else(|e| panic!("op {n}: {e}"));
                s.check().unwrap();
                // Either both tables exist (the DDL group survived) or none.
                let a = s.columns("a").is_ok();
                trace.num(ATOMIC);
                trace.num(u64::from(a));
                trace.num(u64::from(s.columns("b").is_ok()));
                if !a {
                    s.execute_ddl("CREATE TABLE a (k U64 NOT NULL, v TEXT NULL, f F64 NULL)")
                        .unwrap();
                }
                let mut t = s.begin().unwrap();
                s.insert(&mut t, "a", &[Value::U64(1), Value::Null, Value::Null])
                    .unwrap();
                s.commit(t).unwrap();
            }
        }
    }
);
