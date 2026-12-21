//! Exercise real readers and writers. The writer's committed state, every
//! scan and each point lookup go to the verifier after the threads join.
pub mod verdict;
use std::collections::BTreeMap;
use std::sync::Mutex;
use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::time::{Duration, Instant};
use verdict::{Trace, observe};
use vesper_quarry::Value;
use vesper_quarry::device::SimDevice;
use vesper_quarry::store::{Store, StoreErrorKind, StoreLimits};

const SNAPSHOTS: &str = "reader_snapshots";
const SNAPSHOT_BATCH: usize = 32;
const READERS: u64 = 4;
const WRITERS: u64 = 4;
const INITIAL_ROWS: u64 = 40;
const SNAPSHOT_LOOKUPS: u64 = 4;
const WRITER_COMMITS: u64 = 400;
const TRANSFERS: u64 = 60;
const STRESS_SECONDS: u64 = 6;
const ACCOUNTS: u64 = 6;
const BALANCE: usize = 1;
const MULTIPLIER: u64 = 0x2545_f491_4f6c_dd1d;
const FIRST: u32 = 12;
const SECOND: u32 = 25;
const THIRD: u32 = 27;
const TOTAL: u64 = 1_000_000;

fn limits() -> StoreLimits {
    StoreLimits {
        pool_frames: 8,
        btree_fanout: 3,
        leaf_max_versions: 4,
        checkpoint_step_pages: 2,
        log_region_bytes: 2 << 20,
        ..StoreLimits::default()
    }
}
fn open() -> Store<SimDevice> {
    let (mut s, _) = Store::open(SimDevice::new(), limits()).unwrap();
    s.execute_ddl("CREATE TABLE acct (owner U64 NOT NULL, balance U64 NOT NULL, note TEXT NULL)")
        .unwrap();
    s
}
fn acct(owner: u64, balance: u64) -> Vec<Value> {
    vec![
        Value::U64(owner),
        Value::U64(balance),
        Value::Text(format!("owner {owner}")),
    ]
}
fn balance(row: &[Value]) -> u64 {
    match row[BALANCE] {
        Value::U64(b) => b,
        ref v => panic!("balance {v:?}"),
    }
}
// xorshift64*: deterministic per thread.
struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 >> FIRST;
        self.0 ^= self.0 << SECOND;
        self.0 ^= self.0 >> THIRD;
        self.0.wrapping_mul(MULTIPLIER)
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}
type State = BTreeMap<u64, Vec<Value>>;

// One writer thread transfers, inserts and deletes (conserving the total)
// while four readers check every snapshot against the recorded history.
observe!(
    readers_see_exact_snapshots_while_a_writer_splits_and_merges,
    trace,
    {
        let s = open();
        let mut state: State = BTreeMap::new();
        let mut t = s.begin().unwrap();
        for i in 0..INITIAL_ROWS {
            let row = acct(i, TOTAL / INITIAL_ROWS);
            let id = s.insert(&mut t, "acct", &row).unwrap();
            state.insert(id, row);
        }
        let ts0 = s.commit(t).unwrap().ts;
        let history: Mutex<BTreeMap<u64, State>> =
            Mutex::new(BTreeMap::from([(ts0, state.clone())]));
        let done = AtomicBool::new(false);
        let checked = AtomicU64::new(0);
        let snapshots = Mutex::new(Vec::<Trace>::new());
        let deadline = Instant::now() + Duration::from_secs(STRESS_SECONDS);
        std::thread::scope(|scope| {
            scope.spawn(|| {
                // Readers stop even if this thread panics.
                struct Done<'a>(&'a AtomicBool);
                impl Drop for Done<'_> {
                    fn drop(&mut self) {
                        self.0.store(true, Ordering::SeqCst);
                    }
                }
                let _done = Done(&done);
                let mut rng = Rng(0x9e37_79b9_7f4a_7c15);
                let mut commits = 0;
                let mut deferred = false;
                while commits < WRITER_COMMITS && Instant::now() < deadline {
                    // A deferred commit is invisible to new snapshots until
                    // the log is synced; the writer's next transaction must
                    // see it (first committer wins otherwise).
                    if deferred {
                        s.flush().unwrap();
                    }
                    let mut t = s.begin().unwrap();
                    let ids: Vec<u64> = state.keys().copied().collect();
                    let pick = |rng: &mut Rng| ids[rng.below(ids.len() as u64) as usize];
                    match rng.below(10) {
                        // Insert: a new account funded by an existing one.
                        0..=2 if state.len() < 120 => {
                            let from = pick(&mut rng);
                            let fb = balance(&state[&from]);
                            let amount = fb / 2;
                            let mut f = state[&from].clone();
                            f[BALANCE] = Value::U64(fb - amount);
                            s.update(&mut t, "acct", from, &f).unwrap();
                            let row = acct(rng.below(1 << 20), amount);
                            let id = s.insert(&mut t, "acct", &row).unwrap();
                            state.insert(from, f);
                            state.insert(id, row);
                        }
                        // Delete: an account's balance moves to another.
                        3..=5 if state.len() > 8 => {
                            let gone = pick(&mut rng);
                            let mut to = pick(&mut rng);
                            while to == gone {
                                to = pick(&mut rng);
                            }
                            let mut r = state[&to].clone();
                            r[BALANCE] = Value::U64(balance(&r) + balance(&state[&gone]));
                            s.delete(&mut t, "acct", gone).unwrap();
                            s.update(&mut t, "acct", to, &r).unwrap();
                            state.remove(&gone);
                            state.insert(to, r);
                        }
                        // Transfer.
                        _ => {
                            let (a, b) = (pick(&mut rng), pick(&mut rng));
                            if a == b {
                                s.abort(t).unwrap();
                                continue;
                            }
                            let amount = rng.below(balance(&state[&a]) + 1);
                            let mut ra = state[&a].clone();
                            let mut rb = state[&b].clone();
                            ra[BALANCE] = Value::U64(balance(&ra) - amount);
                            rb[BALANCE] = Value::U64(balance(&rb) + amount);
                            s.update(&mut t, "acct", a, &ra).unwrap();
                            s.update(&mut t, "acct", b, &rb).unwrap();
                            state.insert(a, ra);
                            state.insert(b, rb);
                        }
                    }
                    // Deferred commits make visibility lag installation.
                    deferred = rng.below(3) == 0;
                    let c = if deferred {
                        s.commit_deferred(t).unwrap()
                    } else {
                        s.commit(t).unwrap()
                    };
                    history.lock().unwrap().insert(c.ts, state.clone());
                    commits += 1;
                }
                s.flush().unwrap();
            });
            for r in 0..READERS {
                let snapshots = &snapshots;
                let (s, history, done, checked) = (&s, &history, &done, &checked);
                scope.spawn(move || {
                    let mut rng = Rng(0x1234_5678 + r);
                    while !done.load(Ordering::SeqCst) {
                        let t = s.begin().unwrap();
                        let rows = s.scan(&t, "acct").unwrap();
                        let total: u64 = rows.iter().map(|(_, row)| balance(row)).sum();
                        let mut observation = Trace::default();
                        observation.num(total);
                        // Point reads through the same tree agree with the scan.
                        for _ in 0..SNAPSHOT_LOOKUPS {
                            let (id, row) = &rows[rng.below(rows.len() as u64) as usize];
                            observation.push(s.get(&t, "acct", *id).unwrap());
                            observation.push(Some(row));
                        }
                        let snap = t.snapshot();
                        s.commit(t).unwrap();
                        // The writer records a commit right after it returns.
                        let expected = loop {
                            if let Some(st) = history.lock().unwrap().get(&snap) {
                                break st.clone();
                            }
                            std::thread::yield_now();
                        };
                        let got: State = rows.into_iter().collect();
                        observation.push(got);
                        observation.push(expected);
                        snapshots.lock().unwrap().push(observation);
                        checked.fetch_add(1, Ordering::Relaxed);
                    }
                });
            }
        });
        let mut s = s;
        let shapes = s.check().unwrap();
        let st = s.stats();
        let observed = snapshots.into_inner().unwrap();
        for group in observed.chunks(SNAPSHOT_BATCH) {
            let mut batch = Trace::default();
            batch.num(group.len() as u64);
            for snapshot in group {
                batch.append(snapshot);
            }
            batch.verdict(SNAPSHOTS);
        }
        trace.num(st.pinned as u64);
        trace.num(st.leaked_pins);
        trace.num(checked.load(Ordering::Relaxed));
        trace.num(observed.len() as u64);
        trace.num(st.evictions);
        trace.num(shapes["acct"].height as u64);
    }
);

// Writers on several threads race on the same rows: no-wait locks and
// first-committer-wins turn every race into a typed `Conflict`, retried
// by the caller, and no transfer is lost.
observe!(conflicting_writer_threads_never_lose_an_update, trace, {
    let s = open();
    let mut t = s.begin().unwrap();
    let ids: Vec<u64> = (0..ACCOUNTS)
        .map(|i| s.insert(&mut t, "acct", &acct(i, 1000)).unwrap())
        .collect();
    s.commit(t).unwrap();
    let conflicts = Mutex::new(Vec::new());
    let applied = AtomicU64::new(0);
    std::thread::scope(|scope| {
        for w in 0..WRITERS {
            let (s, ids, conflicts, applied) = (&s, &ids, &conflicts, &applied);
            scope.spawn(move || {
                let mut rng = Rng(0xabcd + w);
                let mut done = 0;
                while done < TRANSFERS {
                    let a = ids[rng.below(ACCOUNTS) as usize];
                    let mut b = ids[rng.below(ACCOUNTS) as usize];
                    if a == b {
                        b = ids[(ids.iter().position(|&x| x == a).unwrap() + 1) % ids.len()];
                    }
                    let mut t = s.begin().unwrap();
                    let r = (|| {
                        let mut ra = s.get(&t, "acct", a)?.expect("row");
                        let mut rb = s.get(&t, "acct", b)?.expect("row");
                        let amount = balance(&ra).min(7);
                        ra[BALANCE] = Value::U64(balance(&ra) - amount);
                        rb[BALANCE] = Value::U64(balance(&rb) + amount);
                        s.update(&mut t, "acct", a, &ra)?;
                        s.update(&mut t, "acct", b, &rb)?;
                        Ok(())
                    })();
                    match r {
                        Ok(()) => {
                            s.commit(t).unwrap();
                            applied.fetch_add(1, Ordering::Relaxed);
                            done += 1;
                        }
                        Err(e) => {
                            let e: vesper_quarry::store::StoreError = e;
                            conflicts.lock().unwrap().push(e.kind);
                            s.abort(t).unwrap();
                            if e.kind != StoreErrorKind::Conflict {
                                break;
                            }
                        }
                    }
                }
            });
        }
    });
    let t = s.begin().unwrap();
    let total: u64 = s
        .scan(&t, "acct")
        .unwrap()
        .iter()
        .map(|(_, r)| balance(r))
        .sum();
    s.commit(t).unwrap();
    let errors = conflicts.into_inner().unwrap();
    trace.num(errors.len() as u64);
    for kind in errors {
        trace.push(kind);
    }
    trace.num(total);
    trace.num(applied.load(Ordering::Relaxed));
    let st = s.stats();
    trace.num(st.locks as u64);
    trace.num(st.active_txns as u64);
    trace.num(st.pinned as u64);
});
