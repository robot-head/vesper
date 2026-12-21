//! Serializable snapshot isolation: the classic write-skew anomalies that
//! snapshot isolation permits are rejected with a typed `Serialization`
//! error for serializable transactions: on-call doctors (row reads and
//! table scans), the phantom variant through an index range, and Fekete,
//! O'Neil and O'Neil's read-only anomaly. Disjoint serializable work
//! commits, mixed levels keep SI semantics, and a threaded stress test
//! keeps an invariant that write skew would break.
pub mod verdict;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::Mutex;
use verdict::observe;
use vesper_quarry::device::SimDevice;
use vesper_quarry::store::{Isolation, Store, StoreError, StoreErrorKind, StoreLimits, Txn};
use vesper_quarry::Value;

fn open(ddl: &str) -> Store<SimDevice> {
    let (mut s, _) = Store::open(
        SimDevice::new(),
        StoreLimits {
            btree_fanout: 3,
            leaf_max_versions: 4,
            ..StoreLimits::default()
        },
    )
    .unwrap();
    s.execute_ddl(ddl).unwrap();
    s
}
const DOCTORS: &str = "CREATE TABLE doc (name TEXT NOT NULL, on_call BOOL NOT NULL)";
fn doc(name: &str, on: bool) -> Vec<Value> {
    vec![Value::Text(name.into()), Value::Bool(on)]
}
fn doctors() -> (Store<SimDevice>, u64, u64) {
    let s = open(DOCTORS);
    let mut t = s.begin().unwrap();
    let alice = s.insert(&mut t, "doc", &doc("alice", true)).unwrap();
    let bob = s.insert(&mut t, "doc", &doc("bob", true)).unwrap();
    s.commit(t).unwrap();
    (s, alice, bob)
}
fn ser(s: &Store<SimDevice>) -> Txn {
    s.begin_with(Isolation::Serializable).unwrap()
}
fn on_call_by_get(s: &Store<SimDevice>, t: &Txn, ids: [u64; 2]) -> usize {
    ids.iter()
        .filter(|&&id| s.get(t, "doc", id).unwrap().unwrap()[1] == Value::Bool(true))
        .count()
}
fn on_call_by_scan(s: &Store<SimDevice>, t: &Txn) -> usize {
    s.scan(t, "doc")
        .unwrap()
        .iter()
        .filter(|(_, r)| r[1] == Value::Bool(true))
        .count()
}

observe!(write_skew_on_call_doctors_is_rejected, trace, {
    for scan in [false, true] {
        let (s, alice, bob) = doctors();
        let count = |t: &Txn| {
            if scan {
                on_call_by_scan(&s, t)
            } else {
                on_call_by_get(&s, t, [alice, bob])
            }
        };
        // Snapshot isolation: both see two doctors on call, each takes a
        // different one off, both commit: nobody is on call.
        let mut t1 = s.begin().unwrap();
        let mut t2 = s.begin().unwrap();
        trace.push((count(&t1), count(&t2)));
        s.update(&mut t1, "doc", alice, &doc("alice", false))
            .unwrap();
        s.update(&mut t2, "doc", bob, &doc("bob", false)).unwrap();
        s.commit(t1).unwrap();
        s.commit(t2).unwrap();
        let t = s.begin().unwrap();
        trace.push(count(&t));
        s.commit(t).unwrap();

        // Serializable: the second committer is the pivot and aborts.
        let (s, alice, bob) = doctors();
        let count = |t: &Txn| {
            if scan {
                on_call_by_scan(&s, t)
            } else {
                on_call_by_get(&s, t, [alice, bob])
            }
        };
        let mut t1 = ser(&s);
        let mut t2 = ser(&s);
        trace.push((count(&t1), count(&t2)));
        s.update(&mut t1, "doc", alice, &doc("alice", false))
            .unwrap();
        s.update(&mut t2, "doc", bob, &doc("bob", false)).unwrap();
        s.commit(t1).unwrap();
        trace.push(s.commit(t2).err().map(|e| e.kind));
        let t = s.begin().unwrap();
        trace.push(count(&t));
        s.commit(t).unwrap();
        let st = s.stats();
        trace.push((st.locks, st.active_txns, st.ssi_retained));
    }
});

observe!(
    phantom_write_skew_through_an_index_range_is_rejected,
    trace,
    {
        let mut s = open("CREATE TABLE booking (room U64 NOT NULL, hour U64 NOT NULL)");
        s.create_index("booking_hour", "booking", "hour").unwrap();
        // Each transaction books room 1 at 10:00 only if no booking exists
        // between 9 and 11; the predicate reads an empty range (a phantom).
        let mut book = |s: &Store<SimDevice>, t: &mut Txn| {
            let busy = s
                .lookup_range(t, "booking_hour", &Value::U64(9), &Value::U64(11))
                .unwrap();
            trace.push(busy.len());
            s.insert(t, "booking", &[Value::U64(1), Value::U64(10)])
                .unwrap();
        };
        let mut t1 = ser(&s);
        let mut t2 = ser(&s);
        book(&s, &mut t1);
        book(&s, &mut t2);
        s.commit(t1).unwrap();
        trace.push(s.commit(t2).err().map(|e| e.kind));
        // A booking outside the range does not conflict.
        let mut t3 = ser(&s);
        let mut t4 = ser(&s);
        let n = s
            .lookup_range(&t3, "booking_hour", &Value::U64(14), &Value::U64(15))
            .unwrap();
        trace.push(n.len());
        s.insert(&mut t3, "booking", &[Value::U64(2), Value::U64(14)])
            .unwrap();
        let busy = s
            .lookup_range(&t4, "booking_hour", &Value::U64(20), &Value::U64(21))
            .unwrap();
        trace.push(busy.len());
        s.insert(&mut t4, "booking", &[Value::U64(3), Value::U64(20)])
            .unwrap();
        s.commit(t3).unwrap();
        s.commit(t4).unwrap();
    }
);

// Fekete, O'Neil and O'Neil (SIGMOD Record 2004): T2 withdraws from
// checking with a penalty when checking + savings would go negative, T1
// deposits into savings, and a read-only T3 sees T1's deposit but not
// T2's withdrawal: no serial order explains T3's view. T3 ->rw T2 ->rw T1
// makes T2 a pivot.
observe!(read_only_anomaly_is_rejected, trace, {
    let s = open("CREATE TABLE acct (kind TEXT NOT NULL, bal I64 NOT NULL)");
    let mut t = s.begin().unwrap();
    let x = s
        .insert(
            &mut t,
            "acct",
            &[Value::Text("checking".into()), Value::I64(0)],
        )
        .unwrap();
    let y = s
        .insert(
            &mut t,
            "acct",
            &[Value::Text("savings".into()), Value::I64(0)],
        )
        .unwrap();
    s.commit(t).unwrap();
    let bal = |t: &Txn, id| match s.get(t, "acct", id).unwrap().unwrap()[1] {
        Value::I64(v) => v,
        _ => unreachable!(),
    };
    let mut t2 = ser(&s);
    trace.num(bal(&t2, x) as u64);
    trace.num(bal(&t2, y) as u64);
    let mut t1 = ser(&s);
    let y1 = bal(&t1, y);
    s.update(
        &mut t1,
        "acct",
        y,
        &[Value::Text("savings".into()), Value::I64(y1 + 20)],
    )
    .unwrap();
    s.commit(t1).unwrap();
    let t3 = ser(&s);
    trace.push((bal(&t3, x), bal(&t3, y)));
    s.commit(t3).unwrap();
    // T2 withdraws 10 and, seeing a total of 0, charges a penalty of 1.
    s.update(
        &mut t2,
        "acct",
        x,
        &[Value::Text("checking".into()), Value::I64(-11)],
    )
    .unwrap();
    trace.push(s.commit(t2).err().map(|e| e.kind));
});

observe!(disjoint_serializable_work_commits_and_levels_mix, trace, {
    let (s, alice, bob) = doctors();
    // Each reads and writes only its own row: no dangerous structure.
    let mut t1 = ser(&s);
    let mut t2 = ser(&s);
    trace.push(s.get(&t1, "doc", alice).unwrap().is_some());
    trace.push(s.get(&t2, "doc", bob).unwrap().is_some());
    s.update(&mut t1, "doc", alice, &doc("alice", false))
        .unwrap();
    s.update(&mut t2, "doc", bob, &doc("bob", false)).unwrap();
    s.commit(t1).unwrap();
    s.commit(t2).unwrap();
    // A snapshot-isolation reader does not take part in the graph.
    let (s, alice, bob) = doctors();
    let mut t1 = s.begin().unwrap();
    let mut t2 = ser(&s);
    trace.push(on_call_by_get(&s, &t1, [alice, bob]));
    trace.push(on_call_by_get(&s, &t2, [alice, bob]));
    s.update(&mut t1, "doc", alice, &doc("alice", false))
        .unwrap();
    s.update(&mut t2, "doc", bob, &doc("bob", false)).unwrap();
    s.commit(t1).unwrap();
    s.commit(t2).unwrap();
    // A plain write-write conflict stays a Conflict.
    let (s, alice, _) = doctors();
    let mut t1 = ser(&s);
    let mut t2 = ser(&s);
    s.update(&mut t1, "doc", alice, &doc("alice", false))
        .unwrap();
    let e = s
        .update(&mut t2, "doc", alice, &doc("alice", false))
        .err()
        .map(|e| e.kind);
    trace.push(e);
    s.commit(t1).unwrap();
    s.abort(t2).unwrap();
    trace.push(s.stats().ssi_retained);
});

// Four threads keep "at least one doctor on call" while taking doctors
// off and putting them back, each deciding from a scan. Write skew would
// break the invariant; serializable transactions retry on Conflict and
// Serialization errors and every committed snapshot keeps it.
observe!(threads_keep_an_invariant_that_write_skew_breaks, trace, {
    let s = open(DOCTORS);
    let mut t = s.begin().unwrap();
    for i in 0..3 {
        s.insert(&mut t, "doc", &doc(&format!("d{i}"), true))
            .unwrap();
    }
    s.commit(t).unwrap();
    const WORKERS: u64 = 4;
    const GROUPS: u64 = 40;
    const FIRST: u32 = 13;
    const SECOND: u32 = 7;
    const THIRD: u32 = 17;
    let committed = AtomicU64::new(0);
    let observations = Mutex::new((Vec::new(), Vec::new()));
    std::thread::scope(|scope| {
        for w in 0..WORKERS {
            let (s, committed, observations) = (&s, &committed, &observations);
            scope.spawn(move || {
                let mut x = 0x9e37_79b9 ^ w;
                let mut done = 0;
                while done < GROUPS {
                    x ^= x << FIRST;
                    x ^= x >> SECOND;
                    x ^= x << THIRD;
                    let mut t = s.begin_with(Isolation::Serializable).unwrap();
                    let r = (|| -> Result<(), StoreError> {
                        let rows = s.scan(&t, "doc")?;
                        let on: Vec<_> = rows
                            .iter()
                            .filter(|(_, r)| r[1] == Value::Bool(true))
                            .collect();
                        observations.lock().unwrap().0.push(on.len());
                        let (id, row) = &rows[(x % rows.len() as u64) as usize];
                        let flip = row[1] == Value::Bool(false) || on.len() >= 2;
                        if flip {
                            let mut r = row.clone();
                            r[1] = Value::Bool(row[1] != Value::Bool(true));
                            s.update(&mut t, "doc", *id, &r)?;
                        }
                        Ok(())
                    })();
                    let r = match r {
                        Ok(()) => s.commit(t).map(drop),
                        Err(e) => {
                            s.abort(t).unwrap();
                            Err(e)
                        }
                    };
                    match r {
                        Ok(()) => {
                            committed.fetch_add(1, Ordering::Relaxed);
                            done += 1;
                        }
                        Err(e) => {
                            observations.lock().unwrap().1.push(e.kind);
                            if !matches!(
                                e.kind,
                                StoreErrorKind::Conflict | StoreErrorKind::Serialization
                            ) {
                                break;
                            }
                        }
                    }
                }
            });
        }
    });
    let t = s.begin().unwrap();
    let (snapshots, retries) = observations.into_inner().unwrap();
    trace.num(snapshots.len() as u64);
    for count in snapshots {
        trace.num(count as u64);
    }
    trace.num(retries.len() as u64);
    for kind in retries {
        trace.push(kind);
    }
    trace.num(on_call_by_scan(&s, &t) as u64);
    s.commit(t).unwrap();
    trace.num(committed.load(Ordering::Relaxed));
    let st = s.stats();
    trace.push((st.locks, st.active_txns, st.ssi_retained));
});
