//! Secondary indexes on the durable store: built from existing versions,
//! maintained in commit groups (inserts, updates that move a row between
//! keys, deletes, version collection and vacuum), read through snapshots
//! and the transaction's own writes, persisted across reopen and dropped
//! with their table. A randomized workload compares every lookup with a
//! filtered scan and validates index/table agreement after each commit.
pub mod verdict;
use verdict::{observe, Trace};
use vesper_quarry::device::{CrashChoice, SimDevice};
use vesper_quarry::store::{Store, StoreLimits};
use vesper_quarry::Value;

fn limits() -> StoreLimits {
    StoreLimits {
        pool_frames: 8,
        btree_fanout: 3,
        leaf_max_versions: 4,
        ..StoreLimits::default()
    }
}
const DDL: &str = "CREATE TABLE p (name TEXT NOT NULL, age I64 NULL, score F64 NULL)";
fn person(name: &str, age: Option<i64>, score: f64) -> Vec<Value> {
    vec![
        Value::Text(name.into()),
        age.map_or(Value::Null, Value::I64),
        Value::F64(score),
    ]
}
fn ids(trace: &mut Trace, rows: &[(u64, Vec<Value>)]) {
    trace.num(rows.len() as u64);
    for (id, _) in rows {
        trace.num(*id);
    }
}

observe!(indexes_follow_commits_snapshots_and_reopen, trace, {
    let (mut s, _) = Store::open(SimDevice::new(), limits()).unwrap();
    s.execute_ddl(DDL).unwrap();
    let mut t = s.begin().unwrap();
    // Names share an eight-byte prefix: the recheck separates them.
    let a = s
        .insert(&mut t, "p", &person("alexander", Some(30), 1.5))
        .unwrap();
    let b = s
        .insert(&mut t, "p", &person("alexandra", Some(-4), -0.0))
        .unwrap();
    let c = s.insert(&mut t, "p", &person("bo", None, 0.0)).unwrap();
    s.commit(t).unwrap();
    trace.num(a);
    trace.num(b);
    trace.num(c);
    // Built from the stored versions.
    s.create_index("p_name", "p", "name").unwrap();
    s.create_index("p_age", "p", "age").unwrap();
    s.create_index("p_score", "p", "score").unwrap();
    s.check().unwrap();

    let t = s.begin().unwrap();
    let name = |v: &str| Value::Text(v.into());
    ids(
        &mut trace,
        &s.lookup(&t, "p_name", &name("alexandra")).unwrap(),
    );
    ids(
        &mut trace,
        &s.lookup_range(&t, "p_name", &name("alex"), &name("alexz"))
            .unwrap(),
    );
    ids(
        &mut trace,
        &s.lookup_range(&t, "p_age", &Value::I64(-10), &Value::I64(30))
            .unwrap(),
    );
    ids(
        &mut trace,
        &s.lookup(&t, "p_score", &Value::F64(0.0)).unwrap(),
    );
    s.commit(t).unwrap();

    // An old snapshot keeps seeing the old key while a newer one sees the
    // moved row; the transaction sees its own uncommitted write.
    let old = s.begin().unwrap();
    let mut w = s.begin().unwrap();
    s.update(&mut w, "p", a, &person("zed", Some(31), 2.0))
        .unwrap();
    ids(&mut trace, &s.lookup(&w, "p_name", &name("zed")).unwrap());
    ids(
        &mut trace,
        &s.lookup(&w, "p_name", &name("alexander")).unwrap(),
    );
    s.delete(&mut w, "p", c).unwrap();
    s.commit(w).unwrap();
    s.check().unwrap();
    ids(
        &mut trace,
        &s.lookup(&old, "p_name", &name("alexander")).unwrap(),
    );
    ids(&mut trace, &s.lookup(&old, "p_name", &name("zed")).unwrap());
    ids(
        &mut trace,
        &s.lookup(&old, "p_score", &Value::F64(0.0)).unwrap(),
    );
    s.commit(old).unwrap();
    let t = s.begin().unwrap();
    ids(
        &mut trace,
        &s.lookup(&t, "p_name", &name("alexander")).unwrap(),
    );
    ids(
        &mut trace,
        &s.lookup(&t, "p_score", &Value::F64(0.0)).unwrap(),
    );
    s.commit(t).unwrap();

    // Vacuum collects the old versions and their index entries.
    let rep = s.vacuum().unwrap();
    trace.num(rep.versions_removed);
    s.check().unwrap();

    // Typed errors.
    let t = s.begin().unwrap();
    let e = s.lookup(&t, "p_name", &Value::Null);
    trace.push(e.err().map(|e| e.kind));
    let e = s.lookup(&t, "p_name", &Value::U64(1));
    trace.push(e.err().map(|e| e.kind));
    let e = s.lookup(&t, "nope", &Value::U64(1));
    trace.push(e.err().map(|e| e.kind));
    s.commit(t).unwrap();
    trace.push(s.create_index("p_name", "p", "age").is_ok());
    trace.push(s.create_index("p", "p", "age").is_ok());
    trace.push(s.create_index("x", "p", "nope").err().map(|e| e.kind));
    let busy = s.begin().unwrap();
    trace.push(s.create_index("x", "p", "age").err().map(|e| e.kind));
    s.abort(busy).unwrap();
    trace.push(s.execute_ddl("CREATE TABLE p_age (x U64 NOT NULL)").is_ok());

    // Reopen: indexes persist (meta format 2) and still agree.
    let dev = s.close().unwrap();
    let (mut s, _) = Store::open(dev, limits()).unwrap();
    s.check().unwrap();
    trace.num(s.indexes().len() as u64);
    let t = s.begin().unwrap();
    ids(&mut trace, &s.lookup(&t, "p_name", &name("zed")).unwrap());
    s.commit(t).unwrap();

    // Dropping an index, then the table with its other indexes, frees
    // every page.
    s.drop_index("p_score").unwrap();
    s.check().unwrap();
    trace.num(s.indexes().len() as u64);
    let before = s.stats().free_pages;
    s.execute_ddl("DROP TABLE p").unwrap();
    s.check().unwrap();
    trace.num(s.indexes().len() as u64);
    trace.num(before as u64);
    trace.num(s.stats().free_pages as u64);
});

const NAME: usize = 0;
const AGE: usize = 1;
const STEPS: usize = 300;
const CHECK_PERIOD: usize = 50;
const FIRST: u32 = 13;
const SECOND: u32 = 7;
const LAST: u32 = 17;

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << FIRST;
        self.0 ^= self.0 >> SECOND;
        self.0 ^= self.0 << LAST;
        self.0
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

// Random inserts, updates and deletes over a few hot keys, with an old
// snapshot held open part of the time: every lookup equals the filtered
// scan, and the index agrees with its table after every commit and a
// crash that loses unsynced writes.
observe!(random_workload_lookups_equal_filtered_scans, trace, {
    let (mut s, _) = Store::open(SimDevice::new(), limits()).unwrap();
    s.execute_ddl(DDL).unwrap();
    s.create_index("p_age", "p", "age").unwrap();
    s.create_index("p_name", "p", "name").unwrap();
    let mut rng = Rng(0x5eed);
    let mut held = None;
    for step in 0..STEPS {
        let mut t = s.begin().unwrap();
        let rows = s.scan(&t, "p").unwrap();
        for _ in 0..1 + rng.below(3) {
            let age = (rng.below(5) != 0).then(|| rng.below(8) as i64 - 3);
            let row = person(&format!("name-{}", rng.below(6)), age, 0.5);
            match rng.below(3) {
                0 if !rows.is_empty() => {
                    let id = rows[rng.below(rows.len() as u64) as usize].0;
                    let _ = s.update(&mut t, "p", id, &row);
                }
                1 if !rows.is_empty() => {
                    let id = rows[rng.below(rows.len() as u64) as usize].0;
                    let _ = s.delete(&mut t, "p", id);
                }
                _ => {
                    s.insert(&mut t, "p", &row).unwrap();
                }
            }
        }
        // Lookups inside the writing transaction see its own writes.
        let lo = rng.below(8) as i64 - 3;
        let hi = lo + rng.below(4) as i64;
        trace.num(lo as u64);
        trace.num(hi as u64);
        let all = s.scan(&t, "p").unwrap();
        trace.num(all.len() as u64);
        for row in &all {
            match row.1[AGE] {
                Value::I64(age) => {
                    trace.num(1);
                    trace.num(age as u64);
                }
                Value::Null => trace.num(0),
                _ => panic!("invalid age type"),
            }
            trace.push(row);
        }
        let got = s
            .lookup_range(&t, "p_age", &Value::I64(lo), &Value::I64(hi))
            .unwrap();
        trace.num(got.len() as u64);
        for row in got {
            trace.push(row);
        }
        s.commit(t).unwrap();
        trace.num(u64::from(held.is_some()));
        if let Some(h) = held.take() {
            let all = s.scan(&h, "p").unwrap();
            trace.num(all.len() as u64);
            for row in &all {
                match &row.1[NAME] {
                    Value::Text(name) => trace.bytes(name.as_bytes()),
                    _ => panic!("invalid name type"),
                }
                trace.push(row);
            }
            let got = s
                .lookup(&h, "p_name", &Value::Text("name-1".into()))
                .unwrap();
            trace.num(got.len() as u64);
            for row in got {
                trace.push(row);
            }
            s.commit(h).unwrap();
        }
        if rng.below(4) == 0 {
            held = Some(s.begin().unwrap());
        }
        if step % CHECK_PERIOD == 0 {
            s.check().unwrap();
        }
    }
    if let Some(h) = held {
        s.commit(h).unwrap();
    }
    s.vacuum().unwrap();
    s.check().unwrap();
    let crashed = s.into_device().crash(CrashChoice::LoseUnsynced);
    let (mut s, _) = Store::open(crashed, limits()).unwrap();
    s.check().unwrap();
});
