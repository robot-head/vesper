//! Owned key and value instrumentation for the Vesper scalar oracle.
#![forbid(unsafe_code)]
use super::{Request, values::panicked};
use std::{
    cell::{Cell, RefCell},
    collections::hash_map::DefaultHasher,
    hash::{Hash, Hasher},
    io::{self, Write},
    iter::FusedIterator,
    rc::Rc,
};
use vesper_alloc::{FlatConfig, HandleError, Region, RegionConfig, RegionFlatTable};
const WORD: usize = size_of::<u64>();
const FIELDS: usize = 4;
const BUDGET: usize = 8 * 1024 * 1024;
const INSERT: u64 = 1;
const REMOVE: u64 = 2;
const EDIT: u64 = 3;
const LOOKUP: u64 = 4;
const SNAPSHOT: u64 = 5;
const STORED_KEY: u8 = b'k';
const STORED_VALUE: u8 = b'v';
type Table = RegionFlatTable<Key, Payload>;

#[derive(Default)]
struct Calls {
    hashes: Cell<usize>,
    equalities: Cell<usize>,
    panic_hash: Cell<bool>,
    panic_eq: Cell<bool>,
    panic_hash_id: Cell<Option<u32>>,
}
#[derive(Default)]
struct Ledger {
    created: RefCell<Vec<(u8, u64)>>,
    dropped: RefCell<Vec<(u8, u64)>>,
    next: Cell<u64>,
    panic_next_value: Cell<bool>,
}
impl Ledger {
    fn serial(&self, kind: u8) -> u64 {
        let serial = self.next.get();
        self.next.set(serial + 1);
        self.created.borrow_mut().push((kind, serial));
        serial
    }
    fn dropped(&self) -> Vec<(u8, u64)> {
        let mut dropped = self.dropped.borrow().clone();
        dropped.sort_unstable_by_key(|pair| pair.1);
        dropped
    }
}
// Equality includes the hash input, so *all* representable equal keys hash
// equally. The serial is observable ownership identity, never key identity.
// Query keys have no ledger serial; stored/incoming keys do.
struct Key {
    id: u32,
    seed: u64,
    serial: Option<u64>,
    calls: Rc<Calls>,
    ledger: Rc<Ledger>,
}
impl Hash for Key {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.calls.hashes.set(self.calls.hashes.get() + 1);
        if self.calls.panic_hash.get() || self.calls.panic_hash_id.get() == Some(self.id) {
            panic!("injected Hash panic");
        }
        self.seed.hash(state);
    }
}
impl PartialEq for Key {
    fn eq(&self, other: &Self) -> bool {
        self.calls.equalities.set(self.calls.equalities.get() + 1);
        if self.calls.panic_eq.get() || other.calls.panic_eq.get() {
            panic!("injected Eq panic");
        }
        self.id == other.id && self.seed == other.seed
    }
}
impl Eq for Key {}
impl Drop for Key {
    fn drop(&mut self) {
        if let Some(serial) = self.serial {
            self.ledger.dropped.borrow_mut().push((STORED_KEY, serial));
        }
    }
}
struct Payload {
    serial: u64,
    data: i64,
    ledger: Rc<Ledger>,
}
impl Drop for Payload {
    fn drop(&mut self) {
        self.ledger
            .dropped
            .borrow_mut()
            .push((STORED_VALUE, self.serial));
        if self.ledger.panic_next_value.replace(false) {
            panic!("single injected payload Drop panic");
        }
    }
}
fn query(id: u32, seed: u64, calls: &Rc<Calls>, ledger: &Rc<Ledger>) -> Key {
    Key {
        id,
        seed,
        serial: None,
        calls: calls.clone(),
        ledger: ledger.clone(),
    }
}
fn owned(id: u32, seed: u64, data: i64, calls: &Rc<Calls>, ledger: &Rc<Ledger>) -> (Key, Payload) {
    let key = Key {
        id,
        seed,
        serial: Some(ledger.serial(STORED_KEY)),
        calls: calls.clone(),
        ledger: ledger.clone(),
    };
    let value = Payload {
        serial: ledger.serial(STORED_VALUE),
        data,
        ledger: ledger.clone(),
    };
    (key, value)
}
fn hash(seed: u64) -> u64 {
    let mut hasher = DefaultHasher::new();
    seed.hash(&mut hasher);
    hasher.finish()
}

fn region() -> Region {
    Region::new(RegionConfig::bounded(BUDGET)).unwrap()
}

#[derive(Debug, PartialEq, Eq, PartialOrd, Ord)]
struct Row {
    id: u32,
    seed: u64,
    key: u64,
    value: u64,
    data: i64,
}
fn row(k: &Key, v: &Payload) -> Row {
    Row {
        id: k.id,
        seed: k.seed,
        key: k.serial.unwrap(),
        value: v.serial,
        data: v.data,
    }
}
fn rows(h: &Region, t: &Table) -> Vec<Row> {
    let mut data = h
        .flat_iter(t)
        .unwrap()
        .map(|(k, v)| row(k, v))
        .collect::<Vec<_>>();
    data.sort_unstable();
    data
}
fn controls(h: &Region, t: &Table) -> Vec<u8> {
    (0..h.flat_group_count(t).unwrap())
        .flat_map(|i| *h.flat_control_group(t, i).unwrap().unwrap())
        .collect()
}

fn small(out: &mut Vec<u8>, n: u64) {
    out.extend(u16::try_from(n).unwrap().to_le_bytes());
}
fn record(out: &mut Vec<u8>, row: Row) {
    for n in [u64::from(row.id), row.seed, row.key, row.value] {
        small(out, n);
    }
    out.extend(row.data.to_le_bytes());
}
fn old(out: &mut Vec<u8>, pair: Option<(Key, Payload)>) {
    out.push(u8::from(pair.is_some()));
    if let Some((k, v)) = pair {
        record(out, row(&k, &v));
    }
}

fn events(r: &mut Request<'_>) {
    let calls = Rc::new(Calls::default());
    let ledger = Rc::new(Ledger::default());
    let mut h = region();
    let mut t = h
        .flat_new::<Key, Payload>(FlatConfig {
            max_groups: r.size(),
        })
        .unwrap();
    let packet = std::fs::read("packet").unwrap();
    let (words, rest) = packet.as_chunks::<WORD>();
    let (commands, partial) = words.as_chunks::<FIELDS>();
    if !rest.is_empty() || !partial.is_empty() {
        panic!("partial table event");
    }
    let mut out = Vec::new();
    for command in commands {
        let [op, id, seed, data] = command.map(u64::from_le_bytes);
        let id = u32::try_from(id).unwrap();
        let q = query(id, seed, &calls, &ledger);
        match op {
            INSERT => {
                let (k, v) = owned(id, seed, data as i64, &calls, &ledger);
                old(&mut out, h.flat_insert(&mut t, k, v).unwrap());
            }
            REMOVE => old(&mut out, h.flat_remove(&t, &q).unwrap()),
            EDIT => {
                let value = h.flat_get_mut(&t, &q).unwrap();
                out.push(u8::from(value.is_some()));
                if let Some(v) = value {
                    v.data ^= data as i64;
                }
            }
            LOOKUP => {
                let value = h.flat_get(&t, &q).unwrap();
                out.push(u8::from(value.is_some()));
                if let Some(v) = value {
                    small(&mut out, v.serial);
                    out.extend(v.data.to_le_bytes());
                }
                h.flat_reserve(&mut t, data as usize).unwrap();
            }
            SNAPSHOT => {
                small(&mut out, h.flat_len(&t).unwrap() as u64);
                out.push(u8::from(h.flat_is_empty(&t).unwrap()));
                small(&mut out, h.flat_group_count(&t).unwrap() as u64);
                small(&mut out, h.flat_capacity(&t).unwrap() as u64);
                for item in rows(&h, &t) {
                    record(&mut out, item);
                }
            }
            _ => panic!("unknown table event"),
        }
    }
    h.flat_release(t).unwrap();
    out.extend((calls.hashes.get() as u64).to_le_bytes());
    write_ledger(&mut out, &ledger);
}

fn show(k: &Key, v: &Payload) {
    println!(
        "{} {} {} {} {}",
        k.id,
        k.seed,
        k.serial.unwrap(),
        v.serial,
        v.data
    );
}

fn finish(ledger: &Ledger) {
    println!("{}", ledger.created.borrow().len());
    for (kind, serial) in ledger.dropped() {
        print!("{}{serial} ", char::from(kind));
    }
    println!();
}

fn panic_call(r: &mut Request<'_>, h: &mut Region, t: &mut Table, c: &Rc<Calls>, l: &Rc<Ledger>) {
    let q = query(r.size() as u32, 0, c, l);
    let other = query(r.size() as u32, 0, c, l);
    let op = r.word();
    let result = match op {
        "get" => panicked(|| {
            let _ = h.flat_get(t, &q);
        }),
        "mut" => panicked(|| {
            let _ = h.flat_get_mut(t, &q);
        }),
        "remove" => panicked(|| {
            let _ = h.flat_remove(t, &q);
        }),
        "insert" => {
            let (k, v) = owned(r.size() as u32, 0, r.size() as i64, c, l);
            panicked(|| {
                let _ = h.flat_insert(t, k, v);
            })
        }
        "pair" => panicked(|| {
            let _ = h.flat_get_disjoint_mut(t, [&q, &other]);
        }),
        "clear" => panicked(|| h.flat_clear(t).unwrap()),
        _ => panic!("unknown panic probe"),
    };
    println!("{result}");
}

fn inspect(r: &mut Request<'_>) {
    let calls = Rc::new(Calls::default());
    let ledger = Rc::new(Ledger::default());
    let mut h = region();
    let mut t = h
        .flat_with_capacity::<Key, Payload>(
            r.size(),
            FlatConfig {
                max_groups: r.size(),
            },
        )
        .unwrap();
    let mut saved = None;
    let mut counters = (0, 0, 0);
    let mut old = None;
    while let Some(op) = r.0.next() {
        match op {
            "fill" => {
                let start = r.size() as u32;
                let end = r.size() as u32;
                let unique = match r.word() {
                    "unique" => true,
                    "shared" => false,
                    _ => panic!("unknown hash inputs"),
                };
                let factor = r.size() as i64;
                let mut replaced = 0;
                for id in start..end {
                    let (k, v) = owned(
                        id,
                        if unique { id.into() } else { 0 },
                        i64::from(id) * factor,
                        &calls,
                        &ledger,
                    );
                    replaced += usize::from(h.flat_insert(&mut t, k, v).unwrap().is_some());
                }
                println!("{replaced}");
            }
            "insert" => {
                let (k, v) = owned(r.size() as u32, 0, r.size() as i64, &calls, &ledger);
                match h.flat_insert(&mut t, k, v) {
                    Ok(replaced) => {
                        if let Some((k, v)) = &replaced {
                            show(k, v);
                        } else {
                            println!("none");
                        }
                        old = replaced;
                    }
                    Err(e) => {
                        println!("{:?}", e.error);
                        show(&e.value.0, &e.value.1);
                        old = Some(e.value);
                    }
                }
            }
            "drop" => drop(old.take()),
            "get" => {
                let id = r.size() as u32;
                let q = query(id, 0, &calls, &ledger);
                println!(
                    "{:?}",
                    h.flat_get(&t, &q).unwrap().map(|v| (v.serial, v.data))
                );
                if let Some((k, v)) = h.flat_iter(&t).unwrap().find(|(k, _)| k.id == id) {
                    show(k, v);
                }
            }
            "remove" => {
                let q = query(r.size() as u32, 0, &calls, &ledger);
                let (k, v) = h.flat_remove(&t, &q).unwrap().unwrap();
                show(&k, &v);
            }
            "lookup" => {
                for item in rows(&h, &t) {
                    let q = query(item.id, item.seed, &calls, &ledger);
                    let v = h.flat_get(&t, &q).unwrap().unwrap();
                    println!("{} {} {}", item.id, v.serial, v.data);
                }
            }
            "pair" | "change" => {
                let a = query(r.size() as u32, 0, &calls, &ledger);
                let b = query(r.size() as u32, 0, &calls, &ledger);
                match h.flat_get_disjoint_mut(&t, [&a, &b]) {
                    Ok([x, y]) if op == "change" => {
                        x.unwrap().data += r.size() as i64;
                        y.unwrap().data += r.size() as i64;
                    }
                    Ok(pair) => println!("{:?}", pair.map(|v| v.map(|p| p.data))),
                    Err(e) => println!("{e:?}"),
                }
            }
            "save" => {
                saved = Some((h.stats(), t.region(), controls(&h, &t), rows(&h, &t)));
                counters = (
                    calls.hashes.get(),
                    calls.equalities.get(),
                    ledger.dropped.borrow().len(),
                );
            }
            "comparisons" => println!("{}", calls.equalities.get() > r.size()),
            "delta" => println!(
                "{} {} {}",
                calls.hashes.get() - counters.0,
                calls.equalities.get() - counters.1,
                ledger.dropped.borrow().len() - counters.2
            ),
            "storage" => {
                let (stats, id, _, _) = saved.as_ref().unwrap();
                println!(
                    "{} {} {} {}",
                    h.stats() == *stats,
                    t.region() == *id,
                    h.flat_len(&t).unwrap(),
                    h.flat_capacity(&t).unwrap()
                );
            }
            "same" => {
                let (stats, id, bytes, items) = saved.as_ref().unwrap();
                println!(
                    "{} {} {} {}",
                    h.stats() == *stats,
                    t.region() == *id,
                    controls(&h, &t) == *bytes,
                    rows(&h, &t) == *items
                );
            }
            "same-rows" => println!("{}", rows(&h, &t) == saved.as_ref().unwrap().3),
            "reserve" => h.flat_reserve(&mut t, r.size()).unwrap(),
            "state" => println!(
                "{} {} {} {}",
                h.flat_len(&t).unwrap(),
                h.flat_is_empty(&t).unwrap(),
                h.flat_capacity(&t).unwrap(),
                h.flat_group_count(&t).unwrap()
            ),
            "rows" => {
                for item in rows(&h, &t) {
                    println!(
                        "{} {} {} {} {}",
                        item.id, item.seed, item.key, item.value, item.data
                    );
                }
            }
            "trap" => {
                let mode = r.word();
                calls.panic_hash.set(matches!(mode, "both" | "hash"));
                calls.panic_eq.set(matches!(mode, "both" | "eq"));
                calls
                    .panic_hash_id
                    .set((mode == "id").then(|| r.size() as u32));
            }
            "panic" => panic_call(r, &mut h, &mut t, &calls, &ledger),
            "deaths" => println!("{}", ledger.dropped.borrow().len()),
            _ => panic!("unknown owned table command"),
        }
    }
    drop(old);
    h.flat_release(t).unwrap();
    finish(&ledger);
}

fn collided(r: &mut Request<'_>) {
    let calls = Rc::new(Calls::default());
    let ledger = Rc::new(Ledger::default());
    let mut h = region();
    let mut t = h
        .flat_with_capacity::<Key, Payload>(
            r.size(),
            FlatConfig {
                max_groups: r.size(),
            },
        )
        .unwrap();
    let count = r.size();
    let group = r.size() as u64;
    let mask = r.size() as u64;
    let shift = r.size();
    let bound = r.size() as u64;
    let first = (0..bound).find(|seed| hash(*seed) & mask == group).unwrap();
    let tag = hash(first) >> shift;
    let mut selected = Vec::new();
    let mut out = Vec::new();
    for seed in first..bound {
        let full = hash(seed);
        if full & mask == group && full >> shift == tag && !selected.contains(&full) {
            let id = selected.len();
            out.extend(full.to_le_bytes());
            if id == count {
                small(&mut out, calls.equalities.get() as u64);
                let q = query(r.size() as u32, seed, &calls, &ledger);
                out.push(u8::from(h.flat_get(&t, &q).unwrap().is_some()));
                small(&mut out, calls.equalities.get() as u64);
                break;
            }
            selected.push(full);
            let (k, v) = owned(id as u32, seed, id as i64, &calls, &ledger);
            h.flat_insert(&mut t, k, v).unwrap();
        }
    }
    out.extend(controls(&h, &t));
    for (k, _) in h.flat_iter(&t).unwrap() {
        out.extend(hash(k.seed).to_le_bytes());
    }
    h.flat_release(t).unwrap();
    write_ledger(&mut out, &ledger);
}

fn write_ledger(out: &mut Vec<u8>, ledger: &Ledger) {
    small(out, ledger.created.borrow().len() as u64);
    for (kind, serial) in ledger.dropped() {
        out.push(kind);
        small(out, serial);
    }
    io::stdout().lock().write_all(out).unwrap();
}

fn saturated(r: &mut Request<'_>) {
    let calls = Rc::new(Calls::default());
    let ledger = Rc::new(Ledger::default());
    let mut h = region();
    let mut t = h
        .flat_with_capacity::<Key, Payload>(
            r.size(),
            FlatConfig {
                max_groups: r.size(),
            },
        )
        .unwrap();
    let first_seed = r.size() as u64;
    let first_count = r.size() as u32;
    let deleted = r.size() as u32;
    let total = r.size() as u32;
    let start = hash(first_seed) & 1;
    let other_seed = (1..r.size() as u64)
        .find(|s| hash(*s) & 1 != start)
        .unwrap();
    let seed = |id| {
        if id < first_count {
            first_seed
        } else {
            other_seed
        }
    };
    for (begin, end, low, high) in [
        (0, first_count, 0, deleted),
        (first_count, total, deleted, total),
    ] {
        for id in begin..end {
            let (k, v) = owned(id, seed(id), i64::from(id), &calls, &ledger);
            h.flat_insert(&mut t, k, v).unwrap();
        }
        for id in low..high {
            let q = query(id, seed(id), &calls, &ledger);
            drop(h.flat_remove(&t, &q).unwrap().unwrap());
        }
    }
    println!("{} {:?}", h.flat_len(&t).unwrap(), controls(&h, &t));
    let id = r.size() as u32;
    let q = query(id, first_seed, &calls, &ledger);
    println!(
        "{} {}",
        h.flat_get(&t, &q).unwrap().is_none(),
        h.flat_remove(&t, &q).unwrap().is_none()
    );
    let (k, v) = owned(id, first_seed, r.size() as i64, &calls, &ledger);
    h.flat_insert(&mut t, k, v).unwrap();
    println!(
        "{} {}",
        h.flat_get(&t, &q).unwrap().unwrap().data,
        h.flat_group_count(&t).unwrap()
    );
    h.flat_release(t).unwrap();
    finish(&ledger);
}

fn clear(r: &mut Request<'_>) {
    let calls = Rc::new(Calls::default());
    let ledger = Rc::new(Ledger::default());
    let mut h = region();
    let mut t = h
        .flat_with_capacity::<Key, Payload>(
            r.size(),
            FlatConfig {
                max_groups: r.size(),
            },
        )
        .unwrap();
    for id in 0..r.size() as u32 {
        let (k, v) = owned(id, 0, i64::from(id), &calls, &ledger);
        h.flat_insert(&mut t, k, v).unwrap();
    }
    let before = h.stats();
    ledger.panic_next_value.set(true);
    let mut out = vec![u8::from(panicked(|| h.flat_clear(&t).unwrap()))];
    let dropped = ledger.dropped();
    let values = dropped
        .iter()
        .filter_map(|&(kind, n)| (kind == STORED_VALUE).then_some(n))
        .collect::<Vec<_>>();
    small(&mut out, values.len() as u64);
    for v in values {
        small(&mut out, v);
    }
    out.push(u8::from(before == h.stats()));
    out.push(u8::from(h.flat_is_empty(&t).unwrap()));
    for n in [
        h.flat_capacity(&t).unwrap(),
        h.flat_group_count(&t).unwrap(),
        h.flat_len(&t).unwrap(),
    ] {
        small(&mut out, n as u64);
    }
    for item in rows(&h, &t) {
        let q = query(item.id, 0, &calls, &ledger);
        record(&mut out, item);
        small(&mut out, h.flat_get(&t, &q).unwrap().unwrap().serial);
    }
    for clear in [true, false] {
        let id = r.size() as u32;
        let (k, v) = owned(id, 0, i64::from(id), &calls, &ledger);
        h.flat_insert(&mut t, k, v).unwrap();
        if clear {
            h.flat_clear(&t).unwrap();
            small(&mut out, h.flat_len(&t).unwrap() as u64);
            small(&mut out, h.flat_capacity(&t).unwrap() as u64);
            out.extend(controls(&h, &t));
        }
    }
    h.flat_release(t).unwrap();
    write_ledger(&mut out, &ledger);
}

fn invalid(r: &mut Request<'_>) {
    let calls = Rc::new(Calls::default());
    let ledger = Rc::new(Ledger::default());
    let mut h = region();
    let mut other = region();
    let mut t = h
        .flat_new::<Key, Payload>(FlatConfig {
            max_groups: r.size(),
        })
        .unwrap();
    let id = r.size() as u32;
    let (k, v) = owned(id, 0, r.size() as i64, &calls, &ledger);
    h.flat_insert(&mut t, k, v).unwrap();
    let q = query(id, 0, &calls, &ledger);
    calls.panic_hash.set(true);
    calls.panic_eq.set(true);
    let hashes = calls.hashes.get();
    let eq = calls.equalities.get();
    for foreign in [true, false] {
        if !foreign {
            h.reset().unwrap();
        }
        let heap = if foreign { &mut other } else { &mut h };
        let target = heap.id();
        let origin = t.region();
        let describe = |error: Option<HandleError>| match error {
            Some(HandleError::CrossRegion { expected, found }) => {
                println!("Cross({},{})", expected == target, found == origin)
            }
            e => println!("{e:?}"),
        };
        describe(heap.flat_get(&t, &q).err());
        describe(heap.flat_get_mut(&t, &q).err());
        describe(heap.flat_remove(&t, &q).err());
        describe(heap.flat_get_disjoint_mut(&t, [&q, &q]).err());
        println!(
            "{} {} {}",
            heap.flat_reserve(&mut t, 0).is_err(),
            calls.hashes.get() - hashes,
            calls.equalities.get() - eq
        );
    }
    finish(&ledger);
}

fn iterate(r: &mut Request<'_>) {
    fn fused<T: ExactSizeIterator + FusedIterator>(_: &T) {}
    let calls = Rc::new(Calls::default());
    let ledger = Rc::new(Ledger::default());
    let mut h = region();
    let count = r.size();
    let mut it = {
        let mut t = h
            .flat_with_capacity::<Key, Payload>(
                r.size(),
                FlatConfig {
                    max_groups: r.size(),
                },
            )
            .unwrap();
        for id in 0..count as u32 {
            let (k, v) = owned(id, 0, i64::from(id), &calls, &ledger);
            h.flat_insert(&mut t, k, v).unwrap();
        }
        while r.0.clone().next().is_some() {
            let q = query(r.size() as u32, 0, &calls, &ledger);
            drop(h.flat_remove(&t, &q).unwrap());
        }
        calls.panic_hash.set(true);
        calls.panic_eq.set(true);
        h.flat_iter(&t).unwrap()
    };
    fused(&it);
    let mut ids = Vec::new();
    for _ in 0..count {
        println!("{} {:?}", it.len(), it.size_hint());
        let Some((k, _)) = it.next() else {
            break;
        };
        ids.push(k.id);
    }
    ids.sort_unstable();
    println!(
        "{} {} {ids:?} {}",
        it.next().is_none(),
        it.next().is_none(),
        ledger.dropped.borrow().len()
    );
    drop(h);
    finish(&ledger);
}

fn zero(r: &mut Request<'_>) {
    thread_local! {static DROPS:Cell<usize>=const{Cell::new(0)};}
    struct Zero;
    impl Drop for Zero {
        fn drop(&mut self) {
            DROPS.with(|v| v.set(v.get() + 1));
        }
    }
    #[derive(Hash, Eq, PartialEq)]
    struct ZeroKey;
    let cfg = FlatConfig {
        max_groups: r.size(),
    };
    let mut h = region();
    let mut t = h.flat_new::<u32, Zero>(cfg).unwrap();
    let a = r.size() as u32;
    let b = r.size() as u32;
    let missing = r.size() as u32;
    h.flat_insert(&mut t, a, Zero).unwrap();
    h.flat_insert(&mut t, b, Zero).unwrap();
    for (x, y) in [(a, b), (a, a), (missing, missing)] {
        println!(
            "{:?}",
            h.flat_get_disjoint_mut(&t, [&x, &y])
                .map(|pair| pair.map(|v| v.is_some()))
        );
    }
    h.flat_release(t).unwrap();
    println!("{}", DROPS.with(Cell::get));
    let mut t = h.flat_new::<ZeroKey, Zero>(cfg).unwrap();
    println!(
        "{}",
        h.flat_insert(&mut t, ZeroKey, Zero).unwrap().is_none()
    );
    let old = h.flat_insert(&mut t, ZeroKey, Zero).unwrap().unwrap();
    println!("{}", h.flat_len(&t).unwrap());
    drop(old);
    println!("{}", DROPS.with(Cell::get));
    drop(h.flat_remove(&t, &ZeroKey).unwrap().unwrap());
    println!("{}", DROPS.with(Cell::get));
    h.flat_release(t).unwrap();
    println!("{}", DROPS.with(Cell::get));
}

pub(super) fn observe(r: &mut Request<'_>) {
    match r.word() {
        "events" => events(r),
        "inspect" => inspect(r),
        "collided" => collided(r),
        "saturated" => saturated(r),
        "clear" => clear(r),
        "invalid" => invalid(r),
        "iterate" => iterate(r),
        "zero" => zero(r),
        _ => panic!("unknown table model"),
    }
}
