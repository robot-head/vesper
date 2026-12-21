//! Typed public calls for the scalar and owned flat table examples.
use super::Request;
use std::{error::Error, iter::FusedIterator};
use vesper_alloc::{AllocError, FlatConfig, FlatError, Region, RegionConfig, RegionFlatTable};

const BUDGET: usize = 4 * 1024 * 1024;

fn config(r: &mut Request<'_>) -> FlatConfig {
    FlatConfig {
        max_groups: r.size(),
    }
}

fn fused<T: ExactSizeIterator + FusedIterator>(_: &T) {}

fn state<K: std::hash::Hash + Eq, V>(h: &Region, t: &RegionFlatTable<K, V>) {
    println!(
        "{} {} {} {} {}",
        t.region() == h.id(),
        h.flat_len(t).unwrap(),
        h.flat_is_empty(t).unwrap(),
        h.flat_group_count(t).unwrap(),
        h.flat_capacity(t).unwrap()
    );
}

fn empty_controls<K: std::hash::Hash + Eq, V>(h: &Region, t: &RegionFlatTable<K, V>) {
    let groups = h.flat_group_count(t).unwrap();
    let mut flags = Vec::<u8>::new();
    for index in 0..groups {
        let control = h.flat_control_group(t, index).unwrap().unwrap();
        flags.extend(control);
    }
    flags.sort_unstable();
    flags.dedup();
    println!(
        "{flags:?} {}",
        h.flat_control_group(t, groups).unwrap().is_none()
    );
}

fn initial(h: &mut Region, r: &mut Request<'_>) {
    let cfg = config(r);
    while r.0.clone().next().is_some() {
        let t = h.flat_with_capacity::<u64, u64>(r.size(), cfg).unwrap();
        state(h, &t);
        empty_controls(h, &t);
        h.flat_release(t).unwrap();
    }
}

fn strings(h: &mut Region, r: &mut Request<'_>) {
    let mut t = h.flat_new::<String, String>(config(r)).unwrap();
    let count = r.size();
    for key in 0..count {
        println!(
            "{:?}",
            h.flat_insert(&mut t, format!("key{key}"), format!("value{key}"))
                .unwrap()
        );
    }
    let before = h.stats();
    let old = h
        .flat_insert(&mut t, r.word().to_owned(), r.word().to_owned())
        .unwrap();
    println!("{old:?} {}", before == h.stats());
    state(h, &t);
    let incoming = r.word().to_owned();
    h.flat_insert(&mut t, incoming.clone(), r.word().to_owned())
        .unwrap();
    state(h, &t);
    for key in 0..count {
        println!("{:?}", h.flat_get(&t, &format!("key{key}")).unwrap());
    }
    println!("{:?}", h.flat_remove(&t, &incoming).unwrap());
    println!("{:?}", h.flat_remove(&t, &incoming).unwrap());
    state(h, &t);
    h.flat_clear(&t).unwrap();
    state(h, &t);
    empty_controls(h, &t);
}

fn full(h: &mut Region, r: &mut Request<'_>) {
    let mut t = h.flat_new::<u32, String>(config(r)).unwrap();
    for key in 0..r.size() as u32 {
        h.flat_insert(&mut t, key, format!("v{key}")).unwrap();
    }
    let before = h.stats();
    let failed = h
        .flat_insert(&mut t, r.size() as u32, r.word().to_owned())
        .unwrap_err();
    println!(
        "{:?} {:?} {}",
        failed.value,
        failed.error,
        before == h.stats()
    );
    state(h, &t);
    println!(
        "{:?}",
        h.flat_insert(&mut t, r.size() as u32, r.word().to_owned())
            .unwrap()
    );
    println!("{:?}", h.flat_remove(&t, &(r.size() as u32)).unwrap());
    let (key, value) = failed.value;
    h.flat_insert(&mut t, key, value).unwrap();
    println!("{:?}", h.flat_get(&t, &key).unwrap());
}

fn reserve(h: &mut Region, r: &mut Request<'_>) {
    let mut t = h.flat_new::<usize, usize>(config(r)).unwrap();
    let count = r.size();
    let factor = r.size();
    for key in 0..count {
        h.flat_insert(&mut t, key, key * factor).unwrap();
    }
    while r.0.clone().next().is_some() {
        let before = h.stats();
        let result = h.flat_reserve(&mut t, r.size());
        println!(
            "{result:?} {} {}",
            h.flat_capacity(&t).unwrap(),
            before == h.stats()
        );
    }
    for key in 0..count {
        println!("{:?}", h.flat_get(&t, &key).unwrap());
    }
}

fn word_table(h: &mut Region, r: &mut Request<'_>) {
    let count = r.size() as u64;
    let mut t = h
        .flat_with_capacity::<u64, u64>(r.size(), config(r))
        .unwrap();
    let scale = r.size() as u64;
    let offset = r.size() as u64;
    for key in 0..count {
        h.flat_insert(&mut t, key, key * scale + offset).unwrap();
    }
    while let Some(op) = r.0.next() {
        match op {
            "remove" => {
                h.flat_remove(&t, &(r.size() as u64)).unwrap();
            }
            "set" => {
                let key = r.size() as u64;
                *h.flat_get_mut(&t, &key).unwrap().unwrap() = r.size() as u64;
            }
            "mut" => println!("{:?}", h.flat_get_mut(&t, &(r.size() as u64)).unwrap()),
            "get" => println!("{:?}", h.flat_get(&t, &(r.size() as u64)).unwrap()),
            "pair" => {
                let a = r.size() as u64;
                let b = r.size() as u64;
                let [x, y] = h.flat_get_disjoint_mut(&t, [&a, &b]).unwrap();
                *x.unwrap() = r.size() as u64;
                *y.unwrap() = r.size() as u64;
                println!(
                    "{:?} {:?}",
                    h.flat_get(&t, &a).unwrap(),
                    h.flat_get(&t, &b).unwrap()
                );
            }
            "read" => {
                let a = r.size() as u64;
                let b = r.size() as u64;
                println!("{:?}", h.flat_get_disjoint_mut(&t, [&a, &b]));
            }
            "insert" => {
                h.flat_insert(&mut t, r.size() as u64, r.size() as u64)
                    .unwrap();
            }
            "reserve" => {
                let before = h.stats();
                let res = h.flat_reserve(&mut t, r.size());
                println!("{res:?} {}", before == h.stats());
            }
            "iterate" => {
                let mut it = h.flat_iter(&t).unwrap();
                fused(&it);
                let mut rows = Vec::new();
                for _ in 0..count {
                    if it.len() == 0 {
                        break;
                    }
                    let (lower, upper) = it.size_hint();
                    println!("{} {lower} {upper:?}", it.len());
                    let (&k, &v) = it.next().unwrap();
                    rows.push((k, v));
                }
                println!("{:?} {:?} {}", it.next(), it.next(), it.len());
                rows.sort_unstable();
                for (k, v) in rows {
                    println!("{k} {v}");
                }
            }
            "local" => {
                let mut it = {
                    let mut owner = h.flat_new::<u64, u64>(FlatConfig::default()).unwrap();
                    h.flat_insert(&mut owner, r.size() as u64, r.size() as u64)
                        .unwrap();
                    h.flat_iter(&owner).unwrap()
                };
                println!("{:?}", it.next());
            }
            _ => panic!("unknown word table operation"),
        }
    }
}

#[derive(Hash, PartialEq, Eq)]
struct Key(u32);
struct Value(String);

fn nondebug(h: &mut Region, r: &mut Request<'_>) {
    let mut t = h.flat_new::<Key, Value>(config(r)).unwrap();
    let name = format!("{t:?}");
    println!("{}", name.split_ascii_whitespace().next().unwrap());
    let k = r.size() as u32;
    h.flat_insert(&mut t, Key(k), Value(r.word().to_owned()))
        .unwrap();
    println!("{}", h.flat_get(&t, &Key(k)).unwrap().unwrap().0);
    let (old, value) = h
        .flat_insert(&mut t, Key(k), Value(r.word().to_owned()))
        .unwrap()
        .unwrap();
    println!("{} {}", old.0, value.0);
    let wrapped = FlatError::from(AllocError::SizeOverflow);
    println!(
        "{} {}",
        wrapped.source().is_some(),
        FlatError::InvalidMaxGroups {
            max_groups: r.size()
        }
        .source()
        .is_some()
    );
    h.flat_insert(&mut t, Key(r.size() as u32), Value(r.word().to_owned()))
        .unwrap();
    let other = Region::new(RegionConfig::bounded(BUDGET)).unwrap();
    let err = other.flat_len(&t).unwrap_err();
    if let vesper_alloc::HandleError::CrossRegion { expected, found } = err {
        println!("Cross({},{})", expected == other.id(), found == h.id());
    } else {
        println!("{err:?}");
    }
    h.reset().unwrap();
    let failed = match h.flat_insert(&mut t, Key(r.size() as u32), Value(r.word().to_owned())) {
        Err(e) => e,
        Ok(_) => panic!("stale insert produced no error"),
    };
    println!(
        "{} {} {failed}",
        failed.value.1.0,
        failed.source().is_some()
    );
}

fn zero(h: &mut Region, r: &mut Request<'_>) {
    let mut t = h.flat_new::<u64, ()>(FlatConfig::default()).unwrap();
    let a = r.size() as u64;
    let b = r.size() as u64;
    h.flat_insert(&mut t, a, ()).unwrap();
    h.flat_insert(&mut t, b, ()).unwrap();
    println!("{:?}", h.flat_get_disjoint_mut(&t, [&a, &b]));
    println!("{:?}", h.flat_get_disjoint_mut(&t, [&a, &a]));
    let mut keys = h.flat_new::<(), String>(FlatConfig::default()).unwrap();
    println!(
        "{:?}",
        h.flat_insert(&mut keys, (), r.word().to_owned()).unwrap()
    );
    println!(
        "{:?}",
        h.flat_insert(&mut keys, (), r.word().to_owned()).unwrap()
    );
    println!(
        "{} {:?}",
        h.flat_len(&keys).unwrap(),
        h.flat_remove(&keys, &()).unwrap()
    );
}

pub(super) fn observe(r: &mut Request<'_>) {
    let mut h = Region::new(RegionConfig::bounded(BUDGET)).unwrap();
    match r.word() {
        "initial" => initial(&mut h, r),
        "strings" => strings(&mut h, r),
        "full" => full(&mut h, r),
        "reserve" => reserve(&mut h, r),
        "words" => word_table(&mut h, r),
        "nondebug" => nondebug(&mut h, r),
        "zero" => zero(&mut h, r),
        _ => panic!("unknown table observation"),
    }
}
