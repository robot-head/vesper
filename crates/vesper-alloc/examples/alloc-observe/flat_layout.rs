//! Public control bytes, entry views and the addresses of their backing
//! ranges. Return full independent host hashes for Vesper to derive tags.
use super::{
    Request,
    backing::{Counting, Ledger},
    regions::config,
};
use std::{
    collections::hash_map::DefaultHasher,
    hash::{Hash, Hasher},
    io::{self, Write},
};
use vesper_alloc::{
    FLAT_GROUP_WIDTH, FlatConfig, HARD_MAX_FLAT_GROUP_BYTES, HARD_MAX_FLAT_GROUPS, Region,
};

const CONTROL_ALIGNMENT: usize = 16;
const REQUESTED: usize = 43;
const MAX_GROUPS: usize = 8;
const EXTRA: usize = 60;
const GOOD_VALUE: usize = 4000;
const BAD_VALUE: usize = 4096;
const BIG_VALUE: usize = 8192;
const HUGE_VALUE: usize = 1024 * 1024;

#[repr(align(64))]
#[derive(Hash, Eq, PartialEq)]
struct AlignedKey(u64);
#[repr(align(128))]
struct AlignedValue(u8);

fn covered(log: &Ledger, at: usize, size: usize) -> bool {
    log.live
        .borrow()
        .iter()
        .any(|(&base, layout)| at >= base && at + size <= base + layout.size())
}

fn word(out: &mut Vec<u8>, value: usize) {
    out.extend((value as u64).to_le_bytes());
}

fn hash<T: Hash>(key: &T) -> u64 {
    let mut h = DefaultHasher::new();
    key.hash(&mut h);
    h.finish()
}

fn inspect<K: Hash + Eq + 'static, V: 'static>(r: &mut Request<'_>, inputs: Vec<(K, V)>) {
    let backing = Counting::default();
    let log = backing.0.clone();
    let mut h = Region::with_backing(config(r), backing).unwrap();
    let mut t = h
        .flat_with_capacity(
            REQUESTED,
            FlatConfig {
                max_groups: MAX_GROUPS,
            },
        )
        .unwrap();
    let groups = h.flat_group_count(&t).unwrap();
    let mut out = Vec::new();
    for n in [
        groups,
        h.flat_capacity(&t).unwrap(),
        log.attempts.get(),
        h.stats().used_bytes,
    ] {
        word(&mut out, n);
    }
    let base = h
        .flat_control_group(&t, 0)
        .unwrap()
        .unwrap()
        .as_ptr()
        .addr();
    let stride = h
        .flat_control_group(&t, 1)
        .unwrap()
        .unwrap()
        .as_ptr()
        .addr()
        - base;
    word(&mut out, stride);
    for i in 0..groups {
        let bytes = h.flat_control_group(&t, i).unwrap().unwrap();
        let at = bytes.as_ptr().addr();
        word(&mut out, at - base);
        word(&mut out, at % CONTROL_ALIGNMENT);
        word(&mut out, at % align_of::<V>());
        word(&mut out, bytes.len());
        out.push(u8::from(covered(&log, at, bytes.len())));
        out.extend(bytes);
    }
    for (k, v) in inputs {
        out.extend(hash(&k).to_le_bytes());
        out.push(u8::from(h.flat_insert(&mut t, k, v).unwrap().is_some()));
    }
    word(&mut out, log.attempts.get());
    for i in 0..groups {
        out.extend(h.flat_control_group(&t, i).unwrap().unwrap());
    }
    for (key, value) in h.flat_iter(&t).unwrap() {
        for (at, bytes) in [
            (std::ptr::from_ref(key).addr(), size_of::<K>()),
            (std::ptr::from_ref(value).addr(), size_of::<V>()),
        ] {
            if bytes != 0 {
                out.push(u8::from(at >= base && at + bytes <= base + groups * stride));
                out.push(u8::from(covered(&log, at, bytes)));
            }
        }
    }
    h.flat_reserve(&mut t, EXTRA).unwrap();
    let grown = h.flat_group_count(&t).unwrap();
    for n in [grown, h.flat_len(&t).unwrap(), log.attempts.get()] {
        word(&mut out, n);
    }
    let first = h
        .flat_control_group(&t, 0)
        .unwrap()
        .unwrap()
        .as_ptr()
        .addr();
    for i in 0..grown {
        word(
            &mut out,
            h.flat_control_group(&t, i)
                .unwrap()
                .unwrap()
                .as_ptr()
                .addr()
                - first,
        );
    }
    drop(h);
    word(&mut out, log.live.borrow().len());
    io::stdout().lock().write_all(&out).unwrap();
}

fn bounds(r: &mut Request<'_>) {
    let backing = Counting::default();
    let log = backing.0.clone();
    let mut h = Region::with_backing(config(r), backing).unwrap();
    let before = h.stats();
    println!(
        "{} {} {} {}",
        FLAT_GROUP_WIDTH,
        HARD_MAX_FLAT_GROUPS,
        HARD_MAX_FLAT_GROUP_BYTES,
        FlatConfig::default().max_groups
    );
    while let Some(op) = r.0.next() {
        match op {
            "aligned" => println!(
                "{} {:?}",
                align_of::<AlignedValue>(),
                h.flat_new::<u8, AlignedValue>(FlatConfig::default()).err()
            ),
            "huge" => println!(
                "{:?}",
                h.flat_new::<u64, [u8; HUGE_VALUE]>(FlatConfig::default())
                    .err()
            ),
            _ => {
                let entries = r.size();
                let cfg = FlatConfig {
                    max_groups: r.size(),
                };
                let error = match op {
                    "small" => h.flat_with_capacity::<u8, u8>(entries, cfg).err(),
                    "regular" => h.flat_with_capacity::<u32, u32>(entries, cfg).err(),
                    "word" => h.flat_with_capacity::<u64, u64>(entries, cfg).err(),
                    "bad" => h
                        .flat_with_capacity::<u8, [u8; BAD_VALUE]>(entries, cfg)
                        .err(),
                    "big" => h
                        .flat_with_capacity::<u64, [u8; BIG_VALUE]>(entries, cfg)
                        .err(),
                    _ => panic!("unknown layout"),
                };
                println!("{error:?}");
            }
        }
        println!("{} {}", h.stats() == before, log.attempts.get());
    }
}

fn tags(r: &mut Request<'_>) {
    let count = r.size() as u64;
    let remove = r.size() as u64;
    let mut h = Region::new(config(r)).unwrap();
    let mut t = h.flat_new(FlatConfig::default()).unwrap();
    let mut out = Vec::new();
    for k in 0..count {
        h.flat_insert(&mut t, k, k).unwrap();
        out.extend(hash(&k).to_le_bytes());
    }
    out.extend(h.flat_control_group(&t, 0).unwrap().unwrap());
    h.flat_remove(&t, &remove).unwrap();
    out.extend(h.flat_control_group(&t, 0).unwrap().unwrap());
    for k in 0..count {
        if let Some(value) = h.flat_get(&t, &k).unwrap() {
            out.extend(value.to_le_bytes());
        }
    }
    out.push(u8::from(
        h.flat_control_group(&t, usize::MAX).unwrap().is_some(),
    ));
    io::stdout().lock().write_all(&out).unwrap();
}

pub(super) fn observe(r: &mut Request<'_>) {
    match r.word() {
        "bounds" => bounds(r),
        "good" => {
            let backing = Counting::default();
            let log = backing.0.clone();
            let mut h = Region::with_backing(config(r), backing).unwrap();
            let t = h
                .flat_new::<u8, [u8; GOOD_VALUE]>(FlatConfig { max_groups: 1 })
                .unwrap();
            let mut out = Vec::new();
            word(&mut out, h.flat_group_count(&t).unwrap());
            word(&mut out, h.stats().used_bytes);
            word(&mut out, log.attempts.get());
            io::stdout().lock().write_all(&out).unwrap();
        }
        "tags" => tags(r),
        "bytes" => inspect(r, vec![(1u8, 11u16), (2, 22), (3, 33)]),
        "arrays" => inspect(r, vec![([1u8; 17], [2u8; 3]), ([3u8; 17], [4u8; 3])]),
        "zero" => inspect(r, vec![((), ())]),
        "aligned" => {
            let v = AlignedValue(r.size() as u8);
            let k = AlignedKey(r.size() as u64);
            io::stdout().lock().write_all(&[v.0]).unwrap();
            inspect(r, vec![(k, v)]);
        }
        _ => panic!("unknown flat layout"),
    }
}
