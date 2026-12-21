//! Typed region collection operations. Keep owners in issue order and
//! carry values returned by consuming operations until the caller drops them.
use crate::{
    Request,
    backing::Counting,
    regions::config,
    values::{Log, Tracked, panicked, tracked},
};
use std::cell::Cell;
use vesper_alloc::{Region, RegionConfig, RegionVec, RewindError};

type Heap = Region<Counting>;

fn address<T>(r: &Heap, v: &RegionVec<T>) -> usize {
    r.vec_as_slice(v).unwrap().as_ptr().addr()
}

fn ids(data: &[Tracked]) -> Vec<u32> {
    data.iter().map(|item| item.id).collect()
}

fn capacities(mut r: Heap) {
    const LAST: usize = isize::MAX as usize / size_of::<u64>();
    let before = r.stats();
    for capacity in [usize::MAX, LAST + 1, LAST] {
        println!("{:?}", r.vec_with_capacity::<u64>(capacity).err());
    }
    println!(
        "{:?} {}",
        r.string_with_capacity(isize::MAX as usize + 1).err(),
        before == r.stats()
    );
    let mut v = r.vec_with_capacity::<u32>(2).unwrap();
    r.vec_push(&mut v, 1).unwrap();
    println!("{:?}", r.vec_reserve(&mut v, usize::MAX));
    println!("{:?}", r.vec_reserve_exact(&mut v, isize::MAX as usize));
    println!("{:?} {:?}", r.vec_as_slice(&v), r.vec_capacity(&v));
}

fn words(mut r: Heap, request: &mut Request<'_>) {
    let mut v = match request.word() {
        "new" => r.vec_new::<u64>().unwrap(),
        n => r.vec_with_capacity(n.parse().unwrap()).unwrap(),
    };
    while let Some(op) = request.0.next() {
        match op {
            "empty" => {
                println!(
                    "{:?} {:?} {:?} {:?}",
                    r.vec_len(&v),
                    r.vec_capacity(&v),
                    r.vec_is_empty(&v),
                    r.vec_as_slice(&v)
                );
                println!(
                    "{:?} {:?} {}",
                    r.vec_get(&v, 0).map(|x| x.copied()),
                    r.vec_pop(&mut v),
                    r.stats().used_bytes
                );
            }
            "push" => {
                let first = request.size() as u64;
                for item in first..first + request.size() as u64 {
                    if let Err(err) = r.vec_push(&mut v, item) {
                        println!("{} {:?}", err.value, err.error);
                    }
                }
            }
            "state" => println!(
                "{:?} {:?} {:?}",
                r.vec_len(&v),
                r.vec_capacity(&v),
                r.vec_as_slice(&v)
            ),
            _ => panic!("unknown word operation"),
        }
    }
}

fn aligned(mut r: Heap, count: usize, block_after: usize) {
    #[repr(align(256))]
    struct Line(u32);
    #[repr(align(8192))]
    struct TooWide;
    r.alloc_bytes(5, 1).unwrap();
    let mut v = r.vec_new::<Line>().unwrap();
    let mut misaligned = 0;
    for i in 0..count {
        r.vec_push(&mut v, Line(i as u32)).unwrap();
        misaligned += address(&r, &v) % align_of::<Line>();
        if i == block_after {
            r.alloc_bytes(1, 1).unwrap();
        }
    }
    let data: Vec<_> = r
        .vec_as_slice(&v)
        .unwrap()
        .iter()
        .map(|item| item.0)
        .collect();
    println!("{misaligned} {data:?}\n{:?}", r.vec_new::<TooWide>().err());
}

fn zero(mut r: Heap, pushes: usize, keep: usize) {
    thread_local!(static DROPS: Cell<usize> = const { Cell::new(0) });
    struct Unit;
    impl Drop for Unit {
        fn drop(&mut self) {
            DROPS.with(|d| d.set(d.get() + 1));
        }
    }
    let mut v = r.vec_with_capacity::<Unit>(0).unwrap();
    println!("{:?}", r.vec_capacity(&v));
    for _ in 0..pushes {
        r.vec_push(&mut v, Unit).unwrap();
    }
    println!(
        "{} {:?} {:?}",
        r.stats().used_bytes,
        r.vec_len(&v),
        r.vec_reserve(&mut v, usize::MAX)
    );
    drop(r.vec_pop(&mut v).unwrap());
    println!("{}", DROPS.get());
    r.vec_truncate(&v, keep).unwrap();
    println!("{}", DROPS.get());
    drop(r);
    println!("{}", DROPS.get());
}

fn typed(mut r: Heap, request: &mut Request<'_>) {
    #[repr(align(1024))]
    struct Wide;
    r.alloc_bytes(3, 1).unwrap();
    let mut w = r.vec_new::<Wide>().unwrap();
    r.vec_push(&mut w, Wide).unwrap();
    println!("{}", address(&r, &w) % align_of::<Wide>());
    let mut v = r.vec_with_capacity::<u16>(1).unwrap();
    r.vec_push(&mut v, 1).unwrap();
    let start = address(&r, &v);
    r.vec_reserve_exact(&mut v, request.size()).unwrap();
    println!("{} {:?}", address(&r, &v) == start, r.vec_capacity(&v));
    let other = r.alloc_bytes(1, 1).unwrap();
    let tracked = r.stats().tracked_allocations;
    r.vec_reserve_exact(&mut v, request.size()).unwrap();
    println!(
        "{} {} {:?} {:?}",
        address(&r, &v) == start,
        r.stats().tracked_allocations - tracked,
        r.vec_as_slice(&v),
        r.bytes(&other)
    );
}

fn stale(mut r: Heap, capacity: usize) {
    let mark = r.checkpoint().unwrap();
    let mut old = r.vec_with_capacity::<u32>(capacity).unwrap();
    r.vec_push(&mut old, 7).unwrap();
    let start = address(&r, &old);
    r.rewind(mark).unwrap();
    let mut new = r.vec_with_capacity::<u32>(capacity).unwrap();
    r.vec_push(&mut new, 9).unwrap();
    println!(
        "{} {:?} {:?}",
        address(&r, &new) == start,
        r.vec_as_slice(&old).err(),
        r.vec_get_mut(&old, 0).err()
    );
    let err = r.vec_push(&mut old, 1).unwrap_err();
    println!("{} {:?} {:?}", err.value, err.error, r.vec_pop(&mut old));
    println!(
        "{:?} {:?}",
        r.vec_release(old).err().map(|e| e.error),
        r.vec_as_slice(&new)
    );
    r.reset().unwrap();
    let fresh = r.vec_with_capacity::<u32>(capacity).unwrap();
    println!("{:?} {:?}", r.vec_len(&new), r.vec_len(&fresh));
}

fn foreign(mut a: Heap, cfg: RegionConfig) {
    let mut b = Region::with_backing(cfg, Counting::default()).unwrap();
    let mut va = a.vec_new::<u8>().unwrap();
    let vb = b.vec_new::<u8>().unwrap();
    println!("{:?}", b.vec_len(&va).err());
    println!("{:?}", b.vec_as_mut_slice(&va).err());
    println!("{:?}", b.vec_push(&mut va, 1).err().map(|e| e.error));
    let sa = a.string_from_str("a").unwrap();
    println!("{:?}", b.string_as_str(&sa).err());
    let frozen = a.vec_freeze(va).unwrap();
    println!("{:?}", b.slice(&frozen).err());
    println!("{:?}", b.slice_release(frozen).err());
    println!("{:?} {:?}", b.vec_len(&vb), a.slice_len(&frozen));
}

fn aliases(mut r: Heap, request: &mut Request<'_>) {
    let log = Log::default();
    let mut v = r.vec_new::<Tracked>().unwrap();
    for _ in 0..request.size() {
        r.vec_push(&mut v, tracked(request.size(), &log)).unwrap();
    }
    let frozen = r.vec_freeze(v).unwrap();
    let copy = frozen;
    let (x, y) = (r.slice(&frozen).unwrap(), r.slice(&copy).unwrap());
    println!("{} {:?}", x.as_ptr() == y.as_ptr(), ids(x));
    r.slice_release(frozen).unwrap();
    println!(
        "{:?} {:?} {:?}",
        log.borrow(),
        r.slice(&copy).err(),
        r.slice_release(copy)
    );
    let mark = r.checkpoint().unwrap();
    let mut w = r.vec_new::<u8>().unwrap();
    r.vec_push(&mut w, 5).unwrap();
    let frozen = r.vec_freeze(w).unwrap();
    let copy = frozen;
    r.rewind(mark).unwrap();
    println!("{:?} {:?}", r.slice_len(&frozen), r.slice_len(&copy));
    drop(r);
    println!("{:?}", log.borrow());
}

pub(super) fn observe(request: &mut Request<'_>) {
    let cfg = config(request);
    let backing = Counting::default();
    let ledger = backing.0.clone();
    let mut r = Region::with_backing(cfg, backing).unwrap();
    match request.word() {
        "capacity" => return capacities(r),
        "words" => return words(r, request),
        "aligned" => return aligned(r, request.size(), request.size()),
        "zero" => return zero(r, request.size(), request.size()),
        "typed" => return typed(r, request),
        "stale" => return stale(r, request.size()),
        "foreign" => return foreign(r, cfg),
        "aliases" => return aliases(r, request),
        "unwind" => return unwind(r, &ledger, request),
        "model" => return model(r, &ledger, request),
        "owners" => {}
        _ => panic!("unknown vector type"),
    }
    let log = Log::default();
    let mut vectors: Vec<Option<RegionVec<Tracked>>> = Vec::new();
    let mut index = 0;
    let mut held = Vec::new();
    let mut mark = None;
    let mut snapshot = None;
    let mut saved = 0;
    while let Some(op) = request.0.next() {
        match op {
            "new" | "linear" | "capacity" => {
                index = vectors.len();
                let vector = match op {
                    "linear" => r.vec_with_capacity_linear(request.size()),
                    "capacity" => r.vec_with_capacity(request.size()),
                    _ => r.vec_new(),
                };
                vectors.push(Some(vector.unwrap()));
            }
            "select" => index = request.size(),
            "reserve" => r
                .vec_reserve_exact(vectors[index].as_mut().unwrap(), request.size())
                .unwrap(),
            "save" => saved = address(&r, vectors[index].as_ref().unwrap()),
            "address" => println!("{}", address(&r, vectors[index].as_ref().unwrap()) == saved),
            "mark" => mark = Some(r.checkpoint().unwrap()),
            "commit" => r.commit(mark.take().unwrap()).unwrap(),
            "rewind" => match r.rewind(mark.take().unwrap()) {
                Ok(()) => {}
                Err(RewindError::LinearObligationsLive { mark: m, count }) => {
                    mark = Some(m);
                    println!("linear {count}");
                }
                Err(error) => println!("{error:?}"),
            },
            "windows" => {
                for batch in 0..request.size() {
                    let mark = r.checkpoint().unwrap();
                    let mut scratch = r.vec_new::<u64>().unwrap();
                    r.vec_extend_from_slice(&mut scratch, &[1, 2, 3]).unwrap();
                    r.vec_push(vectors[index].as_mut().unwrap(), tracked(batch, &log))
                        .unwrap();
                    r.rewind(mark).unwrap();
                    println!("{:?}", r.vec_len(&scratch));
                }
            }
            "fill" => {
                r.alloc_bytes(cfg.initial_chunk_bytes - r.stats().used_bytes, 1)
                    .unwrap();
            }
            "bytes" => {
                r.alloc_bytes(request.size(), 1).unwrap();
            }
            "raw" => {
                r.alloc_raw(request.size(), 1).unwrap();
            }
            "refuse" => ledger.fail_after.set(Some(ledger.allocations.get())),
            "snapshot" => snapshot = Some(r.stats()),
            "same" => println!("{}", snapshot.unwrap() == r.stats()),
            "push" | "burst" => {
                let first = request.size();
                let count = request.size();
                let stride = if op == "burst" { request.size() } else { 0 };
                for i in first..first + count {
                    if let Err(err) = r.vec_push(vectors[index].as_mut().unwrap(), tracked(i, &log))
                    {
                        println!("{} {:?}", err.value.id, err.error);
                        held.push(err.value);
                    }
                    if stride != 0 && i.is_multiple_of(stride) {
                        r.alloc_bytes(3, 1).unwrap();
                    }
                }
            }
            "len" => println!("{:?}", r.vec_len(vectors[index].as_ref().unwrap())),
            "view" => {
                let v = vectors[index].as_ref().unwrap();
                println!(
                    "{} {:?}",
                    r.vec_capacity(v).unwrap(),
                    ids(r.vec_as_slice(v).unwrap())
                );
            }
            "live" => println!("{}", r.stats().live_linear),
            "pop" => held.push(
                r.vec_pop(vectors[index].as_mut().unwrap())
                    .unwrap()
                    .unwrap(),
            ),
            "drain" => r
                .vec_drain(vectors[index].as_mut().unwrap(), |x| held.push(x))
                .unwrap(),
            "held" => println!("{:?}", ids(&held)),
            "discard" => held.clear(),
            "truncate" => println!(
                "{:?}",
                r.vec_truncate(vectors[index].as_ref().unwrap(), request.size())
            ),
            "clear" => println!("{:?}", r.vec_clear(vectors[index].as_ref().unwrap())),
            "release" => {
                let before = r.stats();
                match r.vec_release(vectors[index].take().unwrap()) {
                    Ok(()) => println!(
                        "{} {}",
                        r.stats().used_bytes < before.used_bytes,
                        before.tracked_allocations - r.stats().tracked_allocations
                    ),
                    Err(error) => {
                        println!("{:?}", error.error);
                        vectors[index] = Some(error.owner);
                    }
                }
            }
            "freeze" => {
                let error = r.vec_freeze(vectors[index].take().unwrap()).unwrap_err();
                println!("{:?}", error.error);
                vectors[index] = Some(error.owner);
            }
            "drops" => println!("{:?}", log.borrow()),
            "reset" => println!("{:?}", r.reset()),
            "close" => {
                println!("{:?}", r.close().map(|stats| stats.live_linear));
                break;
            }
            "drop" => {
                drop(r);
                break;
            }
            _ => panic!("unknown owner operation"),
        }
    }
    println!("{:?} {}", log.borrow(), ledger.live_bytes.get());
}

fn model(mut r: Heap, ledger: &crate::backing::Ledger, request: &mut Request<'_>) {
    const CHOICES: usize = 10;
    const PUSH: usize = 1;
    const LAST_PUSH: usize = 3;
    const POP: usize = 4;
    const TRUNCATE: usize = 5;
    const RESERVE: usize = 6;
    const MARK: usize = 7;
    const REWIND: usize = 8;
    const RELEASE: usize = 9;
    const CAPACITIES: usize = 4;
    const RESERVES: usize = 8;
    const RELEASE_PERIOD: usize = 3;
    let mut rng = crate::trees::Rng(request.word().parse().unwrap());
    let mut draw = |bound: usize| (rng.next() % bound as u64) as usize;
    let limit = request.size();
    let depth_limit = request.size();
    let log = Log::default();
    let mut vectors: Vec<(RegionVec<Tracked>, Vec<u32>, usize)> = Vec::new();
    let mut marks = Vec::new();
    let mut next_id = 0u32;
    let mut live: Vec<u32> = Vec::new();
    let (mut wrong_id, mut wrong_pop, mut revived, mut mismatches) = (0, 0, 0, 0);
    let (mut duplicate, mut premature, mut reads) = (0, 0, 0);
    for _ in 0..request.size() {
        match draw(CHOICES) {
            0 if vectors.len() < limit => {
                if let Ok(v) = r.vec_with_capacity::<Tracked>(draw(CAPACITIES)) {
                    vectors.push((v, Vec::new(), marks.len()));
                }
            }
            PUSH..=LAST_PUSH if !vectors.is_empty() => {
                let i = draw(vectors.len());
                let id = next_id;
                next_id += 1;
                match r.vec_push(&mut vectors[i].0, tracked(id as usize, &log)) {
                    Ok(()) => {
                        vectors[i].1.push(id);
                        live.push(id);
                    }
                    Err(e) => wrong_id += usize::from(e.value.id != id),
                }
            }
            POP if !vectors.is_empty() => {
                let i = draw(vectors.len());
                let item = r.vec_pop(&mut vectors[i].0).unwrap().map(|x| x.id);
                let expected = vectors[i].1.pop();
                wrong_pop += usize::from(item != expected);
                live.retain(|a| Some(*a) != expected);
            }
            TRUNCATE if !vectors.is_empty() => {
                let i = draw(vectors.len());
                let n = draw(CAPACITIES);
                r.vec_truncate(&vectors[i].0, n).unwrap();
                let expected = &mut vectors[i].1;
                let removed: Vec<u32> = expected.drain(n.min(expected.len())..).collect();
                live.retain(|a| !removed.contains(a));
            }
            RESERVE if !vectors.is_empty() => {
                let i = draw(vectors.len());
                let _ = r.vec_reserve(&mut vectors[i].0, draw(RESERVES));
            }
            MARK if marks.len() < depth_limit => marks.push(r.checkpoint().unwrap()),
            REWIND if !marks.is_empty() => {
                r.rewind(marks.pop().unwrap()).unwrap();
                let (gone, kept): (Vec<_>, Vec<_>) = vectors
                    .drain(..)
                    .partition(|(_, _, depth)| *depth > marks.len());
                for (v, expected, _) in gone {
                    revived += usize::from(r.vec_len(&v) != Err(vesper_alloc::HandleError::Stale));
                    live.retain(|a| !expected.contains(a));
                }
                vectors = kept;
            }
            RELEASE if !vectors.is_empty() && draw(RELEASE_PERIOD) == 0 => {
                let (v, expected, _) = vectors.swap_remove(draw(vectors.len()));
                r.vec_release(v).unwrap();
                live.retain(|a| !expected.contains(a));
            }
            _ => {}
        }
        for (v, expected, _) in &vectors {
            reads += 1;
            mismatches += usize::from(ids(r.vec_as_slice(v).unwrap()) != *expected);
        }
        let mut dropped = log.borrow().clone();
        dropped.sort_unstable();
        dropped.dedup();
        duplicate += log.borrow().len() - dropped.len();
        premature += live
            .iter()
            .filter(|id| dropped.binary_search(id).is_ok())
            .count();
    }
    drop(r);
    let mut dropped = log.borrow_mut();
    dropped.sort_unstable();
    println!(
        "{next_id} {reads} {wrong_id} {wrong_pop} {revived} {mismatches} {duplicate} {premature}"
    );
    println!(
        "{:?} {}",
        dropped.iter().copied().cmp(0..next_id),
        ledger.live_bytes.get()
    );
}

fn unwind(mut r: Heap, ledger: &crate::backing::Ledger, request: &mut Request<'_>) {
    struct Bomb {
        id: u32,
        log: Log,
        explode: bool,
    }
    impl Drop for Bomb {
        fn drop(&mut self) {
            self.log.borrow_mut().push(self.id);
            if self.explode {
                panic!("bomb {}", self.id);
            }
        }
    }
    let log = Log::default();
    let bomb = |id, explode| Bomb {
        id,
        log: log.clone(),
        explode,
    };
    let mut v = r.vec_new::<Bomb>().unwrap();
    let explode = request.size() as u32;
    for i in 0..5 {
        r.vec_push(&mut v, bomb(i, i == explode)).unwrap();
    }
    let threw = panicked(|| r.vec_truncate(&v, 1));
    println!("{threw} {:?} {:?}", log.borrow(), r.vec_len(&v));
    for i in 10..14 {
        r.vec_push(&mut v, bomb(i, false)).unwrap();
    }
    log.borrow_mut().clear();
    let fail = request.size() as u32;
    let threw = panicked(|| {
        r.vec_drain(&mut v, |item| {
            if item.id == fail {
                panic!("sink");
            }
        })
    });
    log.borrow_mut().sort_unstable();
    println!("{threw} {:?} {:?}", log.borrow(), r.vec_len(&v));
    let explode = request.size() as u32;
    for i in 20..23 {
        r.vec_push(&mut v, bomb(i, i == explode)).unwrap();
    }
    log.borrow_mut().clear();
    let threw = panicked(|| drop(r));
    println!("{threw} {:?} {}", log.borrow(), ledger.live_bytes.get());
}
