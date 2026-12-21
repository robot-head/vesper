//! Observe the same owner across rewinds, relocation, stale accesses,
//! backing failures and consuming operations. Region IDs and addresses are
//! reported by equality so the byte stream does not contain process state.
use super::{Request, backing::Counting, regions::config};
use std::{fmt::Debug, mem::ManuallyDrop, str::FromStr};
use vesper_alloc::{HandleError, Region, RegionError, RegionId, RegionTiled2};

const SMALL: usize = 8;
const LARGE: usize = 16;
type Heap = Region<Counting>;

trait Field: Copy + Debug + FromStr + 'static {}
impl<T: Copy + Debug + FromStr + 'static> Field for T {}

fn input<T: Field>(r: &mut Request<'_>) -> T {
    r.word().parse().unwrap_or_else(|_| panic!("invalid field"))
}

fn error(e: RegionError, expected_region: RegionId, owner_region: RegionId) -> String {
    match e {
        RegionError::Handle(HandleError::CrossRegion { expected, found }) => {
            format!(
                "Cross({},{})",
                expected == expected_region,
                found == owner_region
            )
        }
        RegionError::Handle(other) => format!("{other:?}"),
        other => format!("{other:?}"),
    }
}

fn rejected<A: Field, B: Field, const N: usize>(
    h: &mut Heap,
    owner: &mut RegionTiled2<A, B, N>,
    r: &mut Request<'_>,
) {
    let before = h.stats();
    let id = h.id();
    let origin = owner.region();
    let report = |failure: HandleError, heap: &Heap| {
        println!(
            "{} {}",
            error(RegionError::Handle(failure), id, origin),
            heap.stats() == before
        );
    };
    report(h.tiled2_len(owner).unwrap_err(), h);
    report(h.tiled2_is_empty(owner).unwrap_err(), h);
    report(h.tiled2_capacity(owner).unwrap_err(), h);
    report(h.tiled2_tile_count(owner).unwrap_err(), h);
    for index in [0, usize::MAX] {
        report(h.tiled2_get(owner, index).unwrap_err(), h);
        report(h.tiled2_columns(owner, index).unwrap_err(), h);
        report(h.tiled2_columns_mut(owner, index).unwrap_err(), h);
    }
    for additional in [0, usize::MAX] {
        let e = h.tiled2_reserve(owner, additional).unwrap_err();
        println!("{} {}", error(e, id, origin), h.stats() == before);
    }
    report(h.tiled2_pop(owner).unwrap_err(), h);
    let result = h.tiled2_push(owner, input(r), input(r)).unwrap_err();
    println!(
        "{} {} {:?}",
        error(result.error, id, origin),
        h.stats() == before,
        result.value
    );
}

fn address<A: Field, B: Field, const N: usize>(h: &Heap, owner: &RegionTiled2<A, B, N>) -> usize {
    h.tiled2_columns(owner, 0)
        .unwrap()
        .unwrap()
        .0
        .as_ptr()
        .addr()
}

fn replay<A: Field, B: Field, const N: usize>(r: &mut Request<'_>) {
    let cfg = config(r);
    let backing = Counting::default();
    let log = backing.0.clone();
    let mut h = Region::with_backing(cfg, backing).unwrap();
    let origin = h.id();
    let mut foreign = Region::with_backing(cfg, Counting::default()).unwrap();
    let mut owner: Option<RegionTiled2<A, B, N>> = None;
    let mut spare = None;
    let mut fresh: Option<RegionTiled2<A, B, N>> = None;
    let mut mark = None;
    let mut bytes = None;
    let mut saved_address = None;
    let mut snapshot = h.stats();
    let mut attempts = log.attempts.get();
    while let Some(op) = r.0.next() {
        match op {
            "foreign" => std::mem::swap(&mut h, &mut foreign),
            "swap" => std::mem::swap(&mut owner, &mut spare),
            "new" => owner = Some(h.tiled2_new().unwrap()),
            "fresh" => fresh = Some(h.tiled2_new().unwrap()),
            "fresh-length" => println!("{}", h.tiled2_len(fresh.as_ref().unwrap()).unwrap()),
            "capacity" => owner = Some(h.tiled2_with_capacity(r.size()).unwrap()),
            "constructor" => println!("{:?}", h.tiled2_with_capacity::<A, B, N>(r.size()).err()),
            "push" => h
                .tiled2_push(owner.as_mut().unwrap(), input(r), input(r))
                .unwrap(),
            "reject" => {
                let failure = h
                    .tiled2_push(owner.as_mut().unwrap(), input(r), input(r))
                    .unwrap_err();
                println!("{:?} {:?}", failure.value, failure.error);
            }
            "empty" => {
                let x = owner.as_mut().unwrap();
                let index = r.size();
                println!(
                    "{} {} {} {} {:?} {:?}",
                    h.tiled2_len(x).unwrap(),
                    h.tiled2_capacity(x).unwrap(),
                    h.tiled2_tile_count(x).unwrap(),
                    h.tiled2_is_empty(x).unwrap(),
                    h.tiled2_get(x, index).unwrap(),
                    h.tiled2_columns(x, index).unwrap()
                );
                println!(
                    "{:?} {:?}",
                    h.tiled2_columns_mut(x, index)
                        .unwrap()
                        .map(|(a, b)| (a.len(), b.len())),
                    h.tiled2_pop(x).unwrap()
                );
            }
            "read" => {
                let x = owner.as_ref().unwrap();
                let values = (0..h.tiled2_len(x).unwrap())
                    .map(|i| h.tiled2_get(x, i).unwrap().unwrap())
                    .collect::<Vec<_>>();
                println!(
                    "{} {} {values:?}",
                    x.region() == h.id(),
                    h.tiled2_tile_count(x).unwrap()
                );
            }
            "space" => println!("{}", h.tiled2_capacity(owner.as_ref().unwrap()).unwrap()),
            "reserve" => println!("{:?}", h.tiled2_reserve(owner.as_mut().unwrap(), r.size())),
            "edit" => {
                let index = r.size();
                let (a, b) = h
                    .tiled2_columns_mut(owner.as_ref().unwrap(), index / N)
                    .unwrap()
                    .unwrap();
                a[index % N] = input(r);
                b[index % N] = input(r);
            }
            "audit" => rejected(&mut h, owner.as_mut().unwrap(), r),
            "release" => match h.tiled2_release(owner.take().unwrap()) {
                Ok(()) => println!("released"),
                Err(e) => {
                    println!(
                        "{} {}",
                        error(e.error, h.id(), e.owner.region()),
                        e.owner.region() == origin
                    );
                    owner = Some(e.owner);
                }
            },
            "forget" => {
                let _forgotten = ManuallyDrop::new(owner.take().unwrap());
            }
            "address" => saved_address = Some(address(&h, owner.as_ref().unwrap())),
            "same" => println!(
                "{}",
                saved_address.unwrap() == address(&h, owner.as_ref().unwrap())
            ),
            "mark" => mark = Some(h.checkpoint().unwrap()),
            "rewind" => h.rewind(mark.take().unwrap()).unwrap(),
            "commit" => h.commit(mark.take().unwrap()).unwrap(),
            "scratch" => bytes = Some(h.alloc_bytes(r.size(), r.size()).unwrap()),
            "bytes" => println!("{:?}", h.bytes(bytes.as_ref().unwrap()).err()),
            "reset" => h.reset().unwrap(),
            "save" => {
                snapshot = h.stats();
                attempts = log.attempts.get();
            }
            "stats" => println!(
                "{} {}",
                snapshot == h.stats(),
                log.attempts.get() - attempts
            ),
            "attempted" => println!(
                "{} {}",
                snapshot == h.stats(),
                log.attempts.get() > attempts
            ),
            "tracked" => println!("{} {}", h.stats().tracked_allocations, h.stats().used_bytes),
            "usage" => {
                let now = h.stats();
                println!(
                    "{} {} {} {}",
                    now.tracked_allocations,
                    now.used_bytes,
                    now.reserved_bytes == snapshot.reserved_bytes,
                    now.chunks == snapshot.chunks
                );
            }
            "fail" => log.fail_after.set(Some(log.allocations.get())),
            "resume" => log.fail_after.set(None),
            "live" => println!(
                "{} {}",
                log.live.borrow().len(),
                log.allocations.get() == log.releases.get()
            ),
            "ledger" => println!(
                "{} {} {}",
                log.live.borrow().is_empty(),
                log.allocations.get() > 0,
                log.releases.get()
            ),
            _ => panic!("unknown tile operation"),
        }
    }
    drop(h);
    drop(foreign);
    println!(
        "{} {}",
        log.live.borrow().len(),
        log.allocations.get() == log.releases.get()
    );
}

pub(super) fn observe(r: &mut Request<'_>) {
    match r.word() {
        "signed" => replay::<u32, i64, SMALL>(r),
        "short" => replay::<u32, u16, SMALL>(r),
        "mixed" => replay::<u64, u32, SMALL>(r),
        "wide" => replay::<u64, u32, LARGE>(r),
        _ => panic!("unknown tile row type"),
    }
}
