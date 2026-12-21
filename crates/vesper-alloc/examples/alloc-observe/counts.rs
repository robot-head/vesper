//! Count heap traffic only inside the requested critical section. Sending
//! records and reporting results both happen outside the measured interval.

use crate::Request;
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::sync::mpsc;
use std::thread;
use vesper_alloc::{
    Region, RegionConfig, ShardBlock, ShardedSlab, ShardedSlabConfig, Tiled, TiledRecord,
    VirtualArena, VirtualArenaConfig,
};

struct Counting;
thread_local! {
    static ALLOCS: Cell<u64> = const { Cell::new(0) };
}
// SAFETY: forwards to System; only bumps a thread-local counter.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, l: Layout) -> *mut u8 {
        let _ = ALLOCS.try_with(|c| c.set(c.get() + 1));
        // SAFETY: caller contract forwarded.
        unsafe { System.alloc(l) }
    }
    unsafe fn dealloc(&self, p: *mut u8, l: Layout) {
        let _ = ALLOCS.try_with(|c| c.set(c.get() + 1));
        // SAFETY: caller contract forwarded.
        unsafe { System.dealloc(p, l) }
    }
    unsafe fn realloc(&self, p: *mut u8, l: Layout, n: usize) -> *mut u8 {
        let _ = ALLOCS.try_with(|c| c.set(c.get() + 1));
        // SAFETY: caller contract forwarded.
        unsafe { System.realloc(p, l, n) }
    }
}
#[global_allocator]
static GLOBAL: Counting = Counting;

pub(super) fn count<R>(f: impl FnOnce() -> R) -> (R, u64) {
    let before = ALLOCS.with(Cell::get);
    let r = f();
    (r, ALLOCS.with(Cell::get) - before)
}

pub(super) fn observe(request: &mut Request<'_>) {
    match request.word() {
        "local" => local(request.size(), request.size(), request.size()),
        "unbound" => unbound(request.size(), request.size(), request.size()),
        "remote" => remote(
            request.size(),
            request.size(),
            request.size(),
            request.size(),
            request.size(),
        ),
        "scan" => scan(request.size(), request.size()),
        "arena" => arena(
            request.size(),
            request.size(),
            request.size(),
            request.size(),
        ),
        "refs" => references(request.size(), request.size(), request.size()),
        _ => panic!("unknown counter"),
    }
}

fn local(base: usize, align: usize, iterations: usize) {
    let heap = ShardedSlab::new(ShardedSlabConfig::default()).unwrap();
    let mut owner = heap.claim(0).unwrap();
    for size in [base, base + align] {
        let warm = owner.allocate(size, align).unwrap();
        owner.free(warm).unwrap();
    }
    let ((), n) = count(|| {
        for i in 0..iterations {
            let mut block = owner.allocate(base + i % align, align).unwrap();
            block[0] = 1;
            owner.free(block).unwrap();
        }
    });
    println!("{n}");
}

fn unbound(size: usize, align: usize, blocks: usize) {
    let heap = ShardedSlab::new(ShardedSlabConfig::default()).unwrap();
    let mut owner = heap.claim(0).unwrap();
    let mut cycle = || {
        for _ in 0..blocks {
            heap.free_unbound(owner.allocate(size, align).unwrap())
                .unwrap();
        }
        owner.drain_remote()
    };
    let warm = cycle();
    let (drained, n) = count(cycle);
    println!("{warm} {drained} {n}");
}

fn remote(size: usize, align: usize, width: usize, warm: usize, rounds: usize) {
    const SINGLE_BATCH: usize = 1;
    let heap = ShardedSlab::new(ShardedSlabConfig {
        shards: 2,
        max_slabs_per_shard: 4,
        remote_batch: width,
    })
    .unwrap();
    let mut origin = heap.claim(0).unwrap();
    let (to_worker, from_origin) = mpsc::sync_channel::<Vec<ShardBlock>>(SINGLE_BATCH);
    let (to_origin, from_worker) = mpsc::sync_channel(SINGLE_BATCH);
    let other_heap = heap.clone();
    let worker = thread::spawn(move || {
        let mut other = other_heap.claim(1).unwrap();
        while let Ok(mut batch) = from_origin.recv() {
            let ((), n) = count(|| {
                for block in batch.drain(..) {
                    other.free(block).unwrap();
                }
            });
            to_origin.send((batch, n)).unwrap();
        }
    });
    let mut batch = Vec::with_capacity(width);
    let mut worker_allocs = 0;
    let mut origin_allocs = 0;
    for round in 0..rounds {
        let ((), n) = count(|| {
            origin.drain_remote();
            for _ in 0..width {
                batch.push(origin.allocate(size, align).unwrap());
            }
        });
        to_worker.send(std::mem::take(&mut batch)).unwrap();
        let (back, other) = from_worker.recv().unwrap();
        batch = back;
        if round >= warm {
            origin_allocs += n;
            worker_allocs += other;
        }
    }
    drop(to_worker);
    worker.join().unwrap();
    println!("{origin_allocs} {worker_allocs} {}", origin.drain_remote());
}

#[derive(Clone, Copy, Debug)]
struct Row(u64, u32);
impl TiledRecord for Row {
    type Hot = (u64, u32);
    type Cold = ();
    fn split(self) -> ((u64, u32), ()) {
        ((self.0, self.1), ())
    }
    fn join(h: (u64, u32), (): ()) -> Self {
        Row(h.0, h.1)
    }
}

fn scan(rows: usize, modulus: usize) {
    const LANES: usize = 16;
    let mut tiled = Tiled::<Row, LANES>::with_capacity(rows).unwrap();
    let (hits, n) = count(|| {
        for i in 0..rows {
            tiled.push(Row(i as u64, (i % modulus) as u32)).unwrap();
        }
        tiled
            .column(|x| &x.1)
            .flatten()
            .filter(|c| **c == 0)
            .count()
    });
    println!("{hits} {n}");
}

fn arena(reservation: usize, capacity: usize, elements: usize, rounds: usize) {
    let mut arena = VirtualArena::new(VirtualArenaConfig::reserve(reservation)).unwrap();
    let mut cycle = || {
        let mut v = arena.vec_with_capacity::<u32>(capacity).unwrap();
        for i in 0..elements {
            arena.vec_push(&mut v, i as u32).unwrap();
        }
        let mark = arena.checkpoint().unwrap();
        arena.alloc_bytes(100, 8).unwrap();
        arena.rewind(mark).unwrap();
        arena.reset();
    };
    cycle();
    let ((), n) = count(|| {
        for _ in 0..rounds {
            cycle();
        }
    });
    println!("{n}");
}

fn references(bytes: usize, start: usize, steps: usize) {
    let mut region = Region::new(RegionConfig::bounded(bytes)).unwrap();
    let owner = region.alloc_value(start as u64).unwrap();
    let rr = region.box_ref(&owner).unwrap();
    let (value, n) = count(|| {
        for _ in 0..steps {
            *region.ref_get_mut(rr).unwrap() += 1;
        }
        *region.ref_get(rr).unwrap()
    });
    println!("{value} {n}");
}
