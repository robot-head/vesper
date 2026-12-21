//! The Vesper program directs the heap, claims and block stack. Threads
//! own their claims and send only blocks across the worker boundary.
use crate::Request;
use std::{sync::mpsc, thread};
use vesper_alloc::{
    Alloc, REMOTE_FREE_BATCH, Shard, ShardBlock, ShardSlab, ShardedSlab, ShardedSlabConfig,
    SlabConfig, SlabError, dropped_shard_blocks,
};

pub(super) fn observe(request: &mut Request<'_>) {
    let config = ShardedSlabConfig {
        shards: request.size(),
        max_slabs_per_shard: request.size(),
        remote_batch: request.size(),
    };
    let mut heap = match ShardedSlab::new(config) {
        Err(error) => {
            println!("{error:?}");
            return;
        }
        Ok(heap) => Some(heap),
    };
    let mut claim: Option<Shard> = None;
    let mut blocks = Vec::new();
    let mut previous = None;
    let dropped = dropped_shard_blocks();
    while let Some(op) = request.0.next() {
        match op {
            "claim" => match heap.as_ref().unwrap().claim(request.size()) {
                Ok(shard) => {
                    println!("claim {}", shard.index());
                    claim = Some(shard);
                }
                Err(error) => println!("{error:?}"),
            },
            "park" => drop(claim.take()),
            "drop" => drop(heap.take()),
            "alloc" => {
                let n = request.size();
                let size = request.size();
                let align = request.size();
                for _ in 0..n {
                    match claim.as_mut().unwrap().allocate(size, align) {
                        Ok(block) => blocks.push(block),
                        Err(error) => println!("{error:?}"),
                    }
                }
            }
            "fill" => blocks.last_mut().unwrap().fill(request.size() as u8),
            "write" => {
                let index = request.size();
                blocks.last_mut().unwrap()[index] = request.size() as u8;
            }
            "read" => println!("{}", blocks.last().unwrap()[request.size()]),
            "inspect" => {
                let b = blocks.last().unwrap();
                let nonzero = b.iter().filter(|x| **x != 0).count();
                println!("{} {} {nonzero}", b.len(), b.capacity());
                if let Some((ptr, generation)) = previous {
                    println!(
                        "{} {:?}",
                        b.as_ptr() == ptr,
                        b.generation().cmp(&generation)
                    );
                }
                previous = Some((b.as_ptr(), b.generation()));
            }
            "free" => {
                let shard = claim.as_mut().unwrap();
                for block in blocks.drain(..) {
                    shard.free(block).unwrap();
                }
            }
            "abandon" => {
                blocks.clear();
                println!("{}", dropped_shard_blocks() - dropped);
            }
            "foreign" => {
                let other = ShardedSlab::new(config).unwrap();
                let mut sender = other.claim(0).unwrap();
                let err = sender.free(blocks.pop().unwrap()).unwrap_err();
                println!("{:?}", err.error);
                let err = other.free_unbound(err.owner).unwrap_err();
                println!("{:?}", err.error);
                blocks.push(err.owner);
            }
            "remote" => {
                let index = request.size();
                let heap = heap.as_ref().unwrap().clone();
                let batch = std::mem::take(&mut blocks);
                let pending = thread::spawn(move || {
                    let mut other = heap.claim(index).unwrap();
                    let mut pending = Vec::new();
                    for b in batch {
                        let owner = b.shard();
                        other.free(b).unwrap();
                        pending.push((owner, other.pending_outgoing()));
                    }
                    pending
                })
                .join()
                .unwrap();
                println!("{pending:?}");
            }
            "unbound" => {
                let heap = heap.as_ref().unwrap().clone();
                let b = blocks.pop().unwrap();
                thread::spawn(move || heap.free_unbound(b).unwrap())
                    .join()
                    .unwrap();
            }
            "drain" => println!("{}", claim.as_mut().unwrap().drain_remote()),
            "stats" => {
                let s = match &claim {
                    Some(shard) => shard.stats(),
                    None => heap.as_ref().unwrap().stats().unwrap(),
                };
                println!(
                    "{} {} {} {} {} {} {}",
                    s.slabs,
                    s.reserved_bytes,
                    s.live_blocks,
                    s.local_frees,
                    s.remote_frees,
                    s.remote_batches,
                    s.queued_remote_frees
                );
            }
            "close" => match heap.take().unwrap().close() {
                Ok(stats) => println!("closed {} {}", stats.live_blocks, stats.remote_frees),
                Err(error) => println!("{:?}", error.error),
            },
            "ring" => ring(heap.as_ref().unwrap(), config.shards, request.size()),
            "race" => race(
                heap.as_ref().unwrap(),
                config.shards - 1,
                request.size(),
                request.size(),
            ),
            "raw" => {
                let size = request.size();
                let align = request.size();
                let mut local = ShardSlab::new(SlabConfig::default()).unwrap();
                println!(
                    "{:?} {:?} {}",
                    round_trip(claim.as_mut().unwrap(), size, align),
                    round_trip(&mut local, size, align),
                    local.stats().unwrap().live_blocks
                );
            }
            _ => panic!("unknown shard operation"),
        }
    }
}

fn round_trip<A: Alloc>(a: &mut A, size: usize, align: usize) -> Result<(), SlabError>
where
    A::Block: std::ops::DerefMut<Target = [u8]>,
{
    let mut b = a.alloc_raw(size, align)?;
    b[size - 1] = 1;
    a.dealloc_raw(b).map_err(|e| e.error)
}

fn ring(heap: &ShardedSlab, threads: usize, count: usize) {
    const ALIGN: usize = 8;
    const SIZES: usize = 200;
    let (senders, receivers): (Vec<_>, Vec<_>) =
        (0..threads).map(|_| mpsc::channel::<ShardBlock>()).unzip();
    let mut workers = Vec::new();
    for (index, rx) in receivers.into_iter().enumerate() {
        let heap = heap.clone();
        let tx = senders[(index + 1) % threads].clone();
        workers.push(thread::spawn(move || {
            let mut shard = heap.claim(index).unwrap();
            for n in 0..count {
                let mut b = shard.allocate(ALIGN + n % SIZES, ALIGN).unwrap();
                b[0] = index as u8;
                tx.send(b).unwrap();
            }
            drop(tx);
            let mut origins = vec![0usize; threads];
            for b in rx {
                origins[b[0] as usize] += 1;
                shard.free(b).unwrap();
            }
            origins
        }));
    }
    drop(senders);
    for worker in workers {
        println!("{:?}", worker.join().unwrap());
    }
}

fn race(heap: &ShardedSlab, senders: usize, rounds: usize, tail: usize) {
    const SINGLE_GROUP: usize = 1;
    let mut owner = heap.claim(0).unwrap();
    thread::scope(|scope| {
        let mut workers = Vec::new();
        for i in 1..=senders {
            let mut shard = i.is_multiple_of(2).then(|| heap.claim(i).unwrap());
            let heap = heap.clone();
            let (tx, rx) = mpsc::sync_channel::<Vec<ShardBlock>>(SINGLE_GROUP);
            workers.push(tx);
            scope.spawn(move || {
                for blocks in rx {
                    for block in blocks {
                        if let Some(sender) = &mut shard {
                            sender.free(block).unwrap();
                        } else {
                            heap.free_unbound(block).unwrap();
                        }
                    }
                    if let Some(sender) = &mut shard {
                        sender.flush_remote();
                    }
                }
            });
        }
        for _ in 0..rounds {
            for tx in &workers {
                let group = (0..REMOTE_FREE_BATCH + tail)
                    .map(|_| owner.allocate(8, 8).unwrap())
                    .collect();
                tx.send(group).unwrap();
                owner.drain_remote();
            }
        }
    });
    owner.drain_remote();
    let stats = owner.stats();
    println!(
        "{} {} {}",
        stats.remote_frees, stats.queued_remote_frees, stats.live_blocks
    );
}
