use crate::{Request, backing::Counting};
use std::rc::Rc;
use vesper_alloc::{SLAB_SIZE_CLASSES, ShardSlab, SlabBlock, SlabConfig};

type Pool = ShardSlab<Counting>;

pub(super) fn observe(request: &mut Request<'_>) {
    let config = SlabConfig {
        max_slabs: request.size(),
        max_live_blocks: request.size(),
    };
    let backing = Counting::default();
    let log = backing.0.clone();
    let mut pool = match Pool::with_backing(config, backing) {
        Ok(pool) => Some(pool),
        Err(error) => {
            println!("{error:?}");
            return;
        }
    };
    let mut blocks: Vec<SlabBlock<Counting>> = Vec::new();
    let mut saved = None;
    let mut snapshot = None;
    while let Some(op) = request.0.next() {
        match op {
            "classes" => classes(config, request.size(), request.size()),
            "race" => reenter(pool.take().unwrap(), &log, request.size()),
            "model" => model(
                pool.as_ref().unwrap(),
                config.max_live_blocks,
                request.size(),
                request.size(),
            ),
            "refuse" => log.fail_after.set(Some(log.allocations.get())),
            "allow" => log.fail_after.set(None),
            "alloc" => {
                let n = request.size();
                let size = request.size();
                let align = request.size();
                for _ in 0..n {
                    match pool.as_ref().unwrap().allocate(size, align) {
                        Ok(block) => blocks.push(block),
                        Err(error) => println!("{error:?}"),
                    }
                }
            }
            "copy" => {
                let align = request.size();
                blocks.push(
                    pool.as_ref()
                        .unwrap()
                        .allocate_copy(request.word().replace('_', " ").as_bytes(), align)
                        .unwrap(),
                );
            }
            "size" => {
                let b = blocks.last().unwrap();
                println!(
                    "{} {} {}",
                    b.len(),
                    b.capacity(),
                    b.as_ptr().addr() % request.size()
                );
            }
            "data" => println!("{:?}", &**blocks.last().unwrap()),
            "text" => println!("{}", std::str::from_utf8(blocks.last().unwrap()).unwrap()),
            "oldest" => println!("{}", std::str::from_utf8(blocks.first().unwrap()).unwrap()),
            "write" => {
                let index = request.size();
                blocks.last_mut().unwrap()[index] = request.size() as u8;
            }
            "save" => {
                let b = blocks.last().unwrap();
                saved = Some((b.key(), b.as_ptr()));
            }
            "compare" => {
                let (old, ptr) = saved.unwrap();
                let b = blocks.last().unwrap();
                println!(
                    "{} {} {} {}",
                    b.as_ptr() == ptr,
                    b.key() == old,
                    b.key().generation() == old.generation(),
                    b.iter().filter(|x| **x != 0).count()
                );
            }
            "validate" => println!("{:?}", pool.as_ref().unwrap().validate(saved.unwrap().0)),
            "current" => println!(
                "{:?}",
                pool.as_ref()
                    .unwrap()
                    .validate(blocks.last().unwrap().key())
            ),
            "free" => pool.as_ref().unwrap().free(blocks.pop().unwrap()).unwrap(),
            "foreign" => {
                let foreign = Pool::with_backing(config, Counting::default()).unwrap();
                let rejected = foreign.free(blocks.pop().unwrap()).unwrap_err();
                println!(
                    "{:?} {:?}",
                    rejected.error,
                    foreign.validate(saved.unwrap().0)
                );
                blocks.push(rejected.owner);
            }
            "resize" => {
                match pool.as_ref().unwrap().resize(
                    blocks.pop().unwrap(),
                    request.size(),
                    request.size(),
                ) {
                    Ok(block) => blocks.push(block),
                    Err(error) => {
                        println!("{:?}", error.error);
                        blocks.push(error.owner);
                    }
                }
            }
            "transfer" => {
                let other = Pool::with_backing(config, Counting::default()).unwrap();
                let reserve = request.size();
                let _held = (reserve != 0).then(|| other.allocate(reserve, 8).unwrap());
                match other.transfer_from(blocks.pop().unwrap()) {
                    Ok(block) => {
                        println!("{}", block.key().pool() == other.id());
                        blocks.push(block);
                    }
                    Err(error) => {
                        println!("{:?}", error.error);
                        blocks.push(error.owner);
                    }
                }
            }
            "pop" => drop(blocks.pop().unwrap()),
            "first" => drop(blocks.remove(0)),
            "clear" => blocks.clear(),
            "snapshot" => snapshot = Some(pool.as_ref().unwrap().stats().unwrap()),
            "same" => println!(
                "{}",
                pool.as_ref().unwrap().stats().unwrap() == snapshot.unwrap()
            ),
            "stats" => {
                let s = pool.as_ref().unwrap().stats().unwrap();
                println!("{} {}", s.reserved_bytes, s.live_blocks);
            }
            "log" => println!("{} {}", log.allocations.get(), log.releases.get()),
            "drop" => drop(pool.take()),
            "close" => match pool.take().unwrap().close() {
                Ok(stats) => println!("closed {}", stats.live_blocks),
                Err(error) => {
                    println!("{:?}", error.error);
                    pool = Some(error.pool);
                }
            },
            _ => panic!("unknown slab operation"),
        }
    }
}

fn classes(config: SlabConfig, max_shift: usize, batch: usize) {
    let mut samples = 0;
    let mut padding = 0;
    let mut nonzero = 0;
    let mut duplicates = 0;
    let mut misaligned = 0;
    let mut releases = Vec::new();
    for class in SLAB_SIZE_CLASSES {
        let backing = Counting::default();
        let log = backing.0.clone();
        let pool = Pool::with_backing(config, backing).unwrap();
        let mut blocks: Vec<SlabBlock<Counting>> = Vec::new();
        for align in (0..=max_shift)
            .map(|shift| 1usize << shift)
            .filter(|a| class.is_multiple_of(*a))
        {
            let b = pool.allocate(class, align).unwrap();
            samples += 1;
            misaligned += b.as_ptr().addr() % align;
            padding += b.capacity().abs_diff(class);
            nonzero += b.iter().filter(|x| **x != 0).count();
            duplicates += blocks
                .iter()
                .filter(|old| old.as_ptr() == b.as_ptr())
                .count();
            blocks.push(b);
            if blocks.len() == batch {
                blocks.clear();
            }
        }
        drop(blocks);
        pool.close().unwrap();
        releases.push((log.allocations.get(), log.releases.get()));
    }
    println!(
        "{} {samples} {misaligned} {padding} {nonzero} {duplicates}",
        SLAB_SIZE_CLASSES.len()
    );
    println!("{:?} {:?}", releases.iter().min(), releases.iter().max());
}

fn reenter(pool: Pool, log: &crate::backing::Ledger, next: usize) {
    let pool = Rc::new(pool);
    let block = pool.allocate(8, 8).unwrap();
    let old = block.key();
    let nested = pool.clone();
    *log.callback.borrow_mut() = Some(Box::new(move || {
        println!("{:?}", nested.allocate(8, 8).err());
        let error = nested.free(block).unwrap_err();
        println!("{:?}", error.error);
        drop(error.owner);
    }));
    let new = pool.allocate(next, 8).unwrap();
    println!(
        "{:?} {}",
        pool.validate(old),
        pool.stats().unwrap().live_blocks
    );
    drop(new);
    println!("{}", pool.stats().unwrap().live_blocks);
}

fn model(pool: &Pool, limit: usize, initial: usize, turns: usize) {
    const MULTIPLIER: u64 = 6364136223846793005;
    const REMOVE_MASK: u64 = 3;
    const BYTES: usize = size_of::<u64>();
    let mut seed = initial as u64;
    let mut live = vec![];
    let mut reads = 0;
    let mut differences = 0;
    let mut count_delta = 0;
    for turn in 0..turns as u64 {
        seed = seed.wrapping_mul(MULTIPLIER).wrapping_add(1);
        if seed & REMOVE_MASK == 0 && !live.is_empty() {
            drop(live.swap_remove(seed as usize % live.len()));
        } else if live.len() < limit
            && let Ok(mut block) = pool.allocate(16, 8)
        {
            block[..BYTES].copy_from_slice(&turn.to_le_bytes());
            live.push((turn, block));
        }
        for (expected, block) in &live {
            let observed = u64::from_le_bytes(block[..BYTES].try_into().unwrap());
            differences += usize::from(observed != *expected);
            reads += 1;
        }
        count_delta += pool.stats().unwrap().live_blocks.abs_diff(live.len());
    }
    println!("{reads} {differences} {count_delta}");
}
