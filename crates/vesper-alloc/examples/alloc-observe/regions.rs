//! Region handles are identified by issue order, even when the allocator
//! reuses the same slot. Save addresses only for equality and alignment.
use crate::{Request, backing::Counting};
use std::alloc::Layout;
use vesper_alloc::{
    ChunkBacking, Region, RegionBox, RegionBytes, RegionConfig, RewindError, SystemBacking,
    Watermark,
};

type Heap = Region<Counting>;

pub(super) fn config(request: &mut Request<'_>) -> RegionConfig {
    let mut config = RegionConfig {
        initial_chunk_bytes: 64,
        max_chunk_bytes: 256,
        max_reserved_bytes: request.size(),
        max_align: 4096,
        max_allocations: 1 << 16,
        max_checkpoints: 16,
        retained_bytes: 64,
    };
    loop {
        match request.word() {
            "initial" => config.initial_chunk_bytes = request.size(),
            "chunk" => config.max_chunk_bytes = request.size(),
            "align" => config.max_align = request.size(),
            "slots" => config.max_allocations = request.size(),
            "marks" => config.max_checkpoints = request.size(),
            "retain" => config.retained_bytes = request.size(),
            "open" => return config,
            _ => panic!("unknown config field"),
        }
    }
}

fn alignments(region: &mut Heap, limit: usize) {
    let mut samples = 0;
    let mut padding = 0;
    let mut nonzero = 0;
    let mut delta = 0;
    for shift in 0..=limit {
        let align = 1usize << shift;
        for len in [0, 1, 3, align, align + 1] {
            region.alloc_bytes(1, 1).unwrap();
            let h = region.alloc_bytes(len, align).unwrap();
            let bytes = region.bytes(&h).unwrap();
            padding += region.bytes_ptr(&h).unwrap().as_ptr().addr() % align;
            delta += bytes.len().abs_diff(len);
            nonzero += bytes.iter().filter(|x| **x != 0).count();
            samples += 1;
        }
    }
    println!("{samples} {padding} {nonzero} {delta}");
}

fn wide(region: &mut Heap, value: u8) {
    #[repr(align(256))]
    struct Wide(u8);
    let b = region.alloc_value(Wide(value)).unwrap();
    let v = region.get(&b).unwrap();
    println!(
        "{} {}",
        std::ptr::from_ref(v).addr() % align_of::<Wide>(),
        v.0
    );
    let z = region.alloc_value(()).unwrap();
    println!("{:?}", region.take(z));
}

fn page(region: &mut Heap, first: RegionBytes, empty: RegionBytes) {
    #[repr(align(4096))]
    struct Page;
    let page = region.alloc_value(Page).unwrap();
    let bytes_ptr = region.bytes_ptr(&empty).unwrap();
    let page_ptr = std::ptr::from_ref(region.get(&page).unwrap());
    region.release_bytes(first).unwrap();
    region.alloc_bytes(3, 1).unwrap();
    println!(
        "{} {} {} {}",
        bytes_ptr == region.bytes_ptr(&empty).unwrap(),
        std::ptr::eq(page_ptr, region.get(&page).unwrap()),
        bytes_ptr.as_ptr().addr() % align_of::<Page>(),
        page_ptr.addr() % align_of::<Page>()
    );
}

pub(super) fn observe(request: &mut Request<'_>) {
    let config = config(request);
    let backing = Counting::default();
    let log = backing.0.clone();
    let mut region = match Region::with_backing(config, backing) {
        Ok(region) => region,
        Err(error) => {
            println!("{error:?}");
            return;
        }
    };
    let mut bytes: Vec<RegionBytes> = vec![];
    let mut values: Vec<Option<RegionBox<u64>>> = vec![];
    let mut marks: Vec<Option<Watermark>> = vec![];
    let mut saved = None;
    let mut snapshot = None;
    while let Some(op) = request.0.next() {
        match op {
            "defaults" => println!(
                "{:?} {:?}",
                Region::new(RegionConfig::default()).err(),
                Region::new(RegionConfig::bounded(request.size())).err()
            ),
            "brand" => println!(
                "{} {}",
                region.id().bits(),
                Region::new(config).unwrap().id().bits()
            ),
            "alignments" => alignments(&mut region, request.size()),
            "wide" => wide(&mut region, request.size() as u8),
            "page" => page(&mut region, bytes[request.size()], bytes[request.size()]),
            "system" => {
                println!("{}", SystemBacking.allocate(Layout::new::<()>()).is_some());
                let layout = Layout::from_size_align(request.size(), request.size()).unwrap();
                let ptr = SystemBacking.allocate(layout).unwrap();
                // SAFETY: same originating allocation and layout.
                unsafe { SystemBacking.deallocate(ptr, layout) };
            }
            "alloc" | "copy" | "fill" | "linear" | "repeat" => {
                let count = if op == "repeat" { request.size() } else { 1 };
                let len = if op == "copy" { 0 } else { request.size() };
                let align = request.size();
                for _ in 0..count {
                    let result = match op {
                        "copy" => region.alloc_bytes_copy(request.word().as_bytes(), align),
                        "fill" => region.alloc_bytes_copy(&vec![request.size() as u8; len], align),
                        "linear" => region.alloc_linear_bytes(len, align),
                        _ => region.alloc_bytes(len, align),
                    };
                    match result {
                        Ok(h) => bytes.push(h),
                        Err(error) => println!("{error:?}"),
                    }
                }
            }
            "raw" => {
                let size = request.size();
                match region.alloc_raw(size, request.size()) {
                    Ok(raw) => {
                        const SENTINEL: u8 = 0xaa;
                        // SAFETY: a fresh exclusive allocation of exactly size bytes.
                        unsafe { raw.as_ptr().write_bytes(SENTINEL, size) };
                    }
                    Err(error) => println!("{error:?}"),
                }
            }
            "huge" => {
                const SIZE: usize = 1 << 14;
                println!(
                    "{:?}",
                    region.alloc_value([0u8; SIZE]).err().map(|e| e.error)
                );
            }
            "value" => match region.alloc_value(request.size() as u64) {
                Ok(b) => values.push(Some(b)),
                Err(error) => println!("{:?}", error.error),
            },
            "get" => println!("{:?}", region.get(values[request.size()].as_ref().unwrap())),
            "inc" => {
                *region
                    .get_mut(values[request.size()].as_ref().unwrap())
                    .unwrap() += 1
            }
            "take" => println!("{:?}", region.take(values[request.size()].take().unwrap())),
            "mark" => match region.checkpoint() {
                Ok(mark) => marks.push(Some(mark)),
                Err(error) => println!("{error:?}"),
            },
            "rewind" => {
                let index = request.size();
                match region.rewind(marks[index].take().unwrap()) {
                    Ok(()) => {}
                    Err(RewindError::LinearObligationsLive { mark, count }) => {
                        marks[index] = Some(mark);
                        println!("linear {count}");
                    }
                    Err(error) => println!("{error:?}"),
                }
            }
            "commit" => {
                if let Err(error) = region.commit(marks[request.size()].take().unwrap()) {
                    println!("{error:?}");
                }
            }
            "release" => {
                if let Err(error) = region.release_bytes(bytes[request.size()]) {
                    println!("{error:?}");
                }
            }
            "reset" => println!("{:?}", region.reset()),
            "close" => {
                println!("{:?}", region.close());
                return;
            }
            "save" => {
                let h = bytes[request.size()];
                saved = Some((h, region.bytes_ptr(&h).unwrap()));
            }
            "compare" => {
                let h = bytes[request.size()];
                let (old, ptr) = saved.unwrap();
                println!("{} {}", h == old, ptr == region.bytes_ptr(&h).unwrap());
            }
            "old" => println!("{:?}", region.bytes(&saved.unwrap().0).err()),
            "old-release" => println!("{:?}", region.release_bytes(saved.unwrap().0)),
            "alignment" => {
                let h = bytes[request.size()];
                println!(
                    "{}",
                    region.bytes_ptr(&h).unwrap().as_ptr().addr() % request.size()
                );
            }
            "pair" => match region.bytes_mut_pair(&bytes[request.size()], &bytes[request.size()]) {
                Ok((x, y)) => {
                    x.fill(b'a');
                    y.fill(b'b');
                }
                Err(error) => println!("{error:?}"),
            },
            "extend" | "append" => {
                let h = &mut bytes[request.size()];
                let result = if op == "extend" {
                    region.extend_bytes(h, request.word().as_bytes())
                } else {
                    let len = request.size();
                    region.extend_bytes(h, &vec![request.size() as u8; len])
                };
                if let Err(error) = result {
                    println!("{error:?}");
                }
            }
            "len" => println!("{:?}", region.len(&bytes[request.size()])),
            "data" => println!("{:?}", region.bytes(&bytes[request.size()])),
            "text" => {
                let b = region.bytes(&bytes[request.size()]).unwrap();
                println!("{}", std::str::from_utf8(b).unwrap());
            }
            "contents" => {
                let b = region.bytes(&bytes[request.size()]).unwrap();
                let prefix = request.size();
                let value = request.size() as u8;
                println!(
                    "{} {:?} {}",
                    b.len(),
                    &b[..prefix],
                    b[prefix..].iter().filter(|x| **x != value).count()
                );
            }
            "refuse" => log.fail_after.set(Some(log.allocations.get())),
            "snapshot" => snapshot = Some(region.stats()),
            "same" => println!("{}", snapshot.unwrap() == region.stats()),
            "epoch" => println!("{}", region.stats().epoch - snapshot.unwrap().epoch),
            "stats" => {
                let s = region.stats();
                println!(
                    "{} {} {} {} {} {}",
                    s.chunks,
                    s.reserved_bytes,
                    s.used_bytes,
                    s.tracked_allocations,
                    s.checkpoints,
                    s.live_linear
                );
            }
            "log" => println!(
                "{} {} {}",
                log.allocations.get(),
                log.releases.get(),
                log.live_bytes.get()
            ),
            _ => panic!("unknown region operation"),
        }
    }
}
