//! Process-local virtual memory observations. Relative addresses and page
//! counts are stable under ASLR. Linux residency is scoped to this mapping.

use super::Request;
use std::alloc::Layout;
use std::io::{self, Write};
use vesper_alloc::{
    ChunkBacking, HUGE_PAGE, HugePageStatus, Region, RegionConfig, VIRTUAL_PAGE, VirtualArena,
    VirtualArenaConfig, VirtualChunkBacking,
};

fn arena(bytes: usize) -> VirtualArena {
    VirtualArena::new(VirtualArenaConfig::reserve(bytes)).unwrap()
}

fn nonzero(data: &[u8]) -> usize {
    data.iter().filter(|x| **x != 0).count()
}

fn invalid(r: &mut Request<'_>) {
    let config = VirtualArenaConfig::reserve(r.size());
    let mut a = match VirtualArena::new(config) {
        Ok(a) => a,
        Err(e) => return println!("{e}"),
    };
    println!("{}", a.reserved_bytes());
    while r.0.clone().next().is_some() {
        match r.word() {
            "bytes" => println!("{:?}", a.alloc_bytes(r.size(), r.size()).err()),
            "unit" => println!("{:?}", a.vec_with_capacity::<()>(r.size()).err()),
            "words" => println!("{:?}", a.vec_with_capacity::<u64>(r.size()).err()),
            _ => panic!("unknown virtual layout"),
        }
    }
}

fn contiguous(a: &mut VirtualArena, r: &mut Request<'_>) {
    let text = r.word();
    let x = a.alloc_bytes(text.len(), 1).unwrap();
    let align = r.size();
    let y = a.alloc_bytes(r.size(), align).unwrap();
    let addr = a.bytes_addr(&y).unwrap();
    a.bytes_mut(&x).unwrap().copy_from_slice(text.as_bytes());
    println!(
        "{} {} {:?} {}",
        addr % align,
        addr - a.bytes_addr(&x).unwrap(),
        a.bytes(&x).unwrap(),
        nonzero(a.bytes(&y).unwrap())
    );
}

fn growth(a: &mut VirtualArena, r: &mut Request<'_>) {
    let mut v = a.vec_with_capacity::<u64>(r.size()).unwrap();
    let base = a.vec_addr(&v).unwrap();
    let count = r.size() as u64;
    let scale = r.size() as u64;
    for i in 0..count {
        a.vec_push(&mut v, i * scale).unwrap();
    }
    let values = a.vec_as_slice(&v).unwrap();
    let delta = values
        .iter()
        .enumerate()
        .map(|(i, value)| value.abs_diff(i as u64 * scale))
        .sum::<u64>();
    println!(
        "{} {} {} {delta}",
        a.vec_addr(&v).unwrap() == base,
        a.vec_capacity(&v).unwrap(),
        a.stats().in_place_growths
    );
    a.vec_as_mut_slice(&v).unwrap()[0] = r.size() as u64;
    println!(
        "{:?} {} {}",
        a.vec_pop(&mut v),
        a.vec_len(&v).unwrap(),
        a.vec_as_slice(&v).unwrap()[0]
    );
}

fn tip(a: &mut VirtualArena, r: &mut Request<'_>) {
    let count = r.size();
    let mut v = a.vec_with_capacity::<u32>(count).unwrap();
    let other = a.alloc_bytes(r.size(), r.size()).unwrap();
    for i in 0..count {
        a.vec_push(&mut v, i as u32).unwrap();
    }
    println!("{:?}", a.vec_push(&mut v, r.size() as u32));
    println!(
        "{:?} {:?} {:?}",
        a.extend(&other, r.size()),
        a.extend(&other, r.size()),
        a.vec_as_slice(&v).unwrap()
    );
}

fn rewind(a: &mut VirtualArena, r: &mut Request<'_>) {
    let mut v = a.vec_with_capacity::<u16>(r.size()).unwrap();
    a.vec_push(&mut v, r.size() as u16).unwrap();
    let mark = a.checkpoint().unwrap();
    a.vec_push(&mut v, r.size() as u16).unwrap();
    let final_value = r.size() as u16;
    println!("{:?}", a.vec_push(&mut v, final_value));
    let len = r.size();
    let align = r.size();
    let scratch = a.alloc_bytes(len, align).unwrap();
    a.bytes_mut(&scratch).unwrap().fill(u8::MAX);
    let used = a.stats().used_bytes;
    a.rewind(mark).unwrap();
    println!(
        "{} {:?} {:?}",
        a.stats().used_bytes < used,
        a.bytes(&scratch).err(),
        a.vec_as_slice(&v).unwrap()
    );
    a.vec_push(&mut v, final_value).unwrap();
    let reused = a.alloc_bytes(len, align).unwrap();
    println!(
        "{} {:?} {}",
        reused == scratch,
        a.bytes(&scratch).err(),
        nonzero(a.bytes(&reused).unwrap())
    );
}

fn marks(a: &mut VirtualArena, r: &mut Request<'_>) {
    let mut b = arena(a.reserved_bytes());
    let outer = a.checkpoint().unwrap();
    let inner = a.checkpoint().unwrap();
    let x = a.alloc_bytes(r.size(), r.size()).unwrap();
    a.commit(inner).unwrap();
    println!(
        "{:?} {:?}",
        a.rewind(b.checkpoint().unwrap()),
        b.bytes(&x).err()
    );
    a.rewind(outer).unwrap();
    println!("{:?}", a.bytes(&x).err());
    let mut tight = VirtualArena::new(VirtualArenaConfig {
        max_checkpoints: r.size(),
        max_allocations: r.size(),
        ..VirtualArenaConfig::reserve(a.reserved_bytes())
    })
    .unwrap();
    let mark = tight.checkpoint().unwrap();
    tight.alloc_bytes(1, 1).unwrap();
    println!(
        "{:?} {:?} {:?}",
        tight.checkpoint().err(),
        tight.alloc_bytes(1, 1).err(),
        tight.rewind(mark)
    );
}

fn reset(a: &mut VirtualArena, r: &mut Request<'_>) {
    let len = r.size();
    let align = r.size();
    let x = a.alloc_bytes(len, align).unwrap();
    a.bytes_mut(&x).unwrap().fill(r.size() as u8);
    let _mark = a.checkpoint().unwrap();
    let touched = a.stats().touched_bytes;
    a.reset();
    let stats = a.stats();
    let y = a.alloc_bytes(len, align).unwrap();
    println!(
        "{touched} {:?} {} {} {} {} {}",
        a.bytes(&x).err(),
        stats.used_bytes,
        stats.touched_bytes,
        stats.allocations,
        stats.resets,
        nonzero(a.bytes(&y).unwrap())
    );
}

fn pair(x: usize, y: usize) {
    let mut output = io::stdout().lock();
    for n in [x, y] {
        output.write_all(&(n as u64).to_le_bytes()).unwrap();
    }
}

#[cfg(target_os = "linux")]
fn resident_bytes(a: &VirtualArena) -> io::Result<usize> {
    const MINCORE_IN_CORE: u8 = 1;
    unsafe extern "C" {
        fn getpagesize() -> std::ffi::c_int;
        fn mincore(addr: *mut std::ffi::c_void, length: usize, vec: *mut u8) -> std::ffi::c_int;
    }
    // SAFETY: getpagesize takes no arguments and has no preconditions.
    let page = usize::try_from(unsafe { getpagesize() }).unwrap();
    let len = a.reserved_bytes();
    let mut pages = vec![0u8; len.div_ceil(page)];
    // SAFETY: a owns the whole aligned mapping and pages has one byte for
    // every OS page intersecting it. No reference is made to unused pages.
    let rc = unsafe {
        mincore(
            std::ptr::without_provenance_mut(a.base_addr()),
            len,
            pages.as_mut_ptr(),
        )
    };
    if rc != 0 {
        return Err(io::Error::last_os_error());
    }
    Ok(pages.iter().filter(|&&b| b & MINCORE_IN_CORE != 0).count() * page)
}

#[cfg(target_os = "linux")]
fn resident(a: &mut VirtualArena, r: &mut Request<'_>) {
    let before = resident_bytes(a).unwrap();
    let mut v = a.vec_with_capacity::<u8>(0).unwrap();
    for _ in 0..r.size() {
        a.vec_push(&mut v, 1).unwrap();
    }
    pair(before, resident_bytes(a).unwrap());
    a.reset();
}

fn platform(a: &mut VirtualArena, r: &mut Request<'_>) {
    let len = r.size();
    let align = r.size();
    let idle = a.stats().committed_bytes;
    let h = a.alloc_bytes(len, align).unwrap();
    a.bytes_mut(&h).unwrap()[len - 1] = r.size() as u8;
    let committed = a.stats().committed_bytes;
    let base = a.bytes_addr(&h).unwrap();
    a.extend(&h, r.size()).unwrap();
    let bytes = a.bytes(&h).unwrap();
    pair(idle, committed);
    println!(
        "{:?} {} {} {}",
        a.backing_kind(),
        base == a.bytes_addr(&h).unwrap(),
        bytes[len - 1],
        nonzero(&bytes[len..])
    );
    a.reset();
    let after = a.stats().committed_bytes;
    let fresh = a.alloc_bytes(len, align).unwrap();
    println!("{after} {}", nonzero(a.bytes(&fresh).unwrap()));
}

fn huge(bytes: usize, r: &mut Request<'_>) {
    let mut a = VirtualArena::new(VirtualArenaConfig::reserve(bytes).huge_page_hint()).unwrap();
    let status = match a.huge_pages() {
        HugePageStatus::Refused { .. } => "Refused".to_owned(),
        status => format!("{status:?}"),
    };
    println!(
        "{status} {} {:?}",
        a.base_addr() % HUGE_PAGE,
        arena(VIRTUAL_PAGE).huge_pages()
    );
    if r.0.clone().next().is_some() {
        let h = a.alloc_bytes(r.size(), VIRTUAL_PAGE).unwrap();
        for page in a.bytes_mut(&h).unwrap().chunks_mut(VIRTUAL_PAGE) {
            page[0] = 1;
        }
        println!("{}", a.resident_huge_bytes().is_some());
    }
}

fn guard(bytes: usize, r: &mut Request<'_>) {
    let config = VirtualArenaConfig::reserve(bytes)
        .huge_page_hint()
        .with_guard_pages(true);
    let mut a = VirtualArena::new(config).unwrap();
    println!(
        "{:?} {:?} {} {}",
        a.backing_kind(),
        a.huge_pages(),
        a.has_guard_page(),
        a.base_addr() % HUGE_PAGE
    );
    for _ in 0..r.size() {
        let idle = a.stats().committed_bytes;
        let h = a.alloc_bytes(bytes, VIRTUAL_PAGE).unwrap();
        let committed = a.stats().committed_bytes;
        let last = a.bytes_mut(&h).unwrap().last_mut().unwrap();
        let initial = *last;
        *last = 1;
        println!(
            "{idle} {committed} {initial} {}",
            a.alloc_bytes(1, 1).is_err()
        );
        a.reset();
    }
}

fn chunks(bytes: usize, r: &mut Request<'_>) {
    const WIDTH: usize = 64;
    let chunk = r.size();
    let config = RegionConfig {
        initial_chunk_bytes: chunk,
        retained_bytes: chunk,
        max_chunk_bytes: r.size(),
        max_reserved_bytes: bytes,
        ..RegionConfig::default()
    };
    let mut region = Region::new_virtual(config, false).unwrap();
    let handles = (0..r.size() as u32)
        .map(|i| region.alloc_value([i; WIDTH]).unwrap())
        .collect::<Vec<_>>();
    let delta = handles
        .iter()
        .enumerate()
        .map(|(i, h)| region.get(h).unwrap()[WIDTH - 1].abs_diff(i as u32) as u64)
        .sum::<u64>();
    let stats = region.backing().stats();
    println!(
        "{} {} {} {} {} {delta}",
        region.backing().base_addr() != 0,
        region.stats().chunks,
        stats.live_chunks,
        stats.cursor_bytes == region.stats().reserved_bytes,
        stats.hole_bytes
    );
    region.reset().unwrap();
    let stats = region.backing().stats();
    println!(
        "{} {} {} {}",
        stats.live_chunks, stats.cursor_bytes, stats.tail_releases, stats.committed_bytes
    );
    let invalid = RegionConfig {
        max_align: r.size(),
        ..RegionConfig::default()
    };
    println!(
        "{} {} {}",
        region.alloc_bytes(r.size(), r.size()).is_err(),
        Region::new_virtual(invalid, false).is_err(),
        VirtualChunkBacking::reservation_for(&config).is_some()
    );
}

fn holes(bytes: usize, r: &mut Request<'_>) {
    let mut b = VirtualChunkBacking::new(bytes, false).unwrap();
    let align = r.size();
    let layout = Layout::from_size_align(r.size(), align).unwrap();
    let x = b.allocate(layout).unwrap();
    let y = b.allocate(layout).unwrap();
    let z = b.allocate(layout).unwrap();
    let delta = y.addr().get() - x.addr().get();
    // SAFETY: y is the live allocation returned by b with this layout.
    unsafe { b.deallocate(y, layout) };
    let before = b.stats().hole_bytes;
    let small = Layout::from_size_align(r.size(), align).unwrap();
    let replacement = b.allocate(small).unwrap();
    println!(
        "{delta} {before} {} {}",
        replacement == y,
        b.stats().hole_bytes
    );
    // SAFETY: all three live allocations are returned once with the same
    // layout supplied when they were allocated, including the reused hole.
    unsafe {
        b.deallocate(z, layout);
        b.deallocate(replacement, small);
        b.deallocate(x, layout);
    }
    let stats = b.stats();
    let wide = Layout::from_size_align(r.size(), align).unwrap();
    println!(
        "{} {} {} {}",
        stats.cursor_bytes,
        stats.hole_bytes,
        stats.live_chunks,
        b.allocate(wide).is_none()
    );
}

pub(super) fn observe(r: &mut Request<'_>) {
    let op = r.word();
    if op == "layout" {
        return invalid(r);
    }
    let bytes = r.size();
    match op {
        "contiguous" => contiguous(&mut arena(bytes), r),
        "growth" => growth(&mut arena(bytes), r),
        "tip" => tip(&mut arena(bytes), r),
        "rewind" => rewind(&mut arena(bytes), r),
        "marks" => marks(&mut arena(bytes), r),
        "reset" => reset(&mut arena(bytes), r),
        #[cfg(target_os = "linux")]
        "resident" => resident(&mut arena(bytes), r),
        "platform" => platform(&mut arena(bytes), r),
        "huge" => huge(bytes, r),
        "guard" => guard(bytes, r),
        "chunks" => chunks(bytes, r),
        "holes" => holes(bytes, r),
        _ => panic!("unknown virtual memory request"),
    }
}
