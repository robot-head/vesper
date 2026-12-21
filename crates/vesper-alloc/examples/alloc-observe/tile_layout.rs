//! Inspect host column geometry through the public initialized-prefix views.
use crate::{Request, backing::Counting};
use std::io::{self, Write};
use std::mem::size_of_val;
use vesper_alloc::{HARD_MAX_TILE_BYTES, Region, RegionConfig};

const LINE: usize = 64;
const ALIGNMENT_LIMIT: usize = 128;
const LANES8: usize = 8;
const LANES16: usize = 16;
const LANES32: usize = 32;
const LANES64: usize = 64;
const BORDER: usize = 512;
const FIRST_BYTES: usize = 17;
const SECOND_WORDS: usize = 3;
const HIGH_SHIFT: u32 = 80;
const TILES: usize = 4;
const TAIL: usize = 3;
const BUDGET: usize = 4 * 1024 * 1024;

#[derive(Clone, Copy, PartialEq)]
#[repr(C, align(64))]
struct Line([u8; LINE]);

#[derive(Clone, Copy)]
#[repr(C, align(128))]
struct Wide([u8; ALIGNMENT_LIMIT]);

fn word(output: &mut Vec<u8>, n: usize) {
    output.extend((n as u64).to_le_bytes());
}

fn gaps<T>(column: &[T]) -> usize {
    column
        .windows(2)
        .map(|pair| {
            let delta = std::ptr::from_ref(&pair[1]).addr() - std::ptr::from_ref(&pair[0]).addr();
            delta.abs_diff(size_of::<T>())
        })
        .sum()
}

fn physical<A: Copy + PartialEq + 'static, B: Copy + PartialEq + 'static, const N: usize>(
    output: &mut Vec<u8>,
    make: impl Fn(usize) -> (A, B),
) {
    let mut region = Region::new(RegionConfig::bounded(BUDGET)).unwrap();
    let mut rows = region.tiled2_with_capacity::<A, B, N>(TILES * N).unwrap();
    let count = (TILES - 1) * N + TAIL;
    let input = (0..count).map(make).collect::<Vec<_>>();
    for &(a, b) in &input {
        region.tiled2_push(&mut rows, a, b).unwrap();
    }
    let tiles = region.tiled2_tile_count(&rows).unwrap();
    word(output, region.tiled2_len(&rows).unwrap());
    word(output, tiles);
    output.extend([
        u8::from(region.tiled2_is_empty(&rows).unwrap()),
        u8::from(region.tiled2_get(&rows, count).unwrap().is_some()),
        u8::from(region.tiled2_get(&rows, usize::MAX).unwrap().is_some()),
        u8::from(region.tiled2_columns(&rows, tiles).unwrap().is_some()),
        u8::from(region.tiled2_columns(&rows, usize::MAX).unwrap().is_some()),
    ]);
    let mut errors = 0;
    let (origin_a, origin_b) = region.tiled2_columns(&rows, 0).unwrap().unwrap();
    for tile in 0..tiles {
        let (a, b) = region.tiled2_columns(&rows, tile).unwrap().unwrap();
        let first = a.as_ptr().addr();
        let second = b.as_ptr().addr();
        for field in [
            a.len(),
            b.len(),
            first % LINE,
            second % LINE,
            second - first,
            first - origin_a.as_ptr().addr(),
            second - origin_b.as_ptr().addr(),
            gaps(a),
            gaps(b),
        ] {
            word(output, field);
        }
        output.push(u8::from(first + size_of_val(a) > second));
        for (lane, (&left, &right)) in a.iter().zip(b).enumerate() {
            let index = tile * N + lane;
            errors += usize::from(input[index] != (left, right));
            errors += usize::from(region.tiled2_get(&rows, index).unwrap() != Some(input[index]));
        }
    }
    word(output, errors);
}

fn fields<const N: usize>() {
    const SHORT: u16 = 13;
    const FIRST: u32 = 7;
    const SECOND: u64 = 19;
    let mut out = Vec::new();
    physical::<_, _, N>(&mut out, |i| (i as u8, (i as u16) * SHORT));
    physical::<_, _, N>(&mut out, |i| ((i as u32) * FIRST, (i as u64) * SECOND));
    physical::<_, _, N>(&mut out, |i| {
        ((i as u128) << HIGH_SHIFT | i as u128, i as u8)
    });
    physical::<_, _, N>(&mut out, |i| {
        ([i as u8; FIRST_BYTES], [i as u32; SECOND_WORDS])
    });
    physical::<_, _, N>(&mut out, |i| (Line([i as u8; LINE]), i as u16));
    io::stdout().lock().write_all(&out).unwrap();
}

fn shape<A: Copy + 'static, B: Copy + 'static, const N: usize>(region: &mut Region<Counting>) {
    let before = region.stats();
    println!(
        "{:?} {:?} {}",
        region.tiled2_new::<A, B, N>().err(),
        region.tiled2_with_capacity::<A, B, N>(usize::MAX).err(),
        region.stats() == before
    );
}

fn invalid() {
    let backing = Counting::default();
    let ledger = backing.0.clone();
    ledger.fail_after.set(Some(0));
    let mut region = Region::with_backing(RegionConfig::default(), backing).unwrap();
    shape::<u8, u8, 0>(&mut region);
    shape::<u8, u8, 3>(&mut region);
    shape::<u8, u8, 128>(&mut region);
    shape::<u8, u16, 0>(&mut region);
    shape::<u8, u16, 1>(&mut region);
    shape::<u8, u16, 7>(&mut region);
    shape::<u8, u16, 9>(&mut region);
    shape::<u8, u16, 15>(&mut region);
    shape::<u8, u16, 17>(&mut region);
    shape::<u8, u16, 31>(&mut region);
    shape::<u8, u16, 33>(&mut region);
    shape::<u8, u16, 63>(&mut region);
    shape::<u8, u16, 65>(&mut region);
    shape::<u8, u16, 128>(&mut region);
    shape::<(), u8, LANES8>(&mut region);
    shape::<u8, (), LANES8>(&mut region);
    shape::<u8, (), LANES64>(&mut region);
    shape::<[u8; 0], [u8; 0], LANES16>(&mut region);
    shape::<Wide, u8, LANES8>(&mut region);
    shape::<u8, Wide, LANES32>(&mut region);
    shape::<[u8; 8192], u8, LANES8>(&mut region);
    shape::<[u8; 1024], [u8; 1024], LANES64>(&mut region);
    shape::<[u8; BORDER], [u8; BORDER], LANES64>(&mut region);
    let before = region.stats();
    let attempts = ledger.attempts.get();
    let refused = region.tiled2_with_capacity::<u64, u32, LANES16>(1).err();
    println!(
        "{attempts} {refused:?} {} {}",
        ledger.attempts.get(),
        region.stats() == before
    );
}

fn boundary() {
    const SECOND: usize = BORDER - 1;
    let mut region = Region::new(RegionConfig::bounded(BUDGET)).unwrap();
    let mut rows = region
        .tiled2_with_capacity::<[u8; BORDER], [u8; SECOND], LANES64>(LANES64 * 2)
        .unwrap();
    for i in 0..=LANES64 {
        region
            .tiled2_push(&mut rows, [i as u8; BORDER], [u8::MAX - i as u8; SECOND])
            .unwrap();
    }
    let (a, b) = region.tiled2_columns(&rows, 0).unwrap().unwrap();
    let (c, d) = region.tiled2_columns(&rows, 1).unwrap().unwrap();
    println!(
        "{HARD_MAX_TILE_BYTES} {} {} {} {} {} {} {} {} {}",
        a.len(),
        b.len(),
        c.len(),
        d.len(),
        b.as_ptr().addr() - a.as_ptr().addr(),
        c.as_ptr().addr() - a.as_ptr().addr(),
        d.as_ptr().addr() - b.as_ptr().addr(),
        c[0].iter().map(|&v| u64::from(v)).sum::<u64>(),
        d[0].iter().map(|&v| u64::from(v)).sum::<u64>()
    );
    println!(
        "{} {}",
        c[0].windows(2).filter(|pair| pair[0] != pair[1]).count(),
        d[0].windows(2).filter(|pair| pair[0] != pair[1]).count()
    );
}

pub(super) fn observe(r: &mut Request<'_>) {
    match r.word() {
        "fields" => match r.size() {
            LANES8 => fields::<LANES8>(),
            LANES16 => fields::<LANES16>(),
            LANES32 => fields::<LANES32>(),
            LANES64 => fields::<LANES64>(),
            _ => panic!("unsupported layout width"),
        },
        "invalid" => invalid(),
        "boundary" => boundary(),
        _ => panic!("unknown layout event"),
    }
}
