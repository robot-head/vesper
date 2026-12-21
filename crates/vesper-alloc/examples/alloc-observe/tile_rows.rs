//! Replay Vesper-supplied row operations. For every snapshot return the
//! initialized column data and whether each index agrees with the row API.
use super::Request;
use std::io::{self, Write};
use vesper_alloc::{Region, RegionConfig, RegionTiled2};

const WORD: usize = size_of::<u64>();
const FIELDS: usize = 4;
const LANES8: usize = 8;
const LANES16: usize = 16;
const LANES32: usize = 32;
const LANES64: usize = 64;
const PUSH: u64 = 1;
const POP: u64 = 2;
const MUTATE: u64 = 3;
const REPLACE: u64 = 4;
const RESERVE: u64 = 5;
const ROTATE: u32 = 11;

#[derive(Clone, Copy, PartialEq)]
struct NoDefault<T>(T);

impl<T: Into<u64>> From<NoDefault<T>> for u64 {
    fn from(value: NoDefault<T>) -> u64 {
        value.0.into()
    }
}

trait Field: Copy + Into<u64> + PartialEq + 'static {}
impl<T: Copy + Into<u64> + PartialEq + 'static> Field for T {}

fn word(out: &mut Vec<u8>, value: usize) {
    out.extend((value as u64).to_le_bytes());
}

fn snapshot<A: Field, B: Field, const N: usize>(
    region: &mut Region,
    owner: &RegionTiled2<A, B, N>,
    out: &mut Vec<u8>,
) {
    let len = region.tiled2_len(owner).unwrap();
    let count = region.tiled2_tile_count(owner).unwrap();
    word(out, len);
    word(out, count);
    out.extend([
        u8::from(region.tiled2_is_empty(owner).unwrap()),
        u8::from(region.tiled2_get(owner, len).unwrap().is_some()),
        u8::from(region.tiled2_get(owner, usize::MAX).unwrap().is_some()),
        u8::from(region.tiled2_columns(owner, count).unwrap().is_some()),
        u8::from(region.tiled2_columns(owner, usize::MAX).unwrap().is_some()),
        u8::from(region.tiled2_columns_mut(owner, count).unwrap().is_some()),
    ]);
    for tile in 0..count {
        let (a, b) = region.tiled2_columns(owner, tile).unwrap().unwrap();
        word(out, a.len());
        word(out, b.len());
        for (lane, (&x, &y)) in a.iter().zip(b).enumerate() {
            out.extend(x.into().to_le_bytes());
            out.extend(y.into().to_le_bytes());
            out.push(u8::from(
                region.tiled2_get(owner, tile * N + lane).unwrap() == Some((x, y)),
            ));
        }
    }
}

fn run<A: Field, B: Field, const N: usize>(
    budget: usize,
    capacity: usize,
    first: impl Fn(u64) -> A,
    second: impl Fn(u64) -> B,
) {
    let mut region = Region::new(RegionConfig::bounded(budget)).unwrap();
    let mut owner = if capacity == 0 {
        region.tiled2_new::<A, B, N>().unwrap()
    } else {
        region.tiled2_with_capacity::<A, B, N>(capacity).unwrap()
    };
    let mut out = vec![u8::from(owner.region() == region.id())];
    let debug = format!("{owner:?}");
    out.extend(debug.split_ascii_whitespace().next().unwrap().as_bytes());
    word(&mut out, region.tiled2_capacity(&owner).unwrap());
    snapshot(&mut region, &owner, &mut out);
    let packet = std::fs::read("packet").unwrap();
    let (words, trailing) = packet.as_chunks::<WORD>();
    let (commands, incomplete) = words.as_chunks::<FIELDS>();
    if !trailing.is_empty() || !incomplete.is_empty() {
        panic!("partial tile command");
    }
    for cmd in commands {
        let [op, x, y, z] = cmd.map(u64::from_le_bytes);
        match op {
            PUSH => {
                region.tiled2_push(&mut owner, first(x), second(y)).unwrap();
                if z == 0 {
                    continue;
                }
            }
            POP => {
                let pair = region.tiled2_pop(&mut owner).unwrap();
                out.push(u8::from(pair.is_some()));
                if let Some((a, b)) = pair {
                    out.extend(a.into().to_le_bytes());
                    out.extend(b.into().to_le_bytes());
                }
            }
            MUTATE => {
                for tile in 0..region.tiled2_tile_count(&owner).unwrap() {
                    let (a, b) = region.tiled2_columns_mut(&owner, tile).unwrap().unwrap();
                    let left = a.as_ptr().addr();
                    let right = b.as_ptr().addr();
                    out.push(u8::from(
                        left + size_of_val(a) <= right || right + size_of_val(b) <= left,
                    ));
                    for lane in 0..a.len() {
                        let row = (tile * N + lane) as u64;
                        let old_b = b[lane];
                        a[lane] = first(a[lane].into().wrapping_add(row + x));
                        out.push(u8::from(b[lane] == old_b));
                        b[lane] = second(b[lane].into() ^ a[lane].into().rotate_left(ROTATE));
                        let old_a = a[lane];
                        b[lane] = second(b[lane].into().wrapping_sub(y));
                        out.push(u8::from(a[lane] == old_a));
                    }
                }
            }
            REPLACE => {
                let (a, b) = region
                    .tiled2_columns_mut(&owner, x as usize / N)
                    .unwrap()
                    .unwrap();
                word(&mut out, a.len());
                word(&mut out, b.len());
                a[x as usize % N] = first(y);
                b[x as usize % N] = second(z);
            }
            RESERVE => {
                let before = region.stats();
                region.tiled2_reserve(&mut owner, x as usize).unwrap();
                out.push(u8::from(before == region.stats()));
                out.push(u8::from(
                    region.tiled2_capacity(&owner).unwrap() >= y as usize,
                ));
            }
            _ => panic!("unknown tile command"),
        }
        snapshot(&mut region, &owner, &mut out);
    }
    io::stdout().lock().write_all(&out).unwrap();
}

fn width<const N: usize>(r: &mut Request<'_>) {
    let budget = r.size();
    let capacity = r.size();
    match r.word() {
        "equal" => run::<_, _, N>(budget, capacity, |x| x, |x| x),
        "mixed" => run::<_, _, N>(budget, capacity, |x| x, |x| x as u32),
        "copy32" => run::<_, _, N>(
            budget,
            capacity,
            |x| NoDefault(x as u32),
            |x| NoDefault(x as u32),
        ),
        "copy64" => run::<_, _, N>(budget, capacity, NoDefault, NoDefault),
        _ => panic!("unknown tile fields"),
    }
}

pub(super) fn observe(r: &mut Request<'_>) {
    match r.size() {
        LANES8 => width::<LANES8>(r),
        LANES16 => width::<LANES16>(r),
        LANES32 => width::<LANES32>(r),
        LANES64 => width::<LANES64>(r),
        _ => panic!("unknown tile width"),
    }
}
