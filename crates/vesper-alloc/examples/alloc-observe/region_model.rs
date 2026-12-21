//! Replay a requested xorshift stream. Alongside each handle keep the
//! independent byte vector and the depth at which it was issued.

use crate::{Request, backing::Counting, regions::config, trees::Rng};
use std::io::{self, Write};
use vesper_alloc::{Region, RegionBytes, RegionError};

const CHOICES: u64 = 10;
const LAST_ALLOCATE: u64 = 3;
const EXTEND: u64 = 4;
const LAST_EXTEND: u64 = 5;
const RELEASE: u64 = 6;
const CHECKPOINT: u64 = 7;
const REWIND: u64 = 8;
const COMMIT: u64 = 9;
const SIZES: u64 = 48;
const ALIGNMENTS: u64 = 7;
const TAGS: usize = 251;
const EXTRA_TAGS: usize = 13;
const EXTRA_SIZES: u64 = 40;

pub(super) fn observe(request: &mut Request<'_>) {
    let backing = Counting::default();
    let ledger = backing.0.clone();
    let mut r = Region::with_backing(config(request), backing).unwrap();
    let mut rng = Rng(request.word().parse().unwrap());
    let depth_limit = request.size();
    let mut live: Vec<(RegionBytes, Vec<u8>, usize)> = Vec::new();
    let mut marks = Vec::new();
    let mut stale = Vec::new();
    let (mut growth, mut relocated, mut protected) = (0, 0, 0);
    let (mut released, mut rewinds, mut commits) = (0, 0, 0);
    let (mut misaligned, mut depth_deltas, mut wrong_protection) = (0, 0, 0);
    let (mut reads, mut mismatches, mut overlaps, mut revived) = (0, 0, 0, 0);
    for step in 0..request.size() {
        match rng.next() % CHOICES {
            0..=LAST_ALLOCATE => {
                let len = (rng.next() % SIZES) as usize;
                let align = 1 << (rng.next() % ALIGNMENTS);
                let data = vec![(step % TAGS) as u8; len];
                let h = r.alloc_bytes_copy(&data, align).unwrap();
                misaligned += r.bytes_ptr(&h).unwrap().as_ptr().addr() % align;
                live.push((h, data, marks.len()));
            }
            EXTEND..=LAST_EXTEND if !live.is_empty() => {
                let i = rng.next() as usize % live.len();
                let extra = vec![(step % EXTRA_TAGS) as u8; (rng.next() % EXTRA_SIZES) as usize];
                let (h, data, depth) = &mut live[i];
                let old = *h;
                match r.extend_bytes(h, &extra) {
                    Ok(()) => {
                        if !extra.is_empty() {
                            depth_deltas += depth.abs_diff(marks.len());
                        }
                        data.extend_from_slice(&extra);
                        if old != *h {
                            stale.push(old);
                            *depth = marks.len();
                            relocated += 1;
                        } else if !extra.is_empty() {
                            growth += 1;
                        }
                    }
                    Err(RegionError::ProtectedByWatermark) => {
                        wrong_protection += usize::from(*depth >= marks.len());
                        protected += 1;
                    }
                    Err(error) => panic!("{error:?}"),
                }
            }
            RELEASE if !live.is_empty() => {
                let (h, _, _) = live.swap_remove(rng.next() as usize % live.len());
                r.release_bytes(h).unwrap();
                stale.push(h);
                released += 1;
            }
            CHECKPOINT if marks.len() < depth_limit => marks.push(r.checkpoint().unwrap()),
            REWIND if !marks.is_empty() => {
                r.rewind(marks.pop().unwrap()).unwrap();
                rewinds += 1;
                live.retain(|(h, _, depth)| {
                    if *depth > marks.len() {
                        stale.push(*h);
                    }
                    *depth <= marks.len()
                });
            }
            COMMIT if !marks.is_empty() => {
                r.commit(marks.pop().unwrap()).unwrap();
                commits += 1;
                for (_, _, depth) in &mut live {
                    *depth = (*depth).min(marks.len());
                }
            }
            _ => {}
        }
        let mut ranges: Vec<_> = live
            .iter()
            .map(|(h, data, _)| {
                reads += 1;
                mismatches += usize::from(r.bytes(h).unwrap() != data.as_slice());
                let start = r.bytes_ptr(h).unwrap().as_ptr().addr();
                (start, start + r.len(h).unwrap())
            })
            .filter(|(s, e)| s != e)
            .collect();
        ranges.sort_unstable();
        overlaps += ranges.windows(2).filter(|w| w[0].1 > w[1].0).count();
        revived += stale.iter().filter(|h| r.bytes(h).is_ok()).count();
    }
    let chunks = r.stats().chunks;
    drop(r);
    let mut output = io::stdout().lock();
    for count in [
        growth,
        relocated,
        protected,
        released,
        rewinds,
        commits,
        reads,
        mismatches,
        overlaps,
        revived,
        misaligned,
        depth_deltas,
        wrong_protection,
        chunks,
        ledger.live_bytes.get(),
        ledger.live.borrow().len(),
    ] {
        output.write_all(&(count as u64).to_le_bytes()).unwrap();
    }
}
