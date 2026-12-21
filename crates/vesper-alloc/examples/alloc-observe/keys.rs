//! Report every lookup after each arena operation. The wire format uses
//! changes from the preceding step so the entire trace fits in one capture.
use super::Request;
use std::io::{self, Write};
use vesper_alloc::{ArenaKey, Region, RegionConfig};

const INSERT: u64 = u64::MAX;
const ABSENT: u64 = u64::MAX;
const WORD: usize = size_of::<u64>();

pub(super) fn observe(request: &mut Request<'_>) {
    let mut region = Region::new(RegionConfig::bounded(request.size())).unwrap();
    let mut arena = region.arena_new::<u32>().unwrap();
    let mut keys: Vec<(ArenaKey<u32>, Option<u32>)> = Vec::new();
    let packet = std::fs::read("packet").unwrap();
    let mut output = io::BufWriter::new(io::stdout().lock());
    let mut changed = Vec::new();
    let (commands, trailing) = packet.as_chunks::<WORD>();
    if !trailing.is_empty() {
        panic!("truncated arena command");
    }
    for (step, &word) in commands.iter().enumerate() {
        let command = u64::from_le_bytes(word);
        let result = if command == INSERT {
            let key = region
                .arena_insert(&mut arena, step.try_into().unwrap())
                .ok()
                .unwrap();
            keys.push((key, None));
            u64::from(key.slot())
        } else {
            let key = keys[command as usize].0;
            region
                .arena_remove(&mut arena, key)
                .map_or(ABSENT, u64::from)
        };
        changed.clear();
        for (index, (key, prior)) in keys.iter_mut().enumerate() {
            let value = region.arena_get(&arena, *key).ok().copied();
            if value != *prior {
                changed.push((index as u64, value.map_or(ABSENT, u64::from)));
                *prior = value;
            }
        }
        output.write_all(&result.to_le_bytes()).unwrap();
        output
            .write_all(&(changed.len() as u64).to_le_bytes())
            .unwrap();
        for (index, value) in &changed {
            output.write_all(&index.to_le_bytes()).unwrap();
            output.write_all(&value.to_le_bytes()).unwrap();
        }
    }
    region.arena_release(arena).ok().unwrap();
    output.flush().unwrap();
}
