//! Execute caller-generated edits on two independent slot arenas. Return
//! every audited value, address identity and key status in issue order.
use crate::Request;
use std::{
    collections::HashSet,
    io::{self, Write},
};
use vesper_alloc::{ArenaError, ArenaId, ArenaKey, Region, RegionConfig, RegionSlotArena};

const INSERT: u64 = 1;
const REMOVE: u64 = 2;
const UPDATE: u64 = 3;
const PAIR: u64 = 4;
const RESERVE: u64 = 5;
const RETIRED: u64 = 6;
const FOREIGN: u64 = 7;
const AUDIT: u64 = 8;
const DRAIN: u64 = 9;
const STALE: u8 = 1;
const OTHER_ARENA: u8 = 2;
const UNCLASSIFIED: u8 = 0;
const WORD: usize = size_of::<u64>();
const FIELDS: usize = 5;
const OWNERS: usize = 2;

struct Item {
    id: u64,
    value: i64,
    marker: Box<[u8; WORD]>,
}

struct Handle {
    key: ArenaKey<Item>,
    id: u64,
    address: usize,
}

struct State {
    owner: RegionSlotArena<Item>,
    identity: ArenaId,
    live: Vec<Handle>,
    retired: Vec<ArenaKey<Item>>,
    issued: HashSet<ArenaKey<Item>>,
    last: u64,
}

impl State {
    fn new(region: &mut Region) -> Self {
        let owner = region.arena_new().unwrap();
        let identity = region.arena_id(&owner).unwrap();
        Self {
            owner,
            identity,
            live: vec![],
            retired: vec![],
            issued: HashSet::new(),
            last: 0,
        }
    }
}

fn status(error: Option<ArenaError>, owner: ArenaId, key: ArenaKey<Item>) -> u8 {
    match error {
        Some(ArenaError::StaleKey) => STALE,
        Some(ArenaError::ForeignArena { expected, found })
            if expected == owner && found == key.arena() =>
        {
            OTHER_ARENA
        }
        _ => UNCLASSIFIED,
    }
}

fn small(output: &mut Vec<u8>, v: u64) {
    output.extend(u16::try_from(v).unwrap().to_le_bytes());
}

fn item(output: &mut Vec<u8>, p: &Item, h: &Handle) {
    small(output, p.id);
    output.extend(i32::try_from(p.value).unwrap().to_le_bytes());
    output.push(u8::from(
        p.marker.as_ptr().addr() == h.address && *p.marker == h.id.to_le_bytes(),
    ));
}

fn audit(region: &Region, state: &State, output: &mut Vec<u8>) {
    let owner = &state.owner;
    let len = region.arena_len(owner).unwrap();
    let capacity = region.arena_capacity(owner).unwrap();
    small(output, len as u64);
    output.push(u8::from(region.arena_id(owner).unwrap() == state.identity));
    output.push(u8::from(region.arena_is_empty(owner).unwrap()));
    output.push(u8::from(capacity >= len));
    for h in &state.live {
        item(output, region.arena_get(owner, h.key).unwrap(), h);
        output.push(u8::from((h.key.slot() as usize) < capacity));
    }
}

pub(super) fn observe(r: &mut Request<'_>) {
    let cfg = RegionConfig::bounded(r.size());
    let mut region = Region::new(cfg).unwrap();
    let mut states: [State; OWNERS] = std::array::from_fn(|_| State::new(&mut region));
    let mut other = Region::new(cfg).unwrap();
    let mut unrelated = other.arena_new().unwrap();
    let external = other
        .arena_insert(
            &mut unrelated,
            Item {
                id: u64::MAX,
                value: -1,
                marker: Box::new([0; WORD]),
            },
        )
        .unwrap();
    let packet = std::fs::read("packet").unwrap();
    let (words, trailing) = packet.as_chunks::<WORD>();
    let (commands, incomplete) = words.as_chunks::<FIELDS>();
    if !trailing.is_empty() || !incomplete.is_empty() {
        panic!("partial arena command");
    }
    let mut output = vec![u8::from(states[0].identity != states[1].identity)];
    for raw in commands {
        let [op, arena, x, y, z] = raw.map(u64::from_le_bytes);
        let index = arena as usize;
        let foreign = states[1 - index].live.first().map_or(external, |h| h.key);
        let state = &mut states[index];
        let owner = &mut state.owner;
        let id = state.identity;
        match op {
            INSERT => {
                let p = Item {
                    id: x,
                    value: y as i64,
                    marker: Box::new(x.to_le_bytes()),
                };
                let address = p.marker.as_ptr().addr();
                let key = region.arena_insert(owner, p).unwrap();
                output.extend([
                    u8::from(key.arena() == id),
                    u8::from(key.generation() > state.last),
                    u8::from(key.generation() == u64::MAX),
                    u8::from(state.issued.insert(key)),
                ]);
                state.last = key.generation();
                state.live.push(Handle {
                    key,
                    id: x,
                    address,
                });
            }
            REMOVE => {
                let h = state.live.swap_remove(x as usize);
                let p = region.arena_remove(owner, h.key).unwrap();
                item(&mut output, &p, &h);
                state.retired.push(h.key);
                output.push(status(region.arena_get(owner, h.key).err(), id, h.key));
                output.push(status(region.arena_remove(owner, h.key).err(), id, h.key));
            }
            UPDATE => {
                region
                    .arena_get_mut(owner, state.live[x as usize].key)
                    .unwrap()
                    .value += y as i64
            }
            PAIR => {
                let (a, b) = region
                    .arena_get_disjoint_mut(
                        owner,
                        state.live[x as usize].key,
                        state.live[y as usize].key,
                    )
                    .unwrap();
                small(&mut output, a.id);
                small(&mut output, b.id);
                a.value += z as i64;
                b.value -= z as i64;
            }
            RESERVE => {
                let before = region.stats();
                let old = region.arena_capacity(owner).unwrap();
                let needed = state.live.len() + x as usize;
                region.arena_reserve(owner, x as usize).unwrap();
                output.push(u8::from(region.arena_capacity(owner).unwrap() >= needed));
                output.push(u8::from(needed <= old && before != region.stats()));
            }
            RETIRED => {
                let key = state.retired[x as usize];
                let before = region.stats();
                output.push(status(region.arena_get_mut(owner, key).err(), id, key));
                output.push(status(
                    region.arena_get_disjoint_mut(owner, key, key).err(),
                    id,
                    key,
                ));
                output.push(u8::from(before == region.stats()));
            }
            FOREIGN => {
                let before = region.stats();
                output.push(status(region.arena_get(owner, foreign).err(), id, foreign));
                output.push(status(
                    region.arena_get_disjoint_mut(owner, foreign, foreign).err(),
                    id,
                    foreign,
                ));
                output.push(status(
                    region.arena_remove(owner, foreign).err(),
                    id,
                    foreign,
                ));
                output.push(u8::from(before == region.stats()));
            }
            AUDIT => audit(&region, state, &mut output),
            DRAIN => {
                for &key in &state.retired {
                    output.push(status(region.arena_get(owner, key).err(), id, key));
                }
                for h in state.live.drain(..) {
                    let p = region.arena_remove(owner, h.key).unwrap();
                    item(&mut output, &p, &h);
                }
                small(&mut output, region.arena_len(owner).unwrap() as u64);
            }
            _ => panic!("unknown arena event"),
        }
    }
    for state in states {
        region.arena_release(state.owner).unwrap();
    }
    other.arena_release(unrelated).unwrap();
    io::stdout().lock().write_all(&output).unwrap();
}
