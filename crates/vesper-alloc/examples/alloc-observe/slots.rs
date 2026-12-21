//! Exercise opaque generational keys and observe affine ownership across
//! arena relocation, recovery, checkpoints and owner destruction.
use super::{Request, backing::Counting, regions::config};
use std::{
    cell::{Cell, RefCell},
    collections::{HashSet, VecDeque},
    hash::{DefaultHasher, Hash, Hasher},
    mem::ManuallyDrop,
    rc::Rc,
};
use vesper_alloc::{ArenaError, ArenaKey, HARD_MAX_ARENA_ENTRY_BYTES, Region, RegionSlotArena};

type Log = Rc<RefCell<Vec<u64>>>;
type Heap = Region<Counting>;
type Key = ArenaKey<Payload>;
type Owner = RegionSlotArena<Payload>;

// No Clone, Copy, Debug, Eq or Hash. Keys and error wrappers must work
// without imposing their own trait bounds on this payload.
struct Payload {
    id: u64,
    value: u64,
    bytes: Box<[u8]>,
    drops: Log,
}
impl Payload {
    fn new(id: u64, value: u64, drops: &Log) -> Self {
        const PAYLOAD_BYTES: usize = 17;
        Self {
            id,
            value,
            bytes: vec![id as u8; PAYLOAD_BYTES].into_boxed_slice(),
            drops: drops.clone(),
        }
    }
    fn address(&self) -> usize {
        self.bytes.as_ptr().addr()
    }
}
impl Drop for Payload {
    fn drop(&mut self) {
        self.drops.borrow_mut().push(self.id);
    }
}

fn dropped(log: &Log) -> Vec<u64> {
    let mut ids = log.borrow().clone();
    ids.sort_unstable();
    ids
}

fn digest<T: Hash>(key: &T) -> u64 {
    let mut state = DefaultHasher::new();
    key.hash(&mut state);
    state.finish()
}

fn copied<T: Clone>(key: &T) -> T {
    key.clone()
}

fn invalid(region: &mut Heap, owner: &mut Owner, key: Key, id: u64) {
    let before = region.stats();
    let mut errors = vec![
        region.arena_id(owner).err(),
        region.arena_len(owner).err(),
        region.arena_is_empty(owner).err(),
        region.arena_capacity(owner).err(),
        region.arena_reserve(owner, 0).err(),
        region.arena_get(owner, key).err(),
        region.arena_get_mut(owner, key).err(),
        region.arena_get_disjoint_mut(owner, key, key).err(),
        region.arena_remove(owner, key).err(),
    ];
    let log = Log::default();
    let input = Payload::new(id, id, &log);
    let original = input.address();
    let failed = region.arena_insert(owner, input).unwrap_err();
    errors.push(Some(failed.error));
    println!(
        "{:?} {} {}",
        errors[0],
        errors.len(),
        errors.iter().filter(|e| **e != errors[0]).count()
    );
    println!("{} {:?}", original == failed.value.address(), dropped(&log));
    drop(failed.value);
    println!("{:?} {}", dropped(&log), region.stats() == before);
}

#[repr(align(128))]
struct Aligned(u8);

fn layout(region: &mut Heap, r: &mut Request<'_>) {
    const LARGE: usize = 16 * 1024 * 1024 + 1;
    type Oversized = [u8; HARD_MAX_ARENA_ENTRY_BYTES + 1];
    let before = region.stats();
    let error = match r.word() {
        "limit" => {
            println!("{HARD_MAX_ARENA_ENTRY_BYTES}");
            region.arena_new::<Oversized>().err()
        }
        "large" => region.arena_new::<[u8; LARGE]>().err(),
        "words" => region.arena_with_capacity::<u64>(r.size()).err(),
        "aligned" => region.arena_new::<Aligned>().err(),
        "byte" => region.arena_new::<u8>().err(),
        "payload" => region.arena_new::<Payload>().err(),
        _ => panic!("unknown arena layout"),
    };
    println!("{error:?} {}", region.stats() == before);
}

thread_local! { static DROPS: Cell<usize> = const { Cell::new(0) }; }
struct Unit;
impl Drop for Unit {
    fn drop(&mut self) {
        DROPS.with(|n| n.set(n.get() + 1));
    }
}

fn zst(region: &mut Heap, n: usize) -> Unit {
    let mut owner = region.arena_new::<Unit>().unwrap();
    let a = region.arena_insert(&mut owner, Unit).unwrap();
    let b = region.arena_insert(&mut owner, Unit).unwrap();
    println!(
        "{} {} {:?}",
        region.stats().used_bytes > 0,
        a == b,
        region.arena_get_disjoint_mut(&owner, a, b).err()
    );
    for _ in 2..n {
        region.arena_insert(&mut owner, Unit).unwrap();
    }
    let removed = region.arena_remove(&mut owner, a).unwrap();
    println!(
        "{} {}",
        region.arena_len(&owner).unwrap(),
        DROPS.with(Cell::get)
    );
    region.reset().unwrap();
    println!("{}", DROPS.with(Cell::get));
    removed
}

fn retire(region: &mut Heap, count: u64) {
    let mut arena = region.arena_with_capacity(1).unwrap();
    let mut retired = Vec::new();
    let mut issued = HashSet::new();
    let mut previous = 0;
    let mut delta = 0;
    let mut empty = 0;
    let mut same = 0;
    let mut generations = 0;
    let mut stale = 0;
    let mut slots = 0;
    for id in 0..count {
        let key = region.arena_insert(&mut arena, id).unwrap();
        slots += key.slot();
        generations += u64::from(key.generation() > previous);
        issued.insert(key);
        previous = key.generation();
        for old in &retired {
            stale += u64::from(region.arena_get(&arena, *old).err() == Some(ArenaError::StaleKey));
        }
        let before = region.stats();
        let removed = region.arena_remove(&mut arena, key).unwrap();
        delta += removed.abs_diff(id);
        empty += u64::from(region.arena_is_empty(&arena).unwrap());
        same += u64::from(region.stats() == before);
        retired.push(key);
    }
    for old in retired {
        stale += u64::from(region.arena_get(&arena, old).err() == Some(ArenaError::StaleKey));
    }
    println!(
        "{slots} {generations} {} {stale} {delta} {empty} {same}",
        issued.len()
    );
}

fn vacancies(region: &mut Heap, r: &mut Request<'_>) {
    let mut owner = region.arena_with_capacity(r.size()).unwrap();
    let cap = region.arena_capacity(&owner).unwrap();
    let stride = r.size();
    let keys = (0..cap)
        .map(|v| region.arena_insert(&mut owner, v).unwrap())
        .collect::<Vec<_>>();
    let mut vacant = HashSet::new();
    for key in keys.iter().step_by(stride) {
        region.arena_remove(&mut owner, *key).unwrap();
        vacant.insert(key.slot());
    }
    let before = region.stats();
    region.arena_reserve(&mut owner, vacant.len()).unwrap();
    println!(
        "{} {} {}",
        cap,
        region.arena_capacity(&owner).unwrap(),
        region.stats() == before
    );
    let mut generation = keys.last().unwrap().generation();
    let mut stale = 0;
    for id in 0..vacant.len() {
        let key = region.arena_insert(&mut owner, id).unwrap();
        vacant.remove(&key.slot());
        println!("{}", key.generation() - generation);
        generation = key.generation();
        for old in keys.iter().step_by(stride) {
            stale +=
                usize::from(region.arena_get(&owner, *old).err() == Some(ArenaError::StaleKey));
        }
    }
    println!(
        "{} {} {} {stale}",
        vacant.len(),
        region.stats() == before,
        region.arena_len(&owner).unwrap()
    );
    region.arena_reserve(&mut owner, r.size()).unwrap();
    let key = region.arena_insert(&mut owner, r.size()).unwrap();
    let live = keys
        .iter()
        .skip(1)
        .step_by(stride)
        .map(|k| *region.arena_get(&owner, *k).unwrap())
        .collect::<Vec<_>>();
    println!("{} {live:?}", key.generation() - generation);
}

struct Vertex {
    value: usize,
    edges: Vec<ArenaKey<Vertex>>,
}

fn walk(region: &Heap, owner: &RegionSlotArena<Vertex>, root: ArenaKey<Vertex>) {
    let mut queue = VecDeque::from([root]);
    let mut seen = HashSet::new();
    let mut sum = 0;
    let mut stale = 0;
    while let Some(key) = queue.pop_front() {
        match region.arena_get(owner, key) {
            Ok(v) => {
                if seen.insert(key) {
                    sum += v.value;
                    queue.extend(v.edges.iter().copied());
                }
            }
            Err(ArenaError::StaleKey) => stale += 1,
            Err(e) => panic!("cannot read vertex: {e}"),
        }
    }
    println!("{sum} {} {stale}", seen.len());
}

fn graph(region: &mut Heap, r: &mut Request<'_>) {
    const NODES: usize = 4;
    let mut owner = region.arena_with_capacity(NODES).unwrap();
    let [a, b, c, d] = std::array::from_fn(|_| {
        region
            .arena_insert(
                &mut owner,
                Vertex {
                    value: r.size(),
                    edges: Vec::new(),
                },
            )
            .unwrap()
    });
    for (node, edges) in [(a, vec![b, c]), (b, vec![c]), (c, vec![a, d]), (d, vec![b])] {
        region.arena_get_mut(&owner, node).unwrap().edges = edges;
    }
    walk(region, &owner, a);
    let delta = r.size();
    for node in [a, b, c, d] {
        region.arena_get_mut(&owner, node).unwrap().value += delta;
    }
    let (last, first) = region.arena_get_disjoint_mut(&owner, d, a).unwrap();
    std::mem::swap(&mut last.value, &mut first.value);
    walk(region, &owner, a);
    let removed = region.arena_remove(&mut owner, c).unwrap();
    println!("{}", removed.value);
    walk(region, &owner, a);
    let replacement = region
        .arena_insert(
            &mut owner,
            Vertex {
                value: r.size(),
                edges: vec![a, d],
            },
        )
        .unwrap();
    println!(
        "{} {}",
        replacement.slot() == c.slot(),
        replacement.generation() != c.generation()
    );
    walk(region, &owner, a);
    for node in [a, b] {
        for edge in &mut region.arena_get_mut(&owner, node).unwrap().edges {
            if *edge == c {
                *edge = replacement;
            }
        }
    }
    walk(region, &owner, a);
    region.arena_release(owner).unwrap();
    println!("{} {}", removed.value, removed.edges.len());
}

fn strings(region: &mut Heap, r: &mut Request<'_>) {
    let mut owner = region.arena_with_capacity(r.size()).unwrap();
    let [a, b, c] = std::array::from_fn(|_| {
        region
            .arena_insert(&mut owner, r.word().to_owned())
            .unwrap()
    });
    let before = region.arena_id(&owner).unwrap();
    let mut moved = owner;
    let (second, first) = region.arena_get_disjoint_mut(&moved, b, a).unwrap();
    second.push_str(r.word());
    first.push_str(r.word());
    let removed = region.arena_remove(&mut moved, b).unwrap();
    let snapshot = region.stats();
    region.arena_reserve(&mut moved, 1).unwrap();
    println!("{removed} {}", region.stats() == snapshot);
    let replacement = region
        .arena_insert(&mut moved, r.word().to_owned())
        .unwrap();
    println!(
        "{} {} {} {:?} {}",
        replacement.slot() == b.slot(),
        replacement.generation() > c.generation(),
        region.stats() == snapshot,
        region.arena_get(&moved, b).err(),
        region.arena_get(&moved, replacement).unwrap()
    );
    region.arena_reserve(&mut moved, r.size()).unwrap();
    println!(
        "{} {} {} {} {}",
        region.arena_capacity(&moved).unwrap(),
        region.arena_len(&moved).unwrap(),
        region.arena_get(&moved, a).unwrap(),
        region.arena_get(&moved, c).unwrap(),
        region.arena_id(&moved).unwrap() == before
    );
    *region.arena_get_mut(&moved, a).unwrap() = r.word().to_owned();
    println!("{}", region.arena_remove(&mut moved, a).unwrap());
}

fn run(region: &mut Heap, r: &mut Request<'_>, log: &Log, held: &mut Vec<Payload>) {
    let ledger = region.backing().0.clone();
    let mut mark = None;
    let mut owner: Owner = loop {
        match r.word() {
            "mark" => mark = Some(region.checkpoint().unwrap()),
            "layout" => layout(region, r),
            "attempts" => println!("{} {}", ledger.attempts.get(), ledger.allocations.get()),
            "block" => ledger.fail_after.set(Some(ledger.allocations.get())),
            "quit" => return,
            "aligned" => {
                let mut owner = region.arena_new::<Aligned>().unwrap();
                let key = region
                    .arena_insert(&mut owner, Aligned(r.size() as u8))
                    .unwrap();
                let value = region.arena_get(&owner, key).unwrap();
                println!(
                    "{} {}",
                    std::ptr::from_ref(value).addr() % align_of::<Aligned>(),
                    value.0
                );
            }
            "graph" => return graph(region, r),
            "strings" => return strings(region, r),
            "retire" => return retire(region, r.size() as u64),
            "vacancies" => return vacancies(region, r),
            "new" => break region.arena_new().unwrap(),
            "capacity" => break region.arena_with_capacity(r.size()).unwrap(),
            "orphan" => {
                let mut other = region.arena_new().unwrap();
                let id = r.size() as u64;
                region
                    .arena_insert(&mut other, Payload::new(id, id, log))
                    .unwrap();
                if r.word() == "keep" {
                    let _forgotten = ManuallyDrop::new(other);
                }
            }
            _ => panic!("unknown slot constructor"),
        }
    };
    let mut keys: Vec<Key> = Vec::new();
    let mut addresses = Vec::new();
    let mut original = 0;
    let mut pending = None;
    let identity = region.arena_id(&owner).unwrap();
    let mut snapshot = region.stats();
    let mut attempts = ledger.attempts.get();
    let mut pinned = 0;
    while let Some(op) = r.0.next() {
        match op {
            "put" | "retry" => {
                let input = if op == "retry" {
                    pending.take().unwrap()
                } else {
                    let p = Payload::new(r.size() as u64, r.size() as u64, log);
                    original = p.address();
                    p
                };
                match region.arena_insert(&mut owner, input) {
                    Ok(key) => {
                        keys.push(key);
                        addresses.push(original);
                        println!("{} {}", key.slot(), key.generation());
                    }
                    Err(f) => {
                        println!(
                            "{:?} {} {} {}",
                            f.error,
                            f.value.id,
                            f.value.value,
                            f.value.address() == original
                        );
                        pending = Some(f.value);
                    }
                }
            }
            "fill" => {
                let start = r.size() as u64;
                let count = if r.0.clone().next() == Some("capacity") {
                    r.word();
                    region.arena_capacity(&owner).unwrap()
                } else {
                    r.size()
                };
                for id in start..start + count as u64 {
                    let p = Payload::new(id, id, log);
                    addresses.push(p.address());
                    keys.push(region.arena_insert(&mut owner, p).unwrap());
                }
            }
            "read" => {
                let i = r.size();
                match region.arena_get(&owner, keys[i]) {
                    Ok(v) => println!(
                        "{} {} {} {}",
                        v.id,
                        v.value,
                        v.bytes[0],
                        v.address() == addresses[i]
                    ),
                    Err(e) => println!("{e:?}"),
                }
            }
            "write" => {
                let key = keys[r.size()];
                region.arena_get_mut(&owner, key).unwrap().bytes[0] = r.size() as u8;
            }
            "pin" => {
                pinned =
                    std::ptr::from_ref(region.arena_get(&owner, keys[r.size()]).unwrap()).addr()
            }
            "moved" => println!(
                "{}",
                std::ptr::from_ref(region.arena_get(&owner, keys[r.size()]).unwrap()).addr()
                    != pinned
            ),
            "pair" => {
                let first = keys[r.size()];
                let second = keys[r.size()];
                match region.arena_get_disjoint_mut(&owner, first, second) {
                    Ok((a, b)) => {
                        println!("{} {} {} {}", a.id, b.id, a.value, b.value);
                        a.value = r.size() as u64;
                        b.value = r.size() as u64;
                    }
                    Err(e) => println!("{e:?}"),
                }
            }
            "take" => {
                let i = r.size();
                let removed = region.arena_remove(&mut owner, keys[i]).unwrap();
                println!("{} {}", removed.id, removed.address() == addresses[i]);
                held.push(removed);
            }
            "identity" => {
                let mut set = HashSet::new();
                let mut copies = 0;
                for key in &keys {
                    let copy = copied(key);
                    set.insert(*key);
                    copies += usize::from(
                        *key == copy && set.contains(&copy) && copy.arena() == identity,
                    );
                }
                println!(
                    "{} {} {} {} {}",
                    format!("{owner:?}").contains("RegionSlotArena"),
                    identity.bits() > 0,
                    region.arena_id(&owner) == Ok(identity),
                    set.len(),
                    copies
                );
            }
            "traits" => {
                const BLOCK: usize = 32;
                let key = keys[r.size()];
                let copy = copied(&key);
                let hash = digest(&key);
                let before = std::ptr::from_ref(region.arena_get(&owner, key).unwrap()).addr();
                let value = r.size() as u8;
                let blocker = region.alloc_value([value; BLOCK]).unwrap();
                region.arena_reserve(&mut owner, r.size()).unwrap();
                let after = std::ptr::from_ref(region.arena_get(&owner, copy).unwrap()).addr();
                let mut set = HashSet::new();
                println!(
                    "{} {} {} {} {} {} {}",
                    before != after,
                    copy == key,
                    digest(&copy) == hash,
                    set.insert(key),
                    set.insert(copy),
                    *region.get(&blocker).unwrap() == [value; BLOCK],
                    owner.region() == region.id()
                );
            }
            "reserve" => println!("{:?}", region.arena_reserve(&mut owner, r.size())),
            "snapshot" => {
                snapshot = region.stats();
                attempts = ledger.attempts.get();
            }
            "same" => println!(
                "{} {}",
                snapshot == region.stats(),
                ledger.attempts.get() - attempts
            ),
            "size" => println!(
                "{} {} {}",
                region.arena_len(&owner).unwrap(),
                region.arena_capacity(&owner).unwrap(),
                region.arena_is_empty(&owner).unwrap()
            ),
            "bytes" => {
                region.alloc_bytes(r.size(), r.size()).unwrap();
            }
            "block" => ledger.fail_after.set(Some(ledger.allocations.get())),
            "allow" => ledger.fail_after.set(None),
            "mark" => mark = Some(region.checkpoint().unwrap()),
            "rewind" => region.rewind(mark.take().unwrap()).unwrap(),
            "reset" => {
                region.reset().unwrap();
                println!(
                    "{} {}",
                    region.stats().reserved_bytes,
                    region.stats().used_bytes
                );
            }
            "scratch" => {
                let mut scratch = region.arena_new().unwrap();
                let id = r.size() as u64;
                region
                    .arena_insert(&mut scratch, Payload::new(id, id, log))
                    .unwrap();
            }
            "invalid" => invalid(region, &mut owner, keys[r.size()], r.size() as u64),
            "newer" => {
                let mut fresh = region.arena_with_capacity(1).unwrap();
                let value = r.size() as u64;
                let fresh_key = region
                    .arena_insert(&mut fresh, Payload::new(value, value, log))
                    .unwrap();
                let key = keys[r.size()];
                println!(
                    "{} {} {:?} {:?} {:?}",
                    fresh_key.slot() == key.slot(),
                    fresh_key.arena() != identity,
                    region.arena_get(&fresh, key).err(),
                    region
                        .arena_get_disjoint_mut(&owner, fresh_key, fresh_key)
                        .err(),
                    region.arena_get_disjoint_mut(&owner, key, fresh_key).err()
                );
                region.arena_release(fresh).unwrap();
            }
            "foreign" => {
                let mut other =
                    Region::with_backing(*region.config(), Counting::default()).unwrap();
                let key = keys[r.size()];
                invalid(&mut other, &mut owner, key, r.size() as u64);
                let mut second = other.arena_new().unwrap();
                let other_key = other
                    .arena_insert(&mut second, Payload::new(0, 0, &Log::default()))
                    .unwrap();
                println!(
                    "{:?} {:?}",
                    other.arena_get(&owner, other_key).err(),
                    other.arena_get(&second, key).err()
                );
                let before = other.stats();
                let failure = other.arena_release(owner).unwrap_err();
                owner = failure.owner;
                println!(
                    "{:?} {} {}",
                    failure.error,
                    before == other.stats(),
                    owner.region() == region.id()
                );
            }
            "foreign-put" => {
                let mut other =
                    Region::with_backing(*region.config(), Counting::default()).unwrap();
                let input = Payload::new(r.size() as u64, r.size() as u64, log);
                original = input.address();
                let before = other.stats();
                let f = other.arena_insert(&mut owner, input).unwrap_err();
                println!(
                    "{:?} {} {} {} {}",
                    f.error,
                    f.value.id,
                    f.value.value,
                    f.value.address() == original,
                    before == other.stats()
                );
                pending = Some(f.value);
            }
            "drops" => println!("{:?}", dropped(log)),
            "forget" => {
                let _forgotten = ManuallyDrop::new(owner);
                return;
            }
            "release" => {
                let before = region.stats();
                if let Err(f) = region.arena_release(owner) {
                    println!(
                        "{:?} {} {}",
                        f.error,
                        region.stats() == before,
                        f.owner.region() == region.id()
                    );
                }
                println!("{:?}", dropped(log));
                return;
            }
            _ => panic!("unknown slot operation"),
        }
    }
}

pub(super) fn observe(r: &mut Request<'_>) {
    let backing = Counting::default();
    let ledger = backing.0.clone();
    let mut region = Region::with_backing(config(r), backing).unwrap();
    if r.0.clone().next() == Some("zst") {
        r.word();
        let removed = zst(&mut region, r.size());
        drop(region);
        println!("{}", DROPS.with(Cell::get));
        drop(removed);
        println!("{}", DROPS.with(Cell::get));
        return;
    }
    let log = Log::default();
    let mut held = Vec::new();
    run(&mut region, r, &log, &mut held);
    drop(region);
    let ids = held.iter().map(|p| p.id).collect::<Vec<_>>();
    println!(
        "{} {} {:?} {ids:?}",
        ledger.live.borrow().len(),
        ledger.allocations.get() == ledger.releases.get(),
        dropped(&log)
    );
    drop(held);
    println!("{:?}", dropped(&log));
}
