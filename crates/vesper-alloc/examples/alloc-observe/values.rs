//! Host-only lifetimes for opaque payloads, moves and unwinding.
use crate::{Request, backing::Counting, regions::config};
use std::{
    cell::{Cell, RefCell},
    panic::{AssertUnwindSafe, catch_unwind, set_hook, take_hook},
    rc::Rc,
};
use vesper_alloc::{Region, RegionBox, RegionConfig, RewindError, Watermark};

pub(super) type Log = Rc<RefCell<Vec<u32>>>;
#[derive(Debug)]
pub(super) struct Tracked {
    pub id: u32,
    pub log: Log,
}

impl Drop for Tracked {
    fn drop(&mut self) {
        self.log.borrow_mut().push(self.id);
    }
}

pub(super) fn tracked(id: usize, log: &Log) -> Tracked {
    Tracked {
        id: id as u32,
        log: log.clone(),
    }
}

struct Bomb(Rc<Cell<u32>>);
impl Drop for Bomb {
    fn drop(&mut self) {
        self.0.set(self.0.get() + 1);
        panic!("finalizer failed");
    }
}

struct EmptyBomb;
impl Drop for EmptyBomb {
    fn drop(&mut self) {
        panic!("finalizer failed");
    }
}

// Panic messages and source locations vary between toolchains. Return
// whether the requested operation unwound, then restore the ordinary hook.
pub(super) fn panicked<T>(call: impl FnOnce() -> T) -> bool {
    let hook = take_hook();
    set_hook(Box::new(|_| {}));
    let result = catch_unwind(AssertUnwindSafe(call));
    set_hook(hook);
    result.is_err()
}

fn scopes(cfg: RegionConfig, request: &mut Request<'_>) {
    let backing = Counting::default();
    let ledger = backing.0.clone();
    let log = Log::default();
    while let Some(operation) = request.0.next() {
        match operation {
            "decode" => {
                let out = Region::scoped_in(cfg, backing.clone(), |r| -> Result<u32, &str> {
                    let a = r
                        .alloc_value(tracked(request.size(), &log))
                        .map_err(|_| "alloc")?;
                    let n = r.get(&a).map_err(|_| "get")?.id;
                    r.alloc_bytes(500, 64).map_err(|_| "bytes")?;
                    Err::<u32, _>("decode failed").map(|v| v + n)
                });
                println!("{out:?}");
            }
            "linear" => {
                let out = Region::scoped_in(cfg, backing.clone(), |r| {
                    let _ = r.alloc_linear(tracked(request.size(), &log)).unwrap();
                    7
                });
                println!("{out:?}");
            }
            "invalid" => println!("{:?}", Region::scoped_in(cfg, backing.clone(), |_| 0u8)),
            "success" => {
                let out =
                    Region::scoped(cfg, |r| r.alloc_bytes(request.size(), 1).map(|h| r.len(&h)));
                println!("{out:?}");
            }
            "panic" => {
                let result = panicked(|| {
                    Region::scoped_in(cfg, backing.clone(), |r| -> u8 {
                        r.alloc_value(tracked(request.size(), &log)).unwrap();
                        let _ = r.checkpoint().unwrap();
                        r.alloc_value(tracked(request.size(), &log)).unwrap();
                        r.alloc_bytes(300, 1).unwrap();
                        panic!("body failed");
                    })
                });
                println!("{result}");
            }
            _ => panic!("unknown scope operation"),
        }
        println!("{:?} {}", log.borrow(), ledger.live_bytes.get());
    }
}

fn foreign(cfg: RegionConfig, len: usize) {
    let mut a = Region::new(cfg).unwrap();
    let mut b = Region::new(cfg).unwrap();
    let handle = a.alloc_bytes(len, 1).unwrap();
    b.alloc_bytes(len, 1).unwrap();
    println!("{:?}", b.bytes(&handle).err());
    println!("{:?}", b.release_bytes(handle).err());
    let owner = a.alloc_value(1u8).unwrap();
    println!("{:?}", b.get(&owner).err());
    println!("{:?}", b.take(owner).err());
    match b.rewind(a.checkpoint().unwrap()) {
        Err(RewindError::Handle(error)) => println!("{:?}", Some(error)),
        other => println!("{other:?}"),
    }
    println!("{:?}", b.commit(a.checkpoint().unwrap()).err());
}

fn stale(cfg: RegionConfig, before: u64, after: u64) {
    let mut r = Region::new(cfg).unwrap();
    let mark = r.checkpoint().unwrap();
    let old = r.alloc_value(before).unwrap();
    let addr = std::ptr::from_ref(r.get(&old).unwrap());
    r.rewind(mark).unwrap();
    let new = r.alloc_value(after).unwrap();
    println!("{}", std::ptr::eq(addr, r.get(&new).unwrap()));
    println!(
        "{:?} {:?} {:?} {:?}",
        r.get(&old).copied(),
        r.get_mut(&old).copied(),
        r.take(old),
        r.get(&new)
    );
}

pub(super) fn observe(request: &mut Request<'_>) {
    let cfg = config(request);
    match request.word() {
        "scope" => return scopes(cfg, request),
        "foreign" => return foreign(cfg, request.size()),
        "stale" => return stale(cfg, request.size() as u64, request.size() as u64),
        "track" => {}
        _ => panic!("unknown value observation"),
    }
    let backing = Counting::default();
    let ledger = backing.0.clone();
    let mut r = Region::with_backing(cfg, backing).unwrap();
    let log = Log::default();
    let bombs = Rc::new(Cell::new(0));
    let mut handles: Vec<Option<RegionBox<Tracked>>> = Vec::new();
    let mut marks: Vec<Option<Watermark>> = Vec::new();
    let mut taken = None;
    let mut frozen = None;
    while let Some(op) = request.0.next() {
        match op {
            "alloc" => handles.push(Some(r.alloc_value(tracked(request.size(), &log)).unwrap())),
            "linear" => handles.push(Some(r.alloc_linear(tracked(request.size(), &log)).unwrap())),
            "refuse" => {
                const PAD: usize = 128;
                ledger.fail_after.set(Some(ledger.allocations.get()));
                let err = r
                    .alloc_value(([0u8; PAD], tracked(request.size(), &log)))
                    .unwrap_err();
                println!("{:?} {:?} {}", err.error, log.borrow(), err.value.1.id);
                drop(err.value);
                ledger.fail_after.set(None);
            }
            "bytes" => {
                let h = r.alloc_bytes(request.size(), 1).unwrap();
                println!("{:?}", r.len(&h));
            }
            "freeze" => {
                let mut v = r.vec_with_capacity::<Tracked>(1).unwrap();
                r.vec_push(&mut v, tracked(request.size(), &log)).unwrap();
                r.alloc_bytes(8, 1).unwrap();
                r.vec_push(&mut v, tracked(request.size(), &log)).unwrap();
                frozen = Some(r.vec_freeze(v).unwrap());
            }
            "reuse" => {
                let b = r.alloc_bytes_copy(request.word().as_bytes(), 1).unwrap();
                let owner = r.alloc_value(tracked(request.size(), &log)).unwrap();
                let linear = r.alloc_linear_bytes(8, 8).unwrap();
                println!(
                    "{:?} {} {} {}",
                    r.slice_len(frozen.as_ref().unwrap()),
                    std::str::from_utf8(r.bytes(&b).unwrap()).unwrap(),
                    r.get(&owner).unwrap().id,
                    r.stats().live_linear
                );
                r.release_bytes(linear).unwrap();
            }
            "mark" => marks.push(Some(r.checkpoint().unwrap())),
            "rewind" => {
                let i = request.size();
                match r.rewind(marks[i].take().unwrap()) {
                    Ok(()) => {}
                    Err(RewindError::LinearObligationsLive { mark, count }) => {
                        marks[i] = Some(mark);
                        println!("linear {count}");
                    }
                    Err(error) => println!("{error:?}"),
                }
            }
            "panic-rewind" => {
                let mark = marks[request.size()].take().unwrap();
                let unwind = panicked(|| r.rewind(mark));
                println!("{unwind} {}", bombs.get());
            }
            "bomb" => {
                r.alloc_value(Bomb(bombs.clone())).unwrap();
            }
            "empty-bomb" => {
                r.alloc_value(EmptyBomb).unwrap();
            }
            "reset" => println!("{:?}", r.reset()),
            "get" => println!(
                "{:?}",
                r.get(handles[request.size()].as_ref().unwrap())
                    .map(|v| v.id)
            ),
            "take" => {
                let value = r.take(handles[request.size()].take().unwrap()).unwrap();
                println!("{}", value.id);
                taken = Some(value);
            }
            "discard" => drop(taken.take().unwrap()),
            "drops" => println!("{:?}", log.borrow()),
            "stats" => println!(
                "{} {}",
                r.stats().tracked_allocations,
                r.stats().live_linear
            ),
            "close" => {
                println!("{:?}", r.close().map(|stats| stats.live_linear));
                break;
            }
            "drop" => {
                drop(r);
                break;
            }
            "panic-drop" => {
                let unwind = panicked(|| drop(r));
                println!("{unwind} {}", bombs.get());
                break;
            }
            _ => panic!("unknown tracking operation"),
        }
    }
    println!("{:?} {}", log.borrow(), ledger.live_bytes.get());
}
