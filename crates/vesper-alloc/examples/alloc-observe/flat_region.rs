//! Observe actual region token identities, drop timing, address reuse and
//! callback ordering for the Vesper flat table tests.
use super::{
    Request,
    backing::{Counting, Ledger},
    regions::config,
    values::panicked,
};
use std::{
    cell::{Cell, RefCell},
    hash::{Hash, Hasher},
    mem::ManuallyDrop,
    rc::Rc,
};
use vesper_alloc::{
    AllocError, FlatConfig, FlatError, HandleError, Region, RegionError, RegionFlatTable,
};
type Heap = Region<Counting>;
const VALUE_BYTES: usize = 32;

// Group sizes depend on the native payload layout. Expose the allocator
// refusal and configured limit independently of that layout.
fn refusal(e: FlatError) -> String {
    match e {
        FlatError::Region(RegionError::Alloc(AllocError::OutOfMemory { .. })) => {
            "OutOfMemory".into()
        }
        FlatError::Region(RegionError::Alloc(AllocError::CapacityExceeded { limit, .. })) => {
            format!("CapacityExceeded({limit})")
        }
        other => format!("{other:?}"),
    }
}

fn failed<T, E>(result: Result<T, E>) -> E {
    match result {
        Err(error) => error,
        Ok(_) => panic!("unexpected success"),
    }
}
type Log = Rc<RefCell<Vec<u64>>>;
struct Token {
    id: u64,
    log: Log,
}
impl Drop for Token {
    fn drop(&mut self) {
        self.log.borrow_mut().push(self.id);
    }
}
fn token(id: u64, log: &Log) -> Token {
    Token {
        id,
        log: log.clone(),
    }
}
fn sorted(log: &Log) -> Vec<u64> {
    let mut values = log.borrow().clone();
    values.sort_unstable();
    values
}

struct Key {
    number: u64,
    owned: Option<Token>,
}
impl PartialEq for Key {
    fn eq(&self, other: &Self) -> bool {
        self.number == other.number
    }
}
impl Eq for Key {}
impl Hash for Key {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.number.hash(state)
    }
}

fn cfg(r: &mut Request<'_>) -> FlatConfig {
    FlatConfig {
        max_groups: r.size(),
    }
}
fn addr<K: Hash + Eq, V>(h: &Heap, t: &RegionFlatTable<K, V>) -> usize {
    h.flat_control_group(t, 0).unwrap().unwrap().as_ptr().addr()
}
fn pairs(r: &mut Request<'_>, h: &mut Heap, log: &Log) {
    let mut t = h.flat_new::<Key, Token>(cfg(r)).unwrap();
    let number = r.size() as u64;
    for _ in 0..2 {
        let key = Key {
            number,
            owned: Some(token(r.size() as u64, log)),
        };
        let replaced = h
            .flat_insert(&mut t, key, token(r.size() as u64, log))
            .unwrap();
        if let Some((k, v)) = &replaced {
            println!(
                "{} {} {:?} {}",
                k.owned.as_ref().unwrap().id,
                v.id,
                sorted(log),
                h.flat_len(&t).unwrap()
            );
        } else {
            println!("none");
        }
        drop(replaced);
        println!("{:?}", sorted(log));
    }
    let removed = h
        .flat_remove(
            &t,
            &Key {
                number,
                owned: None,
            },
        )
        .unwrap()
        .unwrap();
    println!(
        "{} {} {} {:?}",
        removed.0.owned.as_ref().unwrap().id,
        removed.1.id,
        h.flat_len(&t).unwrap(),
        sorted(log)
    );
    h.flat_release(t).unwrap();
    println!("{:?}", sorted(log));
    drop(removed);
    println!("{:?}", sorted(log));
}
fn full(r: &mut Request<'_>, h: &mut Heap, log: &Log, ledger: &Ledger) {
    let mut t = h.flat_new::<u64, Token>(cfg(r)).unwrap();
    let count = r.size() as u64;
    let mut replaced = 0;
    for id in 0..count {
        replaced += usize::from(h.flat_insert(&mut t, id, token(id, log)).unwrap().is_some());
    }
    let mode = r.word();
    let mark = match mode {
        "refuse" => {
            ledger.fail_after.set(Some(ledger.allocations.get()));
            None
        }
        "protect" => Some(h.checkpoint().unwrap()),
        _ => panic!("unknown growth failure"),
    };
    let before = h.stats();
    let address = addr(h, &t);
    let original = t.region();
    let e = failed(h.flat_insert(&mut t, r.size() as u64, token(r.size() as u64, log)));
    println!(
        "{replaced} {} {} {} {}",
        refusal(e.error),
        e.value.0,
        e.value.1.id,
        Rc::ptr_eq(&e.value.1.log, log)
    );
    println!(
        "{} {} {} {} {:?}",
        h.stats() == before,
        t.region() == original,
        addr(h, &t) == address,
        h.flat_len(&t).unwrap(),
        sorted(log)
    );
    let stored = (0..count)
        .map(|id| h.flat_get(&t, &id).unwrap().unwrap().id)
        .collect::<Vec<_>>();
    println!("{stored:?}");
    if let Some(m) = mark {
        let key = r.size() as u64;
        let previous = h
            .flat_insert(&mut t, key, token(r.size() as u64, log))
            .unwrap()
            .unwrap();
        println!("{} {:?}", previous.1.id, sorted(log));
        drop(previous);
        drop(e.value);
        h.rewind(m).unwrap();
        println!("{}", h.flat_get(&t, &key).unwrap().unwrap().id);
    } else {
        let res = failed(h.flat_reserve(&mut t, r.size()));
        println!("{} {}", refusal(res), h.stats() == before);
        ledger.fail_after.set(None);
        let (k, v) = e.value;
        println!(
            "{} {} {} {} {:?}",
            h.flat_insert(&mut t, k, v).unwrap().is_none(),
            h.flat_group_count(&t).unwrap(),
            h.flat_capacity(&t).unwrap(),
            h.flat_len(&t).unwrap(),
            sorted(log)
        );
    }
}
fn finite(r: &mut Request<'_>, h: &mut Heap, ledger: &Ledger) {
    ledger.fail_after.set(Some(0));
    let before = h.stats();
    let e = failed(h.flat_new::<u64, [u8; VALUE_BYTES]>(FlatConfig::default()));
    println!("{} {}", refusal(e), h.stats() == before);
    ledger.fail_after.set(None);
    let mut t = h.flat_new::<u64, [u8; VALUE_BYTES]>(cfg(r)).unwrap();
    let count = r.size() as u64;
    for id in 0..count {
        h.flat_insert(&mut t, id, [id as u8; VALUE_BYTES]).unwrap();
    }
    let before = h.stats();
    let attempts = ledger.attempts.get();
    let e = failed(h.flat_reserve(&mut t, r.size()));
    println!(
        "{} {} {} {}",
        refusal(e),
        h.stats() == before,
        ledger.attempts.get() - attempts,
        h.flat_len(&t).unwrap()
    );
    for id in 0..count {
        let v = h.flat_get(&t, &id).unwrap().unwrap();
        println!(
            "{} {}",
            v[0],
            v.windows(2).filter(|pair| pair[0] != pair[1]).count()
        );
    }
}
fn watermark(r: &mut Request<'_>, h: &mut Heap) {
    let mut t = h.flat_with_capacity::<u64, u64>(r.size(), cfg(r)).unwrap();
    let count = r.size() as u64;
    for id in 0..count {
        h.flat_insert(&mut t, id, id).unwrap();
    }
    let mark = h.checkpoint().unwrap();
    let scratch = h.alloc_bytes(r.size(), r.size()).unwrap();
    let key = r.size() as u64;
    *h.flat_get_mut(&t, &key).unwrap().unwrap() = r.size() as u64;
    let previous = h
        .flat_insert(&mut t, r.size() as u64, r.size() as u64)
        .unwrap();
    let removed = h.flat_remove(&t, &(r.size() as u64)).unwrap();
    let end = r.size() as u64;
    for id in count..end {
        h.flat_insert(&mut t, id, id).unwrap();
    }
    println!("{previous:?} {removed:?} {}", h.flat_len(&t).unwrap());
    let before = h.stats();
    let failure = failed(h.flat_insert(&mut t, r.size() as u64, r.size() as u64));
    println!("{:?} {:?}", failure.value, failure.error);
    for _ in 0..2 {
        let result = h.flat_reserve(&mut t, r.size());
        println!("{result:?} {}", h.stats() == before);
    }
    let prior = h
        .flat_insert(&mut t, r.size() as u64, r.size() as u64)
        .unwrap();
    h.rewind(mark).unwrap();
    println!(
        "{prior:?} {:?} {}",
        h.bytes(&scratch).err(),
        h.flat_len(&t).unwrap()
    );
    let values = (0..end)
        .map(|id| h.flat_get(&t, &id).unwrap().copied())
        .collect::<Vec<_>>();
    println!("{values:?}");
    h.flat_insert(&mut t, failure.value.0, failure.value.1)
        .unwrap();
    println!("{}", h.flat_group_count(&t).unwrap());
}
fn relocation(r: &mut Request<'_>, h: &mut Heap) {
    let mark = h.checkpoint().unwrap();
    let mut old = h.flat_new::<u64, u64>(FlatConfig::default()).unwrap();
    let address = addr(h, &old);
    h.rewind(mark).unwrap();
    let fresh = h.flat_new::<u64, u64>(FlatConfig::default()).unwrap();
    println!(
        "{} {:?} {:?}",
        addr(h, &fresh) == address,
        h.flat_len(&old),
        h.flat_reserve(&mut old, 0)
    );
    let mark = h.checkpoint().unwrap();
    let mut moved = h.flat_new::<u64, u64>(FlatConfig::default()).unwrap();
    for id in 0..r.size() as u64 {
        h.flat_insert(&mut moved, id, id).unwrap();
    }
    println!("{}", h.flat_group_count(&moved).unwrap());
    h.rewind(mark).unwrap();
    println!("{:?} {:?}", h.flat_len(&moved), h.flat_len(&fresh));
}

#[derive(Clone)]
struct TrapKey {
    number: u64,
    callbacks: Rc<Cell<usize>>,
}
impl TrapKey {
    fn called(&self, operation: &str) -> ! {
        self.callbacks.set(self.callbacks.get() + 1);
        panic!("invalid owner invoked {operation}")
    }
}
impl Hash for TrapKey {
    fn hash<H: Hasher>(&self, _: &mut H) {
        self.called("Hash");
    }
}
impl PartialEq for TrapKey {
    fn eq(&self, _: &Self) -> bool {
        self.called("Eq")
    }
}
impl Eq for TrapKey {}

fn invalid(h: &mut Heap, t: &mut RegionFlatTable<TrapKey, usize>, q: &TrapKey, value: usize) {
    let before = h.stats();
    let id = h.id();
    let owner = t.region();
    let show = |e: HandleError| {
        if let HandleError::CrossRegion { expected, found } = e {
            println!("Cross({},{})", expected == id, found == owner);
        } else {
            println!("{e:?}");
        }
    };
    show(failed(h.flat_len(t)));
    show(failed(h.flat_is_empty(t)));
    show(failed(h.flat_capacity(t)));
    show(failed(h.flat_group_count(t)));
    show(failed(h.flat_get(t, q)));
    show(failed(h.flat_get_mut(t, q)));
    show(failed(h.flat_get_disjoint_mut(t, [q, q])));
    show(failed(h.flat_remove(t, q)));
    show(failed(h.flat_clear(t)));
    show(failed(h.flat_iter(t)));
    show(failed(h.flat_control_group(t, usize::MAX)));
    let reserve = failed(h.flat_reserve(t, 0));
    let failed = failed(h.flat_insert(t, q.clone(), value));
    for e in [reserve, failed.error] {
        if let FlatError::Region(RegionError::Handle(error)) = e {
            show(error);
        } else {
            println!("{e:?}");
        }
    }
    println!(
        "{} {} {} {}",
        failed.value.0.number,
        failed.value.1,
        h.stats() == before,
        q.callbacks.get()
    );
}
fn handles(r: &mut Request<'_>, h: &mut Heap, foreign: &mut Heap) {
    let q = TrapKey {
        number: r.size() as u64,
        callbacks: Rc::new(Cell::new(0)),
    };
    let value = r.size();
    let mut t = h.flat_new::<TrapKey, usize>(FlatConfig::default()).unwrap();
    invalid(foreign, &mut t, &q, value);
    h.reset().unwrap();
    invalid(h, &mut t, &q, value);
    let fresh = h.flat_new::<TrapKey, usize>(FlatConfig::default()).unwrap();
    println!("{}", h.flat_len(&fresh).unwrap());
    invalid(h, &mut t, &q, value);
}

fn release(r: &mut Request<'_>, h: &mut Heap, foreign: &mut Heap, log: &Log, ledger: &Ledger) {
    let mut t = h.flat_new::<u64, Token>(FlatConfig::default()).unwrap();
    let id = r.size() as u64;
    h.flat_insert(&mut t, id, token(id, log)).unwrap();
    let failure = failed(foreign.flat_release(t));
    match failure.error {
        RegionError::Handle(HandleError::CrossRegion { expected, found }) => {
            println!("Cross({},{})", expected == foreign.id(), found == h.id())
        }
        other => println!("{other:?}"),
    }
    println!("{:?} {}", sorted(log), h.flat_len(&failure.owner).unwrap());
    h.flat_release(failure.owner).unwrap();
    println!("{:?}", sorted(log));
    for forget in [false, true] {
        let mut t = h.flat_new::<u64, Token>(FlatConfig::default()).unwrap();
        let id = r.size() as u64;
        h.flat_insert(&mut t, id, token(id, log)).unwrap();
        if forget {
            let _forgotten = ManuallyDrop::new(t);
        }
    }
    println!("{:?}", sorted(log));
    h.reset().unwrap();
    println!("{:?} {}", sorted(log), ledger.live.borrow().len());
    let mark = h.checkpoint().unwrap();
    let mut t = h.flat_new::<u64, Token>(FlatConfig::default()).unwrap();
    let start = r.size() as u64;
    let end = r.size() as u64;
    for id in start..end {
        h.flat_insert(&mut t, id, token(id, log)).unwrap();
    }
    let _forgotten = ManuallyDrop::new(t);
    h.rewind(mark).unwrap();
    println!("{:?}", sorted(log));
}

struct PanicValue {
    id: u64,
    log: Log,
    once: Rc<Cell<bool>>,
}
impl Drop for PanicValue {
    fn drop(&mut self) {
        self.log.borrow_mut().push(self.id);
        if self.once.replace(false) {
            panic!("injected destructor failure");
        }
    }
}
fn panic_clear(r: &mut Request<'_>, h: &mut Heap, log: &Log) {
    let once = Rc::new(Cell::new(false));
    let mut t = h
        .flat_new::<u64, PanicValue>(FlatConfig::default())
        .unwrap();
    let value = |id| PanicValue {
        id,
        log: log.clone(),
        once: once.clone(),
    };
    let count = r.size() as u64;
    for id in 0..count {
        h.flat_insert(&mut t, id, value(id)).unwrap();
    }
    once.set(true);
    let unwound = panicked(|| h.flat_clear(&t).unwrap());
    println!(
        "{} {unwound} {} {}",
        log.borrow()[0],
        h.flat_len(&t).unwrap(),
        log.borrow().len()
    );
    let mut owners = sorted(log);
    for id in 0..count {
        if let Some(v) = h.flat_get(&t, &id).unwrap() {
            println!("{} {}", id, v.id);
            owners.push(v.id);
        }
    }
    owners.sort_unstable();
    println!("{owners:?}");
    let id = r.size() as u64;
    h.flat_insert(&mut t, id, value(id)).unwrap();
    h.flat_clear(&t).unwrap();
    println!("{}", h.flat_len(&t).unwrap());
    h.flat_release(t).unwrap();
}

pub(super) fn observe(r: &mut Request<'_>) {
    let backing = Counting::default();
    let ledger = backing.0.clone();
    let setup = config(r);
    let mut h = Region::with_backing(setup, backing).unwrap();
    let mut foreign = Region::with_backing(setup, Counting::default()).unwrap();
    let log = Log::default();
    match r.word() {
        "pairs" => pairs(r, &mut h, &log),
        "full" => full(r, &mut h, &log, &ledger),
        "finite" => finite(r, &mut h, &ledger),
        "watermark" => watermark(r, &mut h),
        "move" => relocation(r, &mut h),
        "invalid" => handles(r, &mut h, &mut foreign),
        "release" => release(r, &mut h, &mut foreign, &log, &ledger),
        "panic" => panic_clear(r, &mut h, &log),
        _ => panic!("unknown table region command"),
    }
    drop(h);
    println!("{:?}", sorted(&log));
    println!(
        "{} {} {}",
        ledger.live.borrow().len(),
        ledger.live_bytes.get(),
        ledger.allocations.get() == ledger.releases.get()
    );
}
