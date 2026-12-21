//! Observe each atomic result through the Vesper binding and an independent
//! Rust atomic. The Vesper tests compare complete paired traces.
#![cfg(feature = "vesper-port")]

mod verdict;
use std::sync::atomic::Ordering::{self, AcqRel, Acquire, Relaxed, Release, SeqCst};
use std::sync::atomic::{AtomicBool, AtomicI32, AtomicI64, AtomicU8, AtomicU64, AtomicUsize};
use std::sync::{Arc, Barrier, Mutex};
use verdict::{Trace, observe};
use vesper_port_pilot::atoms::{self, Cells};

// The library's allocation counter is global: tests that allocate take
// turns, so each can check that it freed everything it made.
static LIVE: Mutex<()> = Mutex::new(());

fn settled(f: impl FnOnce()) -> i64 {
    let _turn = LIVE.lock().unwrap_or_else(|e| e.into_inner());
    let before = atoms::live_allocations();
    f();
    atoms::live_allocations() - before
}

impl Trace {
    fn pair<T: std::fmt::Debug>(&mut self, observed: T, model: T) {
        self.push(observed);
        self.push(model);
    }
}

// A deterministic generator (splitmix64) for operand streams.
struct Rng(u64);

const STEP: u64 = 0x9E37_79B9_7F4A_7C15;
const MIX_A: u64 = 0xBF58_476D_1CE4_E5B9;
const MIX_B: u64 = 0x94D0_49BB_1331_11EB;
const SHIFT_A: u32 = 30;
const SHIFT_B: u32 = 27;
const SHIFT_C: u32 = 31;
const OPERAND_CLASSES: u64 = 6;
const SMALL_RANGE: u64 = 8;
const WORD_OPS: u64 = 9;
const FLAG_OPS: u64 = 7;
const RING_MIXED_OPS: u64 = 5;
const HANDOFF_COUNT: u64 = 1000;
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(STEP);
        let mut z = self.0;
        z = (z ^ (z >> SHIFT_A)).wrapping_mul(MIX_A);
        z = (z ^ (z >> SHIFT_B)).wrapping_mul(MIX_B);
        z ^ (z >> SHIFT_C)
    }

    // An operand biased toward edge values, where wrapping shows.
    fn operand(&mut self) -> u64 {
        match self.next() % OPERAND_CLASSES {
            0 => 0,
            1 => u64::MAX,
            2 => 1u64 << (self.next() % u64::from(u64::BITS)),
            3 => self.next() % SMALL_RANGE,
            _ => self.next(),
        }
    }
}

const EDGE_STEPS: usize = 4000;
const THREADS: usize = 8;
const ROUNDS_PER_THREAD: u64 = 20_000;

observe!(handle_cells_are_rust_atomics, trace, {
    let delta = settled(|| {
        let cells = atoms::cells_new(77);
        let view = cells.as_ref();
        trace.push(view.plain());
        trace.push(view.hits().load(SeqCst));
        trace.push(view.flag().load(SeqCst));
        // A store through Rust is what Vesper's load reads, and back.
        view.hits().store(41, Release);
        trace.push(atoms::hits_load(&cells));
        trace.push(atoms::hits_add(&cells, 1));
        trace.push(view.hits().load(Acquire));
        view.flag().store(true, SeqCst);
        trace.push(atoms::flag_load(&cells));
        atoms::delta_store(&cells, -5);
        trace.push(view.delta().load(SeqCst));
        trace.push(atoms::cells_plain(&cells));
    });
    trace.push(delta);
});

observe!(dropping_a_handle_frees_its_cells, trace, {
    // Record the live count after every handle is dropped.
    let delta = settled(|| {
        for _ in 0..16 {
            let cells = atoms::cells_new(1);
            atoms::hits_add(&cells, 3);
        }
    });
    trace.push(delta);
});

// Run `steps` random operations on the `u64` cell through Vesper and on a
// Rust `AtomicU64` model, returning each result and the final value.
observe!(u64_operations_match_rust_atomics, trace, {
    let delta = settled(|| {
        let cells = atoms::cells_new(0);
        let model = AtomicU64::new(0);
        let mut rng = Rng(0x5eed);
        for _ in 0..EDGE_STEPS {
            let (v, w) = (rng.operand(), rng.operand());
            let operation = rng.next() % WORD_OPS;
            trace.push(operation);
            match operation {
                0 => trace.pair(atoms::hits_load(&cells), model.load(Acquire)),
                1 => {
                    atoms::hits_store(&cells, v);
                    model.store(v, Release);
                }
                2 => trace.pair(atoms::hits_swap(&cells, v), model.swap(v, AcqRel)),
                3 => {
                    // Half the compare-exchanges name the value actually held.
                    let current = if w.is_multiple_of(2) {
                        model.load(Relaxed)
                    } else {
                        w
                    };
                    trace.pair(
                        atoms::hits_cas(&cells, current, v),
                        model.compare_exchange(current, v, AcqRel, Acquire),
                    );
                }
                4 => trace.pair(atoms::hits_add(&cells, v), model.fetch_add(v, Relaxed)),
                5 => trace.pair(atoms::hits_sub(&cells, v), model.fetch_sub(v, Relaxed)),
                6 => trace.pair(atoms::hits_and(&cells, v), model.fetch_and(v, SeqCst)),
                7 => trace.pair(atoms::hits_or(&cells, v), model.fetch_or(v, SeqCst)),
                _ => trace.pair(atoms::hits_xor(&cells, v), model.fetch_xor(v, SeqCst)),
            }
            // Rust's view of the Vesper cell is the model's value too.
            trace.pair(cells.as_ref().hits().load(SeqCst), model.load(SeqCst));
        }
    });
    trace.push(delta);
});

observe!(bool_operations_match_rust_atomics, trace, {
    let delta = settled(|| {
        let cells = atoms::cells_new(0);
        let model = AtomicBool::new(false);
        let mut rng = Rng(0xb001);
        for _ in 0..EDGE_STEPS {
            let v = rng.next().is_multiple_of(2);
            let w = rng.next().is_multiple_of(2);
            let operation = rng.next() % FLAG_OPS;
            trace.push(operation);
            match operation {
                0 => trace.pair(atoms::flag_load(&cells), model.load(SeqCst)),
                1 => {
                    atoms::flag_store(&cells, v);
                    model.store(v, SeqCst);
                }
                2 => trace.pair(atoms::flag_swap(&cells, v), model.swap(v, SeqCst)),
                3 => trace.pair(
                    atoms::flag_cas(&cells, w, v),
                    model.compare_exchange(w, v, SeqCst, SeqCst),
                ),
                4 => trace.pair(atoms::flag_and(&cells, v), model.fetch_and(v, SeqCst)),
                5 => trace.pair(atoms::flag_or(&cells, v), model.fetch_or(v, SeqCst)),
                _ => trace.pair(atoms::flag_xor(&cells, v), model.fetch_xor(v, SeqCst)),
            }
            trace.pair(cells.as_ref().flag().load(SeqCst), model.load(SeqCst));
        }
    });
    trace.push(delta);
});

observe!(narrow_and_signed_cells_wrap_at_their_own_width, trace, {
    let delta = settled(|| {
        let cells = atoms::cells_new(0);
        let view = cells.as_ref();
        let (delta, slots, small, mid) = (
            AtomicI64::new(0),
            AtomicUsize::new(0),
            AtomicU8::new(0),
            AtomicI32::new(0),
        );
        let mut rng = Rng(0x71de);
        for _ in 0..EDGE_STEPS {
            let v = rng.operand();
            // Each Vesper kind reads and writes only its own width.
            trace.pair(
                atoms::small_add(&cells, v as u8),
                small.fetch_add(v as u8, SeqCst),
            );
            trace.pair(
                atoms::mid_add(&cells, v as i32),
                mid.fetch_add(v as i32, SeqCst),
            );
            trace.pair(
                atoms::delta_add(&cells, v as i64),
                delta.fetch_add(v as i64, SeqCst),
            );
            trace.pair(
                atoms::slots_add(&cells, v as usize),
                slots.fetch_add(v as usize, SeqCst),
            );
            trace.pair(view.small().load(SeqCst), small.load(SeqCst));
            trace.pair(view.mid().load(SeqCst), mid.load(SeqCst));
            trace.pair(view.delta().load(SeqCst), delta.load(SeqCst));
            trace.pair(view.slots().load(SeqCst), slots.load(SeqCst));
        }
        // The edges of each width, through both sides.
        view.small().store(250, SeqCst);
        trace.push(atoms::small_add(&cells, 10));
        trace.push(view.small().load(SeqCst));
        trace.push(atoms::small_swap(&cells, 9));
        atoms::mid_store(&cells, i32::MAX);
        trace.push(atoms::mid_add(&cells, 1));
        trace.push(view.mid().load(SeqCst));
        trace.push(atoms::mid_load(&cells));
        view.delta().store(i64::MIN, SeqCst);
        trace.push(atoms::delta_cas(&cells, i64::MIN, i64::MAX));
        trace.push(atoms::delta_cas(&cells, 0, 1));
        trace.push(atoms::delta_load(&cells));
        trace.push(atoms::small_load(&cells));
        trace.pair(atoms::slots_load(&cells), slots.load(SeqCst));
    });
    trace.push(delta);
});

// Run `body(thread)` on `THREADS` threads released together.
fn race(cells: &Arc<Cells>, body: impl Fn(usize, &Cells) + Send + Sync + 'static) {
    let body = Arc::new(body);
    let start = Arc::new(Barrier::new(THREADS));
    let threads = (0..THREADS)
        .map(|t| {
            let (cells, body, start) = (cells.clone(), body.clone(), start.clone());
            std::thread::spawn(move || {
                start.wait();
                body(t, &cells);
            })
        })
        .collect::<Vec<_>>();
    for t in threads {
        t.join().expect("worker panicked");
    }
}

// Vesper and Rust threads add to one cell: no update is lost.
observe!(vesper_and_rust_threads_race_on_one_counter, trace, {
    let delta = settled(|| {
        let cells = Arc::new(atoms::cells_new(0));
        race(&cells, |t, cells| match t % 4 {
            // Vesper: one call per increment, so calls interleave.
            0 => (0..ROUNDS_PER_THREAD).for_each(|_| {
                atoms::hits_add(cells, 1);
            }),
            // Vesper: a loop inside one call, so the threads overlap in Vesper.
            1 => atoms::hits_add_many(cells, ROUNDS_PER_THREAD),
            // Rust: the view's own atomic.
            2 => (0..ROUNDS_PER_THREAD).for_each(|_| {
                cells.as_ref().hits().fetch_add(1, Relaxed);
            }),
            // Vesper compare-exchange loop against everyone's fetch_add.
            _ => {
                atoms::hits_bump_cas(cells, ROUNDS_PER_THREAD);
            }
        });
        trace.push(atoms::hits_load(&cells));
    });
    trace.push(delta);
});

// Compare-exchange from both languages elects exactly one owner per round.
observe!(compare_exchange_elects_one_owner_across_languages, trace, {
    const ROUNDS: u64 = 2_000;
    let delta = settled(|| {
        let cells = Arc::new(atoms::cells_new(0));
        let wins = Arc::new(AtomicU64::new(0));
        let counted = wins.clone();
        race(&cells, move |t, cells| {
            for round in 0..ROUNDS {
                // The cell holds `round` until some thread advances it.
                let claimed = if t % 2 == 0 {
                    atoms::hits_cas(cells, round, round + 1).is_ok()
                } else {
                    cells
                        .as_ref()
                        .hits()
                        .compare_exchange(round, round + 1, AcqRel, Acquire)
                        .is_ok()
                };
                if claimed {
                    counted.fetch_add(1, Relaxed);
                }
                // Wait for the winner so the next round starts from `round + 1`.
                while atoms::hits_load(cells) <= round {
                    std::hint::spin_loop();
                }
            }
        });
        trace.push(wins.load(SeqCst));
        trace.push(atoms::hits_load(&cells));
    });
    trace.push(delta);
});

// A latch toggled from both sides ends where the parity says.
observe!(latch_toggles_from_both_languages_keep_parity, trace, {
    let delta = settled(|| {
        let cells = Arc::new(atoms::cells_new(0));
        race(&cells, |t, cells| {
            for _ in 0..ROUNDS_PER_THREAD {
                if t % 2 == 0 {
                    atoms::flag_xor(cells, true);
                } else {
                    cells.as_ref().flag().fetch_xor(true, SeqCst);
                }
            }
        });
        // `ROUNDS_PER_THREAD` is even, so every thread toggles an even count.
        trace.push(atoms::flag_load(&cells));
    });
    trace.push(delta);
});

// Handles are `Send + Sync`: a view on another thread reads a cell a
// worker moves, and dropping the last `Arc` frees the cells.
observe!(handles_move_and_share_across_threads, trace, {
    fn require_send_sync<T: Send + Sync>() {}
    require_send_sync::<Cells>();
    let delta = settled(|| {
        let cells = Arc::new(atoms::cells_new(5));
        let reader = {
            let cells = cells.clone();
            std::thread::spawn(move || {
                while Cells::as_ref(&cells).hits().load(Ordering::Acquire) < HANDOFF_COUNT {
                    std::hint::spin_loop();
                }
                Cells::as_ref(&cells).plain()
            })
        };
        atoms::hits_add_many(&cells, HANDOFF_COUNT);
        trace.push(reader.join().unwrap());
    });
    trace.push(delta);
});

// Sequences of atomic cells (a `ChunkSeq[Atomic[T]]` field of `Ring`): the
// view hands Rust an `AtomicSeq`, every slot a `core::sync::atomic` type.

const RING_CAP: u64 = 64;
const RING_STEPS: usize = 6000;
const RING_THREADS: usize = 8;
const RING_ROUNDS: u64 = 5_000;

observe!(ring_slots_are_rust_atomics_in_place, trace, {
    let delta = settled(|| {
        let ring = atoms::ring_new(RING_CAP);
        trace.push(atoms::ring_cap(&ring));
        let view = atoms::Ring::as_ref(&ring);
        trace.push(view.mask());
        let (slots, marks, narrow) = (view.slots(), view.marks(), view.narrow());
        for seq_len in [slots.len(), marks.len(), narrow.len()] {
            trace.push(seq_len as u64);
        }
        trace.push(slots.get(RING_CAP as usize).is_none());
        // A Rust store is what Vesper loads, and back, slot by slot.
        for i in 0..RING_CAP {
            slots.get(i as usize).unwrap().store(i * 3, Release);
        }
        for i in 0..RING_CAP {
            trace.push(atoms::slot_load(&ring, i).unwrap());
            trace.push(atoms::slot_add(&ring, i, 1).unwrap());
            trace.push(slots.get(i as usize).unwrap().load(Acquire));
        }
        // The slots are distinct cells: a write to one leaves the rest.
        atoms::slot_store(&ring, 5, 99).unwrap();
        for slot in slots.iter() {
            trace.push(slot.load(SeqCst));
        }
        // A position wraps through the mask, in Vesper.
        trace.push(atoms::slot_load(&ring, RING_CAP + 5).unwrap());
        // Vesper's own fill and sum agree with the view.
        atoms::ring_fill(&ring, 1000).unwrap();
        let sum: u64 = slots.iter().map(|s| s.load(SeqCst)).sum();
        trace.push(sum);
        trace.push(atoms::ring_sum(&ring).unwrap());
        trace.push(slots.get(7).unwrap().load(SeqCst));
        // The bool and i32 buffers.
        marks.get(3).unwrap().store(true, SeqCst);
        trace.push(atoms::mark_load(&ring, 3).unwrap());
        trace.push(atoms::mark_load(&ring, 4).unwrap());
        narrow.get(9).unwrap().store(i32::MAX, SeqCst);
        trace.push(atoms::narrow_add(&ring, 9, 1).unwrap());
        trace.push(narrow.get(9).unwrap().load(SeqCst));
        // The view is a plain `Copy` value.
        let copy = slots;
        trace.push(copy.len());
        trace.push(slots.len());
    });
    trace.push(delta);
});

observe!(dropping_a_ring_frees_every_slot, trace, {
    // Record the live count after every handle is dropped.
    let delta = settled(|| {
        for _ in 0..8 {
            let ring = atoms::ring_new(RING_CAP);
            atoms::slot_add(&ring, 1, 1).unwrap();
        }
        // An empty ring has nothing to free but its buffers.
        drop(atoms::ring_new(0));
    });
    trace.push(delta);
});

// Run random operations on one `u64` slot through Vesper and on a Rust
// `AtomicU64` model, comparing every result and the final value.
observe!(ring_u64_operations_match_rust_atomics, trace, {
    let delta = settled(|| {
        let ring = atoms::ring_new(RING_CAP);
        let models: Vec<AtomicU64> = (0..RING_CAP).map(|_| AtomicU64::new(0)).collect();
        let mut rng = Rng(0x71e6);
        for _ in 0..RING_STEPS {
            let slot = rng.next() % RING_CAP;
            let model = &models[slot as usize];
            let (v, w) = (rng.operand(), rng.operand());
            let operation = rng.next() % WORD_OPS;
            trace.push(operation);
            match operation {
                0 => trace.pair(atoms::slot_load(&ring, slot).unwrap(), model.load(Acquire)),
                1 => {
                    atoms::slot_store(&ring, slot, v).unwrap();
                    model.store(v, Release);
                }
                2 => trace.pair(
                    atoms::slot_swap(&ring, slot, v).unwrap(),
                    model.swap(v, AcqRel),
                ),
                3 => {
                    let current = if w.is_multiple_of(2) {
                        model.load(Relaxed)
                    } else {
                        w
                    };
                    trace.pair(
                        atoms::slot_cas(&ring, slot, current, v).unwrap(),
                        model.compare_exchange(current, v, AcqRel, Acquire),
                    );
                }
                4 => trace.pair(
                    atoms::slot_add(&ring, slot, v).unwrap(),
                    model.fetch_add(v, Relaxed),
                ),
                5 => trace.pair(
                    atoms::slot_sub(&ring, slot, v).unwrap(),
                    model.fetch_sub(v, Relaxed),
                ),
                6 => trace.pair(
                    atoms::slot_and(&ring, slot, v).unwrap(),
                    model.fetch_and(v, SeqCst),
                ),
                7 => trace.pair(
                    atoms::slot_or(&ring, slot, v).unwrap(),
                    model.fetch_or(v, SeqCst),
                ),
                _ => trace.pair(
                    atoms::slot_xor(&ring, slot, v).unwrap(),
                    model.fetch_xor(v, SeqCst),
                ),
            }
            trace.pair(
                atoms::Ring::as_ref(&ring)
                    .slots()
                    .get(slot as usize)
                    .unwrap()
                    .load(SeqCst),
                model.load(SeqCst),
            );
        }
        for (i, model) in models.iter().enumerate() {
            trace.pair(
                atoms::Ring::as_ref(&ring)
                    .slots()
                    .get(i)
                    .unwrap()
                    .load(SeqCst),
                model.load(SeqCst),
            );
        }
    });
    trace.push(delta);
});

observe!(ring_bool_and_narrow_slots_match_rust_atomics, trace, {
    let delta = settled(|| {
        let ring = atoms::ring_new(RING_CAP);
        let marks: Vec<AtomicBool> = (0..RING_CAP).map(|_| AtomicBool::new(false)).collect();
        let narrow: Vec<AtomicI32> = (0..RING_CAP).map(|_| AtomicI32::new(0)).collect();
        let mut rng = Rng(0xb17e);
        for _ in 0..RING_STEPS {
            let slot = rng.next() % RING_CAP;
            let i = slot as usize;
            let v = rng.next().is_multiple_of(2);
            let n = rng.operand() as i32;
            let operation = rng.next() % RING_MIXED_OPS;
            trace.push(operation);
            match operation {
                0 => {
                    atoms::mark_store(&ring, slot, v).unwrap();
                    marks[i].store(v, SeqCst);
                }
                1 => trace.pair(
                    atoms::mark_swap(&ring, slot, v).unwrap(),
                    marks[i].swap(v, SeqCst),
                ),
                2 => trace.pair(
                    atoms::mark_xor(&ring, slot, v).unwrap(),
                    marks[i].fetch_xor(v, SeqCst),
                ),
                3 => {
                    atoms::narrow_store(&ring, slot, n).unwrap();
                    narrow[i].store(n, SeqCst);
                }
                _ => trace.pair(
                    atoms::narrow_add(&ring, slot, n).unwrap(),
                    narrow[i].fetch_add(n, SeqCst),
                ),
            }
            let view = atoms::Ring::as_ref(&ring);
            trace.pair(
                view.marks().get(i).unwrap().load(SeqCst),
                marks[i].load(SeqCst),
            );
            trace.pair(
                view.narrow().get(i).unwrap().load(SeqCst),
                narrow[i].load(SeqCst),
            );
        }
    });
    trace.push(delta);
});

// Vesper and Rust threads add to the slots of one ring: no update is lost,
// whether the threads share a slot or each takes its own.
observe!(vesper_and_rust_threads_race_on_ring_slots, trace, {
    let delta = settled(|| {
        let ring = Arc::new(atoms::ring_new(RING_CAP));
        let start = Arc::new(Barrier::new(RING_THREADS));
        let threads = (0..RING_THREADS)
            .map(|t| {
                let (ring, start) = (ring.clone(), start.clone());
                std::thread::spawn(move || {
                    start.wait();
                    match t % 4 {
                        // Vesper, one call per increment, all on slot 0.
                        0 => (0..RING_ROUNDS).for_each(|_| {
                            atoms::slot_add(&ring, 0, 1).unwrap();
                        }),
                        // Vesper, a loop inside one call, on slot 0.
                        1 => atoms::slot_add_many(&ring, 0, RING_ROUNDS).unwrap(),
                        // Rust through the view, on slot 0.
                        2 => {
                            let slot = atoms::Ring::as_ref(&ring).slots().get(0).unwrap();
                            (0..RING_ROUNDS).for_each(|_| {
                                slot.fetch_add(1, Relaxed);
                            });
                        }
                        // Each such thread owns slot `t`, mixing both sides.
                        _ => {
                            let slot = atoms::Ring::as_ref(&ring).slots().get(t).unwrap();
                            for round in 0..RING_ROUNDS {
                                if round % 2 == 0 {
                                    atoms::slot_add(&ring, t as u64, 1).unwrap();
                                } else {
                                    slot.fetch_add(1, SeqCst);
                                }
                            }
                        }
                    }
                })
            })
            .collect::<Vec<_>>();
        for t in threads {
            t.join().expect("worker panicked");
        }
        let view = atoms::Ring::as_ref(&ring);
        trace.push(atoms::slot_load(&ring, 0).unwrap());
        for t in (0..RING_THREADS).filter(|t| t % 4 == 3) {
            trace.push(view.slots().get(t).unwrap().load(SeqCst));
        }
    });
    trace.push(delta);
});

// A single-producer, multi-consumer hand-off through the ring's slots: the
// producer publishes through Vesper, consumers claim through Rust
// compare-exchange, and every value is consumed exactly once.
observe!(ring_hands_values_across_languages_exactly_once, trace, {
    const ITEMS: u64 = 4_000;
    const CONSUMERS: usize = 4;
    const EMPTY: u64 = 0;
    let delta = settled(|| {
        let ring = Arc::new(atoms::ring_new(RING_CAP));
        let taken = Arc::new(AtomicU64::new(0));
        let checksum = Arc::new(AtomicU64::new(0));
        let consumers = (0..CONSUMERS)
            .map(|c| {
                let (ring, taken, checksum) = (ring.clone(), taken.clone(), checksum.clone());
                std::thread::spawn(move || {
                    let slots = atoms::Ring::as_ref(&ring).slots();
                    let mut slot = c;
                    while taken.load(Acquire) < ITEMS {
                        let cell = slots.get(slot % RING_CAP as usize).unwrap();
                        let seen = cell.load(Acquire);
                        if seen != EMPTY
                            && cell.compare_exchange(seen, EMPTY, AcqRel, Acquire).is_ok()
                        {
                            checksum.fetch_add(seen, Relaxed);
                            taken.fetch_add(1, AcqRel);
                        }
                        slot += 1;
                    }
                })
            })
            .collect::<Vec<_>>();
        // Values are `1..=ITEMS`: `EMPTY` marks a free slot.
        for value in 1..=ITEMS {
            let position = value % RING_CAP;
            while atoms::slot_cas(&ring, position, EMPTY, value)
                .unwrap()
                .is_err()
            {
                std::hint::spin_loop();
            }
        }
        for c in consumers {
            c.join().expect("consumer panicked");
        }
        trace.push(taken.load(SeqCst));
        trace.push(checksum.load(SeqCst));
    });
    trace.push(delta);
});

observe!(rings_are_send_and_sync, trace, {
    fn require_send_sync<T: Send + Sync>() {}
    require_send_sync::<atoms::Ring>();
    require_send_sync::<vesper_port_abi::AtomicSeq<'static, AtomicU64>>();
    trace.push(core::mem::size_of::<atoms::Ring>());
});
