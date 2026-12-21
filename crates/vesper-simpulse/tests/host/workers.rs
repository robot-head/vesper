pub mod observe;
use observe::Trace;
use vesper_simpulse::Workers;

const STEAL_SCANS: usize = 1000;
const PIN_SCANS: usize = 100;
const ATTEMPTS: usize = 128;

#[test]
fn half_steals_are_capped_fifo_and_exclude_pins_and_lifo_slots() {
    let mut trace = Trace::default();
    for size in [1, 2, 5, 65] {
        let mut pool = Workers::new(42, 3);
        let pinned = pool.spawn(0, true, false);
        let slot = pool.spawn(0, false, true);
        let first = pool.spawn(0, false, false);
        trace.words(&[size, pinned, slot, first]);
        for _ in 1..size {
            pool.spawn(0, false, false);
        }
        for _ in 0..STEAL_SCANS {
            let d = pool.next();
            trace.words(&[d.task]);
            if d.task != 0 {
                trace.words(&[
                    d.worker,
                    d.victim,
                    d.stolen,
                    u64::from(d.pinned),
                    pool.next().task,
                    u64::from(pool.retire(false)),
                    u64::from(pool.retire(true)),
                ]);
            }
        }
    }
    trace.verdict("steals");
}

#[test]
fn yielded_pins_keep_their_home_and_displaced_slots_become_portable() {
    let mut trace = Trace::default();
    let mut pool = Workers::new(42, 3);
    let pin = pool.spawn(0, true, true);
    let displaced = pool.spawn(0, false, true);
    let current = pool.spawn(0, false, true);
    let first = pool.next();
    trace.words(&[
        pin,
        displaced,
        current,
        first.task,
        first.stolen,
        u64::from(pool.retire(false)),
    ]);
    for _ in 0..PIN_SCANS {
        let pick = pool.next();
        trace.words(&[pick.task]);
        if pick.task != 0 {
            trace.words(&[
                pick.worker,
                u64::from(pick.pinned),
                u64::from(pool.retire(pick.task == pin)),
            ]);
        }
    }
    trace.verdict("pins");
}

#[test]
fn a_hot_slot_cannot_starve_local_or_injected_work() {
    const STREAK: usize = 3;
    const INJECTOR_PERIOD: usize = 61;
    let mut trace = Trace::default();
    let mut pool = Workers::new(0, 1);
    let injected = pool.inject();
    let local = pool.spawn(0, false, false);
    let mut slot = pool.spawn(0, false, true);
    trace.words(&[injected, local]);
    for tick in 1..=INJECTOR_PERIOD {
        let d = pool.next();
        trace.words(&[slot, d.task]);
        if tick != INJECTOR_PERIOD && !tick.is_multiple_of(STREAK + 1) {
            slot = pool.spawn(0, false, true);
        }
        trace.words(&[u64::from(pool.retire(d.task == local))]);
    }
    trace.verdict("hot_slot");
}

#[test]
fn repeated_worker_choices_preserve_every_yielded_task() {
    const WORKERS: u64 = 4;
    const TASKS: u64 = 96;
    const STEPS_PER_TASK: usize = 4;
    const MAX_ATTEMPTS: usize = 4096;
    let mut trace = Trace::default();
    for seed in [42, 42, 42, 43] {
        let mut pool = Workers::new(seed, WORKERS);
        trace.words(&[seed, pool.spawn(WORKERS, false, false), TASKS]);
        let mut remaining = vec![STEPS_PER_TASK; TASKS as usize];
        for _ in 0..TASKS {
            trace.words(&[pool.spawn(0, false, false)]);
        }
        for _ in 0..MAX_ATTEMPTS {
            let pick = pool.next();
            if pick.task == 0 {
                continue;
            }
            let left = &mut remaining[pick.task as usize - 1];
            *left = left.saturating_sub(1);
            trace.words(&[
                pick.task,
                pick.worker,
                pick.victim,
                pick.stolen,
                u64::from(pool.retire(*left > 0)),
            ]);
            if remaining.iter().all(|&n| n == 0) {
                break;
            }
        }
    }
    trace.verdict("choices");
}

#[test]
fn parked_jobs_keep_their_identity_and_can_be_woken_only_once() {
    const WORKERS: u64 = 4;
    const OWNER: u64 = 2;
    let mut pool = Workers::new(42, WORKERS);
    let mut trace = Trace::default();
    for pinned in [true, false] {
        let id = pool.spawn(OWNER, pinned, false);
        let dispatch = |pool: &mut Workers| {
            (0..ATTEMPTS)
                .map(|_| pool.next())
                .find(|p| p.task != 0)
                .unwrap()
        };
        trace.words(&[
            id,
            u64::from(pool.wake(id)),
            dispatch(&mut pool).task,
            u64::from(pool.park()),
            u64::from(pool.park()),
        ]);
        for _ in 0..ATTEMPTS {
            trace.words(&[pool.next().task]);
        }
        for target in [0, id + 1, id, id] {
            trace.words(&[u64::from(pool.wake(target))]);
        }
        let picked = dispatch(&mut pool);
        trace.words(&[
            picked.task,
            u64::from(picked.pinned),
            picked.worker,
            u64::from(pool.retire(false)),
            u64::from(pool.wake(id)),
        ]);
    }
    trace.verdict("parked");
}
