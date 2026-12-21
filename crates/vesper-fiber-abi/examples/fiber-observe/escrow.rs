//! Record worker transitions without allocating during a measurement.
//! These callbacks have a bare fn ABI and run synchronously on this thread.
use super::Result;
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::fmt::Write;
use std::task::Poll;
use vesper_fiber_abi::escrow::{PulseWorkerShard, ReapToken, SharedWorker};

struct CountAlloc;

thread_local! {
    static ALLOCS: Cell<usize> = const { Cell::new(0) };
}

// SAFETY: every request, including its original layout, is forwarded to System.
unsafe impl GlobalAlloc for CountAlloc {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        ALLOCS.with(|n| n.set(n.get() + 1));
        // SAFETY: System has the same layout preconditions as this allocator.
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        // SAFETY: all allocations above come from System.
        unsafe { System.dealloc(ptr, layout) }
    }
}

#[global_allocator]
static ALLOCATOR: CountAlloc = CountAlloc;

thread_local! {
    static CALLS: Cell<usize> = const { Cell::new(0) };
    static DELAY: Cell<usize> = const { Cell::new(0) };
    static ARGUMENT: Cell<u64> = const { Cell::new(0) };
    static DIFFERENCE: Cell<u64> = const { Cell::new(0) };
}

fn compensate(_: &mut [u8], argument: u64) -> Poll<()> {
    ARGUMENT.set(argument);
    let calls = CALLS.get();
    CALLS.set(calls + 1);
    if calls == DELAY.get() {
        Poll::Ready(())
    } else {
        Poll::Pending
    }
}

fn state(poll: Option<Poll<()>>) -> char {
    match poll {
        None => '-',
        Some(Poll::Pending) => 'P',
        Some(Poll::Ready(())) => 'R',
    }
}

fn reserve(worker: &SharedWorker, count: usize, log: &mut String) -> Result<()> {
    let mut called = false;
    let lease = worker.prepare_batch(count, compensate, |_| called = true);
    write!(log, "{}{}", u8::from(lease.is_some()), u8::from(called))?;
    Ok(())
}

fn shared(width: usize, delay: usize, first: u64) -> Result<()> {
    let rows = std::fs::read_to_string("packet")?;
    let worker =
        SharedWorker::new(PulseWorkerShard::admit_batch(1, 1, 1, width).ok_or("admission")?);
    // Enough space for every poll, its queue depth, callback count and u64 argument.
    const POLL_BYTES: usize = 96;
    let mut log = String::with_capacity(rows.lines().count() * (width + delay + 1) * POLL_BYTES);
    let mut previous = None;
    DELAY.set(delay);
    let before = ALLOCS.get();
    reserve(&worker, width + 1, &mut log)?;
    writeln!(log)?;
    for row in rows.lines() {
        let mut fields = row.split_ascii_whitespace();
        let status = fields.next().ok_or("status")?.parse()?;
        let cancelled = fields.next().ok_or("cancelled")?.parse()?;
        let count = fields.next().ok_or("count")?.parse()?;
        let at_exit = fields.next().ok_or("at_exit")?.parse()?;
        let polls: usize = fields.next().ok_or("polls")?.parse()?;
        CALLS.set(0);
        ARGUMENT.set(0);
        let (lease, token) = worker
            .prepare_batch(count, compensate, |_| {})
            .ok_or("no cell")?;
        if let Some(stale) = previous.replace(token.clone()) {
            write!(log, "{}", u8::from(stale.complete_at(0, 0)))?;
        }
        write!(log, "{}", u8::from(token.complete_at(usize::MAX, 0)))?;
        for i in (0..at_exit).rev() {
            write!(
                log,
                "{}{}",
                u8::from(token.complete_at(i, first - i as u64)),
                u8::from(token.complete_at(i, 0))
            )?;
        }
        worker.finish(lease, status, cancelled);
        for i in (at_exit..count).rev() {
            let poll = state(worker.poll_one());
            write!(
                log,
                " {poll}{}{}",
                CALLS.get(),
                u8::from(token.complete_at(i, first - i as u64))
            )?;
        }
        for _ in 0..polls {
            let poll = state(worker.poll_one());
            write!(
                log,
                " {poll}{}:{}:{}:",
                worker.pending(),
                CALLS.get(),
                ARGUMENT.get()
            )?;
            reserve(&worker, 0, &mut log)?;
        }
        let poll = state(worker.poll_one());
        write!(
            log,
            " {poll}{}:{}:{}",
            worker.pending(),
            CALLS.get(),
            ARGUMENT.get()
        )?;
        writeln!(log, " {}", state(worker.poll_one()))?;
    }
    let allocations = ALLOCS.get() - before;
    println!("{log}allocations {allocations}");
    Ok(())
}

fn tickets(width: usize, rounds: usize, answer: u64) -> Result<()> {
    const LINE_BYTES: usize = 80;
    let mut log = String::with_capacity(rounds * (LINE_BYTES + 2 * width));
    let mut shard = PulseWorkerShard::admit_batch(1, 1, 1, width).ok_or("no shard")?;
    let mut previous: Option<ReapToken> = None;
    let before = ALLOCS.get();
    for i in 0..rounds {
        let count = 1 + i % width;
        CALLS.set(0);
        ARGUMENT.set(0);
        let (lease, token) = shard
            .acquire_batch(compensate, |_| count)
            .ok_or("no lease")?;
        write!(
            log,
            "{} {}",
            token.operations(),
            u8::from(token.complete_at(count, 0))
        )?;
        if count > 1 {
            write!(log, "{}", u8::from(token.complete(0)))?;
        }
        if let Some(stale) = previous.take() {
            write!(log, "{}", u8::from(stale.complete_at(0, 0)))?;
        }
        for index in (1..count).rev() {
            write!(
                log,
                "{}{}",
                u8::from(token.complete_at(index, 0)),
                u8::from(token.complete_at(index, 0))
            )?;
        }
        let lease = shard.claim(lease).err().ok_or("lease consumed")?;
        shard.detach(lease);
        let start = state(shard.poll_one());
        let reuse = shard.acquire(compensate, |_| {}).is_some();
        let accepted = token.complete_at(0, answer);
        let end = state(shard.poll_one());
        writeln!(
            log,
            " {start}{}{}{end} {} {}",
            u8::from(reuse),
            u8::from(accepted),
            CALLS.get(),
            ARGUMENT.get()
        )?;
        previous = Some(token);
    }
    let allocations = ALLOCS.get() - before;
    println!("{log}allocations {allocations}");
    Ok(())
}

fn reap(bytes: &mut [u8], result: u64) -> Poll<()> {
    CALLS.set(CALLS.get() + 1);
    DIFFERENCE.set(DIFFERENCE.get() | (u64::from(bytes[0]) ^ result));
    if bytes[1] == 0 {
        bytes[1] = 1;
        Poll::Pending
    } else {
        Poll::Ready(())
    }
}

fn poll_batch(shard: &mut PulseWorkerShard, cells: usize) -> (usize, usize) {
    let mut pending = 0;
    let mut ready = 0;
    for _ in 0..cells {
        match shard.poll_one() {
            Some(Poll::Pending) => pending += 1,
            Some(Poll::Ready(())) => ready += 1,
            None => (),
        }
    }
    (pending, ready)
}

fn storm(bytes: usize, cells: usize, rounds: usize, timing: bool) -> Result<()> {
    let mut shard = PulseWorkerShard::admit(bytes, cells, bytes * cells).ok_or("no shard")?;
    let mut leases = Vec::with_capacity(cells);
    let mut tokens = Vec::with_capacity(cells);
    let mut previous: Vec<ReapToken> = Vec::with_capacity(cells);
    let mut addresses = Vec::with_capacity(cells);
    let mut elapsed = std::time::Duration::ZERO;
    for round in 0..rounds {
        addresses.clear();
        CALLS.set(0);
        DIFFERENCE.set(0);
        for index in 0..cells {
            let (lease, token) = shard
                .acquire(reap, |bytes| {
                    addresses.push(bytes.as_ptr().addr());
                    bytes[0] = index as u8;
                    bytes[1] = 0;
                })
                .ok_or("no lease")?;
            leases.push(shard.claim(lease).err().ok_or("lease consumed")?);
            tokens.push(token);
        }
        addresses.sort_unstable();
        let strides = addresses.windows(2).map(|pair| pair[1] - pair[0]);
        let min = strides.clone().min().ok_or("no stride")?;
        let max = strides.max().ok_or("no stride")?;
        let stale = previous.drain(..).filter(|token| token.complete(0)).count();
        let start = std::time::Instant::now();
        let before = ALLOCS.get();
        while let Some(lease) = leases.pop() {
            shard.detach(lease);
        }
        let allocations = ALLOCS.get() - before;
        elapsed += start.elapsed();
        let waiting = poll_batch(&mut shard, cells);
        let mut accepted = 0;
        for index in 0..cells {
            let i = (index + round) % cells;
            accepted += usize::from(tokens[i].complete(i as u64));
        }
        let first = poll_batch(&mut shard, cells);
        let reuse = shard.acquire(reap, |_| {}).is_some();
        let last = poll_batch(&mut shard, cells);
        println!(
            "{min} {max} {stale} {allocations} {waiting:?} {accepted} {first:?} {reuse} {last:?} {} {} {}",
            shard.pending(),
            CALLS.get(),
            DIFFERENCE.get()
        );
        std::mem::swap(&mut tokens, &mut previous);
    }
    if timing {
        eprintln!("{} detachments in {elapsed:?}", cells * rounds);
    }
    Ok(())
}

pub fn inspect(args: &[&str]) -> Result<()> {
    match args {
        ["admit", bytes, cells, limit, width] => {
            let admitted = PulseWorkerShard::admit_batch(
                bytes.parse()?,
                cells.parse()?,
                limit.parse()?,
                width.parse()?,
            );
            println!("{}", admitted.is_some());
            Ok(())
        }
        ["shared", width, delay, first] => shared(width.parse()?, delay.parse()?, first.parse()?),
        ["tickets", width, rounds, answer] => {
            tickets(width.parse()?, rounds.parse()?, answer.parse()?)
        }
        ["storm", bytes, cells, rounds, timing] => storm(
            bytes.parse()?,
            cells.parse()?,
            rounds.parse()?,
            timing.parse()?,
        ),
        _ => Err("unknown escrow operation".into()),
    }
}
