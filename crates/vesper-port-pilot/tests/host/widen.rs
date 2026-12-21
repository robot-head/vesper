//! Call the widening ABI and isolate each counter interval with a mutex.
#![cfg(feature = "vesper-port")]
mod verdict;
use std::sync::Mutex;
use verdict::observe;
use vesper_port_pilot::widen::{self, Bank, Fabric, Graph, Pt, repr};

/// The library's allocation counter is global: tests that allocate take
/// turns, so each can check that it freed everything it made.
static LIVE: Mutex<()> = Mutex::new(());

fn settled(f: impl FnOnce()) -> i64 {
    let _turn = LIVE.lock().unwrap_or_else(|e| e.into_inner());
    let before = widen::live_allocations();
    f();
    widen::live_allocations() - before
}

observe!(f32_scalars_cross_in_float_registers, trace, {
    trace.push(widen::scale(1.5, 2.0));
    trace.push(widen::scale(0.1, 3.0));
    trace.push(widen::scale(-0.0, 1.0));
    trace.push(widen::scale(f32::NAN, 1.0));
    trace.push(widen::scale(f32::MAX, 2.0));
    trace.push(widen::halve(0.0));
    trace.push(widen::halve(3.0));
    trace.push(widen::halve(f32::MIN_POSITIVE).map(f32::to_bits));
});

observe!(f32_slices_and_sequences, trace, {
    let delta = settled(|| {
        trace.push(widen::total(&[1.0, 2.5, -0.5]));
        trace.push(widen::total(&[]));
        let big = (0..1000).map(|i| i as f32 * 0.125).collect::<Vec<_>>();
        trace.push(widen::total(&big));
        trace.push(widen::ramp(4, 0.25));
        trace.push(widen::ramp(0, 1.0));
    });
    trace.push(delta);
});

observe!(f32_mirror_fields_are_lent_in_place, trace, {
    let mut p = repr::Pt::from_value(&Pt {
        x: -1.5,
        y: 2.0,
        tag: 7,
    });
    trace.push(widen::pt_norm1(&p));
    widen::pt_nudge(&mut p, 0.5);
    trace.push(p.to_value());
    trace.push(p.x.get());
});

observe!(handles_own_sequences_of_handles, trace, {
    let delta = settled(|| {
        let mut f = Fabric::new(3, 4);
        trace.push(f.len());
        trace.push(f.as_ref().files().len());
        trace.push(f.as_ref().names().len());
        let last = f.pop().unwrap();
        trace.push(last.read(1));
        trace.push(f.len());
        drop(last);
        drop(f);
        let mut e = Fabric::new(1, 1);
        trace.push(e.pop().is_some());
        trace.push(e.pop().is_none());
        trace.push(e.as_ref().files().len());
    });
    trace.push(delta);
    trace.push(settled(|| {
        for _ in 0..200 {
            let _ = Fabric::new(4, 8);
        }
    }));
});

observe!(
    a_graph_of_boxed_objects_lives_in_vesper_across_calls,
    trace,
    {
        let delta = settled(|| {
            let mut g = Graph::new(2, 2, true);
            trace.push(g.run(1));
            trace.push(g.run(2));
            trace.push(g.run(5));
            trace.push(g.run(7));
            trace.push(g.runs());
            trace.push(g.as_ref().procs().len());
            trace.push(g.as_ref().tail().map(|t| t.is_present()));
            trace.push(Graph::new(1, 0, false).as_ref().tail().is_none());
        });
        trace.push(delta);
        trace.push(settled(|| {
            for n in 0..100 {
                let mut g = Graph::new(3, n, n % 2 == 0);
                for x in 0..n as i64 {
                    let _ = g.run(x);
                }
            }
        }));
    }
);

observe!(in_handles_are_lent_without_a_copy, trace, {
    let delta = settled(|| {
        let mut b = Bank::new(10, 4);
        trace.push(b.read(2));
        trace.push(b.read(9));
        b.write(1, 99);
        trace.push(widen::bank_read(&b, 1));
        trace.push(b.as_ref().regs().to_vec());
        // Reading in place leaves the handle as it was.
        trace.push(b.as_ref().regs().len());
        for i in 0..1000 {
            trace.push(b.read(i % 4));
        }
        trace.push(b.as_ref().regs().len());
    });
    trace.push(delta);
});

observe!(graph_drops_owned_sequence_elements_last_to_first, trace, {
    // Observe the two Gain destructors. Keep the intervening Delay's real
    // destructor so the allocation counter also checks its nested buffer.
    static ORDER: Mutex<Vec<u64>> = Mutex::new(Vec::new());
    extern "C" fn record_gain(value: *const u64) {
        // SAFETY: only the two Gain boxes use this drop slot. Their payload
        // is a single word, still live until this callback returns.
        let gain = unsafe { value.read() };
        ORDER.lock().unwrap_or_else(|e| e.into_inner()).push(gain);
    }
    unsafe extern "C" {
        fn vesper_widen_graph_new(result: *mut u64, k: i64, n: i64, tail: i64) -> i64;
        fn vesper_widen_Graph_drop(value: *mut u64) -> i64;
    }
    let delta = settled(|| {
        const GRAPH_WORDS: usize = 4;
        const PROCS: usize = 0;
        let mut graph = [0_u64; GRAPH_WORDS];
        let drop_table = [record_gain as *const ()];
        // SAFETY: the ABI v3 constructor fills the four Graph words. The
        // first owns a sequence of one-word Box[dyn Proc] addresses. Only
        // the vtable pointer at the start of each Gain block is replaced.
        // No method is invoked, so only slot zero (drop) is read. The table
        // lives through the synchronous drop of this exclusively owned graph.
        unsafe {
            vesper_widen_graph_new(graph.as_mut_ptr(), 2, 4, 0);
            let procs = vesper_port_abi::seq_copy::<u64>(graph[PROCS]);
            let [first, _, last] = procs.as_slice() else {
                panic!("expected gain, delay, gain");
            };
            for block in [*first, *last] {
                (block as *mut u64).write(drop_table.as_ptr() as u64);
            }
            vesper_widen_Graph_drop(graph.as_mut_ptr());
        }
        trace.push(&*ORDER.lock().unwrap());
    });
    trace.push(delta);
});
