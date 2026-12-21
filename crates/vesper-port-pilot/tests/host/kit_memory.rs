//! Isolated from all other tests so the live allocation counts belong to one case.
mod verdict;
use verdict::observe;
use vesper_port_pilot::kit::patterns::TokenSlab;
use vesper_port_pilot::kit::*;

const CYCLES: u64 = 100_000;

observe!(handles_and_sequences_return_every_allocation, trace, {
    let baseline = live_allocations();
    // Fallthrough, break, return, Fail.
    for (stop_after, early) in [(4, false), (2, false), (2, true), (0, false)] {
        trace.push(nested_lengths(3, stop_after, early));
        trace.push(live_allocations() - baseline);
    }
    let mut slab = TokenSlab::new();
    for i in 0..CYCLES {
        let mut c = Counter::new();
        c.record(i);
        c.record(1);
        trace.push(c.hits().len());
        c.reset();
        c.record(2);
        // The negative control withholds a real Vesper destructor. The
        // same observer and Vesper verdict run on both builds.
        #[cfg(feature = "vesper-port-divergent")]
        std::mem::forget(c);
        #[cfg(not(feature = "vesper-port-divergent"))]
        drop(c);
        trace.push(squares(3).len());
        let mut xs = vec![1];
        push_squares(&mut xs, 2);
        trace.push(xs.len());
        let _ = Tree::build(2).sum();
        drop(Tree::build(1));
        let _ = Ticket::open(i).close();
        slab.push(i);
        if i % 2 == 1 {
            slab.pop();
            slab.pop();
        }
        trace.push(plan_sends(1, 1, 1).len());
        trace.push(greet("x").len());
        let mut s = String::from("a");
        shout(&mut s);
        let mut note = Note::new("n");
        note.append("ote");
        note.clear();
        note.append("again");
        drop(note);
        let mut kept = note_adopt(String::from("kept"));
        kept.append("!");
        drop(kept);
    }
    drop(slab);
    trace.push(live_allocations() - baseline);
});
