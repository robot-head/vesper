pub mod observe;
use observe::Trace;
#[path = "../../workload/mod.rs"]
mod workload;
use vesper_simpulse::{Journal, Simulator};
use workload::{Digest, MIXED, Mix, drive};

fn run(trace: &mut Trace, seed: u64, tasks: u64, dispatches: u64, mix: Mix) {
    let mut sim = Simulator::new(seed);
    let mut d = Digest::new();
    drive(&mut sim, seed, tasks, dispatches, mix, &mut d);
    let json = sim.journal().to_json().unwrap();
    let mut replay = Simulator::replay(Journal::from_json(&json).unwrap()).unwrap();
    let mut again = Digest::new();
    drive(&mut replay, seed, tasks, dispatches, mix, &mut again);
    replay.finish_replay().unwrap();
    trace.words(&[seed, d.0, again.0, sim.journal().events.len() as u64]);
    trace.bytes(json.as_bytes());
}

#[test]
fn mixed_workload_outcomes_and_journal_bytes_match_the_rust_build() {
    let mut trace = Trace::default();
    run(&mut trace, 1, 8, 3000, MIXED);
    run(&mut trace, 0xdead_beef, 64, 5000, MIXED);
    run(&mut trace, u64::MAX, 3, 500, MIXED);
    trace.verdict("stress");
}
