//! Raw software-NIC transitions, auditor snapshots and Rust model results.
#[path = "../common/mod.rs"]
mod common;
pub mod observations;

use common::{Echo, Rng, random_fault, random_packet};
use observations::Trace;
use std::path::PathBuf;
use vesper_warp_umem::{
    LOCATIONS, Location, SoftNic, SoftNicMode, SoftXsk, TransitionKind, UmemAuditor, UmemConfig,
    XdpNic, XdpUmemAccounting,
};

const ALL_KINDS: [TransitionKind; 21] = [
    TransitionKind::NicPullFill,
    TransitionKind::NicDeliver,
    TransitionKind::Harvest,
    TransitionKind::HarvestReject,
    TransitionKind::Recycle,
    TransitionKind::RejectToFree,
    TransitionKind::RecycleToFree,
    TransitionKind::TurnAround,
    TransitionKind::AllocTx,
    TransitionKind::AbandonTx,
    TransitionKind::Submit,
    TransitionKind::NicConsumeTx,
    TransitionKind::NicComplete,
    TransitionKind::CompleteLeased,
    TransitionKind::CompleteRetired,
    TransitionKind::CompleteLeaked,
    TransitionKind::Retire,
    TransitionKind::Replenish,
    TransitionKind::LeakRx,
    TransitionKind::LeakTx,
    TransitionKind::LeakInFlight,
];

fn root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../lean")
}

fn lean_source() -> String {
    std::fs::read_to_string(root().join("WarpUmem.lean")).expect("lean/WarpUmem.lean")
}

#[test]
fn lean_and_rust_vocabularies_agree() {
    let mut trace = Trace::default();
    trace.bytes(lean_source().as_bytes());
    for kind in ALL_KINDS {
        let (from, to) = kind.endpoints();
        for name in [kind.lean_name(), from.lean_name(), to.lean_name()] {
            trace.bytes(name.as_bytes());
        }
    }
    for location in LOCATIONS {
        trace.bytes(location.lean_name().as_bytes());
    }
    trace.verdict("lean/vocabulary");
}

fn render(acc: &XdpUmemAccounting) -> String {
    LOCATIONS
        .iter()
        .map(|l| acc.get(*l).to_string())
        .collect::<Vec<_>>()
        .join(" ")
}

struct Recorded {
    frames: u32,
    trace: Vec<TransitionKind>,
    /// (number of transitions recorded, auditor counts at that moment).
    snapshots: Vec<(usize, XdpUmemAccounting)>,
}

/// A randomized run with faults and backpressure, ending with deliberately
/// dropped owners so that the leak transitions appear too.
fn record(seed: u64, steps: u32) -> Recorded {
    let mode = if seed.is_multiple_of(2) {
        SoftNicMode::Loopback
    } else {
        SoftNicMode::Scripted
    };
    observations::collect("echo trace", || {
        let mut rng = Rng(seed);
        let frames = 24 + rng.below(24) as u32;
        let cfg = UmemConfig {
            frame_count: frames,
            frame_size: 2048,
            headroom: 128,
            fill_size: frames.next_power_of_two(),
            rx_size: 8,
            tx_size: 4,
            completion_size: 4,
        };
        let mut xsk = SoftNic::xsk(cfg, mode).unwrap();
        xsk.backend_mut().enable_trace();
        let mut auditor = UmemAuditor::new();
        let mut snapshots = Vec::new();
        let mut snap = |x: &mut SoftXsk, snapshots: &mut Vec<_>| {
            let acc = auditor.counts(x).expect("structurally consistent");
            snapshots.push((x.backend().trace().len(), acc));
        };
        snap(&mut xsk, &mut snapshots);
        xsk.replenish_fill(frames / 2);
        snap(&mut xsk, &mut snapshots);
        let mut echo = Echo::new(frames as usize);
        for _ in 0..steps {
            for _ in 0..rng.below(3) {
                let packet = random_packet(&mut rng, 900);
                xsk.backend_mut().queue_ingress(packet);
            }
            if rng.chance(15) {
                let fault = random_fault(&mut rng);
                xsk.backend_mut().inject(fault);
            }
            xsk.backend_mut().step();
            snap(&mut xsk, &mut snapshots);
            let mut check = |x: &mut SoftXsk| snap(x, &mut snapshots);
            echo.step(&mut xsk, &mut rng, &mut check);
        }
        // Deliberate leaks: a harvested frame, a staged frame and leases.
        // Drain completions first so fill buffers and frames are available.
        for _ in 0..8 {
            xsk.backend_mut().step();
            xsk.harvest_completions(u32::MAX);
            xsk.replenish_fill(u32::MAX);
        }
        loop {
            match xsk.harvest_rx() {
                Ok(Some(frame)) => xsk.recycle_to_fill_ring(frame).unwrap(),
                Ok(None) => break,
                Err(_) => {}
            }
        }
        for _ in 0..3 {
            observations::sample("delivery", &xsk.backend_mut().deliver(&[1; 64]));
        }
        let mut harvested = Vec::new();
        while harvested.len() < 2 {
            match xsk.harvest_rx() {
                Ok(Some(frame)) => harvested.push(frame),
                Ok(None) => panic!("deliveries pending"),
                Err(_) => {}
            }
        }
        let staged = xsk
            .turn_around_tx_in_place(harvested.pop().unwrap(), 8)
            .unwrap();
        drop(staged);
        drop(harvested);
        // A lease dropped before its transmit completes.
        let third = loop {
            match xsk.harvest_rx() {
                Ok(Some(frame)) => break frame,
                Ok(None) => panic!("third delivery pending"),
                Err(_) => {}
            }
        };
        let tx = xsk.turn_around_tx_in_place(third, 16).unwrap();
        drop(
            xsk.submit_paced_tx(tx, 1 << 40, 0)
                .expect("tx ring drained"),
        );
        snap(&mut xsk, &mut snapshots);
        echo.leases.truncate(echo.leases.len() / 2); // drops the rest
        for _ in 0..6 {
            xsk.backend_mut().step();
            xsk.harvest_completions(u32::MAX);
            snap(&mut xsk, &mut snapshots);
        }
        echo.drain(&mut xsk);
        snap(&mut xsk, &mut snapshots);
        let trace = xsk
            .backend_mut()
            .take_trace()
            .into_iter()
            .map(|t| t.kind)
            .collect();
        Recorded {
            frames,
            trace,
            snapshots,
        }
    })
}

/// Rust count-model replay against the auditor, without Lean.
#[test]
fn rust_count_model_replays_the_audited_runs() {
    let mut trace = Trace::default();
    let mut kinds_seen = std::collections::HashSet::new();
    for seed in 1..=6u64 {
        let run = record(0xa5a5_0000 + seed, 300);
        let mut model = XdpUmemAccounting::new(run.frames);
        let mut applied = 0;
        trace.words(&[run.snapshots.len() as u64]);
        for (at, acc) in &run.snapshots {
            while applied < *at {
                model.apply(run.trace[applied]).expect("real transition");
                kinds_seen.insert(run.trace[applied]);
                applied += 1;
            }
            trace.bytes(render(&model).as_bytes());
            trace.bytes(render(acc).as_bytes());
            trace.words(&[model.sum(), acc.sum(), run.frames.into()]);
        }
        let last = run.snapshots.last().unwrap().1;
        trace.words(&[last.get(Location::Leaked).into()]);
        trace.bytes(format!("{:?}", last.check_conservation()).as_bytes());
    }
    for kind in ALL_KINDS {
        trace.bytes(kind.lean_name().as_bytes());
        trace.words(&[u64::from(kinds_seen.contains(&kind))]);
    }
    let mut empty = XdpUmemAccounting::new(1);
    trace.bytes(format!("{:?}", empty.apply(TransitionKind::Harvest)).as_bytes());
    trace.verdict("lean/snapshots");
}

#[test]
fn lean_model_matches_rust_accounting() {
    if std::env::var_os("VESPER_LEAN").is_none() {
        eprintln!("VESPER_LEAN unset; Lean executable-model differential skipped");
        return;
    }
    let mut input = String::new();
    let mut expected = String::new();
    let mut checkpoints = 0;
    for seed in 1..=4u64 {
        let run = record(0x5eed_0000 + seed, 250);
        input.push_str(&format!("init {}\n", run.frames));
        expected.push_str(&render(&XdpUmemAccounting::new(run.frames)));
        expected.push('\n');
        let mut snaps = run.snapshots.iter().peekable();
        let mut model = XdpUmemAccounting::new(run.frames);
        for (i, kind) in run.trace.iter().enumerate() {
            input.push_str(kind.lean_name());
            input.push('\n');
            model.apply(*kind).unwrap();
            // Only lines at snapshot points carry the auditor's counts; the
            // rest carry the Rust count model's.
            let mut line = render(&model);
            while let Some((at, acc)) = snaps.peek() {
                if *at == i + 1 {
                    line = render(acc);
                    checkpoints += 1;
                    snaps.next();
                } else if *at <= i {
                    snaps.next();
                } else {
                    break;
                }
            }
            expected.push_str(&line);
            expected.push('\n');
        }
    }
    let mut trace = Trace::default();
    trace.bytes(lean_source().as_bytes());
    trace.bytes(&std::fs::read(root().join("WarpUmem/Fixture.lean")).expect("Lean fixture"));
    trace.bytes(
        std::env::temp_dir()
            .to_str()
            .expect("UTF-8 scratch path")
            .as_bytes(),
    );
    trace.words(&[checkpoints]);
    trace.bytes(input.as_bytes());
    trace.bytes(expected.as_bytes());
    eprintln!(
        "{} model responses and {checkpoints} auditor checkpoints",
        expected.lines().count()
    );
    trace.verdict("lean/replay");
}
