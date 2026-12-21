//! Native activation checkpoints on real `vesper-fiber-abi` fibers running
//! machine code from the Vesper encoders (x86_64 Linux here; AArch64 macOS and Linux in
//! CI): capture at a park, restore by re-execution onto a fresh stack,
//! resume to the same result, reject relocation under `SameAddress`, and
//! store checkpoints as Chrono snapshot epochs.

pub mod verdict;
use verdict::{Pairs, observe};
mod checkpoint_support;
use vesper_chrono::checkpoint::CHECKPOINT_MAGIC;
use vesper_chrono::{ActivationCheckpoint, CheckpointError, CheckpointLimits, ResumeTag};

observe!(image_round_trips_and_rejects_damage, facts, {
    let codecs = Pairs::default();

    let c = ActivationCheckpoint {
        fiber_id: 9,
        generation: 4,
        park: vesper_chrono::ParkPoint {
            evidence_depth: 2,
            op: 7,
            flags: 0,
            arg0: 8,
            arg1: 16,
        },
        data_at_park: vec![1, 2, 3, 0],
        data: vec![1, 2, 3, 4],
        stack: Some(vesper_chrono::StackShape {
            anchor: 0x7000_0000,
            words: vec![(0, 64), (8, -8)],
        }),
        journal: vec![vesper_chrono::JournalEntry {
            park: vesper_chrono::ParkPoint {
                evidence_depth: 1,
                op: 1,
                flags: 0,
                arg0: 0,
                arg1: 0,
            },
            data: vec![9; 4],
            tag: ResumeTag::Value,
            value: 0,
        }],
        image: Some(vec![7; 24]),
    };
    let limits = CheckpointLimits::default();
    let bytes = codecs.encode(&c);
    facts.count(bytes.len());
    facts.bytes(&bytes[..8]);
    facts.bytes(&CHECKPOINT_MAGIC);
    facts.push(codecs.decode(&bytes, &limits).unwrap());
    facts.push(c);
    for i in 0..bytes.len() {
        let mut bad = bytes.clone();
        bad[i] ^= 0x40;
        facts.flag(codecs.decode(&bad, &limits).is_err());
    }
    for n in 0..bytes.len() {
        facts.flag(codecs.decode(&bytes[..n], &limits).is_err());
    }
    let tight = CheckpointLimits {
        max_data_bytes: 3,
        ..limits
    };
    facts.push(codecs.decode(&bytes, &tight));
    facts.push(codecs.decode(&[0; 64], &limits));
    codecs.finish(&mut facts);
});

#[cfg(any(
    all(
        target_os = "linux",
        any(target_arch = "x86_64", target_arch = "aarch64")
    ),
    all(target_os = "macos", target_arch = "aarch64"),
    all(target_os = "windows", target_arch = "x86_64")
))]
mod native {
    use super::*;
    use std::rc::Rc;
    use vesper_chrono::checkpoint::{
        RecordedActivation, Step, capture_epoch, checkpoint_from_bundle,
    };
    use vesper_chrono::{
        AddressPolicy, Bundle, BundleKey, BundleLimits, FlightRecorder, RecorderConfig,
        RedactionPolicy, ReplaySession,
    };
    use vesper_fiber_abi::evidence::{EvidenceRegistry, EvidenceVector};
    use vesper_fiber_abi::{Fiber, Resumption};
    use vesper_native_encoder_tests::{fiber::Prototype, prototype};

    const ARG: u64 = 17;
    const INBOX: [u8; 8] = [3, 1, 4, 1, 5, 9, 2, 6];

    fn evidence() -> Rc<EvidenceVector> {
        let mut registry = EvidenceRegistry::new();
        prototype::pulse_read_evidence(&mut registry).unwrap().0
    }

    fn fiber(proto: &Prototype, arg: u64) -> Fiber {
        proto.spawn_pulse_read(arg, evidence()).unwrap()
    }

    fn parked(s: Step) -> RecordedActivation {
        match s {
            Step::Parked(a) => a,
            Step::Exited(e) => panic!("exited: {e:?}"),
        }
    }

    fn resume_value(a: RecordedActivation, value: u64) -> Step {
        let ev = a.parked().request().evidence;
        a.resume(Resumption::value(ev, value)).unwrap()
    }

    // Answer park 2 (the read): deliver the inbox, resume with its length.
    fn finish_read(reads: &mut verdict::Trace, mut a: RecordedActivation) -> u64 {
        reads.count(a.parked().request().op);
        reads.count(prototype::OP_READ);
        a.data_mut()[prototype::INBOX..prototype::INBOX + 8].copy_from_slice(&INBOX);
        let e = resume_value(a, 8).exited().unwrap();
        reads.flag(e.completed());
        e.result
    }

    #[cfg(target_os = "linux")]
    observe!(independent_stack_epochs_across_parks, facts, {
        let mut reads = verdict::Trace::default();

        use vesper_chrono::arena::{WriteTracking, probe_write_tracking};
        let proto = Prototype::load();
        let mut a = parked(RecordedActivation::start(fiber(&proto, ARG)).unwrap());
        let mut b = parked(RecordedActivation::start(fiber(&proto, ARG)).unwrap());
        let probe = probe_write_tracking()
            .into_iter()
            .find(|p| p.mechanism == WriteTracking::UserfaultfdWriteProtect)
            .unwrap();
        println!("{}", probe.detail);
        facts.flag(probe.exercised);
        if !probe.exercised {
            facts.flag(a.take_dirty_stack_pages().is_err());
            facts.flag(b.take_dirty_stack_pages().is_err());
            facts.flag(a.checkpoint().is_ok());
        } else {
            let page = vesper_fiber_abi::write_watch::page_size();
            let (lo, hi) = a.parked().fiber().stack_range();
            let pages = (hi - lo) as usize / page;
            let first = a.take_dirty_stack_pages().unwrap();
            facts.count(pages);
            facts.count(first.len());
            for p in first {
                facts.count(p);
            }

            facts.flag(a.take_dirty_stack_pages().unwrap().is_empty());
            facts.flag(!b.take_dirty_stack_pages().unwrap().is_empty());
        }
        // A rejected resumption returns the same stack and registration.
        let wrong = a.parked().request().evidence.wrapping_add(1);
        let mut a = a
            .resume(Resumption::value(wrong, 0))
            .unwrap_err()
            .activation;
        if probe.exercised {
            facts.flag(a.take_dirty_stack_pages().unwrap().is_empty());
        }
        let mut a = parked(resume_value(a, 0));
        if probe.exercised {
            facts.flag(!a.take_dirty_stack_pages().unwrap().is_empty());
            facts.flag(b.take_dirty_stack_pages().unwrap().is_empty());
        }
        let result = finish_read(&mut reads, a);
        let mut b = parked(resume_value(b, 0));
        if probe.exercised {
            facts.flag(!b.take_dirty_stack_pages().unwrap().is_empty());
        }
        facts.count(finish_read(&mut reads, b));
        facts.count(result);
        facts.append(&reads);
    });

    #[cfg(vesper_watch)]
    observe!(
        vesper_stack_watch_matches_rust_across_parks_and_replay,
        facts,
        {
            let mut reads = verdict::Trace::default();

            const REQUIRE_WATCH: &str = "VESPER_REQUIRE_UFFD";
            let proto = Prototype::load();
            let make = || fiber(&proto, ARG);
            let mut rust = parked(RecordedActivation::start(make()).unwrap());
            let mut port = parked(RecordedActivation::start_vesper(make()).unwrap());
            facts.flag(std::env::var_os(REQUIRE_WATCH).is_some());
            let pages = (rust.take_dirty_stack_pages(), port.take_dirty_stack_pages());
            facts.flag(pages.0.is_ok());
            facts.flag(pages.1.is_ok());
            let available = match pages {
                (Ok(a), Ok(b)) => {
                    facts.count(a.len());
                    facts.push(a);
                    facts.push(b);
                    true
                }
                (Err(a), Err(b)) => {
                    eprintln!("userfaultfd stack tracking unavailable. Rust {a}, Vesper {b}");
                    false
                }
                _ => false,
            };
            let wrong = port.parked().request().evidence.wrapping_add(1);
            let mut port = port
                .resume(Resumption::value(wrong, 0))
                .unwrap_err()
                .activation;
            let mut rust = parked(resume_value(rust, 0));
            if available {
                facts.flag(port.take_dirty_stack_pages().unwrap().is_empty());
            }
            let mut port = parked(resume_value(port, 0));
            let checkpoint = port.checkpoint().unwrap();
            let mut replay = checkpoint
                .restore_vesper(make(), AddressPolicy::Reexecuted)
                .unwrap()
                .activation;
            if available {
                let resumed = rust.take_dirty_stack_pages().unwrap();
                facts.count(resumed.len());
                facts.push(port.take_dirty_stack_pages().unwrap());
                facts.push(resumed);
                facts.flag(!replay.take_dirty_stack_pages().unwrap().is_empty());
                facts.flag(replay.take_dirty_stack_pages().unwrap().is_empty());
            } else {
                facts.flag(port.take_dirty_stack_pages().is_err());
                facts.flag(replay.take_dirty_stack_pages().is_err());
            }
            let expected = finish_read(&mut reads, rust);
            facts.count(finish_read(&mut reads, port));
            facts.count(expected);
            facts.count(finish_read(&mut reads, replay));
            facts.count(expected);
            facts.append(&reads);
        }
    );

    observe!(restore_by_reexecution_resumes_to_the_same_result, facts, {
        let codecs = Pairs::default();
        let mut reads = verdict::Trace::default();

        let proto = Prototype::load();
        let expected = prototype::expected_pulse_read(ARG, 1001, &INBOX);

        // Live run, checkpointing at both parks.
        let a = parked(RecordedActivation::start(fiber(&proto, ARG)).unwrap());
        facts.count(a.parked().request().op);
        facts.count(prototype::OP_YIELD);
        let c1 = codecs.round_trip(a.checkpoint().unwrap());
        let a = parked(resume_value(a, 0));
        let c2 = codecs.round_trip(a.checkpoint().unwrap());
        facts.count(c2.journal.len());
        facts.flag(c2.stack.is_some());

        // The original is still live, so a fresh stack is elsewhere:
        // a same-address restore is rejected as a relocation.
        let err = c2
            .restore(fiber(&proto, ARG), AddressPolicy::SameAddress)
            .unwrap_err();
        facts.push(err);

        // Re-execution onto a fresh stack, then resume: same result.
        let r = c2
            .restore(fiber(&proto, ARG), AddressPolicy::Reexecuted)
            .unwrap();
        facts.count(r.stack_displacement.unsigned_abs());
        facts.bytes(&r.activation.checkpoint().unwrap().data);
        facts.bytes(&c2.data);
        facts.count(finish_read(&mut reads, r.activation));
        facts.count(expected);

        // From the first park, replaying both answers.
        let r = c1
            .restore(fiber(&proto, ARG), AddressPolicy::Reexecuted)
            .unwrap();
        facts.count(finish_read(
            &mut reads,
            parked(resume_value(r.activation, 0)),
        ));
        facts.count(expected);

        // The live activation finishes to the same result too.
        facts.count(finish_read(&mut reads, a));
        facts.count(expected);
        codecs.finish(&mut facts);
        facts.append(&reads);
    });

    observe!(
        vesper_replay_rejects_divergence_and_resumes_the_rebuilt_park,
        facts,
        {
            let codecs = Pairs::default();

            let proto = Prototype::load();
            let a = parked(RecordedActivation::start(fiber(&proto, ARG)).unwrap());
            let mut a = parked(resume_value(a, 0));
            a.data_mut()[prototype::INBOX..prototype::INBOX + INBOX.len()].copy_from_slice(&INBOX);
            let c = codecs.round_trip(a.checkpoint().unwrap());
            let mut rejection = |wrong: &ActivationCheckpoint| {
                let reference = wrong
                    .restore(fiber(&proto, ARG), AddressPolicy::Reexecuted)
                    .unwrap_err();
                let observed = wrong
                    .restore_vesper(fiber(&proto, ARG), AddressPolicy::Reexecuted)
                    .unwrap_err();
                facts.push(observed);
                facts.push(reference);
            };

            let mut changed = c.clone();
            changed.journal[0].park.arg1 ^= 1;
            rejection(&changed);
            let mut changed = c.clone();
            changed.journal[0].data.push(1);
            rejection(&changed);
            let mut changed = c.clone();
            changed.generation ^= 1;
            rejection(&changed);
            let mut changed = c.clone();
            changed.data_at_park[0] ^= 1;
            rejection(&changed);
            let mut changed = c.clone();
            changed.stack.as_mut().unwrap().words.clear();
            rejection(&changed);

            // The captured activation remains live, forcing stack relocation.
            facts.push(
                c.restore_vesper(fiber(&proto, ARG), AddressPolicy::SameAddress)
                    .unwrap_err(),
            );
            let rebuilt = c
                .restore_vesper(fiber(&proto, ARG), AddressPolicy::Reexecuted)
                .unwrap();
            facts.count(rebuilt.stack_displacement.unsigned_abs());
            facts.bytes(rebuilt.activation.parked().data());
            facts.bytes(a.parked().data());
            let observed = resume_value(rebuilt.activation, INBOX.len() as u64)
                .exited()
                .unwrap();
            let live = resume_value(a, INBOX.len() as u64).exited().unwrap();
            facts.count(observed.result);
            facts.count(live.result);
            facts.flag(observed.completed());
            codecs.finish(&mut facts);
        }
    );

    observe!(divergent_or_unsuitable_restores_are_rejected, facts, {
        let codecs = Pairs::default();
        let mut reads = verdict::Trace::default();

        let proto = Prototype::load();
        let a = parked(RecordedActivation::start(fiber(&proto, ARG)).unwrap());
        let a = parked(resume_value(a, 0));
        let c = codecs.round_trip(a.checkpoint().unwrap());

        // The journal names a different park than the code reaches.
        let mut wrong = c.clone();
        wrong.journal[0].park.op ^= 0xff;
        facts.push(
            wrong
                .restore(fiber(&proto, ARG), AddressPolicy::Reexecuted)
                .unwrap_err(),
        );
        // A checkpoint that claims a different data frame.
        let mut wrong = c.clone();
        wrong.data_at_park[0] ^= 1;
        facts.push(
            wrong
                .restore(fiber(&proto, ARG), AddressPolicy::Reexecuted)
                .unwrap_err(),
        );
        // A journal longer than the run: the fiber exits first.
        let mut wrong = c.clone();
        for _ in 0..2 {
            let mut e = wrong.journal[0].clone();
            e.park = c.park;
            e.value = 8;
            wrong.journal.push(e);
        }
        facts.push(
            wrong
                .restore(fiber(&proto, ARG), AddressPolicy::Reexecuted)
                .unwrap_err(),
        );
        // An evidence depth the fresh vector does not have.
        let mut wrong = c.clone();
        wrong.journal[0].park.evidence_depth = 9;
        facts.flag(
            wrong
                .restore(fiber(&proto, ARG), AddressPolicy::Reexecuted)
                .is_err(),
        );
        // Limitation: the entry argument lives in registers and non-pointer
        // stack words, which the public API does not expose, so restoring
        // onto a fiber with a different argument is NOT detected; it then
        // resumes to a different result. Callers must supply the same code
        // and argument.
        let r = c
            .restore(fiber(&proto, ARG + 1), AddressPolicy::Reexecuted)
            .unwrap();
        facts.count(finish_read(&mut reads, r.activation));
        facts.count(prototype::expected_pulse_read(ARG, 1001, &INBOX));
        // The original is unaffected by every failed restore.
        facts.count(finish_read(&mut reads, a));
        facts.count(prototype::expected_pulse_read(ARG, 1001, &INBOX));
        codecs.finish(&mut facts);
        facts.append(&reads);
    });

    // A completion delivered at the captured park, before the checkpoint,
    // is restored too.
    observe!(deliveries_made_at_the_captured_park_are_restored, facts, {
        let codecs = Pairs::default();

        let proto = Prototype::load();
        let a = parked(RecordedActivation::start(fiber(&proto, ARG)).unwrap());
        let mut a = parked(resume_value(a, 0));
        a.data_mut()[prototype::INBOX..prototype::INBOX + 8].copy_from_slice(&INBOX);
        let c = codecs.round_trip(a.checkpoint().unwrap());
        facts.bytes(&c.data);
        facts.bytes(&c.data_at_park);
        let r = c
            .restore(fiber(&proto, ARG), AddressPolicy::Reexecuted)
            .unwrap();
        // Resume without delivering again: the restored frame holds the inbox.
        let restored = resume_value(r.activation, 8).exited().unwrap().result;
        let live = resume_value(a, 8).exited().unwrap().result;
        facts.count(restored);
        facts.count(live);
        facts.count(live);
        facts.count(prototype::expected_pulse_read(ARG, 1001, &INBOX));
        codecs.finish(&mut facts);
    });

    // Record the run in a flight log, store the park-2 checkpoint as a
    // snapshot epoch, seal and reopen the bundle, restore from the epoch and
    // replay the recorded suffix: the result equals the live run.
    observe!(
        checkpoint_epoch_plus_recorded_suffix_equals_live_run,
        facts,
        {
            let codecs = Pairs::default();

            const EFFECT_ASYNC: u16 = 1;
            const EFFECT_NET: u16 = 2;
            let proto = Prototype::load();
            let mut rec = FlightRecorder::new(RecorderConfig {
                snapshot_image_bytes: 4096,
                ..RecorderConfig::small()
            })
            .unwrap();
            let a = parked(RecordedActivation::start(fiber(&proto, ARG)).unwrap());
            let id = a.parked().fiber_id();
            rec.record_effect(id, 10, EFFECT_ASYNC, 0, &0u64.to_le_bytes())
                .unwrap();
            let mut a = parked(resume_value(a, 0));
            let epoch =
                capture_epoch(&mut rec, 20, &codecs.round_trip(a.checkpoint().unwrap())).unwrap();
            let mut payload = 8u64.to_le_bytes().to_vec();
            payload.extend_from_slice(&INBOX);
            rec.record_effect(id, 30, EFFECT_NET, 0, &payload).unwrap();
            a.data_mut()[prototype::INBOX..prototype::INBOX + 8].copy_from_slice(&INBOX);
            let live = resume_value(a, 8).exited().unwrap().result;

            let key = BundleKey::new([5; 32]);
            let bytes = Bundle::export(&rec, &RedactionPolicy::new(), b"", &key).unwrap();
            let session =
                ReplaySession::open_bundle(&bytes, &key, &BundleLimits::default()).unwrap();
            let (start, c) =
                checkpoint_from_bundle(session.bundle(), epoch, &CheckpointLimits::default())
                    .unwrap();
            let mut r = c
                .restore(fiber(&proto, ARG), AddressPolicy::Reexecuted)
                .unwrap()
                .activation;
            let mut result = None;
            for ev in session.bundle().events().filter(|e| e.lamport_seq > start) {
                facts.count(ev.effect_id);
                let value = u64::from_le_bytes(ev.payload[..8].try_into().unwrap());
                r.data_mut()[prototype::INBOX..prototype::INBOX + 8]
                    .copy_from_slice(&ev.payload[8..]);
                match resume_value(r, value) {
                    Step::Exited(e) => {
                        result = Some(e.result);
                        break;
                    }
                    Step::Parked(next) => r = next,
                }
            }
            facts.push(result);
            facts.push(Some(live));
            facts.count(epoch);
            let error =
                checkpoint_from_bundle(session.bundle(), epoch + 7, &CheckpointLimits::default())
                    .unwrap_err();
            facts.push(&error);
            if let CheckpointError::NoSuchEpoch(id) = error {
                facts.count(id);
            }
            let _ = session.close();
            codecs.finish(&mut facts);
        }
    );
}
