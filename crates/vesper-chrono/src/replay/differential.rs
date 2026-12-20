//! Compare callback order, status, cursor commits and retained bundle contents.
use super::*;
use crate::bundle::{RecordedEvent, RecordedSnapshot};
use crate::redact::{RedactionEntry, RedactionTarget};
use std::cell::RefCell;

#[derive(Debug, PartialEq, Eq)]
enum Call {
    Initial,
    Restore(Vec<u8>),
    Models(u16),
    Apply(RecordedEvent),
}

#[derive(Default)]
struct Probe {
    calls: RefCell<Vec<Call>>,
    reject: Option<u64>,
}

impl Replayer for Probe {
    type State = u64;

    fn initial(&self) -> Self::State {
        self.calls.borrow_mut().push(Call::Initial);
        0
    }

    fn restore(&self, image: &[u8]) -> Result<Self::State, String> {
        self.calls.borrow_mut().push(Call::Restore(image.to_vec()));
        image
            .first()
            .copied()
            .map(u64::from)
            .ok_or_else(|| "invalid snapshot".into())
    }

    fn models(&self, effect: u16) -> bool {
        self.calls.borrow_mut().push(Call::Models(effect));
        effect == 1
    }

    fn apply(&self, state: &mut Self::State, event: &FlightEvent<'_>) -> Result<(), String> {
        self.calls
            .borrow_mut()
            .push(Call::Apply(RecordedEvent::from_event(event)));
        if event.effect_id == 1 {
            if self.reject == Some(event.lamport_seq) {
                return Err("rejected event".into());
            }
            *state += u64::from(event.payload[0]);
        }
        Ok(())
    }
}

fn recording(first_seq: u64, variant: u8) -> Bundle {
    let mut bundle = Bundle {
        first_seq,
        next_seq: 18,
        evicted_records: first_seq - 1,
        records: Vec::new(),
        snapshots: Vec::new(),
        redactions: Vec::new(),
        metadata: vec![7],
    };
    for seq in first_seq..bundle.next_seq {
        bundle.records.push(RecordedEvent {
            lamport_seq: seq,
            fiber_id: seq * 2,
            time_ns: seq * 3,
            effect_id: if seq.is_multiple_of(3) { 2 } else { 1 },
            op_tag: seq as u16,
            digest: variant == 1 && matches!(seq, 6 | 10),
            payload: vec![seq as u8; 4],
        });
    }
    if variant != 0 {
        for (epoch_id, start) in [(1, 3), (5, 8), (u32::MAX, 14)] {
            bundle.snapshots.push(RecordedSnapshot {
                epoch_id,
                start_lamport_seq: start,
                time_ns: start,
                image: if variant == 2 && start == 8 {
                    Vec::new()
                } else {
                    vec![start as u8]
                },
            });
        }
    }
    if variant == 3 {
        for target in [
            RedactionTarget::Snapshot { epoch_id: 5 },
            RedactionTarget::Snapshot { epoch_id: 5 },
            RedactionTarget::Snapshot { epoch_id: 6 },
            RedactionTarget::Snapshot { epoch_id: u32::MAX },
            RedactionTarget::Record { lamport_seq: 6 },
            RedactionTarget::Record { lamport_seq: 7 },
            RedactionTarget::Metadata,
        ] {
            bundle.redactions.push(RedactionEntry {
                target,
                offset: 0,
                len: 1,
            });
        }
    }
    if variant == 4 {
        // A caller can supply an in-memory bundle missing its final record.
        bundle.records.pop();
    }
    bundle
}

#[test]
fn borrowed_replay_matches_reference() {
    let mut cases = 0;
    for first in 1..=18 {
        for variant in 0..=4 {
            let bundle = recording(first, variant);
            let mut actual = ReplaySession::from_bundle(bundle.clone()).unwrap();
            let mut oracle = ReplaySession::from_bundle(bundle.clone()).unwrap();
            oracle.cursor = oracle.cursor_at_reference(bundle.next_seq);
            assert_eq!(actual.cursor(), oracle.cursor());
            for seq in (0..=bundle.next_seq + 1).chain([u64::MAX]) {
                for reject in [None, Some(4), Some(10)] {
                    let a = Probe {
                        reject,
                        ..Probe::default()
                    };
                    let b = Probe {
                        reject,
                        ..Probe::default()
                    };
                    for snapshots in [false, true] {
                        assert_eq!(
                            actual.state_at_from(&a, seq, snapshots),
                            oracle.state_at_from_reference(&b, seq, snapshots),
                            "first={first} variant={variant} seq={seq} snapshots={snapshots}"
                        );
                        assert_eq!(a.calls.take(), b.calls.take());
                        cases += 1;
                    }
                    assert_eq!(actual.seek(seq), oracle.seek_reference(seq));
                    assert_eq!(actual.cursor(), oracle.cursor());
                    assert_eq!(actual.step_back(&a), oracle.step_back_reference(&b));
                    assert_eq!(actual.cursor(), oracle.cursor());
                    assert_eq!(a.calls.take(), b.calls.take());
                    cases += 2;
                }
            }
            assert_eq!(actual.close(), bundle);
            assert_eq!(oracle.close(), bundle);
        }
    }
    println!("flip-gate differential differences=0 cases={cases}");
}
