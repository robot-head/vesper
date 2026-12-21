//! Reverse watchpoints against a linear-scan reference, with the number of
//! comparisons bounded by the binary searches' logarithmic depth; ordering
//! rejection and sorting with a recorded reason.

pub mod verdict;
use verdict::observe;
use vesper_chrono::{ChronoTimelineIndex, InOutWriteEvent, IngestOrder, SnapshotEpoch};

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
}

observe!(
    reverse_watch_agrees_with_linear_scan_in_logarithmic_probes,
    trace,
    {
        for (seed, n) in [(1u64, 10usize), (2, 1_000), (3, 50_000)] {
            let mut rng = Rng(seed.wrapping_mul(0x2545_f491_4f6c_dd1d));
            let places = 8;
            let mut index = ChronoTimelineIndex::new();
            let mut epochs = 0;
            let mut seq = 0u64;
            for i in 0..n {
                seq += 1 + rng.next() % 3;
                if i % 97 == 0 {
                    let epoch = SnapshotEpoch {
                        epoch_id: epochs + 1,
                        start_lamport_seq: seq,
                        arena_cow_offset: 0,
                    };
                    index.record_snapshot(epoch).unwrap();
                    epochs += 1;
                    trace.num(epoch.start_lamport_seq);
                    seq += 1;
                }
                let w = InOutWriteEvent {
                    lamport_seq: seq,
                    fiber_id: rng.next() % 4,
                    place_hash: rng.next() % places,
                    span_id: i as u32,
                };
                index.record_inout_write(w).unwrap();
                trace.num(w.lamport_seq);
                trace.num(w.fiber_id);
                trace.num(w.place_hash);
            }
            for _ in 0..2_000 {
                let place = rng.next() % (places + 1); // includes a never-written place
                let before = rng.next() % (seq + 2);
                let (got, probes) = index.find_last_writer_before_probed(place, before);
                trace.num(place);
                trace.num(before);
                trace.flag(got.is_some());
                if let Some((snap, write)) = got {
                    trace.flag(snap.is_some());
                    if let Some(s) = snap {
                        trace.count(s.epoch_id);
                        trace.num(s.start_lamport_seq);
                        trace.num(s.arena_cow_offset);
                    }
                    trace.num(write.lamport_seq);
                    trace.num(write.fiber_id);
                    trace.num(write.place_hash);
                    trace.count(write.span_id);
                }
                trace.count(probes);
            }
        }
    }
);

#[cfg(vesper_port)]
observe!(
    native_reverse_watch_matches_ordered_and_interleaved_places,
    trace,
    {
        use vesper_chrono::timeline::vesper;
        const COUNT: u32 = 50_000;
        const SNAP_INTERVAL: u32 = 97;
        const PLACES: u64 = 8;
        for pattern in 0..4 {
            let mut reference = ChronoTimelineIndex::new();
            let mut index = vesper::new_index();
            let mut rng = Rng(0x2545_f491_4f6c_dd1d);
            let place = |i: u64| match pattern {
                0 => i,
                1 => u64::MAX - i,
                2 => 0,
                _ => i % PLACES,
            };
            for i in 0..COUNT {
                let seq = u64::from(i) * 2 + 1;
                if i.is_multiple_of(SNAP_INTERVAL) {
                    let snap = vesper::SnapshotEpoch {
                        epoch_id: i,
                        start_lamport_seq: seq,
                        arena_cow_offset: seq - 1,
                    };
                    reference
                        .record_snapshot(SnapshotEpoch {
                            epoch_id: i,
                            start_lamport_seq: seq,
                            arena_cow_offset: seq - 1,
                        })
                        .unwrap();
                    trace.count(vesper::record_snapshot(&mut index, snap));
                    trace.count(vesper::record_snapshot(&mut index, snap));
                }
                let hash = place(u64::from(i));
                let event = vesper::InOutWriteEvent {
                    lamport_seq: seq,
                    place_hash: hash,
                    fiber_id: seq,
                    span_id: i,
                };
                reference
                    .record_inout_write(InOutWriteEvent {
                        lamport_seq: seq,
                        place_hash: hash,
                        fiber_id: seq,
                        span_id: i,
                    })
                    .unwrap();
                trace.count(vesper::record_inout_write(&mut index, event));
                if i.is_multiple_of(SNAP_INTERVAL) {
                    trace.count(vesper::record_inout_write(&mut index, event));
                    trace.count(vesper::record_inout_write(
                        &mut index,
                        vesper::InOutWriteEvent {
                            lamport_seq: seq - 1,
                            ..event
                        },
                    ));
                }
            }
            let view = index.as_ref();
            trace.count(view.write_count());
            trace.count(view.nodes().get((view.root() - 1) as usize).unwrap().height);
            for i in 0..2_000 {
                let key = rng.next() % u64::from(COUNT);
                let hash = if i % 5 == 0 { rng.next() } else { place(key) };
                let before = match i % 4 {
                    0 => key * 2 + 1,
                    1 => key * 2 + 2,
                    2 => u64::MAX,
                    _ => rng.next() % (u64::from(COUNT) * 2),
                };
                let result = vesper::find_last_writer_before_probed(&index, hash, before);
                let actual = result.found.then(|| {
                    (
                        result.has_snapshot.then_some(SnapshotEpoch {
                            epoch_id: result.snapshot.epoch_id,
                            start_lamport_seq: result.snapshot.start_lamport_seq,
                            arena_cow_offset: result.snapshot.arena_cow_offset,
                        }),
                        InOutWriteEvent {
                            lamport_seq: result.write.lamport_seq,
                            fiber_id: result.write.fiber_id,
                            place_hash: result.write.place_hash,
                            span_id: result.write.span_id,
                        },
                    )
                });
                trace.push(actual);
                trace.push(reference.find_last_writer_before(hash, before));
                trace.count(result.probes);
            }
        }
    }
);

fn w(seq: u64, place: u64) -> InOutWriteEvent {
    InOutWriteEvent {
        lamport_seq: seq,
        fiber_id: 0,
        place_hash: place,
        span_id: 0,
    }
}

observe!(
    unordered_input_is_rejected_or_sorted_with_a_reason,
    trace,
    {
        let unordered = vec![w(5, 1), w(2, 1), w(9, 2), w(7, 1)];
        trace.push(
            ChronoTimelineIndex::from_writes(unordered.clone(), IngestOrder::RequireOrdered)
                .unwrap_err(),
        );
        let index = ChronoTimelineIndex::from_writes(
            unordered,
            IngestOrder::SortWithReason("merged from two shard rings"),
        )
        .unwrap();
        let notes = index.ordering_notes();
        trace.count(notes.len());
        trace.push(notes[0].reason);
        trace.push((notes[0].moved, notes[0].total));
        trace.count(index.find_last_writer_before(1, 7).unwrap().1.lamport_seq);
        trace.push(
            ChronoTimelineIndex::from_writes(
                vec![w(3, 1), w(3, 2)],
                IngestOrder::SortWithReason("x"),
            )
            .unwrap_err(),
        );
        let ordered = ChronoTimelineIndex::from_writes(
            vec![w(1, 1), w(2, 1)],
            IngestOrder::SortWithReason("x"),
        )
        .unwrap();
        trace.flag(ordered.ordering_notes().is_empty());

        let mut index = ChronoTimelineIndex::new();
        let s = |epoch_id, start| SnapshotEpoch {
            epoch_id,
            start_lamport_seq: start,
            arena_cow_offset: 0,
        };
        index.record_snapshot(s(1, 10)).unwrap();
        trace.push(index.record_snapshot(s(2, 10)).unwrap_err());
        trace.push(index.record_snapshot(s(1, 11)).unwrap_err());
        trace.push(index.find_last_writer_before(1, 100));
    }
);
