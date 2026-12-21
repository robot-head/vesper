//! Flight ring: wire sizes, overwrite-oldest retention against a reference
//! model, typed rejection of bad input, snapshot slots.

pub mod verdict;
use verdict::observe;
#[cfg(vesper_port)]
use vesper_chrono::ring::vesper;
use vesper_chrono::wire::{self, ChronoLayouts, OP_TAG_DIGEST, ObligationHopWire};
use vesper_chrono::{EventHeader, FlightRecorder, RecorderConfig, TraceCursor};
use vesper_ffi::{Declaration, Endian, Field, Integer, Registry, WireType};

observe!(wire_layout_sizes_and_roundtrips, facts, {
    let l = ChronoLayouts::new();
    facts.count(l.header.size());
    facts.count(l.cursor.size());
    facts.count(wire::TRACE_CURSOR_BYTES);
    facts.count(l.hop.size());
    facts.count(wire::OBLIGATION_HOP_BYTES);
    facts.count(l.inout.size());
    facts.count(wire::INOUT_WRITE_BYTES);
    facts.count(l.obligation.size());
    facts.count(wire::OBLIGATION_RECORD_BYTES);
    let offsets: Vec<_> = l.header.fields().iter().map(|f| f.offset()).collect();
    facts.push(offsets);

    let header = EventHeader {
        lamport_seq: u64::MAX,
        fiber_id: 7,
        ipt_tsc_anchor: 0x0102_0304_0506_0708,
        effect_id: 0xABCD,
        op_tag: 0x8001,
        payload_byte_len: 99,
    };
    let mut bytes = [0u8; 32];
    header.encode(&l, &mut bytes).unwrap();
    facts.push(&bytes[16..24]);
    facts.push(EventHeader::decode(&l, &bytes).unwrap());
    facts.push(header);
    facts.flag(EventHeader::decode(&l, &bytes[..31]).is_err());

    let cursor = TraceCursor {
        epoch_id: 3,
        lamport_seq: 9,
    };
    let mut c = [0u8; 12];
    cursor.encode(&l, &mut c).unwrap();
    facts.push(TraceCursor::decode(&l, &c).unwrap());
    facts.push(cursor);

    let hop = ObligationHopWire {
        lamport_seq: 1,
        fiber_id: 2,
        source_span_id: 3,
        hop_kind_tag: 3,
    };
    let mut h = [0u8; 24];
    hop.encode(&l, &mut h).unwrap();
    facts.push(ObligationHopWire::decode(&l, &h).unwrap());
    facts.push(hop);
    h[22] = 1; // explicit padding must stay zero
    facts.flag(ObligationHopWire::decode(&l, &h).is_err());
});

// The size correction: the design's `ObligationHop` fields with natural
// alignment would need 3 implicit tail bytes, which wire layouts reject.
observe!(
    natively_aligned_obligation_hop_is_rejected_without_explicit_padding,
    facts,
    {
        let n = |bits| WireType::Integer(Integer::unsigned(bits, Endian::Native));
        let registry = Registry::new([Declaration::new(
            "ObligationHop",
            vec![
                Field::new("lamport_seq", n(64)),
                Field::new("fiber_id", n(64)),
                Field::new("source_span_id", n(32)),
                Field::new("hop_kind_tag", n(8)),
            ],
        )])
        .unwrap();
        let err = registry.compile("ObligationHop").unwrap_err();
        facts.push(err.kind);
    }
);

fn tiny() -> RecorderConfig {
    RecorderConfig {
        ring_bytes: 512,
        max_records: 10,
        max_payload: 64,
        snapshot_slots: 3,
        snapshot_image_bytes: 16,
    }
}

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
}

#[cfg(vesper_port)]
fn tiny_native() -> vesper::FlightRecorder {
    vesper::new_recorder(vesper::RecorderConfig {
        ring_bytes: tiny().ring_bytes as u64,
        max_records: tiny().max_records as u64,
        max_payload: tiny().max_payload as u64,
        snapshot_slots: tiny().snapshot_slots as u64,
        snapshot_image_bytes: tiny().snapshot_image_bytes as u64,
    })
    .unwrap()
}

#[cfg(vesper_port)]
observe!(
    digest_recording_reuses_state_across_tree_boundaries_and_rejections,
    facts,
    {
        use vesper_chrono::{Bundle, BundleKey, RedactionPolicy};

        const KEY: [u8; 32] = [11; 32];
        const LENGTHS: &[usize] = &[
            0, 1, 63, 64, 65, 1023, 1024, 1025, 2048, 2049, 4097, 65_537, 257, 0, 17,
        ];
        let mut rec = FlightRecorder::new(tiny()).unwrap();
        let mut native = tiny_native();
        let mut rng = Rng(0x8aee_0211_c680_bc87);
        for (step, &len) in LENGTHS.iter().enumerate() {
            let time = step as u64 + 1;
            let input: Vec<_> = (0..len).map(|_| rng.next() as u8).collect();
            let seq = rec.record_effect_digest(1, time, 3, 1, &input).unwrap();
            facts.count(vesper::record_effect_digest(&mut native, 1, time, 3, 1, &input).unwrap());
            facts.count(seq);
            let before = vesper::status(&native);
            facts.flag(
                vesper::record_effect_digest(&mut native, 1, time - 1, 3, 1, &input).is_err(),
            );
            facts.flag(
                vesper::record_effect_digest(&mut native, 1, time, 3, OP_TAG_DIGEST, &input)
                    .is_err(),
            );
            facts.push(vesper::status(&native));
            facts.push(before);
            let state = native.as_ref().hasher();
            facts.bytes(state.block().as_slice());
            facts.count(state.words().len());
            for w in state.words().iter() {
                facts.count(w);
            }
            facts.flag(state.stack().is_empty());
            let expected =
                Bundle::export(&rec, &RedactionPolicy::new(), b"", &BundleKey::new(KEY)).unwrap();
            facts.bytes(
                &vesper::export_recording(&native, &vesper::new_policy(), b"", &KEY).unwrap(),
            );
            facts.bytes(&expected);
        }
    }
);

observe!(overwrite_oldest_matches_reference_model, facts, {
    #[cfg(vesper_port)]
    const KEY: [u8; 32] = [7; 32];
    const SEEDS: u64 = 20;
    for seed in 1..=SEEDS {
        facts.count(seed);
        facts.flag(cfg!(vesper_port));
        let mut rng = Rng(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15));
        let mut rec = FlightRecorder::new(tiny()).unwrap();
        #[cfg(vesper_port)]
        let mut native = tiny_native();

        for step in 0..500u64 {
            let len = (rng.next() % 65) as usize;
            let payload: Vec<u8> = (0..len).map(|_| rng.next() as u8).collect();
            let fiber = rng.next() % 4;
            let tag = (rng.next() % 3) as u16;
            let seq = rec.record_effect(fiber, step, 1, tag, &payload).unwrap();
            #[cfg(vesper_port)]
            {
                use vesper_chrono::{Bundle, BundleKey, RedactionPolicy};
                facts.count(
                    vesper::record_effect(&mut native, fiber, step, 1, tag, &payload).unwrap(),
                );
                let status = vesper::status(&native);
                facts.count(status.first_retained);
                facts.count(status.bytes_used);
                facts.count(status.evicted);
                let expected =
                    Bundle::export(&rec, &RedactionPolicy::new(), b"", &BundleKey::new(KEY))
                        .unwrap();
                let bytes =
                    vesper::export_recording(&native, &vesper::new_policy(), b"", &KEY).unwrap();
                facts.bytes(&bytes);
                facts.bytes(&expected);
            }
            facts.count(seq);
            facts.bytes(&payload);
            facts.count(rec.first_retained_seq());
            facts.count(rec.bytes_used());
            facts.count(rec.evicted_records());
            facts.count(rec.len());
            for ev in rec.events() {
                facts.count(ev.lamport_seq);
                facts.bytes(ev.payload);
            }
        }
        if seed < SEEDS {
            facts.flush(stringify!(overwrite_oldest_matches_reference_model), true);
        }
    }
});

observe!(malformed_input_is_a_typed_error, facts, {
    let mut rec = FlightRecorder::new(tiny()).unwrap();
    facts.push(rec.record_effect(0, 0, 0xFFF0, 0, b"x"));
    facts.push(rec.record_effect(0, 0, 1, OP_TAG_DIGEST, b"x"));
    facts.push(rec.record_effect(0, 0, 1, 0, &[0; 65]));
    rec.record_effect(0, 10, 1, 0, b"x").unwrap();
    facts.push(rec.record_effect(0, 9, 1, 0, b"x"));
    facts.flag(
        rec.record_obligation_hop(0, 10, 1, vesper_chrono::HopKind::Leak, 0)
            .is_err(),
    );
    facts.push(rec.capture_snapshot(10, &[0; 17]));
    facts.push(
        FlightRecorder::new(RecorderConfig {
            ring_bytes: 64,
            ..tiny()
        })
        .err(),
    );
    facts.push(
        FlightRecorder::new(RecorderConfig {
            max_records: 0,
            ..tiny()
        })
        .err(),
    );
    facts.count(rec.len());
});

observe!(digest_records_and_snapshot_slots, facts, {
    let mut rec = FlightRecorder::new(tiny()).unwrap();
    rec.record_effect_digest(1, 0, 5, 2, b"a long secret outcome")
        .unwrap();
    let ev = rec.events().next().unwrap();
    facts.flag(ev.digest);
    facts.count(ev.op_tag);
    facts.bytes(ev.payload);
    facts.bytes(blake3::hash(b"a long secret outcome").as_bytes());
    for i in 0..5u8 {
        let epoch = rec.capture_snapshot(u64::from(i), &[i; 4]).unwrap();
        facts.count(epoch);
    }
    let snaps = rec.snapshots();
    facts.push(snaps.iter().map(|s| s.epoch_id).collect::<Vec<_>>());
    for s in &snaps {
        let marker = rec
            .events()
            .find(|e| e.lamport_seq == s.start_lamport_seq)
            .unwrap();
        facts.count(marker.effect_id);
        facts.bytes(marker.payload);
        facts.bytes(s.image);
    }
});
