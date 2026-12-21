//! Obligation lineage: monotonic ids, full chains with ancestry, single
//! terminal, leak and stall reporting, truncated logs, session leak detection.

pub mod verdict;
use verdict::observe;
use vesper_chrono::{
    Bundle, BundleKey, BundleLimits, FlightRecorder, HopKind, ObligationHop, ObligationLineage,
    RecorderConfig, RedactionPolicy, ReplaySession, leaked_sessions,
};

fn hop(seq: u64, kind: HopKind) -> ObligationHop {
    ObligationHop {
        lamport_seq: seq,
        fiber_id: seq % 3,
        source_span_id: seq as u32,
        kind,
    }
}

observe!(chains_ancestry_and_terminal_rules, facts, {
    let mut l = ObligationLineage::new();
    let txn = l.mint(1, 0, 10, None).unwrap();
    facts.count(txn);
    l.record(txn, hop(2, HopKind::SinkMove)).unwrap();
    l.record(txn, hop(3, HopKind::Projection { place_hash: 0xF1 }))
        .unwrap();
    let page = l.mint(4, 1, 11, Some(txn)).unwrap();
    facts.count(page);
    l.record(page, hop(5, HopKind::ChannelHandoff { to_fiber: 9 }))
        .unwrap();
    l.record(txn, hop(6, HopKind::UnpackDischarge)).unwrap();

    facts.push(l.record(txn, hop(7, HopKind::SinkMove)));
    facts.push(l.record(txn, hop(7, HopKind::UnpackDischarge)));
    facts.push(l.record(99, hop(7, HopKind::Leak)));
    facts.push(l.record(5, hop(7, HopKind::Mint { parent: None })));
    facts.push(l.record(3, hop(7, HopKind::Mint { parent: Some(3) })));
    facts.push(l.record(page, hop(6, HopKind::Leak)));

    // The page is still live: a stall. "Where did it come from?"
    facts.push(l.status(page).unwrap());
    facts.push(l.open_obligations());
    let p = l.provenance(page).unwrap();
    facts.push(p.evicted_ancestor);
    let ids: Vec<_> = p.chains.iter().map(|(id, c)| (*id, c.len())).collect();
    facts.push(ids);
    facts.count(p.hops().count());

    l.record(page, hop(8, HopKind::Leak)).unwrap();
    facts.push(l.status(page).unwrap());
    facts.push(l.leaked());
    facts.flag(l.open_obligations().is_empty());
    facts.flag(l.audit_complete());
});

observe!(
    exhausted_first_mint_fixes_the_truncated_window_base,
    facts,
    {
        let mut lineage = ObligationLineage::for_truncated_log();
        lineage.record(7, hop(1, HopKind::SinkMove)).unwrap();
        facts.push(lineage.record(u64::MAX, hop(2, HopKind::Mint { parent: None })));
        // The base is committed before checking the successor. The rejected
        // mint consumes neither sequence 2 nor the next automatic ID.
        facts.push(lineage.mint(2, 0, 1, None));
        facts.push(lineage.truncated().collect::<Vec<_>>());
        facts.push(lineage.open_obligations());
    }
);

observe!(
    truncated_maximum_id_preserves_successor_overflow_behavior,
    facts,
    {
        use std::panic::{AssertUnwindSafe, catch_unwind};
        let mut lineage = ObligationLineage::for_truncated_log();
        lineage.record(u64::MAX, hop(1, HopKind::SinkMove)).unwrap();
        let automatic = catch_unwind(AssertUnwindSafe(|| lineage.mint(2, 0, 1, None)));
        let explicit = catch_unwind(AssertUnwindSafe(|| {
            lineage.record(1, hop(2, HopKind::Mint { parent: None }))
        }));
        // Overflow checks can be configured independently of debug assertions.
        let overflow = catch_unwind(|| std::hint::black_box(u64::MAX) + 1);

        facts.flag(overflow.is_err());
        facts.push(automatic.ok());
        facts.push(explicit.ok());
        facts.push(lineage.truncated().collect::<Vec<_>>());
        facts.flag(lineage.is_empty());
    }
);

observe!(wire_tags_roundtrip_and_malformed_records_fail, facts, {
    for kind in [
        HopKind::Mint { parent: None },
        HopKind::Mint { parent: Some(4) },
        HopKind::SinkMove,
        HopKind::ChannelHandoff { to_fiber: 3 },
        HopKind::UnpackDischarge,
        HopKind::Projection { place_hash: 77 },
        HopKind::Leak,
    ] {
        facts.push(HopKind::from_record(&kind.to_record(5, 1)).unwrap());
        facts.push(kind);
    }
    let mut bad = HopKind::SinkMove.to_record(1, 0);
    bad.aux = 1;
    facts.flag(HopKind::from_record(&bad).is_err());
    bad.hop_kind_tag = 6;
    facts.flag(HopKind::from_record(&bad).is_err());
});

fn key() -> BundleKey {
    BundleKey::new([3; 32])
}

observe!(truncated_ring_reports_evicted_creations, facts, {
    let mut rec = FlightRecorder::new(RecorderConfig {
        ring_bytes: 4096,
        max_records: 8,
        max_payload: 64,
        snapshot_slots: 0,
        snapshot_image_bytes: 0,
    })
    .unwrap();
    let old = rec.mint_obligation(0, 0, 1, None).unwrap();
    for t in 1..10 {
        rec.record_effect(0, t, 1, 0, b"filler").unwrap();
    }
    let child = rec.mint_obligation(1, 10, 2, Some(old)).unwrap();
    rec.record_obligation_hop(1, 11, old, HopKind::SinkMove, 3)
        .unwrap();
    rec.record_obligation_hop(1, 12, child, HopKind::Leak, 4)
        .unwrap();
    facts.count(rec.evicted_records());
    let bytes = Bundle::export(&rec, &RedactionPolicy::new(), b"", &key()).unwrap();
    let session = ReplaySession::open_bundle(&bytes, &key(), &BundleLimits::default()).unwrap();
    let lineage = session.lineage();
    facts.push(session.query_linear_lineage(old).unwrap_err());
    let p = lineage.provenance(child).unwrap();
    facts.push(p.evicted_ancestor);
    facts.count(p.chains.len());
    facts.push(lineage.truncated().collect::<Vec<_>>());
    facts.push(lineage.leaked());
    let _ = session.close();
});

observe!(dropping_an_unclosed_session_is_detected, facts, {
    let mut rec = FlightRecorder::new(RecorderConfig::small()).unwrap();
    rec.record_effect(0, 0, 1, 0, b"x").unwrap();
    let bytes = Bundle::export(&rec, &RedactionPolicy::new(), b"", &key()).unwrap();
    let before = leaked_sessions();
    let session = ReplaySession::open_bundle(&bytes, &key(), &BundleLimits::default()).unwrap();
    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(move || drop(session)));
    facts.flag(cfg!(debug_assertions));
    facts.flag(result.is_err());
    facts.count(before);
    facts.count(leaked_sessions());
    let closed = ReplaySession::open_bundle(&bytes, &key(), &BundleLimits::default()).unwrap();
    let count = leaked_sessions();
    let bundle = closed.close();
    facts.count(bundle.records.len());
    facts.count(count);
    facts.count(leaked_sessions());
});
