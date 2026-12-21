//! Seeded Raft-style replication under SimPulse: 5 and 7 nodes, partitions,
//! loss, reordering, duplication, clock skew, crash/restart.

pub mod verdict;
use verdict::observe;
use vesper_chorus::raft::{
    APPEND_CHOREOGRAPHY, APPEND_HEADER_LEN, AppendAck, Entry, QuorumRule, RaftAppendWireHeader,
    RaftConfig, VOTE_CHOREOGRAPHY, VoteReq, decode_batch, encode_batch, log_matching_violation,
    run_cluster,
};
use vesper_chorus::{parse_choreography, project};

/// Seeds per cluster size; `CHORUS_SIM_RUNS` overrides.
fn runs(default: u64) -> u64 {
    std::env::var("CHORUS_SIM_RUNS")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(default)
}

fn sweep(facts: &mut verdict::Trace, nodes: u32, seeds: std::ops::Range<u64>) {
    let cfg = RaftConfig::new(nodes);
    let (mut leaders, mut committed, mut elections, mut crashes, mut partitioned, mut dups) =
        (0usize, 0usize, 0u64, 0u64, 0u64, 0u64);
    let count = seeds.end - seeds.start;
    facts.count(count);
    for seed in seeds {
        let r = run_cluster(seed, &cfg, None).unwrap_or_else(|e| panic!("seed {seed}: {e:?}"));
        facts.push(r.violation);
        facts.words(&[r.end_ns, cfg.duration_ns]);
        facts.count(r.audit.leaked);
        facts.count(r.open_sessions);
        facts.count(r.stats.rejected_frames);
        leaders += r.leaders.len();
        committed += r.committed;
        elections += r.stats.elections;
        crashes += r.stats.crashes;
        partitioned += r.stats.partitioned;
        dups += r.stats.duplicated;
    }
    eprintln!(
        "{nodes} nodes, {count} seeds: {leaders} leaders, {elections} elections, {committed} committed entries, {crashes} crashes, {partitioned} partitioned frames, {dups} duplicated frames"
    );
    // The chaos actually happened and the cluster still made progress.
    facts.words(&[crashes, partitioned, dups]);
    facts.count(committed);
}

observe!(
    five_node_cluster_keeps_election_safety_and_log_matching,
    facts,
    {
        sweep(&mut facts, 5, 0..runs(2000));
    }
);

observe!(
    seven_node_cluster_keeps_election_safety_and_log_matching,
    facts,
    {
        sweep(&mut facts, 7, 10_000..10_000 + runs(1000));
    }
);

observe!(non_majority_quorum_is_caught, facts, {
    for nodes in [5, 7] {
        let mut cfg = RaftConfig::new(nodes);
        cfg.quorum = QuorumRule::HalfFloor;
        let mut caught = Vec::new();
        for seed in 0..300 {
            let r = run_cluster(seed, &cfg, None).unwrap();
            if let Some((_, v)) = r.violation {
                caught.push((seed, v));
            }
        }
        eprintln!(
            "{nodes} nodes, half-floor quorum: {} of 300 seeds violated; first {:?}",
            caught.len(),
            caught.first()
        );
        facts.count(caught.len());
        for (_, violation) in caught {
            facts.push(violation);
        }
    }
    // The first 5-node seed it catches, pinned.
    let mut cfg = RaftConfig::new(5);
    cfg.quorum = QuorumRule::HalfFloor;
    let r = run_cluster(16, &cfg, None).unwrap();
    facts.push(r.violation.map(|(_, v)| v));
});

observe!(runs_replay_bit_identically, facts, {
    for (nodes, seed) in [(5, 3u64), (5, 77), (7, 10_001), (7, 424_242)] {
        let cfg = RaftConfig::new(nodes);
        let a = run_cluster(seed, &cfg, None).unwrap();
        let b = run_cluster(seed, &cfg, None).unwrap();
        facts.push(&a.journal);
        facts.push(&b.journal);
        facts.words(&[a.digest, b.digest]);
        facts.push(&a.stats);
        facts.push(&b.stats);
        // Replaying the SimPulse journal checks every scheduling event.
        let c = run_cluster(seed, &cfg, Some(a.journal.clone())).unwrap();
        facts.words(&[c.digest, a.digest]);
        facts.push(&c.journal);
        facts.push(&a.journal);
        // JSON round trip of the journal replays too.
        let json = a.journal.to_json().unwrap();
        let j = vesper_simpulse::Journal::from_json(&json).unwrap();
        facts.words(&[run_cluster(seed, &cfg, Some(j)).unwrap().digest, a.digest]);
        // A different seed differs.
        facts.words(&[run_cluster(seed + 1, &cfg, None).unwrap().digest, a.digest]);
    }
    // A tampered journal is refused.
    let cfg = RaftConfig::new(5);
    let mut j = run_cluster(9, &cfg, None).unwrap().journal;
    j.seed ^= 1;
    facts.flag(run_cluster(9, &cfg, Some(j)).is_err());
});

observe!(rpc_choreographies_project_as_documented, facts, {
    let vote = parse_choreography(VOTE_CHOREOGRAPHY).unwrap();
    facts.bytes(project(&vote, "Voter").unwrap().render(&vote).as_bytes());
    let append = parse_choreography(APPEND_CHOREOGRAPHY).unwrap();
    facts.bytes(
        project(&append, "Follower")
            .unwrap()
            .render(&append)
            .as_bytes(),
    );
    facts.bytes(
        project(&append, "Leader")
            .unwrap()
            .render(&append)
            .as_bytes(),
    );
});

observe!(
    wire_formats_have_exact_lengths_and_reject_malformed_input,
    facts,
    {
        let h = RaftAppendWireHeader {
            term: 0x0102_0304_0506_0708,
            leader_id: 9,
            follower_slot: 10,
            prev_log_index: 11,
            prev_log_term: 12,
            leader_commit: 13,
        };
        let bytes = h.encode();
        facts.count(bytes.len());
        facts.count(APPEND_HEADER_LEN);
        facts.push(&bytes[..8]);
        facts.push(RaftAppendWireHeader::decode(&bytes).unwrap());
        facts.push(h);
        facts.flag(RaftAppendWireHeader::decode(&bytes[..39]).is_err());
        let entries = vec![Entry { term: 1, cmd: 2 }, Entry { term: 3, cmd: 4 }];
        let b = encode_batch(&h, &entries);
        facts.push(decode_batch(&b).unwrap());
        facts.push((h, entries));
        facts.push(decode_batch(&b[..b.len() - 1]));
        let mut huge = b.clone();
        huge[40..44].copy_from_slice(&u32::MAX.to_be_bytes());
        facts.push(decode_batch(&huge));
        let ack = AppendAck {
            follower_id: 3,
            term: 4,
            match_index: 5,
            accepted: true,
        };
        let mut a = ack.encode();
        facts.push(AppendAck::decode(&a).unwrap());
        facts.push(ack);
        a[20] = 2;
        facts.push(AppendAck::decode(&a));
        let v = VoteReq {
            term: 1,
            candidate: 2,
            last_log_index: 3,
            last_log_term: 4,
        };
        facts.push(VoteReq::decode(&v.encode()).unwrap());
        facts.push(v);
        // Arbitrary bytes never panic.
        let mut x = 7u64;
        for len in 0..200 {
            let buf: Vec<u8> = (0..len)
                .map(|_| {
                    x = x.wrapping_mul(6364136223846793005).wrapping_add(1);
                    (x >> 56) as u8
                })
                .collect();
            let _ = decode_batch(&buf);
            let _ = AppendAck::decode(&buf);
            let _ = VoteReq::decode(&buf);
        }
    }
);

observe!(log_matching_checker_detects_divergence, facts, {
    let e = |term, cmd| Entry { term, cmd };
    facts.push(log_matching_violation(
        &[e(1, 1), e(2, 2)],
        &[e(1, 1), e(2, 2), e(2, 3)],
    ));
    // Same index and term, different command.
    facts.push(log_matching_violation(
        &[e(1, 1), e(2, 2)],
        &[e(1, 1), e(2, 9)],
    ));
    // Same term at index 1 but different history before it.
    facts.push(log_matching_violation(
        &[e(1, 1), e(3, 5)],
        &[e(2, 7), e(3, 5)],
    ));
    // Diverging terms are allowed.
    facts.push(log_matching_violation(
        &[e(1, 1), e(2, 2)],
        &[e(1, 1), e(3, 2)],
    ));
});

observe!(quorum_sizes, facts, {
    facts.count(QuorumRule::Majority.size(5));
    facts.count(QuorumRule::Majority.size(7));
    facts.count(QuorumRule::HalfFloor.size(5));
    facts.count(QuorumRule::HalfFloor.size(7));
    // Majority quorums of every size up to 64 intersect; half-floor ones do
    // not (the property the Lean file proves for majorities).
    for n in 1..=64u32 {
        let q = QuorumRule::Majority.size(n);
        facts.count(q);
        if n >= 2 {
            facts.count(QuorumRule::HalfFloor.size(n));
        }
    }
});

observe!(a_single_node_cluster_commits_its_own_entries, facts, {
    let mut cfg = RaftConfig::new(1);
    cfg.crashes = false;
    cfg.partitions = false;
    cfg.propose_per_mille = 1000;
    let r = run_cluster(0, &cfg, None).unwrap();
    facts.push(r.violation);
    facts.count(r.stats.proposals);
    facts.count(r.committed);
    facts.count(cfg.max_log);
});
