//! Raft depth in the SimPulse cluster: snapshots with
//! InstallSnapshot, and single-server membership change, under the same
//! chaos (partitions, loss, duplication, skew, crash/restart) and checks.

pub mod verdict;
use verdict::observe;
use vesper_chorus::raft::{CONFIG_FLAG, RaftConfig, SNAPSHOT_CHOREOGRAPHY, config_of, run_cluster};
use vesper_chorus::{parse_choreography, project};

fn runs(default: u64) -> u64 {
    std::env::var("CHORUS_SIM_RUNS")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(default)
}

observe!(snapshot_choreography_projects, facts, {
    let c = parse_choreography(SNAPSHOT_CHOREOGRAPHY).unwrap();
    let l = project(&c, "Leader").unwrap().render(&c);
    let f = project(&c, "Follower").unwrap().render(&c);
    facts.bytes(l.as_bytes());
    facts.bytes(f.as_bytes());
});

observe!(
    snapshots_keep_safety_and_catch_up_lagging_followers,
    facts,
    {
        let mut cfg = RaftConfig::new(5);
        cfg.snapshot_threshold = 6;
        let (mut sent, mut installed, mut compactions, mut committed) = (0, 0, 0, 0);
        let count = runs(400);
        facts.count(count);
        for seed in 0..count {
            let r = run_cluster(seed, &cfg, None).unwrap_or_else(|e| panic!("seed {seed}: {e:?}"));
            facts.push(r.violation);
            facts.count(r.audit.leaked);
            facts.count(r.open_sessions);
            facts.count(r.stats.rejected_frames);
            sent += r.stats.snapshots_sent;
            installed += r.stats.snapshots_installed;
            compactions += r.stats.compactions;
            committed += r.committed;
        }
        eprintln!(
            "{count} seeds: {compactions} compactions, {sent} snapshots sent, {installed} installed, {committed} committed"
        );
        facts.words(&[compactions, sent, installed]);
        facts.count(committed);
    }
);

observe!(single_server_membership_changes_keep_safety, facts, {
    let mut cfg = RaftConfig::new(7);
    cfg.initial_members = 5;
    cfg.membership_per_mille = 200;
    cfg.snapshot_threshold = 8;
    let (mut changes, mut step_downs, mut committed, mut grew, mut shrank) = (0, 0, 0, 0, 0);
    let count = runs(400);
    facts.count(count);
    for seed in 0..count {
        let r = run_cluster(seed, &cfg, None).unwrap_or_else(|e| panic!("seed {seed}: {e:?}"));
        facts.push(r.violation);
        facts.count(r.audit.leaked);
        facts.count(r.open_sessions);
        facts.count(r.stats.rejected_frames);
        facts.count(cfg.min_members);
        facts.count(r.members.len());
        changes += r.stats.config_changes;
        step_downs += r.stats.leader_step_downs;
        committed += r.committed;
        for m in &r.members {
            let k = m.count_ones();
            facts.count(k);
            grew += u64::from(k > 5);
            shrank += u64::from(k < 5);
        }
    }
    eprintln!(
        "{count} seeds: {changes} config changes, {step_downs} leader step-downs, {committed} committed, {grew}/{shrank} node views grown/shrunk"
    );
    facts.words(&[changes, grew, shrank]);
    facts.count(committed);
});

observe!(
    membership_configuration_is_read_from_the_newest_entry,
    facts,
    {
        use vesper_chorus::raft::Entry;
        let e = |term, cmd| Entry { term, cmd };
        facts.count(config_of(&[], 0b111));
        facts.count(config_of(&[e(1, 5), e(1, CONFIG_FLAG | 0b1011)], 0b111));
        facts.count(config_of(
            &[
                e(1, CONFIG_FLAG | 0b1011),
                e(2, 9),
                e(2, CONFIG_FLAG | 0b11),
            ],
            0b111,
        ));
    }
);

observe!(bad_depth_configuration_is_rejected, facts, {
    let mut cfg = RaftConfig::new(5);
    cfg.initial_members = 6;
    facts.flag(run_cluster(1, &cfg, None).is_err());
    cfg.initial_members = 0;
    facts.flag(run_cluster(1, &cfg, None).is_err());
    let mut cfg = RaftConfig::new(5);
    cfg.snapshot_threshold = 4;
    cfg.max_log = 1000;
    facts.flag(run_cluster(1, &cfg, None).is_err());
});

// A server removed from the configuration must not disrupt the cluster
// that remains: on a quiet network (no loss, crashes or partitions) the
// only elections are the first one and those after a removed leader steps
// down, plus the odd split vote.
observe!(
    removed_servers_do_not_disrupt_the_remaining_cluster,
    facts,
    {
        let mut cfg = RaftConfig::new(7);
        cfg.initial_members = 5;
        cfg.membership_per_mille = 200;
        cfg.crashes = false;
        cfg.partitions = false;
        cfg.drop_per_mille = 0;
        cfg.duplicate_per_mille = 0;
        let (mut extra, mut changes, mut elected) = (0u64, 0u64, 0u64);
        let count = runs(200);
        facts.count(count);
        for seed in 0..count {
            let r = run_cluster(seed, &cfg, None).unwrap_or_else(|e| panic!("seed {seed}: {e:?}"));
            facts.push(r.violation);
            changes += r.stats.config_changes;
            elected += r.stats.leaders_elected;
            extra += r
                .stats
                .leaders_elected
                .saturating_sub(1 + r.stats.leader_step_downs);
        }
        eprintln!(
            "{count} seeds: {changes} config changes, {elected} leaders elected, {extra} beyond first and step-downs"
        );
        facts.count(changes);
        facts.count(extra);
    }
);
