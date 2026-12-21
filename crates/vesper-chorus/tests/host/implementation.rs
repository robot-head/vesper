//! The ported entry points are the Vesper library, which frees what it
//! allocates.
pub mod verdict;
use verdict::observe;
use vesper_chorus::check::{ExploreLimits, explore};
use vesper_chorus::durable::PersistentState;
use vesper_chorus::raft::{Entry, VoteReq};
use vesper_chorus::replog::Replica;
use vesper_chorus::{IMPLEMENTATION, parse_choreography, port_live_allocations, project_all};

/// The library's live-allocation counter is one plain global, so the
/// tests that call into the library take turns: a call on another test
/// thread would otherwise show up in (or race with) the leak count.
static PORT: std::sync::Mutex<()> = std::sync::Mutex::new(());

observe!(the_vesper_library_is_the_build, facts, {
    facts.bytes(IMPLEMENTATION.as_bytes());
});

observe!(
    replica_recovery_keeps_votes_and_discards_volatile_progress,
    facts,
    {
        let _port = PORT.lock().unwrap_or_else(|e| e.into_inner());
        let before = port_live_allocations();
        let state = PersistentState {
            term: 5,
            voted_for: Some(2),
            log: vec![Entry { term: 4, cmd: 7 }, Entry { term: 5, cmd: 9 }],
            ..PersistentState::default()
        };
        facts.flag(Replica::recover(3, 3, 1, &state).is_err());
        facts.flag(Replica::recover(3, 0, 3, &state).is_err());
        let mut node = Replica::recover(3, 0, 1, &state).unwrap();
        facts.count(node.committed());
        facts.flag(node.campaign(state.term).is_none());
        let competing = VoteReq {
            term: state.term,
            candidate: 1,
            last_log_index: 2,
            last_log_term: 5,
        };
        facts.push(node.vote(&competing.encode()));
        facts.flag(node.vote(&[]).is_err());
        facts.flag(node.append(&[]).is_err());
        facts.push(node.persistent());
        facts.push(state);
        drop(node);
        facts.count(port_live_allocations());
        facts.count(before);
    }
);

observe!(
    replica_rejects_an_ack_relayed_under_the_wrong_identity,
    facts,
    {
        let _port = PORT.lock().unwrap_or_else(|e| e.into_inner());
        let before = port_live_allocations();
        let state = PersistentState::default();
        let mut leader = Replica::recover(3, 0, 0, &state).unwrap();
        let mut follower = Replica::recover(3, 1, 0, &state).unwrap();
        let frame = leader.campaign(1).unwrap();
        facts.push(follower.vote(&frame));
        facts.flag(leader.elect(2, 0));
        leader.propose(42);
        facts.flag(leader.prepare(0).is_none());
        facts.flag(leader.prepare(3).is_none());
        let (last, frame) = leader.prepare(1).unwrap();
        let ack = follower.append(&frame).unwrap();
        facts.push(leader.acknowledge(2, last, 1, &ack));
        facts.count(leader.committed());
        facts.push(leader.acknowledge(1, last, 2, &ack));
        facts.count(leader.committed());
        drop((leader, follower));
        facts.count(port_live_allocations());
        facts.count(before);
    }
);

observe!(ported_calls_free_their_allocations, facts, {
    let _port = PORT.lock().unwrap_or_else(|e| e.into_inner());
    let src = "roles A, B, C; rec X { A -> B { Go(u64) { B -> C: Fwd(u64); continue X; } Stop() { B -> C: Done(); } } }";
    let before = port_live_allocations();
    for _ in 0..3 {
        let c = parse_choreography(src).unwrap();
        project_all(&c).unwrap();
        explore(&c, ExploreLimits::default()).unwrap();
        facts.flag(parse_choreography("roles A; A -> A: X();").is_err());
    }
    facts.count(port_live_allocations());
    facts.count(before);
});

observe!(wide_descending_choice_sorts_in_n_log_n, facts, {
    // 20,000 arms whose labels arrive in descending order: a quadratic
    // sort would take about 200 million swaps per endpoint.
    let _port = PORT.lock().unwrap_or_else(|e| e.into_inner());
    let n = 20_000;
    let mut src = String::from("roles A, B; A -> B {\n");
    for i in (0..n).rev() {
        src.push_str(&format!("L{i:05}() {{ }}\n"));
    }
    src.push('}');
    let c = parse_choreography(&src).unwrap();
    let t = std::time::Instant::now();
    let all = project_all(&c).unwrap();
    facts.count(t.elapsed().as_secs());
    facts.count(all.len());
    for l in &all {
        let (vesper_chorus::LocalType::Select { branches, .. }
        | vesper_chorus::LocalType::Offer { branches, .. }) = l
        else {
            facts.flag(false);
            continue;
        };
        facts.flag(true);
        facts.count(branches.len());
        for branch in branches {
            facts.bytes(branch.label.as_bytes());
        }
    }
});
