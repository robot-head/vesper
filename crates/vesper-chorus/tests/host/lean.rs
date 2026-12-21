//! Checks `lean/ChorusQuorum.lean`, `lean/ChorusQuorum/SessionDuality.lean`,
//! `lean/ChorusQuorum/RecursiveDuality.lean` and `lean/TempestConsistency.lean`
//! with the pinned toolchain when `VESPER_LEAN` is set (CI sets it), and
//! always checks the sources for forbidden constructs. The theorems are
//! about the Lean models only.

pub mod verdict;
use std::path::PathBuf;
use verdict::observe;
use vesper_chorus::raft::QuorumRule;

const QUORUM: &str = "ChorusQuorum.lean";
const DUALITY: &str = "ChorusQuorum/SessionDuality.lean";
const RECURSIVE: &str = "ChorusQuorum/RecursiveDuality.lean";
const TEMPEST: &str = "TempestConsistency.lean";
const LAST_CLUSTER: u32 = 64;

fn lean_dir() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../lean")
}

fn source(trace: &mut verdict::Trace, file: &str) {
    let text = std::fs::read_to_string(lean_dir().join(file)).unwrap();
    trace.bytes(text.replace("\r\n", "\n").as_bytes());
}

fn compile(trace: &mut verdict::Trace, file: &str) {
    let Ok(lean) = std::env::var("VESPER_LEAN") else {
        eprintln!("VESPER_LEAN unset, skipping {file}");
        trace.flag(false);
        return;
    };
    trace.flag(true);
    let result = std::process::Command::new(lean)
        .current_dir(lean_dir())
        .arg(file)
        .output()
        .expect("start Lean");
    trace.flag(result.status.success());
    trace.bytes(&result.stdout);
}

observe!(lean_source_has_no_escape_hatches, facts, {
    for file in [QUORUM, DUALITY, RECURSIVE, TEMPEST] {
        source(&mut facts, file);
    }
});

observe!(tempest_consistency_model_checks, facts, {
    source(&mut facts, TEMPEST);
    compile(&mut facts, TEMPEST);
});

observe!(lean_session_duality_model_checks, facts, {
    compile(&mut facts, DUALITY);
});

observe!(lean_model_checks_and_matches_rust_quorum_sizes, facts, {
    compile(&mut facts, QUORUM);
    for n in 0..=LAST_CLUSTER {
        facts.count(QuorumRule::Majority.size(n));
    }
});

// The Rust projection agrees with the Lean `raft_replicate_slot_session_dual`
// and `raft_vote_session_dual` statements on the same choreographies.
observe!(
    rust_projections_of_the_modelled_choreographies_are_dual,
    facts,
    {
        use vesper_chorus::raft::{APPEND_CHOREOGRAPHY, VOTE_CHOREOGRAPHY};
        use vesper_chorus::{RoleId, are_dual, parse_choreography, project_all};
        for src in [APPEND_CHOREOGRAPHY, VOTE_CHOREOGRAPHY] {
            let chor = parse_choreography(src).unwrap();
            let all = project_all(&chor).unwrap();
            facts.flag(are_dual(RoleId(0), &all[0], RoleId(1), &all[1]));
        }
    }
);

observe!(lean_recursive_duality_model_checks, facts, {
    compile(&mut facts, RECURSIVE);
});

// The Rust projection of the choreographies modelled in
// `RecursiveDuality.lean` behaves as the Lean statements say: the loop
// projects to dual recursive types, the client's view is the receive-branch
// merge (an offer with both labels), a loop the client is absent from ends
// for it, and a send/receive conflict is unmergeable.
observe!(
    rust_projection_matches_the_recursive_lean_examples,
    facts,
    {
        use vesper_chorus::{
            LocalType, RoleId, are_dual, parse_choreography, project, project_all,
        };
        let labels = |t: &LocalType| -> Option<(u16, Vec<String>)> {
            match t {
                LocalType::Offer { peer, branches } => {
                    Some((peer.0, branches.iter().map(|b| b.label.clone()).collect()))
                }
                _ => None,
            }
        };
        // raftHeartbeatLoop.
        let chor = parse_choreography(
            "roles Leader, Follower;
         rec Loop { Leader -> Follower {
             AppendEntries() { Follower -> Leader: Accept(); continue Loop; }
             Stop() { }
         } }",
        )
        .unwrap();
        let all = project_all(&chor).unwrap();
        facts.push(&all[0]);
        facts.flag(are_dual(RoleId(0), &all[0], RoleId(1), &all[1]));
        // commitNotify: Coordinator 0, Replica 1, Client 2.
        let chor = parse_choreography(
            "roles Coordinator, Replica, Client;
         Coordinator -> Replica {
             Commit() { Replica -> Client: Committed(); }
             Abort() { Replica -> Client: Aborted(); }
         }",
        )
        .unwrap();
        let c = project(&chor, "Client").unwrap();
        facts.push(labels(&c));
        // streamingLoop.
        let chor = parse_choreography(
            "roles Coordinator, Replica, Client;
         rec Loop { Coordinator -> Replica {
             More() { Replica -> Client: Item(); continue Loop; }
             Fin() { Replica -> Client: Fin(); }
         } }",
        )
        .unwrap();
        match project(&chor, "Client").unwrap() {
            LocalType::Rec { body, .. } => {
                facts.push(labels(&body));
            }
            other => facts.push(other),
        }
        // absentLoop (Rust rejects a role that never appears, so the client
        // hears from the coordinator before the loop): the loop adds nothing
        // to the client's type. (Had the client been told something after the
        // loop, its branch views `continue Loop` and that receive would not
        // merge, in Rust as in the Lean model.)
        let chor = parse_choreography(
            "roles Coordinator, Replica, Client;
         Coordinator -> Client: Done();
         rec Loop { Coordinator -> Replica { Ping() { continue Loop; } Stop() { } } }",
        )
        .unwrap();
        match project(&chor, "Client").unwrap() {
            LocalType::Recv {
                peer, label, next, ..
            } => {
                facts.push((peer.0, label.as_str(), *next));
            }
            other => facts.push(other),
        }
        // conflict.
        let chor = parse_choreography(
            "roles Coordinator, Replica, Client;
         Coordinator -> Replica {
             Commit() { Replica -> Client: Committed(); }
             Abort() { Client -> Replica: Aborted(); }
         }",
        )
        .unwrap();
        facts.push(project(&chor, "Client"));
    }
);
