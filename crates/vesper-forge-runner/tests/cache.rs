//! The committed macro component, and sessions over a cached execution of
//! it: a hit is equivalent to a miss but is approved afresh by every session
//! that uses it.

mod common;

use common::*;
use sha2::{Digest, Sha256};
use vesper_forge::*;
use vesper_forge_runner::*;

fn rw() -> ExecOptions {
    ExecOptions::default()
}

#[test]
fn committed_fixture_matches_its_checksum() {
    let hex: String = Sha256::digest(COMPONENT)
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect();
    assert_eq!(
        SHA256SUMS.split_whitespace().next(),
        Some(hex.as_str()),
        "fixtures/bin/macro.component.wasm differs from SHA256SUMS; rebuild with aspect crate forge-runner build"
    );
}

#[test]
fn real_miss_then_hit_gives_equivalent_fresh_expansions_in_new_sessions() {
    let w = World::new();
    let dir = w.template("pure", "{ let y = hash_into($input); y }");
    let req = w.template_request(&dir);
    let ctx = context(&req, vec![], vec![]);

    let mut a = ctx.open_session(SessionId(1)).unwrap();
    let before = w.executions();
    let first = expand(&mut a, &w.runner, &req, "1", "", rw()).unwrap();
    let ex1 = first.execution.clone().unwrap();
    assert_eq!(ex1.status, CacheStatus::Miss);
    assert!(ex1.executed && ex1.newly_recorded);
    assert!(ex1.fuel_consumed > 0);
    assert_eq!(w.executions(), before + 1);
    assert!(ex1.diagnostics.iter().any(|d| d.message.contains("tokens")));
    let acc1 = first.accepted().expect("pure output is accepted").clone();

    // A different session over the same context hits without executing.
    let mut b = ctx.open_session(SessionId(2)).unwrap();
    let second = expand(&mut b, &w.runner, &req, "1", "", rw()).unwrap();
    let ex2 = second.execution.clone().unwrap();
    assert_eq!(ex2.status, CacheStatus::Hit);
    assert!(!ex2.executed && !ex2.newly_recorded);
    assert_eq!(w.executions(), before + 1);
    assert_eq!((ex2.key, ex2.raw_output), (ex1.key, ex1.raw_output));
    assert_eq!(ex2.fuel_consumed, ex1.fuel_consumed);
    let acc2 = second.accepted().expect("hit is approved afresh").clone();

    // Equivalent expansions ...
    assert_eq!(texts(&a, &acc1.tokens), texts(&b, &acc2.tokens));
    assert_eq!(
        texts(&a, &acc1.tokens),
        [
            "{",
            "let",
            "y",
            "=",
            "hash_into",
            "(",
            "1",
            ")",
            ";",
            "y",
            "}"
        ]
    );
    let strip = |audit: &AuthorityAudit| {
        let mut ops: Vec<_> = audit
            .operations
            .iter()
            .map(|o| (o.token, o.operation, o.requirements.clone()))
            .collect();
        ops.sort();
        let stamps: Vec<_> = audit
            .policies
            .iter()
            .map(|p| {
                (
                    p.macro_def,
                    p.macro_policy_version,
                    p.caller,
                    p.caller_ceiling_version,
                )
            })
            .collect();
        (audit.graph_version.clone(), stamps, ops)
    };
    assert_eq!(strip(&acc1.accepted.audit), strip(&acc2.accepted.audit));
    assert_eq!(first.approval_context, second.approval_context);

    // ... with identities minted by each session, never carried over.
    assert_eq!(acc1.accepted.audit.session, SessionId(1));
    assert_eq!(acc2.accepted.audit.session, SessionId(2));
    assert_eq!(first.expansion.unwrap().session(), SessionId(1));
    assert_eq!(second.expansion.unwrap().session(), SessionId(2));
    for t in &acc2.tokens {
        assert_eq!(t.origin(), Origin::Expansion(second.expansion.unwrap()));
        assert!(t.scopes().iter().all(|s| s.session() == SessionId(2)));
    }
    // Old scopes are foreign to the new session.
    let old = acc1.tokens[0].clone();
    assert!(matches!(
        b.host().validate_token(&old),
        Err(ForgeError::ForeignScope(_))
    ));

    // Reusing the record twice in one session still mints distinct
    // expansions and introduction scopes.
    let third = expand(&mut b, &w.runner, &req, "1", "", rw()).unwrap();
    assert_eq!(third.execution.as_ref().unwrap().status, CacheStatus::Hit);
    assert_ne!(third.expansion, second.expansion);
    let s2: Vec<_> = acc2.tokens[0].scopes().iter().collect();
    let s3: Vec<_> = third.accepted().unwrap().tokens[0]
        .scopes()
        .iter()
        .collect();
    assert_ne!(s2, s3);
}
