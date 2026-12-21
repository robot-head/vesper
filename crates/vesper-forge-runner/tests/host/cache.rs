//! Execution caching with the real component: hits are equivalent to misses
//! but freshly approved, keys bind every execution input, and corrupt or
//! stale entries are rejected or repaired through the documented policy.

pub mod verdict;
use verdict::{observe, overwrite};
#[path = "../common/mod.rs"]
mod common;

use common::*;
use sha2::{Digest, Sha256};
use vesper_forge::*;
use vesper_forge_runner::*;
use vesper_loom_cas::{DerivationInputs, Domain, Store};

fn rw() -> ExecOptions {
    ExecOptions::default()
}

observe!(committed_fixture_matches_its_checksum, facts, {
    let hex: String = Sha256::digest(COMPONENT)
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect();
    facts.bytes(SHA256SUMS.split_whitespace().next().unwrap().as_bytes());
    facts.bytes(hex.as_bytes());
});

observe!(host_identity_is_measured_and_complete, facts, {
    let id = HostIdentity::current();
    facts.flag(id.is_complete());
    facts.count(id.executable.as_ref().unwrap().len());
    facts.flag(cfg!(target_os = "linux"));
    if cfg!(target_os = "linux") {
        facts.flag(id.mapped_objects.is_some());
    }
});

observe!(
    real_miss_then_hit_gives_equivalent_fresh_expansions_in_new_sessions,
    facts,
    {
        let w = World::new();
        let dir = w.template("pure", "{ let y = hash_into($input); y }");
        let req = w.template_request(&dir);
        let ctx = context(&req, vec![], vec![]);

        let mut a = ctx.open_session(SessionId(1)).unwrap();
        let before = w.executions();
        let first = expand(&mut a, &w.runner, &req, "1", "", rw()).unwrap();
        let ex1 = first.execution.clone().unwrap();
        facts.push(ex1.status);
        facts.flag(ex1.executed);
        facts.flag(ex1.newly_recorded);
        facts.num(ex1.fuel_consumed);
        facts.count(before);
        facts.count(w.executions());
        facts.count(ex1.diagnostics.len());
        for d in &ex1.diagnostics {
            facts.bytes(d.message.as_bytes());
        }
        let acc1 = first.accepted().expect("pure output is accepted").clone();

        // A different session over the same context hits without executing.
        let mut b = ctx.open_session(SessionId(2)).unwrap();
        let second = expand(&mut b, &w.runner, &req, "1", "", rw()).unwrap();
        let ex2 = second.execution.clone().unwrap();
        facts.push(ex2.status);
        facts.flag(ex2.executed);
        facts.flag(ex2.newly_recorded);
        facts.count(before);
        facts.count(w.executions());
        facts.push((ex2.key, ex2.raw_output));
        facts.push((ex1.key, ex1.raw_output));
        facts.count(ex2.fuel_consumed);
        facts.count(ex1.fuel_consumed);
        let acc2 = second.accepted().expect("hit is approved afresh").clone();

        // Equivalent expansions ...
        facts.push(texts(&a, &acc1.tokens));
        facts.push(texts(&b, &acc2.tokens));
        facts.push(texts(&a, &acc1.tokens));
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
        facts.push(strip(&acc1.accepted.audit));
        facts.push(strip(&acc2.accepted.audit));
        facts.push(first.approval_context);
        facts.push(second.approval_context);

        // ... with identities minted by each session, never carried over.
        facts.push(acc1.accepted.audit.session);
        facts.push(acc2.accepted.audit.session);
        facts.push(first.expansion.unwrap().session());
        facts.push(second.expansion.unwrap().session());
        facts.count(acc2.tokens.len());
        for t in &acc2.tokens {
            facts.push(t.origin());
            facts.push(second.expansion.unwrap());
            facts.count(t.scopes().iter().count());
            for scope in t.scopes().iter() {
                facts.push(scope.session());
            }
        }
        // Old scopes are foreign to the new session.
        let old = acc1.tokens[0].clone();
        facts.push((b.host().validate_token(&old)).err());

        // Reusing the record twice in one session still mints distinct
        // expansions and introduction scopes.
        let third = expand(&mut b, &w.runner, &req, "1", "", rw()).unwrap();
        facts.push(third.execution.as_ref().unwrap().status);
        facts.push(third.expansion);
        facts.push(second.expansion);
        let s2: Vec<_> = acc2.tokens[0].scopes().iter().collect();
        let s3: Vec<_> = third.accepted().unwrap().tokens[0]
            .scopes()
            .iter()
            .collect();
        facts.push(&s2);
        facts.push(&s3);
    }
);

observe!(
    a_fresh_runner_process_state_reuses_records_from_the_store,
    facts,
    {
        let w = World::new();
        let dir = w.template("pure", "hash_into(1)");
        let req = w.template_request(&dir);
        let ctx = context(&req, vec![], vec![]);
        let mut s = ctx.open_session(SessionId(1)).unwrap();
        expand(&mut s, &w.runner, &req, "", "", rw()).unwrap();
        // A new engine (no compiled components, no counters) sees the record.
        let engine = std::sync::Arc::new(MacroEngine::new().unwrap());
        let runner = w.reopen(engine.clone());
        let mut s = ctx.open_session(SessionId(2)).unwrap();
        let o = expand(&mut s, &runner, &req, "", "", rw()).unwrap();
        facts.push(o.execution.as_ref().unwrap().status);
        facts.count(engine.executions());
        facts.flag(o.accepted().is_some());
    }
);

// Every observable execution input changes the key.
observe!(
    changed_component_input_settings_or_host_invalidate_execution,
    facts,
    {
        let w = World::new();
        let dir = w.template("seeded", "f($seed, $input)");
        let base = w.template_request(&dir);
        let key = |req: &MacroRequest, input: &str| {
            let mut s = context(req, vec![], vec![])
                .open_session(SessionId(9))
                .unwrap();
            let toks = s.lex_source(APP, input).unwrap();
            let inv = s.host().invocation_for(req.kind.step(), &req.entry, &toks);
            w.runner.prepare(req, inv.tokens).unwrap().key()
        };
        let k0 = key(&base, "a");
        facts.push(k0);
        facts.push(key(&base, "a"));

        // Component bytes: append a custom section (still a valid component).
        let mut bytes = COMPONENT.to_vec();
        bytes.extend_from_slice(&[0x00, 0x04, 0x03, b'v', b'f', b'r']);
        let mut other = base.clone();
        other.component = bytes;
        facts.push(key(&other, "a"));
        facts.push(k0);

        // Input tokens, args, entry and kind.
        facts.push(key(&base, "b"));
        facts.push(k0);
        let mut args = base.clone();
        args.args.push("span=1:2:3".into());
        facts.push(key(&args, "a"));
        facts.push(k0);
        let mut kind = base.clone();
        kind.kind = MacroKind::DeriveMacro;
        facts.push(key(&kind, "a"));
        facts.push(k0);

        // Declared input contents.
        let changed = w.template("seeded2", "f($seed, $input) ");
        let mut input = base.clone();
        input.inputs[0].host_path = changed;
        facts.push(key(&input, "a"));
        facts.push(k0);
        // Same contents in another host directory: same key.
        let same = w.template("seeded3", "f($seed, $input)");
        let mut moved = base.clone();
        moved.inputs[0].host_path = same;
        facts.push(key(&moved, "a"));
        facts.push(k0);
        // Guest mount point.
        let mut mount = base.clone();
        mount.inputs[0].guest_path = "/in/other".into();
        facts.push(key(&mount, "a"));
        facts.push(k0);

        // Determinism settings and every budget.
        let mut seed = base.clone();
        seed.determinism.random_seed = 1;
        facts.push(key(&seed, "a"));
        facts.push(k0);
        let mut clock = base.clone();
        clock.determinism.wall_clock_ns = 5;
        facts.push(key(&clock, "a"));
        facts.push(k0);
        let mut fuel = base.clone();
        fuel.limits.fuel -= 1;
        facts.push(key(&fuel, "a"));
        facts.push(k0);
        let mut transport = base.clone();
        transport.limits.transport.max_tokens -= 1;
        facts.push(key(&transport, "a"));
        facts.push(k0);
        let mut backstop = base.clone();
        backstop.limits.wall_clock_backstop -= std::time::Duration::from_nanos(1);
        facts.push(key(&backstop, "a"));
        facts.push(k0);

        // Host implementation identity.
        let mut id = HostIdentity::current();
        id.executable = Some("0".repeat(64));
        let other_host = w.reopen(engine()).with_identity_unchecked(id);
        let mut s = context(&base, vec![], vec![])
            .open_session(SessionId(9))
            .unwrap();
        let toks = s.lex_source(APP, "a").unwrap();
        let inv = s
            .host()
            .invocation_for(base.kind.step(), &base.entry, &toks);
        facts.push(other_host.prepare(&base, inv.tokens).unwrap().key());
        facts.push(k0);
    }
);

observe!(settings_are_observable_and_deterministic, facts, {
    let w = World::new();
    let dir = w.template("seeded", "hash_into($seed, $clock)");
    let req = w.template_request(&dir);
    let ctx = context(&req, vec![], vec![]);
    let run = |req: &MacroRequest, options| {
        let mut s = ctx.open_session(SessionId(1)).unwrap();
        // Bind the request's own component (seed changes do not rebind).
        let o = expand(&mut s, &w.runner, req, "", "", options).unwrap();
        let toks = texts(&s, &o.accepted().unwrap().tokens);
        (o.execution.unwrap(), toks)
    };
    let uncached = ExecOptions {
        cache: CachePolicy::Uncached,
        ..ExecOptions::default()
    };
    let (e1, t1) = run(&req, uncached);
    let (e2, t2) = run(&req, uncached);
    facts.push(e1.status);
    facts.push((e1.raw_output, &t1));
    facts.push((e2.raw_output, &t2));
    facts.count(w.records());
    facts.bytes(t1[4].as_bytes());

    let mut seeded = req.clone();
    seeded.determinism.random_seed = 99;
    seeded.determinism.wall_clock_ns = 7_000_000_000;
    let (e3, t3) = run(&seeded, uncached);
    facts.push(e3.raw_output);
    facts.push(e1.raw_output);
    facts.bytes(t3[2].as_bytes());
    facts.bytes(t1[2].as_bytes());
    facts.bytes(t3[4].as_bytes());

    // Verify mode re-executes and matches the published record.
    let (m, _) = run(&req, ExecOptions::default());
    facts.push(m.status);
    let before = w.executions();
    let (v, _) = run(
        &req,
        ExecOptions {
            cache: CachePolicy::Verify,
            ..ExecOptions::default()
        },
    );
    facts.push(v.status);
    facts.flag(v.executed);
    facts.flag(v.newly_recorded);
    facts.push(v.raw_output);
    facts.push(m.raw_output);
    facts.count(before);
    facts.count(w.executions());
});

observe!(incomplete_host_identity_refuses_the_cache, facts, {
    let w = World::new();
    let dir = w.template("pure", "hash_into(1)");
    let req = w.template_request(&dir);
    let mut id = HostIdentity::current();
    id.executable = None;
    let runner = w.reopen(engine()).with_identity_unchecked(id);
    let ctx = context(&req, vec![], vec![]);
    let mut s = ctx.open_session(SessionId(1)).unwrap();
    let err = expand(&mut s, &runner, &req, "", "", rw()).unwrap_err();
    facts.push(err);
    let ok = expand(
        &mut s,
        &runner,
        &req,
        "",
        "",
        ExecOptions {
            cache: CachePolicy::Uncached,
            ..ExecOptions::default()
        },
    )
    .unwrap();
    facts.push(ok.execution.unwrap().status);
    facts.count(w.records());
});

/// Shared setup: publish one record and return what the tests tamper with.
fn published(
    facts: &mut verdict::Trace,
    w: &World,
) -> (
    MacroRequest,
    ApprovalContext,
    PreparedExecution,
    RawExecution,
) {
    let dir = w.template("pure", "hash_into(1)");
    let req = w.template_request(&dir);
    let ctx = context(&req, vec![], vec![]);
    let mut s = ctx.open_session(SessionId(1)).unwrap();
    let toks = s.lex_source(APP, "").unwrap();
    let inv = s.host().invocation_for(req.kind.step(), &req.entry, &toks);
    let prepared = w.runner.prepare(&req, inv.tokens).unwrap();
    let raw = w.runner.execute(&prepared, rw()).unwrap();
    facts.push(raw.status);
    (req, ctx, prepared, raw)
}

fn rerun() -> ExecOptions {
    ExecOptions {
        cache: CachePolicy::ReadWrite,
        on_corrupt: CorruptionPolicy::Rerun,
    }
}

fn quarantined(store: &Store) -> usize {
    std::fs::read_dir(store.root().join("quarantine"))
        .unwrap()
        .count()
}

observe!(metering_in_the_cache_cannot_exceed_the_request, facts, {
    let w = World::new();
    let (mut req, _, _, raw) = published(&mut facts, &w);
    let store = w.runner.store();
    for (seed, fuel, memory) in [
        (1, req.limits.fuel, req.limits.max_memory_bytes as u64),
        (2, req.limits.fuel + 1, 0),
        (3, 0, req.limits.max_memory_bytes as u64 + 1),
    ] {
        req.determinism.random_seed = seed;
        let prepared = w.runner.prepare(&req, vec![]).unwrap();
        let mut record = raw.record.clone();
        record.key = prepared.key().0.0;
        record.fuel_consumed = fuel;
        record.peak_memory_bytes = memory;
        let blob = store.put_blob(Domain::Artifact, &record.encode()).unwrap();
        store
            .publish_derivation(prepared.derivation_inputs(), blob.id)
            .unwrap();
        let result = w.runner.execute(&prepared, rw());
        facts.push(result.map(|output| output.status));
    }
    facts.count(w.executions());
});

observe!(
    corrupt_raw_output_fails_closed_or_is_quarantined_and_rerun,
    facts,
    {
        let w = World::new();
        let (req, ctx, prepared, raw) = published(&mut facts, &w);
        let store = w.runner.store();
        overwrite(&store.object_path(&raw.record_id), b"VFRX tampered");

        let err = w.runner.execute(&prepared, rw()).unwrap_err();
        facts.push(&err);
        // Approval is never reached from a corrupt entry.
        let mut s = ctx.open_session(SessionId(2)).unwrap();
        facts.flag(expand(&mut s, &w.runner, &req, "", "", rw()).is_err());

        let before = w.executions();
        let fixed = w.runner.execute(&prepared, rerun()).unwrap();
        facts.push(fixed.status);
        facts.push(fixed.record_id);
        facts.push(raw.record_id);
        facts.count(before);
        facts.count(w.executions());
        facts.count(quarantined(store));
        facts.push(w.runner.execute(&prepared, rw()).unwrap().status);
    }
);

observe!(
    corrupt_execution_records_fail_closed_or_are_repaired,
    facts,
    {
        let w = World::new();
        let (_req, _ctx, prepared, raw) = published(&mut facts, &w);
        let key = prepared.key().0.to_hex();
        let path = w
            .runner
            .store()
            .root()
            .join("derivations/v1")
            .join(&key[..2])
            .join(&key);
        overwrite(&path, b"VLDR garbage");
        facts.push((w.runner.execute(&prepared, rw())).err());
        let fixed = w.runner.execute(&prepared, rerun()).unwrap();
        facts.push(fixed.status);
        facts.push(fixed.record_id);
        facts.push(raw.record_id);
        facts.push(w.runner.execute(&prepared, rw()).unwrap().status);
    }
);

// A well-formed record that names another execution's (or undecodable,
// or oversized) output is stale: rejected, never replaced.
observe!(
    stale_or_crossed_records_are_rejected_and_never_replaced,
    facts,
    {
        let w = World::new();
        let (req, _ctx, prepared, raw) = published(&mut facts, &w);
        let store = w.runner.store();

        // Another execution of the same request with a different seed.
        let mut other = req.clone();
        other.determinism.random_seed = 5;
        let other_prep = w.runner.prepare(&other, vec![]).unwrap();
        facts.push(other_prep.key());
        facts.push(prepared.key());
        let cross = |inputs: &DerivationInputs, id| store.publish_derivation(inputs, id).unwrap();
        cross(other_prep.derivation_inputs(), raw.record_id);
        let err = w.runner.execute(&other_prep, rw()).unwrap_err();
        facts.push(&err);
        let err = w.runner.execute(&other_prep, rerun()).unwrap_err();
        facts.push(&err);

        // A record naming a well-hashed blob that is not a valid raw record.
        let mut junk = req.clone();
        junk.determinism.random_seed = 6;
        let junk_prep = w.runner.prepare(&junk, vec![]).unwrap();
        let garbage = store.put_blob(Domain::Artifact, b"not a record").unwrap();
        cross(junk_prep.derivation_inputs(), garbage.id);
        facts.push((w.runner.execute(&junk_prep, rw())).err());

        // An oversized object is rejected by size before it is read.
        let mut big = req.clone();
        big.determinism.random_seed = 7;
        let big_prep = w.runner.prepare(&big, vec![]).unwrap();
        let huge = vec![b'x'; w.runner.caps().max_record_bytes + 1];
        let huge = store.put_blob(Domain::Artifact, &huge).unwrap();
        cross(big_prep.derivation_inputs(), huge.id);
        facts.push((w.runner.execute(&big_prep, rw())).err());

        // The original entry is untouched.
        facts.push(w.runner.execute(&prepared, rw()).unwrap().status);
    }
);

observe!(
    records_are_strictly_bounded_by_the_requests_limits,
    facts,
    {
        let w = World::new();
        let (req, _ctx, _prepared, raw) = published(&mut facts, &w);
        // The same raw bytes under a stricter request no longer decode: the
        // stored record is checked against the limits it is used under.
        let bytes = w.runner.store().read_blob(&raw.record_id).unwrap();
        let mut strict = req.clone();
        strict.limits.transport.max_tokens = 2;
        let limits = RecordLimits {
            transport: strict.limits.transport,
            max_stdio_bytes: strict.limits.max_stdio_bytes,
            max_record_bytes: w.runner.caps().max_record_bytes,
        };
        facts.push((RawRecord::decode(&bytes, &limits)).err());
    }
);
