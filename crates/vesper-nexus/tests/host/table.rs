//! Random operation sequences on the WIT table checked against a simple
//! reference model, plus targeted linear-owner tests.

mod client;
use client::Trace;
use std::collections::HashMap;
use std::fmt::Debug;
#[cfg(not(target_arch = "wasm32"))]
use vesper_nexus::table as port;
use vesper_nexus::table::{
    TenantId, WitBorrow, WitHandle, WitOwn, WitResourceTable, WitTableError,
};

const FIRST_SHIFT: u32 = 13;
const SECOND_SHIFT: u32 = 7;
const THIRD_SHIFT: u32 = 17;
const SEED_MIX: u64 = 0x9e37_79b9_7f4a_7c15;
const SEEDS: u64 = 64;
const STEPS: u64 = 2_000;
const OPTIONS: u64 = 9;
const CANDIDATES: u64 = 4;

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << FIRST_SHIFT;
        self.0 ^= self.0 >> SECOND_SHIFT;
        self.0 ^= self.0 << THIRD_SHIFT;
        self.0
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

/// Reference: live handles with owner, payload and lend count; everything
/// else is invalid.
#[derive(Default)]
struct Model {
    live: HashMap<WitHandle, (TenantId, u64, u32)>,
    ever: Vec<WitHandle>,
}

const CAP: u32 = 16;
const TENANTS: u64 = 3;
const TAG_FULL: &[u8] = b"full";
const TAG_ISSUED: &[u8] = b"issued";
const TAG_LOOKUP: &[u8] = b"lookup";
const TAG_DROP: &[u8] = b"drop";
const TAG_HELD: &[u8] = b"held";
const TAG_BORROW: &[u8] = b"borrow";
const TAG_DENIED: &[u8] = b"denied";
const TAG_STALE: &[u8] = b"stale";
const TAG_END: &[u8] = b"end";
const TAG_MOVE: &[u8] = b"move";
const TAG_BUSY: &[u8] = b"busy";
const TAG_RAW: &[u8] = b"raw";
const TAG_RESTORE: &[u8] = b"restore";

#[cfg(not(target_arch = "wasm32"))]
const ISSUER: u64 = 17;

#[cfg(not(target_arch = "wasm32"))]
fn token(h: WitHandle) -> port::TableToken {
    port::TableToken {
        issuer: ISSUER,
        raw: h.to_bits(),
    }
}

#[cfg(not(target_arch = "wasm32"))]
fn status(error: &WitTableError) -> u32 {
    match error {
        WitTableError::InvalidOrStaleHandle(_) => port::TABLE_STATUS_INVALID_HANDLE,
        WitTableError::UnauthorizedTenant { .. } => port::TABLE_STATUS_UNAUTHORIZED,
        WitTableError::ResourceHasActiveBorrows { .. } => port::TABLE_STATUS_ACTIVE_BORROWS,
        WitTableError::NoActiveBorrow(_) => port::TABLE_STATUS_NO_ACTIVE_BORROW,
        WitTableError::TableFull { .. } => port::TABLE_STATUS_FULL,
        other => panic!("unexpected random operation failure: {other:?}"),
    }
}

fn expect_lookup(model: &Model, tenant: TenantId, h: WitHandle) -> Result<u64, WitTableError> {
    match model.live.get(&h) {
        None => Err(WitTableError::InvalidOrStaleHandle(h)),
        Some((owner, _, _)) if *owner != tenant => {
            Err(WitTableError::UnauthorizedTenant { actual: tenant })
        }
        Some((_, v, _)) => Ok(*v),
    }
}

fn candidate(rng: &mut Rng, model: &Model) -> WitHandle {
    match rng.below(CANDIDATES) {
        // A previously issued handle (live or stale).
        0 | 1 if !model.ever.is_empty() => model.ever[rng.below(model.ever.len() as u64) as usize],
        // A forged neighbour of an issued handle.
        2 if !model.ever.is_empty() => {
            let h = model.ever[rng.below(model.ever.len() as u64) as usize];
            WitHandle {
                idx: h.idx ^ (rng.below(3) as u32),
                generation: h.generation.wrapping_add(rng.below(3) as u32),
            }
        }
        _ => WitHandle::from_bits(rng.next()),
    }
}

// Each outcome is a separate length-delimited field. Record both the
// generated binding and the Rust owner API, including the full error.
fn value(trace: &mut Trace, value: impl Debug) {
    trace.bytes(format!("{value:?}").as_bytes());
}

fn pair<A: Debug + PartialEq<B>, B: Debug>(trace: &mut Trace, actual: A, reference: B) {
    value(trace, actual);
    value(trace, reference);
}

fn slot(trace: &mut Trace, generation: u32, owner: TenantId, lends: u32, live: bool) {
    trace.words(&[generation.into(), owner, lends.into(), live.into()]);
}

#[test]
fn random_sequences_agree_with_the_reference_model() {
    let mut coverage = Trace::default();
    for seed in 1..=SEEDS {
        let mut trace = Trace::default();
        trace.words(&[
            seed,
            STEPS,
            CAP.into(),
            u64::from(cfg!(not(target_arch = "wasm32"))),
        ]);
        let mut rng = Rng(SEED_MIX ^ seed);
        let mut table = WitResourceTable::<u64>::with_capacity(CAP);
        #[cfg(not(target_arch = "wasm32"))]
        let mut native = port::wit_table(ISSUER, CAP.into(), u32::MAX).unwrap();
        let mut model = Model::default();
        let mut owners: Vec<WitOwn> = Vec::new();
        let mut borrows: Vec<WitBorrow> = Vec::new();
        for step in 0..STEPS {
            let tenant = rng.below(TENANTS);
            let event: &[u8] = match rng.below(OPTIONS) {
                0 | 1 => {
                    let r = table.insert_own(tenant, step);
                    #[cfg(not(target_arch = "wasm32"))]
                    pair(
                        &mut trace,
                        port::wit_table_insert(&mut native, tenant, step),
                        r.as_ref()
                            .map(|o| token(o.handle()))
                            .map_err(|(_, e)| status(e)),
                    );
                    if model.live.len() as u32 == CAP {
                        let (v, e) = r.unwrap_err();
                        trace.bytes(TAG_FULL);
                        trace.words(&[v]);
                        value(&mut trace, e);
                        TAG_FULL
                    } else {
                        let own = r.unwrap();
                        let h = own.handle();
                        trace.bytes(TAG_ISSUED);
                        trace.words(&[
                            model.live.contains_key(&h).into(),
                            model.ever.contains(&h).into(),
                        ]);
                        model.live.insert(h, (tenant, step, 0));
                        model.ever.push(h);
                        owners.push(own);
                        TAG_ISSUED
                    }
                }
                2 => {
                    let h = candidate(&mut rng, &model);
                    #[cfg(not(target_arch = "wasm32"))]
                    pair(
                        &mut trace,
                        port::wit_table_lookup(&native, tenant, &token(h)),
                        expect_lookup(&model, tenant, h).map_err(|e| status(&e)),
                    );
                    trace.bytes(TAG_LOOKUP);
                    pair(
                        &mut trace,
                        table.lookup(tenant, h).copied(),
                        expect_lookup(&model, tenant, h),
                    );
                    TAG_LOOKUP
                }
                3 if !owners.is_empty() => {
                    let own = owners.swap_remove(rng.below(owners.len() as u64) as usize);
                    let h = own.handle();
                    let (owner, v, lends) = model.live[&h];
                    let actual_tenant = own.tenant();
                    let dropped = table.drop_own(own);
                    #[cfg(not(target_arch = "wasm32"))]
                    pair(
                        &mut trace,
                        port::wit_table_drop(&mut native, owner, &token(h)),
                        dropped.as_ref().copied().map_err(|(_, e)| status(e)),
                    );
                    match dropped {
                        Ok(got) => {
                            trace.bytes(TAG_DROP);
                            trace.words(&[owner, actual_tenant, got, v, lends.into()]);
                            model.live.remove(&h);
                            TAG_DROP
                        }
                        Err((own, e)) => {
                            trace.bytes(TAG_HELD);
                            trace.words(&[owner, actual_tenant, lends.into()]);
                            pair(
                                &mut trace,
                                e,
                                WitTableError::ResourceHasActiveBorrows {
                                    idx: h.idx,
                                    active_borrows: lends,
                                },
                            );
                            owners.push(own);
                            TAG_HELD
                        }
                    }
                }
                4 | 5 => {
                    let (t, h) = if !owners.is_empty() && rng.below(2) == 0 {
                        let o = &owners[rng.below(owners.len() as u64) as usize];
                        let t = if rng.below(4) == 0 {
                            tenant
                        } else {
                            o.tenant()
                        };
                        (t, o.handle())
                    } else {
                        (tenant, candidate(&mut rng, &model))
                    };
                    let want = expect_lookup(&model, t, h);
                    #[cfg(not(target_arch = "wasm32"))]
                    pair(
                        &mut trace,
                        port::wit_table_begin(&mut native, t, &token(h)),
                        want.as_ref().map(|_| ()).map_err(status),
                    );
                    match table.begin_borrow(t, h) {
                        Ok(b) => {
                            trace.bytes(TAG_BORROW);
                            trace.words(&[want.is_ok().into()]);
                            pair(&mut trace, table.get(&b).copied(), want);
                            model.live.get_mut(&h).unwrap().2 += 1;
                            borrows.push(b);
                            TAG_BORROW
                        }
                        Err(e) => {
                            let kind: &[u8] =
                                if matches!(e, WitTableError::UnauthorizedTenant { .. }) {
                                    TAG_DENIED
                                } else {
                                    TAG_STALE
                                };
                            trace.bytes(kind);
                            pair(&mut trace, Err(e), want);
                            kind
                        }
                    }
                }
                6 if !borrows.is_empty() => {
                    let b = borrows.swap_remove(rng.below(borrows.len() as u64) as usize);
                    let h = b.handle();
                    #[cfg(not(target_arch = "wasm32"))]
                    pair(
                        &mut trace,
                        port::wit_table_end(&mut native, b.tenant(), &token(h)),
                        Ok(()),
                    );
                    table.end_borrow(b).unwrap();
                    trace.bytes(TAG_END);
                    model.live.get_mut(&h).unwrap().2 -= 1;
                    TAG_END
                }
                7 if !owners.is_empty() => {
                    let at = rng.below(owners.len() as u64) as usize;
                    let own = owners.swap_remove(at);
                    let h = own.handle();
                    let to = rng.below(TENANTS);
                    let (_, v, lends) = model.live[&h];
                    #[cfg(not(target_arch = "wasm32"))]
                    let moved = port::wit_table_transfer(&mut native, own.tenant(), &token(h), to);
                    let transfer = table.transfer(own, to);
                    #[cfg(not(target_arch = "wasm32"))]
                    pair(
                        &mut trace,
                        moved,
                        transfer
                            .as_ref()
                            .map(|o| token(o.handle()))
                            .map_err(|(_, e)| status(e)),
                    );
                    match transfer {
                        Ok(moved) => {
                            let nh = moved.handle();
                            trace.bytes(TAG_MOVE);
                            trace.words(&[
                                lends.into(),
                                h.idx.into(),
                                nh.idx.into(),
                                h.generation.into(),
                                nh.generation.into(),
                            ]);
                            model.live.remove(&h);
                            model.live.insert(nh, (to, v, 0));
                            model.ever.push(nh);
                            owners.push(moved);
                            TAG_MOVE
                        }
                        Err((own, _)) => {
                            trace.bytes(TAG_BUSY);
                            trace.words(&[lends.into()]);
                            owners.push(own);
                            TAG_BUSY
                        }
                    }
                }
                _ => {
                    let h = candidate(&mut rng, &model);
                    let r = table.end_borrow_raw(tenant, h);
                    #[cfg(not(target_arch = "wasm32"))]
                    pair(
                        &mut trace,
                        port::wit_table_end(&mut native, tenant, &token(h)),
                        r.as_ref().copied().map_err(status),
                    );
                    match expect_lookup(&model, tenant, h) {
                        Err(e) => {
                            trace.bytes(TAG_RAW);
                            pair(&mut trace, r, Err(e));
                        }
                        Ok(_) if model.live[&h].2 == 0 => {
                            trace.bytes(TAG_RAW);
                            pair(&mut trace, r, Err(WitTableError::NoActiveBorrow(h)));
                        }
                        Ok(_) => {
                            trace.bytes(TAG_RESTORE);
                            r.unwrap();
                            table.begin_borrow_raw(tenant, h).unwrap();
                            #[cfg(not(target_arch = "wasm32"))]
                            port::wit_table_begin(&mut native, tenant, &token(h)).unwrap();
                        }
                    }
                    TAG_RAW
                }
            };
            coverage.bytes(event);
            trace.words(&[model.live.len() as u64, table.live_count() as u64]);
            #[cfg(not(target_arch = "wasm32"))]
            trace.words(&[port::wit_table_counts(&native).live]);
            for (h, (owner, v, lends)) in &model.live {
                let s = table.slot_state(h.idx).unwrap();
                slot(&mut trace, h.generation, *owner, *lends, true);
                slot(
                    &mut trace,
                    s.generation,
                    s.owner_tenant,
                    s.active_borrows,
                    s.live,
                );
                #[cfg(not(target_arch = "wasm32"))]
                {
                    let p = port::wit_table_slot(&native, h.idx.into()).unwrap();
                    slot(
                        &mut trace,
                        p.generation.get(),
                        p.tenant,
                        p.borrows.get(),
                        p.live.get(),
                    );
                    trace.words(&[*v, p.value]);
                }
            }
        }
        for b in borrows {
            #[cfg(not(target_arch = "wasm32"))]
            port::wit_table_end(&mut native, b.tenant(), &token(b.handle())).unwrap();
            table.end_borrow(b).unwrap();
        }
        for o in owners {
            #[cfg(not(target_arch = "wasm32"))]
            port::wit_table_drop(&mut native, o.tenant(), &token(o.handle())).unwrap();
            table.drop_own(o).unwrap();
        }
        #[cfg(not(target_arch = "wasm32"))]
        trace.words(&[port::wit_table_counts(&native).live]);
        trace.words(&[table.live_count() as u64, table.leaked_obligations()]);
        trace.verdict("table_sequence");
    }
    coverage.verdict("random_sequences_agree_with_the_reference_model");
}

#[cfg(not(target_arch = "wasm32"))]
#[test]
fn native_table_generations_retire_without_wrapping() {
    let mut trace = Trace::default();
    let tenant = 7;
    let mut table = port::wit_table(ISSUER, 1, 2).unwrap();
    let first = port::wit_table_insert(&mut table, tenant, u64::MAX).unwrap();
    let final_owner = port::wit_table_transfer(&mut table, tenant, &first, tenant).unwrap();
    trace.words(&[WitHandle::from_bits(final_owner.raw).generation.into()]);
    value(&mut trace, port::wit_table_lookup(&table, tenant, &first));
    value(
        &mut trace,
        port::wit_table_transfer(&mut table, tenant, &final_owner, 8),
    );
    value(
        &mut trace,
        port::wit_table_drop(&mut table, tenant, &final_owner),
    );
    value(&mut trace, port::wit_table_insert(&mut table, tenant, 3));
    let counts = port::wit_table_counts(&table);
    trace.words(&[counts.capacity, counts.retired, counts.live]);
    let mut empty = port::wit_table(ISSUER + 1, 0, u32::MAX).unwrap();
    value(&mut trace, port::wit_table_insert(&mut empty, tenant, 0));
    value(
        &mut trace,
        port::wit_table(ISSUER + 2, u64::MAX, u32::MAX).map(|_| ()),
    );
    let mut clamped = port::wit_table(ISSUER + 3, 1, 0).unwrap();
    let _ = port::wit_table_insert(&mut clamped, tenant, 123).unwrap();
    value(&mut trace, port::wit_table_reclaim(&mut clamped, tenant));
    trace.words(&[port::wit_table_counts(&clamped).retired]);
    trace.verdict("native_table_generations_retire_without_wrapping");
}

#[cfg(not(target_arch = "wasm32"))]
#[test]
fn native_table_reclaim_matches_rust_slot_order_and_revokes_lends() {
    let mut trace = Trace::default();
    let mut native = port::wit_table(ISSUER, 4, u32::MAX).unwrap();
    let mut rust = WitResourceTable::with_capacity(4);
    let mut tokens = Vec::new();
    for (tenant, value) in [(1, 10), (2, 20), (1, 30), (1, 40)] {
        let owner = rust.insert_own(tenant, value).unwrap();
        let h = token(rust.lower_to_guest(owner));
        pair(
            &mut trace,
            port::wit_table_insert(&mut native, tenant, value),
            Ok(h),
        );
        tokens.push(h);
    }
    let a = tokens[0];
    rust.begin_borrow_raw(1, WitHandle::from_bits(a.raw))
        .unwrap();
    port::wit_table_begin(&mut native, 1, &a).unwrap();
    value(&mut trace, port::wit_table_drop(&mut native, 1, &a));
    let mut released = Vec::new();
    trace.words(&[rust.reclaim_tenant(1, |v| released.push(v)) as u64]);
    pair(
        &mut trace,
        port::wit_table_reclaim(&mut native, 1).unwrap(),
        released,
    );
    value(&mut trace, port::wit_table_end(&mut native, 1, &a));
    value(&mut trace, port::wit_table_lookup(&native, 2, &tokens[1]));
    value(&mut trace, port::wit_table_reclaim(&mut native, 1));
    for v in [50, 60, 70] {
        let owner = rust.insert_own(1, v).unwrap();
        pair(
            &mut trace,
            port::wit_table_insert(&mut native, 1, v),
            Ok(token(rust.lower_to_guest(owner))),
        );
    }
    trace.words(&[port::wit_table_counts(&native).live]);
    value(&mut trace, port::wit_table_lookup(&native, 1, &a));
    for tenant in [1, 2] {
        let mut values = Vec::new();
        rust.reclaim_tenant(tenant, |v| values.push(v));
        pair(
            &mut trace,
            port::wit_table_reclaim(&mut native, tenant).unwrap(),
            values,
        );
    }
    trace.verdict("native_table_reclaim_matches_rust_slot_order_and_revokes_lends");
}

#[cfg(not(target_arch = "wasm32"))]
#[test]
fn native_table_checks_issuer_before_using_equal_guest_bits() {
    let mut trace = Trace::default();
    let mut left = port::wit_table(ISSUER, 1, u32::MAX).unwrap();
    let mut right = port::wit_table(ISSUER + 1, 1, u32::MAX).unwrap();
    let a = port::wit_table_insert(&mut left, 1, 10).unwrap();
    let b = port::wit_table_insert(&mut right, 1, 20).unwrap();
    trace.words(&[a.raw, b.raw]);
    value(&mut trace, port::wit_table_begin(&mut left, 1, &b));
    value(&mut trace, port::wit_table_lookup(&right, 1, &a));
    value(&mut trace, port::wit_table_drop(&mut right, 1, &a));
    value(&mut trace, port::wit_table_transfer(&mut right, 1, &a, 3));
    value(&mut trace, port::wit_table_drop(&mut right, 2, &b));
    value(&mut trace, port::wit_table_drop(&mut left, 1, &a));
    value(&mut trace, port::wit_table_drop(&mut right, 1, &b));
    trace.verdict("native_table_checks_issuer_before_using_equal_guest_bits");
}

#[test]
fn dropped_owners_and_borrows_are_counted_leaks() {
    let mut trace = Trace::default();
    let mut t = WitResourceTable::with_capacity(4);
    let own = t.insert_own(1, "x").unwrap();
    let b = t.begin_borrow(1, own.handle()).unwrap();
    drop(b);
    trace.words(&[t.leaked_obligations()]);
    let (own, e) = t.drop_own(own).unwrap_err();
    value(&mut trace, e);
    drop(own);
    trace.words(&[t.leaked_obligations(), t.live_count() as u64]);
    trace.verdict("dropped_owners_and_borrows_are_counted_leaks");
}

#[test]
fn owners_from_another_table_are_refused() {
    let mut trace = Trace::default();
    let mut t1 = WitResourceTable::with_capacity(2);
    let mut t2 = WitResourceTable::with_capacity(2);
    let a = t1.insert_own(1, 10u8).unwrap();
    let b = t2.insert_own(1, 20u8).unwrap();
    trace.words(&[a.handle().to_bits(), b.handle().to_bits()]);
    let (a, e) = t2.drop_own(a).unwrap_err();
    value(&mut trace, e);
    let lend = t1.begin_borrow(1, a.handle()).unwrap();
    value(&mut trace, t2.get(&lend));
    value(&mut trace, t1.get(&lend));
    t1.end_borrow(lend).unwrap();
    value(&mut trace, t1.drop_own(a).unwrap());
    value(&mut trace, t2.drop_own(b).unwrap());
    trace.verdict("owners_from_another_table_are_refused");
}

#[test]
fn teardown_reclaims_and_stales_host_owners() {
    let mut trace = Trace::default();
    let mut t = WitResourceTable::with_capacity(4);
    let a = t.insert_own(1, 1).unwrap();
    let b = t.insert_own(2, 2).unwrap();
    let lend = t.begin_borrow(1, a.handle()).unwrap();
    let mut got = Vec::new();
    trace.words(&[t.reclaim_tenant(1, |v| got.push(v)) as u64]);
    value(&mut trace, got);
    pair(
        &mut trace,
        t.lookup(1, a.handle()),
        Err(WitTableError::InvalidOrStaleHandle(a.handle())),
    );
    t.forget_reclaimed(a).unwrap();
    t.forget_reclaimed_borrow(lend).unwrap();
    let (b, e) = t.forget_reclaimed(b).unwrap_err();
    pair(&mut trace, e, WitTableError::StillLive(b.handle()));
    t.drop_own(b).unwrap();
    trace.words(&[t.leaked_obligations()]);
    trace.verdict("teardown_reclaims_and_stales_host_owners");
}

#[test]
fn guest_lowering_moves_the_obligation_to_teardown() {
    let mut trace = Trace::default();
    let mut t = WitResourceTable::with_capacity(2);
    let own = t.insert_own(7, ()).unwrap();
    let h = t.lower_to_guest(own);
    trace.words(&[t.leaked_obligations()]);
    let back = t.lift_from_guest(7, h).unwrap();
    value(&mut trace, t.lift_from_guest(8, h).unwrap_err());
    t.drop_own(back).unwrap();
    value(&mut trace, t.lift_from_guest(7, h).map(|_| ()));
    trace.verdict("guest_lowering_moves_the_obligation_to_teardown");
}
