//! Differential test of the Rust and Vesper WIT tables against the Lean model
//! in `lean/NexusHandles.lean`.
//!
//! Random operation sequences (inserts, lookups and borrows of issued,
//! stale, forged and cross-tenant handles, drops, transfers, teardown, with a
//! low generation ceiling so slots retire) run on both tables and are
//! replayed through Lean's `step`. Every result must match. The Lean
//! theorems apply to the model. These runs test the two implementations.

mod client;
use client::Trace;
#[cfg(not(target_arch = "wasm32"))]
use vesper_nexus::table as port;
use vesper_nexus::{WitHandle, WitResourceTable, WitTableError};

const SEQUENCES: u64 = 8;
const STEPS: usize = 600;
const SEED_BASE: u64 = 0x5eed_0000;
const ERR_INVALID_OR_STALE: &str = "invalidOrStale";
const ERR_UNAUTHORIZED_TENANT: &str = "unauthorizedTenant";
const ERR_ACTIVE_BORROWS: &str = "activeBorrows";
const ERR_NO_ACTIVE_BORROW: &str = "noActiveBorrow";
const ERR_BORROW_OVERFLOW: &str = "borrowOverflow";
const ERR_TABLE_FULL: &str = "tableFull";
const ERR_GENERATION_EXHAUSTED: &str = "generationExhausted";

fn source(file: &str) -> Vec<u8> {
    let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../lean");
    std::fs::read(dir.join(file)).expect("Lean source")
}

fn err_name(e: &WitTableError) -> &'static str {
    match e {
        WitTableError::InvalidOrStaleHandle(_) => ERR_INVALID_OR_STALE,
        WitTableError::UnauthorizedTenant { .. } => ERR_UNAUTHORIZED_TENANT,
        WitTableError::ResourceHasActiveBorrows { .. } => ERR_ACTIVE_BORROWS,
        WitTableError::NoActiveBorrow(_) => ERR_NO_ACTIVE_BORROW,
        WitTableError::BorrowOverflow(_) => ERR_BORROW_OVERFLOW,
        WitTableError::TableFull { .. } => ERR_TABLE_FULL,
        WitTableError::GenerationExhausted(_) => ERR_GENERATION_EXHAUSTED,
        // Host-owner bookkeeping, not part of the guest-integer model.
        WitTableError::ForeignOwner | WitTableError::StillLive(_) => "unmodelled",
    }
}

#[test]
fn lean_and_rust_vocabularies_agree() {
    let mut trace = Trace::default();
    trace.bytes(&source("NexusHandles.lean"));
    let h = WitHandle {
        idx: 0,
        generation: 0,
    };
    for e in [
        WitTableError::InvalidOrStaleHandle(h),
        WitTableError::UnauthorizedTenant { actual: 0 },
        WitTableError::ResourceHasActiveBorrows {
            idx: 0,
            active_borrows: 1,
        },
        WitTableError::NoActiveBorrow(h),
        WitTableError::BorrowOverflow(h),
        WitTableError::TableFull { capacity: 0 },
        WitTableError::GenerationExhausted(h),
    ] {
        trace.bytes(err_name(&e).as_bytes());
    }
    trace.verdict("lean/vocabulary");
}

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

#[derive(Clone, Copy)]
enum Action {
    Insert(u64),
    Lookup,
    Begin,
    End,
    Drop,
    Transfer(u64),
    Reclaim,
}

#[cfg(not(target_arch = "wasm32"))]
fn native_step(
    t: &mut port::WitTable,
    issuer: u64,
    tenant: u64,
    h: WitHandle,
    action: Action,
    minted_by: &mut u64,
) -> String {
    let token = port::TableToken {
        issuer,
        raw: h.to_bits(),
    };
    let owner = |t: port::TableToken| {
        *minted_by = t.issuer;
        let h = WitHandle::from_bits(t.raw);
        format!("ok {} {}", h.idx, h.generation)
    };
    let value = |v| format!("ok {v}");
    let unit = |()| "ok".to_string();
    match action {
        Action::Insert(v) => port::wit_table_insert(t, tenant, v).map(owner),
        Action::Lookup => port::wit_table_lookup(t, tenant, &token).map(value),
        Action::Begin => port::wit_table_begin(t, tenant, &token).map(unit),
        Action::End => port::wit_table_end(t, tenant, &token).map(unit),
        Action::Drop => port::wit_table_drop(t, tenant, &token).map(value),
        Action::Transfer(to) => port::wit_table_transfer(t, tenant, &token, to).map(owner),
        Action::Reclaim => port::wit_table_reclaim(t, tenant).map(|v| value(v.len() as u64)),
    }
    .unwrap_or_else(|status| {
        let name = match status {
            port::TABLE_STATUS_INVALID_HANDLE => ERR_INVALID_OR_STALE,
            port::TABLE_STATUS_UNAUTHORIZED => ERR_UNAUTHORIZED_TENANT,
            port::TABLE_STATUS_ACTIVE_BORROWS => ERR_ACTIVE_BORROWS,
            port::TABLE_STATUS_NO_ACTIVE_BORROW => ERR_NO_ACTIVE_BORROW,
            port::TABLE_STATUS_BORROW_OVERFLOW => ERR_BORROW_OVERFLOW,
            port::TABLE_STATUS_FULL => ERR_TABLE_FULL,
            port::TABLE_STATUS_GENERATION_EXHAUSTED => ERR_GENERATION_EXHAUSTED,
            _ => panic!("unexpected native table status {status}"),
        };
        format!("err {name}")
    })
}

// Keep the fixture operations and the two tables' observations in the
// same order so Vesper can match every response against the Lean model.
fn record(seed: u64, trace: &mut Trace, input: &mut String) {
    const CAP: u32 = 6;
    const MAX_GEN: u32 = 4;
    let mut rng = Rng(seed);
    let mut t = WitResourceTable::<u64>::with_generation_limit(CAP, MAX_GEN);
    #[cfg(not(target_arch = "wasm32"))]
    let mut native = port::wit_table(seed, CAP.into(), MAX_GEN).unwrap();
    let mut issued: Vec<WitHandle> = Vec::new();
    input.push_str(&format!("init {CAP} {MAX_GEN}\n"));
    trace.words(&[seed]);
    let render_unit = |r: Result<(), WitTableError>| match r {
        Ok(()) => "ok".to_string(),
        Err(e) => format!("err {}", err_name(&e)),
    };
    for step in 0..STEPS {
        let tenant = rng.below(3);
        let h = if !issued.is_empty() && rng.below(4) != 0 {
            let h = issued[rng.below(issued.len() as u64) as usize];
            match rng.below(5) {
                0 => WitHandle {
                    generation: h.generation + 1,
                    ..h
                },
                1 => WitHandle {
                    idx: h.idx + 1,
                    ..h
                },
                _ => h,
            }
        } else {
            WitHandle {
                idx: rng.below(8) as u32,
                generation: rng.below(6) as u32,
            }
        };
        let hs = format!("{} {}", h.idx, h.generation);
        let action = match rng.below(10) {
            0..=2 => Action::Insert(step as u64),
            3 => Action::Lookup,
            4 | 5 => Action::Begin,
            6 => Action::End,
            7 => Action::Drop,
            8 => Action::Transfer(rng.below(3)),
            _ if rng.below(4) == 0 => Action::Reclaim,
            _ => Action::Lookup,
        };
        let (line, out) = match action {
            Action::Insert(v) => {
                let out = match t.insert_own(tenant, v) {
                    Ok(own) => {
                        let h = t.lower_to_guest(own);
                        issued.push(h);
                        format!("ok {} {}", h.idx, h.generation)
                    }
                    Err((_, e)) => format!("err {}", err_name(&e)),
                };
                (format!("insert {tenant} {v}"), out)
            }
            Action::Lookup => (
                format!("lookup {tenant} {hs}"),
                match t.lookup(tenant, h) {
                    Ok(v) => format!("ok {v}"),
                    Err(e) => format!("err {}", err_name(&e)),
                },
            ),
            Action::Begin => (
                format!("borrow {tenant} {hs}"),
                render_unit(t.begin_borrow_raw(tenant, h)),
            ),
            Action::End => (
                format!("unborrow {tenant} {hs}"),
                render_unit(t.end_borrow_raw(tenant, h)),
            ),
            Action::Drop => (
                format!("drop {tenant} {hs}"),
                match t.drop_own_raw(tenant, h) {
                    Ok(v) => format!("ok {v}"),
                    Err(e) => format!("err {}", err_name(&e)),
                },
            ),
            Action::Transfer(to) => (
                format!("transfer {tenant} {hs} {to}"),
                match t.transfer_raw(tenant, h, to) {
                    Ok(h) => {
                        issued.push(h);
                        format!("ok {} {}", h.idx, h.generation)
                    }
                    Err(e) => format!("err {}", err_name(&e)),
                },
            ),
            Action::Reclaim => (
                format!("reclaim {tenant}"),
                format!("ok {}", t.reclaim_tenant(tenant, |_| {})),
            ),
        };
        trace.bytes(out.as_bytes());
        #[cfg(not(target_arch = "wasm32"))]
        {
            let mut issuer = seed;
            let result = native_step(&mut native, seed, tenant, h, action, &mut issuer);
            let counts = port::wit_table_counts(&native);
            trace.bytes(result.as_bytes());
            trace.words(&[
                issuer,
                counts.live,
                t.live_count() as u64,
                counts.retired,
                u64::from(t.retired_slots()),
            ]);
        }
        input.push_str(&line);
        input.push('\n');
    }
}

fn sequences(trace: &mut Trace) -> String {
    let mut input = String::new();
    trace.words(&[u64::from(cfg!(not(target_arch = "wasm32")))]);
    for seed in 1..=SEQUENCES {
        record(SEED_BASE + seed, trace, &mut input);
    }
    input
}

#[test]
fn rust_sequences_cover_every_outcome() {
    let mut trace = Trace::default();
    sequences(&mut trace);
    trace.verdict("lean/outcomes");
}

#[test]
fn lean_model_matches_rust_table() {
    if std::env::var_os("VESPER_LEAN").is_none() {
        eprintln!("VESPER_LEAN unset; Lean executable-model differential skipped");
        return;
    }
    let mut trace = Trace::default();
    let mut input = sequences(&mut trace);
    input.push_str("bogus line\n");
    trace.bytes(input.as_bytes());
    trace.bytes(&source("NexusHandles.lean"));
    trace.bytes(&source("NexusHandles/Fixture.lean"));
    trace.bytes(
        std::env::temp_dir()
            .to_str()
            .expect("UTF-8 scratch path")
            .as_bytes(),
    );
    trace.verdict("lean/replay");
}
