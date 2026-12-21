//! `ConnTable::rekey`: a retired local CID stops
//! routing, the new one routes to the same slot, both lookup paths agree,
//! and the table is unchanged after every rejected call.

pub mod observations;

use vesper_warp_shard::{ConnState, ConnTable, ConnectionId, IsaPath, RekeyError, TableConfig};

fn cid(v: u64) -> ConnectionId {
    ConnectionId::from_u64(v)
}

fn table(isa: IsaPath) -> ConnTable {
    ConnTable::new(TableConfig::new(64, 8).with_isa(isa)).expect("table")
}

fn paths() -> Vec<IsaPath> {
    [IsaPath::Scalar, IsaPath::detect()]
        .into_iter()
        .filter(|p| p.is_supported())
        .collect()
}

#[test]
fn rekey_moves_routing_to_the_new_cid() {
    crate::observations::collect("rekey/rekey_moves_routing_to_the_new_cid", || {
        for isa in paths() {
            let mut t = table(isa);
            let state = ConnState::new(cid(0xAA), 12_000, 77);
            let h = t.insert(&cid(1), &state).expect("insert");
            let other = t.insert(&cid(2), &state).expect("insert");
            crate::observations::pair("retired key", &t.rekey(h, &cid(100)), &Ok(cid(1)));
            for bytes in [cid(1), cid(100), cid(2)] {
                let a = t.lookup(bytes.as_bytes()).expect("lookup");
                let b = t.lookup_cid_simd(bytes.as_bytes()).expect("simd");
                let c = t.lookup_cid_scalar(bytes.as_bytes()).expect("scalar");
                crate::observations::pair("indexed vs scanned", &a, &b);
                crate::observations::pair("indexed vs scalar", &a, &c);
            }
            crate::observations::sample("old route", &t.lookup(cid(1).as_bytes()));
            crate::observations::pair("new route", &t.lookup(cid(100).as_bytes()), &Ok(Some(h)));
            crate::observations::pair("peer route", &t.lookup(cid(2).as_bytes()), &Ok(Some(other)));
            crate::observations::pair("local key", &t.local_cid(h), &Ok(cid(100)));
            // Handle and state survive.
            crate::observations::sample("deadline", &t.get(h).expect("live").idle_deadline_ns);
            crate::observations::sample("count", &t.len());
            // Rekeying again and removing still keep the index consistent.
            crate::observations::pair("move again", &t.rekey(h, &cid(101)), &Ok(cid(100)));
            crate::observations::pair("same key", &t.rekey(h, &cid(101)), &Ok(cid(101)));
            crate::observations::pair("removed key", &t.remove(h).map(|(c, _)| c), &Ok(cid(101)));
            crate::observations::sample("drop route", &t.lookup(cid(101).as_bytes()));
            let again = t.insert(&cid(1), &state).expect("old CID reusable");
            crate::observations::pair("reused key", &t.lookup(cid(1).as_bytes()), &Ok(Some(again)));
        }
    })
}

#[test]
fn rejected_rekeys_leave_the_table_unchanged() {
    crate::observations::collect("rekey/rejected_rekeys_leave_the_table_unchanged", || {
        let mut t = table(IsaPath::Scalar);
        let state = ConnState::new(cid(0xAA), 12_000, 0);
        let a = t.insert(&cid(1), &state).expect("insert");
        let _b = t.insert(&cid(2), &state).expect("insert");
        crate::observations::pair(
            "duplicate",
            &t.rekey(a, &cid(2)),
            &Err(RekeyError::DuplicateCid),
        );
        let short = ConnectionId::from_slice(&[1, 2, 3]).expect("cid");
        crate::observations::pair(
            "short",
            &t.rekey(a, &short),
            &Err(RekeyError::CidLength {
                expected: 8,
                got: 3,
            }),
        );
        crate::observations::pair("kept route", &t.lookup(cid(1).as_bytes()), &Ok(Some(a)));
        let (_, _) = t.remove(a).expect("remove");
        crate::observations::pair("stale", &t.rekey(a, &cid(9)), &Err(RekeyError::Stale));
        crate::observations::sample("stale route", &t.lookup(cid(9).as_bytes()));
    })
}
