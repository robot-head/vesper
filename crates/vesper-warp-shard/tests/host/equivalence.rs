//! SIMD == scalar property tests for kernels, lookup, batch update and idle
//! scan, over random tables with empty slots, rejected duplicates and
//! generation reuse.

pub mod observations;

#[path = "../common/mod.rs"]
mod common;

use common::{FixedHasher, Rng, supported_kernels};
use std::collections::HashMap;
use vesper_warp_shard::simd::scalar;
use vesper_warp_shard::{
    BatchError, ConnEvent, ConnEventDesc, ConnState, ConnTable, ConnectionId, InsertError, IsaPath,
    Kernels, LANES, MAX_BATCH, PN_LIMIT, SlotHandle, TableConfig,
};

const EDGE: [u64; 8] = [
    0,
    1,
    u32::MAX as u64,
    1 << 32,
    i64::MAX as u64,
    1 << 63,
    u64::MAX - 1,
    u64::MAX,
];

fn lanes_u64(rng: &mut Rng) -> [u64; LANES] {
    std::array::from_fn(|_| {
        if rng.chance(1, 3) {
            EDGE[rng.below(8) as usize]
        } else {
            rng.next() >> rng.below(64)
        }
    })
}

#[test]
fn kernels_match_scalar() {
    let mut rng = Rng(1);
    for k in supported_kernels() {
        const SAMPLES: usize = 20_000;
        const WINDOW: usize = 2_000;
        for _ in 0..SAMPLES / WINDOW {
            crate::observations::collect("equivalence/kernels_match_scalar", || {
                for _ in 0..WINDOW {
                    let a = lanes_u64(&mut rng);
                    let mut b = lanes_u64(&mut rng);
                    // Force some equal lanes so the equal-high-dword path is hit.
                    for l in 0..LANES {
                        if rng.chance(1, 4) {
                            b[l] = a[l];
                        } else if rng.chance(1, 4) {
                            b[l] = (a[l] & !0xffff_ffff) | (rng.next() & 0xffff_ffff);
                        }
                    }
                    crate::observations::pair(
                        "greater mask",
                        &k.gt_mask_u64(&a, &b),
                        &scalar::gt_mask_u64(&a, &b),
                    );
                    let bound = b[0];
                    crate::observations::pair(
                        "upper mask",
                        &k.le_mask_u64(&a, bound),
                        &!scalar::gt_mask_u64(&a, &[bound; LANES]),
                    );
                    let (mut x, mut y) = (a, a);
                    k.max_u64(&mut x, &b);
                    scalar::max_u64(&mut y, &b);
                    crate::observations::bytes(
                        "lane maximum",
                        x.map(u64::to_le_bytes).as_flattened(),
                        y.map(u64::to_le_bytes).as_flattened(),
                    );
                    let (mut x, mut y) = (a, a);
                    k.add_u64(&mut x, &b);
                    scalar::add_u64(&mut y, &b);
                    crate::observations::bytes(
                        "lane addition",
                        x.map(u64::to_le_bytes).as_flattened(),
                        y.map(u64::to_le_bytes).as_flattened(),
                    );
                    let (mut x, mut y) = (a, a);
                    k.sub_u64(&mut x, &b);
                    scalar::sub_u64(&mut y, &b);
                    crate::observations::bytes(
                        "lane subtraction",
                        x.map(u64::to_le_bytes).as_flattened(),
                        y.map(u64::to_le_bytes).as_flattened(),
                    );
                    let w: [u32; LANES] = std::array::from_fn(|i| {
                        if rng.chance(1, 3) {
                            7
                        } else {
                            (a[i] as u32) | (i as u32 & 1)
                        }
                    });
                    for key in [7, w[3], u32::MAX, 0] {
                        crate::observations::pair(
                            "key mask",
                            &k.eq_mask_u32(&w, key),
                            &scalar::eq_mask_u32(&w, key),
                        );
                    }
                }
            });
        }
    }
}

#[test]
fn reports_isa_paths() {
    crate::observations::collect("equivalence/reports_isa_paths", || {
        let detected = IsaPath::detect();
        let paths: Vec<_> = supported_kernels()
            .iter()
            .map(|k| k.path().name())
            .collect();
        eprintln!("warp-shard ISA: detected={detected} supported={paths:?}");
        crate::observations::sample("detected supported", &detected.is_supported());
        crate::observations::sample("scalar available", &Kernels::new(IsaPath::Scalar).is_ok());
        #[cfg(target_arch = "x86_64")]
        {
            crate::observations::sample("x86 SSE", &IsaPath::Sse2.is_supported());
            crate::observations::sample("x86 NEON", &IsaPath::Neon.is_supported());
            crate::observations::sample(
                "x86 NEON unavailable",
                &Kernels::new(IsaPath::Neon).is_err(),
            );
        }
        #[cfg(target_arch = "aarch64")]
        {
            crate::observations::sample("ARM NEON", &IsaPath::Neon.is_supported());
            crate::observations::pair("ARM detection", &detected, &IsaPath::Neon);
            crate::observations::sample("ARM AVX", &IsaPath::Avx2.is_supported());
        }
    })
}

fn cid(len: u8, rng: &mut Rng, small_space: bool) -> ConnectionId {
    let mut b = [0u8; 20];
    for x in b.iter_mut().take(usize::from(len)) {
        *x = if small_space {
            rng.below(3) as u8
        } else {
            rng.next() as u8
        };
    }
    ConnectionId::from_slice(&b[..usize::from(len)]).unwrap()
}

fn state(rng: &mut Rng) -> ConnState {
    let mut s = ConnState::new(
        ConnectionId::from_u64(rng.next()),
        rng.next() as u32,
        rng.below(1000),
    );
    s.bytes_in_flight = if rng.chance(1, 4) {
        u32::MAX - rng.below(5000) as u32
    } else {
        rng.below(100_000) as u32
    };
    s.largest_rx_pn = if rng.chance(1, 4) {
        None
    } else {
        Some(rng.below(PN_LIMIT))
    };
    s.next_tx_pn = rng.below(PN_LIMIT);
    s
}

/// A random table plus a model of what it should contain. Uses a small CID
/// alphabet for some lengths so duplicate inserts actually happen.
fn churn(
    k: IsaPath,
    cid_len: u8,
    capacity: u32,
    seed: u64,
) -> (
    ConnTable<FixedHasher>,
    HashMap<ConnectionId, SlotHandle>,
    Vec<SlotHandle>,
) {
    let mut t = ConnTable::with_hasher(
        TableConfig::new(capacity, cid_len).with_isa(k),
        FixedHasher::default(),
    )
    .unwrap();
    let mut rng = Rng(seed);
    let mut model: HashMap<ConnectionId, SlotHandle> = HashMap::new();
    let mut stale = Vec::new();
    let mut order: Vec<ConnectionId> = Vec::new();
    let small = cid_len <= 2;
    for _ in 0..capacity as usize * 3 {
        if rng.chance(2, 3) {
            let c = cid(cid_len, &mut rng, small);
            let r = t.insert(&c, &state(&mut rng));
            match (model.contains_key(&c), r) {
                (true, Err(InsertError::DuplicateCid)) => {}
                (false, Ok(h)) => {
                    model.insert(c, h);
                    order.push(c);
                }
                (false, Err(InsertError::Full)) => {
                    crate::observations::pair("churn.capacity", &(model.len() as u32), &capacity)
                }
                other => panic!("unexpected insert outcome {other:?}"),
            }
        } else if !model.is_empty() {
            let key = order.swap_remove(rng.below(order.len() as u64) as usize);
            let h = model.remove(&key).unwrap();
            let (got, _) = t.remove(h).unwrap();
            crate::observations::pair("churn.removed key", &got, &key);
            crate::observations::sample("churn.duplicate removal", &t.remove(h).is_err());
            stale.push(h);
        }
    }
    crate::observations::pair("churn.final size", &(t.len() as usize), &model.len());
    (t, model, stale)
}

#[test]
fn lookup_index_scan_and_scalar_agree() {
    crate::observations::collect("equivalence/lookup_index_scan_and_scalar_agree", || {
        for k in supported_kernels() {
            for (cid_len, capacity, seed) in [
                (8, 1000, 11),
                (1, 40, 12),
                (2, 300, 13),
                (20, 500, 14),
                (5, 64, 15),
            ] {
                let (t, model, stale) = churn(k.path(), cid_len, capacity, seed);
                for (c, &h) in &model {
                    let b = c.as_bytes();
                    crate::observations::pair("live index", &t.lookup(b).unwrap(), &Some(h));
                    crate::observations::pair(
                        "live tile",
                        &t.lookup_cid_simd(b).unwrap(),
                        &Some(h),
                    );
                    crate::observations::pair(
                        "live scalar",
                        &t.lookup_cid_scalar(b).unwrap(),
                        &Some(h),
                    );
                    crate::observations::pair("local ID", &t.local_cid(h).unwrap(), c);
                }
                let mut rng = Rng(seed ^ 0xabc);
                for _ in 0..2000 {
                    let c = cid(cid_len, &mut rng, cid_len <= 2);
                    let b = c.as_bytes();
                    let want = model.get(&c).copied();
                    crate::observations::pair("random index", &t.lookup(b).unwrap(), &want);
                    crate::observations::pair(
                        "random tile",
                        &t.lookup_scan_with(k, b).unwrap(),
                        &want,
                    );
                    crate::observations::pair(
                        "random scalar",
                        &t.lookup_cid_scalar(b).unwrap(),
                        &want,
                    );
                }
                // Removed handles stay stale even when their slot was reused.
                for h in stale {
                    crate::observations::sample(
                        "stale",
                        &(t.get(h).is_err() || model.values().any(|&m| m == h)),
                    );
                }
                let wrong = vec![0u8; usize::from(cid_len) + 1];
                crate::observations::sample("bad length index", &t.lookup(&wrong).is_err());
                crate::observations::sample("bad length tile", &t.lookup_cid_simd(&wrong).is_err());
            }
        }
    })
}

#[test]
fn generation_reuse_invalidates_old_handles() {
    crate::observations::collect(
        "equivalence/generation_reuse_invalidates_old_handles",
        || {
            let mut t =
                ConnTable::with_hasher(TableConfig::new(1, 8), FixedHasher::default()).unwrap();
            let s = ConnState::new(ConnectionId::EMPTY, 10, 0);
            let a = t.insert(&ConnectionId::from_u64(1), &s).unwrap();
            t.remove(a).unwrap();
            let b = t.insert(&ConnectionId::from_u64(2), &s).unwrap();
            crate::observations::pair("slot index", &a.index(), &b.index());
            crate::observations::pair("generation", &a.generation(), &b.generation());
            crate::observations::sample("old handle", &t.get(a).is_err());
            crate::observations::pair(
                "stale batch",
                &t.apply_batch(&[ConnEventDesc {
                    slot: a,
                    event: ConnEvent::PacketSent { bytes: 1 },
                }]),
                &Err(BatchError::StaleHandle { index: 0 }),
            );
            crate::observations::sample("old ID", &t.lookup(&1u64.to_be_bytes()).unwrap());
            crate::observations::pair("new ID", &t.lookup(&2u64.to_be_bytes()).unwrap(), &Some(b));
            crate::observations::pair(
                "full",
                &t.insert(&ConnectionId::from_u64(3), &s),
                &Err(InsertError::Full),
            );
            crate::observations::pair(
                "duplicate",
                &t.insert(&ConnectionId::from_u64(2), &s),
                &Err(InsertError::DuplicateCid),
            );
            crate::observations::sample(
                "invalid slot",
                &t.get(SlotHandle::from_raw(99, 0)).is_err(),
            );
        },
    )
}

fn random_batch(rng: &mut Rng, live: &[SlotHandle], stale: &[SlotHandle]) -> Vec<ConnEventDesc> {
    let n = rng.below(MAX_BATCH as u64 + 1) as usize;
    // Concentrate on a few slots so aggregation and shared tiles are exercised.
    let hot: Vec<SlotHandle> = (0..1 + rng.below(6))
        .map(|_| live[rng.below(live.len() as u64) as usize])
        .collect();
    (0..n)
        .map(|_| {
            let slot = if !stale.is_empty() && rng.chance(1, 400) {
                stale[rng.below(stale.len() as u64) as usize]
            } else if rng.chance(3, 4) {
                hot[rng.below(hot.len() as u64) as usize]
            } else {
                live[rng.below(live.len() as u64) as usize]
            };
            let big = rng.chance(1, 40);
            let bytes = if big {
                u32::MAX - rng.below(10) as u32
            } else {
                rng.below(1500) as u32
            };
            let event = match rng.below(5) {
                0 => ConnEvent::PacketReceived {
                    pn: if rng.chance(1, 300) {
                        PN_LIMIT + rng.below(5)
                    } else {
                        rng.below(PN_LIMIT)
                    },
                },
                1 => ConnEvent::PacketSent { bytes },
                2 => ConnEvent::BytesAcked { bytes },
                3 => ConnEvent::BytesLost { bytes },
                _ => ConnEvent::CwndUpdate {
                    cwnd_bytes: rng.next() as u32,
                },
            };
            ConnEventDesc { slot, event }
        })
        .collect()
}

// The HashMap iterators can use different random orders.
fn canonical(model: &HashMap<ConnectionId, SlotHandle>) -> Vec<(Vec<u8>, SlotHandle)> {
    let mut entries = model
        .iter()
        .map(|(cid, &slot)| (cid.as_bytes().to_vec(), slot))
        .collect::<Vec<_>>();
    entries.sort_unstable_by(|a, b| a.0.cmp(&b.0));
    entries
}

// Both output snapshots share the same input image. Encode a complete
// replacement record for each modified slot, retaining the slot offset.
// An empty delta reconstructs the input image exactly.
fn changes(before: &[ConnState], after: &[ConnState]) -> Vec<u8> {
    use std::io::Write as _;
    let mut delta = Vec::new();
    for (index, value) in after.iter().enumerate() {
        if before.get(index) != Some(value) {
            writeln!(&mut delta, "{index} {value:?}").unwrap();
        }
    }
    if before.len() != after.len() {
        writeln!(&mut delta, "size {}", after.len()).unwrap();
    }
    delta
}

fn slots(values: &[SlotHandle]) -> Vec<u8> {
    let mut data = Vec::new();
    for handle in values {
        data.extend_from_slice(&handle.index().to_le_bytes());
        data.extend_from_slice(&handle.generation().to_le_bytes());
    }
    data
}

fn snapshot(t: &ConnTable<FixedHasher>, live: &[SlotHandle]) -> Vec<ConnState> {
    live.iter().map(|&h| t.get(h).unwrap()).collect()
}

#[test]
fn batch_simd_matches_scalar() {
    crate::observations::collect("equivalence/batch_simd_matches_scalar", || {
        for k in supported_kernels() {
            let (mut a, model, stale) = churn(k.path(), 8, 400, 21);
            let (mut b, model_b, _) = churn(IsaPath::Scalar, 8, 400, 21);
            let live: Vec<SlotHandle> = model.values().copied().collect();
            crate::observations::pair("initial handles", &canonical(&model), &canonical(&model_b));
            let mut rng = Rng(99);
            let (mut ok, mut errs) = (0, 0);
            const CASES: usize = 4_000;
            const WINDOW: usize = 200;
            for _ in 0..CASES / WINDOW {
                crate::observations::collect("equivalence/batch", || {
                    for _ in 0..WINDOW {
                        let batch = random_batch(&mut rng, &live, &stale);
                        let before = snapshot(&a, &live);
                        let ra = a.apply_batch(&batch);
                        let rb = b.apply_batch_scalar(&batch);
                        crate::observations::pair("result", &ra, &rb);
                        if ra.is_err() {
                            errs += 1;
                            crate::observations::bytes(
                                "rollback",
                                &changes(&before, &snapshot(&a, &live)),
                                &[],
                            );
                        } else {
                            ok += 1;
                        }
                        crate::observations::bytes(
                            "updates",
                            &changes(&before, &snapshot(&a, &live)),
                            &changes(&before, &snapshot(&b, &live)),
                        );
                    }
                });
            }
            const MIN_ACCEPTED: usize = 500;
            const MIN_REJECTED: usize = 200;
            crate::observations::ordering("accepted", &ok, &MIN_ACCEPTED);
            crate::observations::ordering("rejected", &errs, &MIN_REJECTED);
            let too_long = vec![
                ConnEventDesc {
                    slot: live[0],
                    event: ConnEvent::PacketSent { bytes: 0 }
                };
                MAX_BATCH + 1
            ];
            crate::observations::pair(
                "SIMD limit",
                &a.apply_batch(&too_long),
                &Err(BatchError::TooLong { len: 65 }),
            );
            crate::observations::pair(
                "scalar limit",
                &b.apply_batch_scalar(&too_long),
                &Err(BatchError::TooLong { len: 65 }),
            );
        }
    })
}

#[test]
fn batch_semantics_examples() {
    crate::observations::collect("equivalence/batch_semantics_examples", || {
        let mut t =
            ConnTable::with_hasher(TableConfig::new(32, 8), FixedHasher::default()).unwrap();
        let mut s = ConnState::new(ConnectionId::EMPTY, 1000, 0);
        s.bytes_in_flight = 100;
        let h = t.insert(&ConnectionId::from_u64(1), &s).unwrap();
        let g = t.insert(&ConnectionId::from_u64(2), &s).unwrap();
        let d = |slot, event| ConnEventDesc { slot, event };
        // Net semantics: ack before send within one batch is fine.
        t.apply_batch(&[
            d(h, ConnEvent::BytesAcked { bytes: 150 }),
            d(h, ConnEvent::PacketSent { bytes: 100 }),
            d(h, ConnEvent::PacketReceived { pn: 9 }),
            d(h, ConnEvent::PacketReceived { pn: 4 }),
            d(h, ConnEvent::CwndUpdate { cwnd_bytes: 5 }),
            d(h, ConnEvent::CwndUpdate { cwnd_bytes: 7 }),
        ])
        .unwrap();
        let st = t.get(h).unwrap();
        crate::observations::sample(
            "summary",
            &(st.bytes_in_flight, st.largest_rx_pn, st.cwnd_bytes),
        );
        // Underflow on g is reported at g's first descriptor even though h's
        // overflow descriptor comes later.
        let r = t.apply_batch(&[
            d(h, ConnEvent::PacketReceived { pn: 1 }),
            d(g, ConnEvent::BytesLost { bytes: 101 }),
            d(h, ConnEvent::PacketSent { bytes: u32::MAX }),
        ]);
        crate::observations::pair(
            "overflow",
            &r,
            &Err(BatchError::BytesInFlightOverflow { index: 0 }),
        );
        let r = t.apply_batch(&[
            d(g, ConnEvent::BytesLost { bytes: 101 }),
            d(h, ConnEvent::PacketSent { bytes: u32::MAX }),
        ]);
        crate::observations::pair(
            "underflow",
            &r,
            &Err(BatchError::BytesInFlightUnderflow { index: 0 }),
        );
        crate::observations::pair(
            "packet limit",
            &t.apply_batch(&[d(h, ConnEvent::PacketReceived { pn: PN_LIMIT })]),
            &Err(BatchError::PacketNumberRange {
                index: 0,
                pn: PN_LIMIT,
            }),
        );
        crate::observations::pair("unchanged", &t.get(h).unwrap(), &st);
        t.apply_batch(&[]).unwrap();
    })
}

#[test]
fn idle_scan_simd_matches_scalar_with_resumption() {
    crate::observations::collect(
        "equivalence/idle_scan_simd_matches_scalar_with_resumption",
        || {
            for k in supported_kernels() {
                let (t, model, _) = churn(k.path(), 8, 700, 31);
                let mut rng = Rng(5);
                const QUERIES: usize = 200;
                const WINDOW: usize = 20;
                for _ in 0..QUERIES / WINDOW {
                    crate::observations::collect("equivalence/resumption", || {
                        for _ in 0..WINDOW {
                            let now = rng.below(1100);
                            let mut want: Vec<SlotHandle> = model
                                .values()
                                .copied()
                                .filter(|&h| t.get(h).unwrap().idle_deadline_ns <= now)
                                .collect();
                            want.sort_by_key(|h| h.index());
                            for chunk in [1usize, 7, 16, 64, 1000] {
                                let collect = |kern: Kernels| {
                                    let mut got = Vec::new();
                                    let mut buf = vec![SlotHandle::from_raw(0, 0); chunk];
                                    let mut at = 0;
                                    loop {
                                        let r = t.scan_idle_with(kern, now, at, &mut buf);
                                        got.extend_from_slice(&buf[..r.written]);
                                        match r.resume_at {
                                            Some(next) => {
                                                crate::observations::pair(
                                                    "page", &r.written, &chunk,
                                                );
                                                at = next;
                                            }
                                            None => break got,
                                        }
                                    }
                                };
                                crate::observations::bytes(
                                    "SIMD handles",
                                    &slots(&collect(k)),
                                    &slots(&want),
                                );
                                crate::observations::bytes(
                                    "scalar handles",
                                    &slots(&collect(Kernels::scalar())),
                                    &slots(&want),
                                );
                            }
                        }
                    });
                }
                let mut empty: [SlotHandle; 0] = [];
                let r = t.scan_idle(u64::MAX, 0, &mut empty);
                crate::observations::sample("no buffer", &r.written);
                crate::observations::sample("resume", &r.resume_at.is_some());
                crate::observations::sample(
                    "past end",
                    &t.scan_idle(u64::MAX, u32::MAX, &mut [SlotHandle::from_raw(0, 0)])
                        .written,
                );
            }
        },
    )
}

#[test]
fn compaction_preserves_connections_and_relocates_handles() {
    crate::observations::collect(
        "equivalence/compaction_preserves_connections_and_relocates_handles",
        || {
            for k in supported_kernels() {
                let (mut t, mut model, _) = churn(k.path(), 8, 500, 41);
                // Punch holes so compaction has work to do and the table is not full.
                let victims: Vec<ConnectionId> = model
                    .keys()
                    .copied()
                    .filter(|c| c.as_bytes()[0] % 3 == 0)
                    .collect();
                for c in victims {
                    t.remove(model.remove(&c).unwrap()).unwrap();
                }
                crate::observations::ordering("capacity", &t.len(), &t.capacity());
                let before: HashMap<ConnectionId, ConnState> = model
                    .iter()
                    .map(|(c, &h)| (*c, t.get(h).unwrap()))
                    .collect();
                let mut moves = HashMap::new();
                let n = t.compact(|r| {
                    moves.insert(r.from, r.to);
                });
                crate::observations::pair("moved count", &n, &moves.len());
                for (c, h) in model.iter_mut() {
                    if let Some(&to) = moves.get(h) {
                        crate::observations::sample("relocated", &t.get(*h).is_err());
                        *h = to;
                    }
                    crate::observations::ordering("dense", &h.index(), &t.len());
                    crate::observations::pair("state", &t.get(*h).unwrap(), &before[c]);
                    crate::observations::pair("index", &t.lookup(c.as_bytes()).unwrap(), &Some(*h));
                    crate::observations::pair(
                        "tile",
                        &t.lookup_cid_simd(c.as_bytes()).unwrap(),
                        &Some(*h),
                    );
                }
                // Inserting after compaction fills the lowest free slot.
                let len = t.len();
                let h = t
                    .insert(
                        &ConnectionId::from_u64(u64::MAX),
                        &ConnState::new(ConnectionId::EMPTY, 1, 0),
                    )
                    .unwrap();
                crate::observations::pair("lowest free", &h.index(), &len);
                crate::observations::sample("fixed point", &t.compact(|_| {}));
            }
        },
    )
}

#[test]
fn rejects_bad_configs_and_inputs() {
    crate::observations::collect("equivalence/rejects_bad_configs_and_inputs", || {
        use vesper_warp_shard::{ConfigError, MAX_CAPACITY, SetError};
        crate::observations::pair(
            "zero capacity",
            &ConnTable::new(TableConfig::new(0, 8)).err(),
            &Some(ConfigError::ZeroCapacity),
        );
        crate::observations::pair(
            "excess capacity",
            &ConnTable::new(TableConfig::new(MAX_CAPACITY + 1, 8)).err(),
            &Some(ConfigError::CapacityTooLarge {
                requested: MAX_CAPACITY + 1,
            }),
        );
        crate::observations::pair(
            "zero length",
            &ConnTable::new(TableConfig::new(16, 0)).err(),
            &Some(ConfigError::CidLength { len: 0 }),
        );
        crate::observations::pair(
            "oversize length",
            &ConnTable::new(TableConfig::new(16, 21)).err(),
            &Some(ConfigError::CidLength { len: 21 }),
        );
        let unsupported = IsaPath::ALL
            .into_iter()
            .find(|p| !p.is_supported())
            .unwrap();
        crate::observations::sample(
            "ISA rejected",
            &matches!(
                ConnTable::new(TableConfig::new(16, 8).with_isa(unsupported)),
                Err(ConfigError::Isa(_))
            ),
        );
        crate::observations::sample("long ID", &ConnectionId::from_slice(&[0; 21]).is_err());
        let mut t = ConnTable::new(TableConfig::new(16, 8)).unwrap();
        let mut s = ConnState::new(ConnectionId::EMPTY, 1, 0);
        crate::observations::pair(
            "insert length",
            &t.insert(&ConnectionId::from_slice(&[1; 4]).unwrap(), &s),
            &Err(InsertError::CidLength {
                expected: 8,
                got: 4,
            }),
        );
        s.largest_rx_pn = Some(PN_LIMIT);
        crate::observations::pair(
            "packet number",
            &t.insert(&ConnectionId::from_u64(1), &s),
            &Err(InsertError::PacketNumberRange { pn: PN_LIMIT }),
        );
        s.largest_rx_pn = None;
        let h = t.insert(&ConnectionId::from_u64(1), &s).unwrap();
        s.next_tx_pn = PN_LIMIT + 1;
        crate::observations::pair(
            "set packet",
            &t.set(h, &s),
            &Err(SetError::PacketNumberRange { pn: PN_LIMIT + 1 }),
        );
        s.next_tx_pn = PN_LIMIT;
        t.set(h, &s).unwrap();
        crate::observations::pair("retained packet", &t.get(h).unwrap().next_tx_pn, &PN_LIMIT);
    })
}
