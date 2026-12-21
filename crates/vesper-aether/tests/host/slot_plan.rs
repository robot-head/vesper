//! Observe the complete result of each KVM slot-plan operation (§37.5).
mod observe;
use observe::Trace;
use vesper_aether::slot_plan::*;
use vesper_aether::*;
use vesper_loom_cas::{Domain, blob_id};

const P: u64 = PAGE_SIZE_4K;
const ADDRESS_BITS: u32 = 36;
const SLOT_SPACING: u64 = 0x100_0000;

fn region(slot: u32, gpa: u64, size: u64, hva: u64, flags: u32) -> PlannedRegion {
    PlannedRegion {
        slot,
        flags,
        guest_phys_addr: gpa,
        memory_size: size,
        userspace_addr: hva,
    }
}
fn verify(regions: Vec<PlannedRegion>) -> Result<VerifiedKvmSlotPlan, PlanError> {
    KvmSlotPlan::from_regions(7, regions)?.verify(&KvmHostLimits::default())
}
fn record<T: std::fmt::Debug>(t: &mut Trace, result: T) {
    t.bytes(format!("{result:?}").as_bytes());
}

#[test]
fn accepts_adjacent_aligned_slots() {
    let mut t = observe::start();
    let plan = verify(vec![
        region(0, 0, 2 * P, 0x10_0000, 0),
        region(1, 2 * P, P, 0x10_0000 + 2 * P, KVM_MEM_READONLY),
        region(2, 0x10_0000, P, 0x20_0000, KVM_MEM_LOG_DIRTY_PAGES),
    ]);
    record(
        &mut t,
        plan.map(|p| (p.vm_id(), p.regions().len(), p.regions()[1].read_only())),
    );
    t.verdict("accepts_adjacent_aligned_slots");
}

#[test]
fn rejects_each_malformed_region() {
    let ok = region(3, P, P, 0x40_0000, 0);
    let end = (1 << ADDRESS_BITS) - P;
    let mut t = observe::start();
    for bad in [
        PlannedRegion {
            memory_size: 0,
            ..ok
        },
        PlannedRegion {
            guest_phys_addr: P + 1,
            ..ok
        },
        PlannedRegion {
            userspace_addr: 0x40_0008,
            ..ok
        },
        PlannedRegion {
            memory_size: P + 512,
            ..ok
        },
        PlannedRegion {
            guest_phys_addr: u64::MAX - P + 1,
            ..ok
        },
        PlannedRegion {
            userspace_addr: u64::MAX - P + 1,
            ..ok
        },
        PlannedRegion {
            userspace_addr: 0,
            ..ok
        },
        PlannedRegion { flags: 4, ..ok },
        PlannedRegion {
            flags: KVM_MEM_READONLY | KVM_MEM_LOG_DIRTY_PAGES,
            ..ok
        },
        PlannedRegion { slot: 32, ..ok },
        PlannedRegion {
            guest_phys_addr: end,
            memory_size: 2 * P,
            ..ok
        },
    ] {
        record(&mut t, verify(vec![bad]));
    }
    record(
        &mut t,
        verify(vec![PlannedRegion {
            guest_phys_addr: end,
            ..ok
        }])
        .map(|_| ()),
    );
    t.verdict("rejects_each_malformed_region");
}

#[test]
fn rejects_overlaps_duplicates_and_capability_gaps() {
    let mut t = observe::start();
    let a = region(0, 0, 4 * P, 0x10_0000, 0);
    let b = region(1, P, P, 0x20_0000, 0);
    let c = region(2, 3 * P, 2 * P, 0x30_0000, 0);
    record(&mut t, verify(vec![b, c, a]));
    record(
        &mut t,
        verify(vec![
            region(0, 0, P, 0x10_0000, 0),
            region(1, 8 * P, P, 0x10_0000, 0),
        ]),
    );
    record(
        &mut t,
        verify(vec![
            region(4, 0, P, 0x10_0000, 0),
            region(4, 8 * P, P, 0x20_0000, 0),
        ]),
    );
    let no_ro = KvmHostLimits {
        readonly_mem: false,
        ..KvmHostLimits::default()
    };
    record(
        &mut t,
        KvmSlotPlan::from_regions(1, vec![region(0, 0, P, 0x10_0000, KVM_MEM_READONLY)])
            .unwrap()
            .verify(&no_ro),
    );
    let two = KvmHostLimits {
        max_slots: 2,
        ..KvmHostLimits::default()
    };
    let three = (0..3)
        .map(|i| region(i, u64::from(i) * P, P, 0x10_0000 + u64::from(i) * P, 0))
        .collect();
    record(
        &mut t,
        KvmSlotPlan::from_regions(1, three).unwrap().verify(&two),
    );
    record(&mut t, KvmSlotPlan::from_regions(1, vec![]));
    let bad = KvmHostLimits {
        guest_phys_bits: 65,
        ..KvmHostLimits::default()
    };
    record(
        &mut t,
        KvmSlotPlan::from_regions(1, vec![a]).unwrap().verify(&bad),
    );
    t.verdict("rejects_overlaps_duplicates_and_capability_gaps");
}

#[test]
fn overlap_check_matches_pairwise_definition() {
    let spans: Vec<_> = (0..4u64)
        .flat_map(|s| (1..=3u64).map(move |l| (s, l)))
        .collect();
    let mut t = observe::start();
    for &a in &spans {
        for &b in &spans {
            for &c in &spans {
                let regions = [a, b, c]
                    .into_iter()
                    .enumerate()
                    .map(|(i, (s, l))| {
                        region(i as u32, s * P, l * P, SLOT_SPACING * (i as u64 + 1), 0)
                    })
                    .collect();
                record(&mut t, verify(regions).map(|_| ()));
            }
        }
    }
    t.verdict("overlap_check_matches_pairwise_definition");
}

#[test]
fn cross_vm_sharing_only_for_identical_read_only_ranges() {
    let mut t = observe::start();
    let shared = region(1, 0x10_0000, P, 0x80_0000, KVM_MEM_READONLY);
    let vm = |id: u64, extra: PlannedRegion| {
        KvmSlotPlan::from_regions(id, vec![region(0, 0, P, 0x10_0000 * (id + 1), 0), extra])
            .unwrap()
            .verify(&KvmHostLimits::default())
            .unwrap()
    };
    let a = vm(1, shared);
    let b = vm(2, shared);
    let writable = vm(3, PlannedRegion { flags: 0, ..shared });
    let partial = vm(
        4,
        PlannedRegion {
            memory_size: 2 * P,
            ..shared
        },
    );
    let alias = KvmSlotPlan::from_regions(5, vec![region(0, 0, P, 0x20_0000, 0)])
        .unwrap()
        .verify(&KvmHostLimits::default())
        .unwrap();
    for other in [&b, &a, &writable, &partial, &alias] {
        record(&mut t, verify_cross_vm(&[&a, other]));
    }
    t.verdict("cross_vm_sharing_only_for_identical_read_only_ranges");
}

#[test]
fn snapshot_map_becomes_read_only_cas_and_private_slots() {
    let bytes = [3u8; PAGE_BYTES];
    let object = blob_id(Domain::Artifact, &bytes);
    let cas = CasPage {
        object,
        object_len: P,
        offset: 0,
    };
    let entries = vec![
        SlotSnapshot {
            slot: MemorySlot {
                vm_id: 9,
                slot_id: 0,
                guest_start: 0,
                host_virtual_start: 0x100_0000,
                byte_len: 2 * P,
                permission: Permission::Private,
            },
            pages: vec![PageMapping::Zero, PageMapping::PrivateCow(cas)],
        },
        SlotSnapshot {
            slot: MemorySlot {
                vm_id: 9,
                slot_id: 1,
                guest_start: 0x10_0000,
                host_virtual_start: 0x200_0000,
                byte_len: P,
                permission: Permission::ReadOnlyCas {
                    object,
                    object_len: P,
                    offset: 0,
                },
            },
            pages: vec![PageMapping::ReadOnlyCas(cas)],
        },
    ];
    let mut t = observe::start();
    let map = SnapshotMap::validate(&entries, Limits::default()).unwrap();
    let plan = map.kvm_slot_plan(9, true).unwrap();
    t.words(&[plan.regions().len() as u64]);
    for r in plan.regions() {
        t.words(&[
            r.slot.into(),
            r.flags.into(),
            r.guest_phys_addr,
            r.memory_size,
            r.userspace_addr,
        ]);
    }
    record(&mut t, plan.verify(&KvmHostLimits::default()).map(|_| ()));
    t.words(&[map.kvm_slot_plan(9, false).unwrap().regions()[0]
        .flags
        .into()]);
    record(&mut t, map.kvm_slot_plan(10, false));
    t.verdict("snapshot_map_becomes_read_only_cas_and_private_slots");
}
