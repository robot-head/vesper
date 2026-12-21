use vesper_aether::virtio::*;
use vesper_aether::{Limits, MemorySlot, PageMapping, Permission, SlotSnapshot, SnapshotMap};

mod observe;

impl observe::Trace {
    fn descriptor(&mut self, desc: PackedDescriptor) {
        self.words(&[
            desc.guest_address,
            desc.byte_len.into(),
            desc.buffer_id.into(),
            desc.flags.into(),
        ]);
    }

    fn cursor(&mut self, cursor: RingCursor) {
        self.words(&[cursor.index.into(), cursor.wrap.into()]);
    }

    fn pair(&mut self, before: impl std::fmt::Debug, after: impl std::fmt::Debug) {
        self.bytes(format!("{before:?}").as_bytes());
        self.bytes(format!("{after:?}").as_bytes());
    }

    fn fault(&mut self, error: QueueError) {
        self.bytes(format!("{error:?}").as_bytes());
    }
}

fn memory() -> SnapshotMap {
    SnapshotMap::validate(
        &[SlotSnapshot {
            slot: MemorySlot {
                vm_id: 7,
                slot_id: 1,
                guest_start: 0x1000,
                host_virtual_start: 0x10000,
                byte_len: 0x4000,
                permission: Permission::Private,
            },
            pages: vec![PageMapping::Zero; 4],
        }],
        Limits::default(),
    )
    .unwrap()
}
fn authorization() -> GuestAuthorization {
    GuestAuthorization::new(
        &memory(),
        7,
        &[
            AuthorizedRange {
                guest_start: 0x1000,
                byte_len: 0x1000,
                access: DeviceAccess::Read,
            },
            AuthorizedRange {
                guest_start: 0x2000,
                byte_len: 0x1000,
                access: DeviceAccess::Write,
            },
            AuthorizedRange {
                guest_start: 0x3000,
                byte_len: 0x1000,
                access: DeviceAccess::ReadWrite,
            },
        ],
        QueueLimits::default(),
    )
    .unwrap()
}
fn descriptor(gpa: u64, len: u32, id: u16, flags: u16, wrap: bool) -> PackedDescriptor {
    PackedDescriptor {
        guest_address: gpa,
        byte_len: len,
        buffer_id: id,
        flags: flags | if wrap { FLAG_AVAIL } else { FLAG_USED },
    }
}
fn put(ring: &mut [u8], index: usize, desc: PackedDescriptor) {
    ring[index * 16..index * 16 + 16].copy_from_slice(&desc.encode());
}
fn get(ring: &[u8], index: usize) -> PackedDescriptor {
    PackedDescriptor::decode(&ring[index * 16..index * 16 + 16]).unwrap()
}
fn queue(size: usize) -> PackedQueue {
    PackedQueue::new(size, &authorization(), QueueLimits::default()).unwrap()
}

#[test]
fn exact_le_codec_and_phase_bit_truth_table() {
    let raw = [
        0x08, 0x07, 0x06, 0x05, 0x04, 0x03, 0x02, 0x01, 0x14, 0x13, 0x12, 0x11, 0x22, 0x21, 0x82,
        0x80,
    ];
    let d = PackedDescriptor::decode(&raw).unwrap();
    let mut trace = observe::start();
    trace.descriptor(d);
    trace.bytes(&d.encode());
    trace.fault(PackedDescriptor::decode(&raw[..DESCRIPTOR_BYTES - 1]).unwrap_err());
    trace.fault(PackedDescriptor::decode(&[0; DESCRIPTOR_BYTES + 1]).unwrap_err());
    for wrap in [false, true] {
        for avail in [false, true] {
            for used in [false, true] {
                let d = PackedDescriptor {
                    flags: if avail { FLAG_AVAIL } else { 0 } | if used { FLAG_USED } else { 0 },
                    ..d
                };
                trace.words(&[d.is_available(wrap).into(), d.is_used(wrap).into()]);
            }
        }
    }
    trace.verdict("exact_le_codec_and_phase_bit_truth_table");
}
#[test]
fn multi_descriptor_capture_and_one_used_record_skip_entire_chain() {
    let mut q = queue(4);
    let mut ring = vec![0; 64];
    // Nonterminal IDs are ignored. The final ID is the buffer identity (§2.8.6).
    put(
        &mut ring,
        0,
        descriptor(0x1000, 20, u16::MAX, FLAG_NEXT, true),
    );
    put(&mut ring, 1, descriptor(0x2000, 30, 2, FLAG_WRITE, true));
    let lease = q.capture(&ring).unwrap();
    let mut trace = observe::start();
    trace.words(&[
        lease.chain().vm_id(),
        lease.chain().buffer_id().into(),
        lease.chain().readable_bytes(),
        lease.chain().writable_bytes(),
        lease.chain().descriptors().len() as u64,
    ]);
    let tail = get(&ring, 1);
    let used = q.complete(&mut ring, lease, 17).unwrap();
    trace.cursor(used.cursor);
    trace.words(&[used.skipped_descriptors as u64]);
    trace.descriptor(get(&ring, 0));
    trace.pair(tail, get(&ring, 1));
    trace.words(&[
        q.state().next_used.index.into(),
        q.state().in_flight_descriptors as u64,
    ]);
    trace.verdict("multi_descriptor_capture_and_one_used_record_skip_entire_chain");
}
#[test]
fn non_power_of_two_wrap_and_chain_crossing_both_phase_values() {
    let mut trace = observe::start();
    let mut q = queue(3);
    let mut ring = vec![0; 48];
    for (round, wrap) in [(0, true), (1, false), (2, true)] {
        // Advance to index 2, then complete a chain straddling end/start.
        // After the chain leaves cursor 1, the second/third rounds use one filler.
        let filler = if round == 0 { 2 } else { 1 };
        for _ in 0..filler {
            let cursor = q.state().next_available;
            put(
                &mut ring,
                usize::from(cursor.index),
                descriptor(0x1000, 1, 0, 0, cursor.wrap),
            );
            let lease = q.capture(&ring).unwrap();
            q.complete(&mut ring, lease, 0).unwrap();
        }
        trace.cursor(q.state().next_available);
        put(
            &mut ring,
            2,
            descriptor(0x1000, 4, u16::MAX, FLAG_NEXT, wrap),
        );
        put(&mut ring, 0, descriptor(0x2000, 5, 1, FLAG_WRITE, !wrap));
        let lease = q.capture(&ring).unwrap();
        trace.cursor(lease.chain().descriptors()[1].cursor);
        trace.cursor(q.state().next_available);
        q.complete(&mut ring, lease, 5).unwrap();
        trace.words(&[get(&ring, 2).is_used(wrap).into()]);
        trace.cursor(q.state().next_used);
    }
    trace.verdict("non_power_of_two_wrap_and_chain_crossing_both_phase_values");
}
#[test]
fn full_queue_backpressure_and_id_reuse_after_completion() {
    let mut q = queue(2);
    let mut ring = vec![0; 32];
    put(&mut ring, 0, descriptor(0x1000, 1, 0, 0, true));
    put(&mut ring, 1, descriptor(0x1001, 1, 1, 0, true));
    let a = q.capture(&ring).unwrap();
    let b = q.capture(&ring).unwrap();
    let state = q.state();
    let bytes = ring.clone();
    let mut trace = observe::start();
    trace.fault(q.capture(&ring).unwrap_err());
    trace.pair(state, q.state());
    trace.bytes(&bytes);
    trace.bytes(&ring);
    q.complete(&mut ring, a, 0).unwrap();
    put(&mut ring, 0, descriptor(0x1000, 1, 0, 0, false));
    let c = q.capture(&ring).unwrap();
    q.complete(&mut ring, b, 0).unwrap();
    q.complete(&mut ring, c, 0).unwrap();
    trace.words(&[q.state().in_flight_descriptors as u64]);
    trace.verdict("full_queue_backpressure_and_id_reuse_after_completion");
}
#[test]
fn failures_return_completion_owner_and_leave_bytes_and_state_untouched() {
    let mut q = queue(2);
    let mut other = queue(2);
    let mut ring = vec![0; 32];
    put(&mut ring, 0, descriptor(0x2000, 8, 0, FLAG_WRITE, true));
    put(&mut ring, 1, descriptor(0x2008, 8, 1, FLAG_WRITE, true));
    let a = q.capture(&ring).unwrap();
    let b = q.capture(&ring).unwrap();
    let state = q.state();
    let bytes = ring.clone();
    let other_state = other.state();
    let err = other.complete(&mut ring, a, 0).unwrap_err();
    let mut trace = observe::start();
    trace.fault(err.error);
    let a = err.lease;
    trace.pair(other_state, other.state());
    trace.pair(state, q.state());
    trace.bytes(&bytes);
    trace.bytes(&ring);
    let err = q.complete(&mut ring, b, 1).unwrap_err();
    trace.fault(err.error);
    let b = err.lease;
    let err = q.complete(&mut ring[..16], a, 1).unwrap_err();
    trace.fault(err.error);
    let a = err.lease;
    let err = q.complete(&mut ring, a, 9).unwrap_err();
    trace.fault(err.error);
    let a = err.lease;
    trace.pair(state, q.state());
    trace.bytes(&bytes);
    trace.bytes(&ring);
    q.complete(&mut ring, a, 8).unwrap();
    q.complete(&mut ring, b, 8).unwrap();
    trace.verdict("failures_return_completion_owner_and_leave_bytes_and_state_untouched");
}
#[test]
fn hostile_ring_mutation_after_capture_cannot_change_snapshot_or_completion() {
    let mut q = queue(2);
    let mut ring = vec![0; 32];
    put(&mut ring, 0, descriptor(0x1000, 4, 99, FLAG_NEXT, true));
    put(&mut ring, 1, descriptor(0x2000, 8, 1, FLAG_WRITE, true));
    let lease = q.capture(&ring).unwrap();
    let captured: Vec<_> = lease.chain().descriptors().to_vec();
    ring.fill(0xff);
    let mut trace = observe::start();
    trace.pair(captured, lease.chain().descriptors());
    let used = q.complete(&mut ring, lease, 8).unwrap();
    trace.descriptor(used.descriptor);
    trace.descriptor(get(&ring, 0));
    trace.verdict("hostile_ring_mutation_after_capture_cannot_change_snapshot_or_completion");
}
#[test]
fn malformed_capture_is_transactional_including_partial_chain() {
    let mut trace = observe::start();
    for descriptors in [
        vec![descriptor(0x1000, 1, 0, FLAG_INDIRECT, true)],
        vec![descriptor(0x1000, 1, 0, 8, true)],
        vec![descriptor(0x1000, 0, 0, 0, true)],
        vec![descriptor(u64::MAX, 1, 0, 0, true)],
        vec![descriptor(0x1fff, 2, 0, 0, true)],
        vec![descriptor(0x1000, 1, 0, FLAG_WRITE, true)],
        vec![descriptor(0x2000, 1, 0, 0, true)],
        vec![descriptor(0x1000, 1, 3, 0, true)],
        vec![
            descriptor(0x2000, 1, 0, FLAG_WRITE | FLAG_NEXT, true),
            descriptor(0x1000, 1, 0, 0, true),
        ],
        vec![
            descriptor(0x1000, 1, 0, FLAG_NEXT, true),
            descriptor(0x1001, 1, 0, 0, false),
        ],
        vec![descriptor(0x1000, 1, 0, FLAG_NEXT, true); 3],
    ] {
        let mut q = queue(3);
        let state = q.state();
        let mut ring = vec![0; 48];
        for (i, d) in descriptors.into_iter().enumerate() {
            put(&mut ring, i, d);
        }
        let bytes = ring.clone();
        trace.fault(q.capture(&ring).unwrap_err());
        trace.pair(state, q.state());
        trace.bytes(&bytes);
        trace.bytes(&ring);
        put(&mut ring, 0, descriptor(0x1000, 1, 0, 0, true));
        let good = q.capture(&ring).unwrap();
        q.complete(&mut ring, good, 0).unwrap();
    }
    let mut q = queue(3);
    trace.fault(q.capture(&[0; 47]).unwrap_err());
    trace.fault(q.capture(&[0; 48]).unwrap_err());
    trace.verdict("malformed_capture_is_transactional_including_partial_chain");
}
#[test]
fn duplicate_live_id_and_chain_overlapping_reserved_slots_fail_without_commit() {
    let mut q = queue(3);
    let mut ring = vec![0; 48];
    put(&mut ring, 0, descriptor(0x1000, 1, 1, 0, true));
    let a = q.capture(&ring).unwrap();
    let state = q.state();
    put(&mut ring, 1, descriptor(0x1000, 1, 1, 0, true));
    let mut trace = observe::start();
    trace.fault(q.capture(&ring).unwrap_err());
    trace.pair(state, q.state());
    put(&mut ring, 1, descriptor(0x1000, 1, 0, FLAG_NEXT, true));
    put(&mut ring, 2, descriptor(0x1001, 1, 0, FLAG_NEXT, true));
    trace.fault(q.capture(&ring).unwrap_err());
    trace.pair(state, q.state());
    q.complete(&mut ring, a, 0).unwrap();
    trace.verdict("duplicate_live_id_and_chain_overlapping_reserved_slots_fail_without_commit");
}
#[test]
fn zero_initialized_and_old_phase_bytes_never_reconsume() {
    let mut q = queue(1);
    let mut ring = vec![0; 16];
    let mut trace = observe::start();
    trace.fault(q.capture(&ring).unwrap_err());
    put(&mut ring, 0, descriptor(0x1000, 1, 0, 0, true));
    let a = q.capture(&ring).unwrap();
    q.complete(&mut ring, a, 0).unwrap();
    trace.fault(q.capture(&ring).unwrap_err());
    put(&mut ring, 0, descriptor(0x1000, 1, 0, 0, false));
    let a = q.capture(&ring).unwrap();
    q.complete(&mut ring, a, 0).unwrap();
    trace.cursor(q.state().next_available);
    trace.fault(q.capture(&ring).unwrap_err());
    trace.verdict("zero_initialized_and_old_phase_bytes_never_reconsume");
}
#[test]
fn permission_allowlist_is_bounded_and_derived_from_validated_map() {
    let l = QueueLimits::default();
    let m = memory();
    let auth = |start, len, access| {
        GuestAuthorization::new(
            &m,
            7,
            &[AuthorizedRange {
                guest_start: start,
                byte_len: len,
                access,
            }],
            l,
        )
    };
    let mut trace = observe::start();
    trace.fault(auth(u64::MAX, 1, DeviceAccess::Read).unwrap_err());
    trace.fault(auth(0x1000, 0, DeviceAccess::Read).unwrap_err());
    trace.fault(auth(0x4fff, 2, DeviceAccess::Read).unwrap_err());
    trace.fault(
        GuestAuthorization::new(
            &m,
            8,
            &[AuthorizedRange {
                guest_start: 0x1000,
                byte_len: 1,
                access: DeviceAccess::Read,
            }],
            l,
        )
        .unwrap_err(),
    );
    let overlap = [
        AuthorizedRange {
            guest_start: 0x1000,
            byte_len: 8,
            access: DeviceAccess::Read,
        },
        AuthorizedRange {
            guest_start: 0x1007,
            byte_len: 8,
            access: DeviceAccess::Read,
        },
    ];
    trace.fault(GuestAuthorization::new(&m, 7, &overlap, l).unwrap_err());
    trace.fault(
        GuestAuthorization::new(
            &m,
            7,
            &overlap,
            QueueLimits {
                max_authorized_ranges: 1,
                ..l
            },
        )
        .unwrap_err(),
    );
    trace.fault(
        GuestAuthorization::new(&m, 7, &overlap[..1], QueueLimits { max_work: 1, ..l })
            .unwrap_err(),
    );
    trace.fault(PackedQueue::new(0, &authorization(), l).unwrap_err());
    trace.fault(PackedQueue::new(32769, &authorization(), l).unwrap_err());
    let ro = vesper_loom_cas::blob_id(vesper_loom_cas::Domain::Artifact, &[0; 4096]);
    let map = SnapshotMap::validate(
        &[SlotSnapshot {
            slot: MemorySlot {
                vm_id: 7,
                slot_id: 0,
                guest_start: 0x1000,
                host_virtual_start: 0x10000,
                byte_len: 4096,
                permission: Permission::ReadOnlyCas {
                    object: ro,
                    object_len: 4096,
                    offset: 0,
                },
            },
            pages: vec![PageMapping::ReadOnlyCas(vesper_aether::CasPage {
                object: ro,
                object_len: 4096,
                offset: 0,
            })],
        }],
        Limits::default(),
    )
    .unwrap();
    for access in [DeviceAccess::Write, DeviceAccess::ReadWrite] {
        trace.fault(
            GuestAuthorization::new(
                &map,
                7,
                &[AuthorizedRange {
                    guest_start: 0x1000,
                    byte_len: 8,
                    access,
                }],
                l,
            )
            .unwrap_err(),
        );
    }
    trace.words(&[GuestAuthorization::new(
        &map,
        7,
        &[AuthorizedRange {
            guest_start: 0x1000,
            byte_len: 8,
            access: DeviceAccess::Read,
        }],
        l,
    )
    .is_ok()
    .into()]);
    trace.verdict("permission_allowlist_is_bounded_and_derived_from_validated_map");
}
#[test]
fn chain_bytes_descriptors_and_work_limits_fail_atomically() {
    let mut trace = observe::start();
    let defaults = QueueLimits::default();
    for limits in [
        QueueLimits {
            max_chain_descriptors: 1,
            ..defaults
        },
        QueueLimits {
            max_chain_bytes: 1,
            ..defaults
        },
        QueueLimits {
            max_work: 1,
            ..defaults
        },
    ] {
        let mut q = PackedQueue::new(3, &authorization(), limits).unwrap();
        let mut ring = vec![0; 48];
        put(&mut ring, 0, descriptor(0x1000, 1, 0, FLAG_NEXT, true));
        put(&mut ring, 1, descriptor(0x1001, 1, 1, 0, true));
        let state = q.state();
        trace.fault(q.capture(&ring).unwrap_err());
        trace.pair(state, q.state());
    }
    for limits in [
        QueueLimits {
            max_chain_bytes: u64::MAX,
            ..defaults
        },
        QueueLimits {
            max_work: usize::MAX,
            ..defaults
        },
        QueueLimits {
            max_chain_descriptors: 0,
            ..defaults
        },
    ] {
        trace.fault(PackedQueue::new(3, &authorization(), limits).unwrap_err());
    }
    trace.verdict("chain_bytes_descriptors_and_work_limits_fail_atomically");
}
#[test]
fn dropped_lease_stalls_instead_of_silently_recycling() {
    let mut q = queue(1);
    let mut ring = vec![0; 16];
    put(&mut ring, 0, descriptor(0x1000, 1, 0, 0, true));
    let a = q.capture(&ring).unwrap();
    drop(a);
    let mut trace = observe::start();
    trace.words(&[q.state().in_flight_descriptors as u64]);
    trace.fault(q.capture(&ring).unwrap_err());
    trace.verdict("dropped_lease_stalls_instead_of_silently_recycling");
}

#[test]
fn byte_ring_reference_cursor_model_across_many_sizes_and_full_chains() {
    let mut trace = observe::start();
    for size in 1..10 {
        let mut q = queue(size);
        let mut ring = vec![0; size * DESCRIPTOR_BYTES];
        let (mut index, mut wrap) = (0usize, true);
        for round in 0..64 {
            let count = 1 + round % size;
            let start_wrap = wrap;
            for element in 0..count {
                let write = element == count - 1;
                let flags = if element < count - 1 { FLAG_NEXT } else { 0 }
                    | if write { FLAG_WRITE } else { 0 };
                put(
                    &mut ring,
                    index,
                    descriptor(
                        if write { 0x2000 } else { 0x1000 },
                        1,
                        (round % size) as u16,
                        flags,
                        wrap,
                    ),
                );
                index += 1;
                if index == size {
                    index = 0;
                    wrap = !wrap;
                }
            }
            let lease = q.capture(&ring).unwrap();
            trace.words(&[lease.chain().descriptors().len() as u64]);
            trace.cursor(q.state().next_available);
            let used = q.complete(&mut ring, lease, 1).unwrap();
            trace.cursor(used.cursor);
            trace.words(&[
                used.descriptor.is_used(start_wrap).into(),
                used.skipped_descriptors as u64,
            ]);
            trace.cursor(q.state().next_used);
            trace.words(&[q.state().in_flight_descriptors as u64]);
        }
    }
    trace.verdict("byte_ring_reference_cursor_model_across_many_sizes_and_full_chains");
}
