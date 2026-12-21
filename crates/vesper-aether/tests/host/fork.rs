//! Copy-on-write snapshot fork and per-clone nonce reseeding (§37.3).
mod observe;
use vesper_aether::PAGE_BYTES;
use vesper_aether::entropy::CloneEntropy;
use vesper_aether::fork::*;
use vesper_aether::page_source::PageSource;

fn generation(t: &mut observe::Trace, id: VmGenIdWire) {
    t.words(&[
        id.vm_gen_lo,
        id.vm_gen_hi,
        id.host_tsc_khz.into(),
        id.virtio_mmio_count.into(),
    ]);
}

const GENID: VmGenIdLocation = VmGenIdLocation {
    page: 1,
    offset: 64,
};

fn memory(pages: usize) -> QuiescedMemory {
    QuiescedMemory {
        pages: (0..pages)
            .map(|i| {
                if i == 2 {
                    None
                } else {
                    Some(Box::new([i as u8 + 1; PAGE_BYTES]))
                }
            })
            .collect(),
        genid: GENID,
        host_tsc_khz: 2_400_000,
        virtio_mmio_count: 3,
    }
}
fn golden(auth: &mut ForkAuthority, root: &RootKey) -> SnapshotImage {
    let mut sealer = auth.boot_sealer(root).unwrap();
    sealer.next_nonce().unwrap();
    quiesce_and_snapshot(sealer, memory(4)).unwrap()
}

#[test]
fn genid_wire_is_24_le_bytes() {
    let w = VmGenIdWire {
        vm_gen_lo: 0x0102_0304_0506_0708,
        vm_gen_hi: 0x1112_1314_1516_1718,
        host_tsc_khz: 0x2122_2324,
        virtio_mmio_count: 0x3132_3334,
    };
    let b = w.encode();
    let mut t = observe::start();
    t.bytes(&b);
    generation(&mut t, VmGenIdWire::decode(&b).unwrap());
    for bytes in [&b[..VMGENID_WIRE_BYTES - 1], &[0; VMGENID_WIRE_BYTES + 1]] {
        t.bytes(format!("{:?}", VmGenIdWire::decode(bytes)).as_bytes());
    }
    t.verdict("genid_wire_is_24_le_bytes");
}

#[test]
fn clones_share_pages_until_written() {
    let root = RootKey::new([5; 32]);
    let mut auth = ForkAuthority::new(0xfeed);
    let image = golden(&mut auth, &root);
    let (mut a, ta) = image.fork(&mut auth).unwrap();
    let (mut b, tb) = image.fork(&mut auth).unwrap();
    let mut t = observe::start();
    t.words(&[
        a.shares_page_with(&b, 0).into(),
        a.shares_page_with(&b, 3).into(),
    ]);
    a.write(10, b"hello").unwrap();
    t.words(&[
        a.is_shared(0).into(),
        b.is_shared(0).into(),
        a.shares_page_with(&b, 0).into(),
    ]);
    let mut out = [0u8; 5];
    a.read(10, &mut out).unwrap();
    t.bytes(&out);
    b.read(10, &mut out).unwrap();
    t.bytes(&out);
    // Writes spanning a page boundary copy both pages, and zero pages read as 0.
    b.write(3 * PAGE_BYTES - 2, &[9, 9, 9, 9]).unwrap();
    t.words(&[b.private_page_count() as u64]);
    let mut span = [0u8; 4];
    b.read(3 * PAGE_BYTES - 2, &mut span).unwrap();
    t.bytes(&span);
    let mut z = [1u8; 8];
    a.read(2 * PAGE_BYTES, &mut z).unwrap();
    t.bytes(&z);
    // Out-of-range spans fail before any page is copied.
    let before = a.private_page_count();
    t.bytes(format!("{:?}", a.write(4 * PAGE_BYTES - 1, &[0, 0])).as_bytes());
    t.bytes(format!("{:?}", a.write(usize::MAX, &[0])).as_bytes());
    t.words(&[before as u64, a.private_page_count() as u64]);
    let ra = ta
        .reseed_after_fork(&root, &mut a, CloneEntropy::gather().unwrap())
        .unwrap();
    let rb = tb
        .reseed_after_fork(&root, &mut b, CloneEntropy::gather().unwrap())
        .unwrap();
    ra.fresh_sealer.retire();
    rb.fresh_sealer.retire();
    t.verdict("clones_share_pages_until_written");
}

#[test]
fn reseeding_writes_generation_and_derives_distinct_keys() {
    let root = RootKey::new([7; 32]);
    let mut auth = ForkAuthority::new(0xabcd);
    let image = golden(&mut auth, &root);
    let parent = image.snapshot_generation();
    let (mut clone, ticket) = image.fork(&mut auth).unwrap();
    let mut t = observe::start();
    t.words(&[clone.is_reseeded().into()]);
    t.bytes(format!("{:?}", clone.fill(0).unwrap_err()).as_bytes());
    let id = ticket.generation();
    t.words(&[parent.lo, parent.hi, id.lo, id.hi]);
    let epoch = ticket
        .reseed_after_fork(&root, &mut clone, CloneEntropy::gather().unwrap())
        .unwrap();
    t.words(&[clone.is_reseeded().into(), epoch.fork_epoch_id]);
    generation(&mut t, clone.read_genid().unwrap());
    // Only the generation page was copied.
    t.words(&[
        clone.private_page_count() as u64,
        clone.is_shared(GENID.page).into(),
    ]);
    let (mut other, other_ticket) = image.fork(&mut auth).unwrap();
    let other_epoch = other_ticket
        .reseed_after_fork(&root, &mut other, CloneEntropy::gather().unwrap())
        .unwrap();
    t.bytes(&epoch.fresh_sealer.key_id());
    t.bytes(&other_epoch.fresh_sealer.key_id());
    generation(&mut t, other.read_genid().unwrap());
    generation(&mut t, clone.read_genid().unwrap());
    epoch.fresh_sealer.retire();
    other_epoch.fresh_sealer.retire();
    t.verdict("reseeding_writes_generation_and_derives_distinct_keys");
}

/// The acceptance property: no two sealers of one authority (the booted VM
/// and every clone of every generation) ever emit the same nonce.
#[test]
fn nonces_are_unique_across_clones_and_generations() {
    let root = RootKey::new([9; 32]);
    let mut auth = ForkAuthority::new(1);
    let mut t = observe::start();
    let mut sealer = auth.boot_sealer(&root).unwrap();
    t.bytes(&sealer.key_id());
    for _generation in 0..4 {
        for _ in 0..16 {
            t.bytes(&sealer.next_nonce().unwrap());
        }
        let image = quiesce_and_snapshot(sealer, memory(3)).unwrap();
        let mut clones = Vec::new();
        for _ in 0..32 {
            let (mut c, ticket) = image.fork(&mut auth).unwrap();
            let mut fresh = ticket
                .reseed_after_fork(&root, &mut c, CloneEntropy::gather().unwrap())
                .unwrap()
                .fresh_sealer;
            for _ in 0..16 {
                t.bytes(&fresh.next_nonce().unwrap());
            }
            t.bytes(&fresh.key_id());
            clones.push(fresh);
        }
        // The last clone keeps running and is snapshotted next generation.
        sealer = clones.pop().unwrap();
        for s in clones {
            s.retire();
        }
    }
    sealer.retire();
    t.verdict("nonces_are_unique_across_clones_and_generations");
}

#[test]
fn tickets_bind_to_their_clone_and_epochs_run_out() {
    let root = RootKey::new([1; 32]);
    let mut auth = ForkAuthority::with_epoch_limit(2, 3);
    let image = golden(&mut auth, &root);
    let (mut a, ta) = image.fork(&mut auth).unwrap();
    let (mut b, tb) = image.fork(&mut auth).unwrap();
    let mut t = observe::start();
    t.bytes(format!("{:?}", image.fork(&mut auth).unwrap_err()).as_bytes());
    t.bytes(format!("{:?}", auth.boot_sealer(&root).unwrap_err()).as_bytes());
    let refused = *tb
        .reseed_after_fork(&root, &mut a, CloneEntropy::gather().unwrap())
        .unwrap_err();
    t.bytes(format!("{:?}", refused.0).as_bytes());
    t.words(&[a.is_reseeded().into()]);
    let tb = refused.1;
    let sa = ta
        .reseed_after_fork(&root, &mut a, CloneEntropy::gather().unwrap())
        .unwrap();
    let sb = tb
        .reseed_after_fork(&root, &mut b, CloneEntropy::gather().unwrap())
        .unwrap();
    sa.fresh_sealer.retire();
    sb.fresh_sealer.retire();
    t.verdict("tickets_bind_to_their_clone_and_epochs_run_out");
}

#[test]
fn malformed_snapshot_layout_returns_the_sealer() {
    let root = RootKey::new([2; 32]);
    let mut auth = ForkAuthority::new(3);
    let mut t = observe::start();
    for (pages, genid) in [
        (0, GENID),
        (1, GENID),
        (
            2,
            VmGenIdLocation {
                page: 0,
                offset: PAGE_BYTES - VMGENID_WIRE_BYTES + 1,
            },
        ),
        (
            2,
            VmGenIdLocation {
                page: 0,
                offset: usize::MAX,
            },
        ),
    ] {
        let sealer = auth.boot_sealer(&root).unwrap();
        let mut m = memory(pages);
        m.genid = genid;
        let (error, sealer) = *quiesce_and_snapshot(sealer, m).unwrap_err();
        t.bytes(format!("{error:?}").as_bytes());
        sealer.retire();
    }
    t.verdict("malformed_snapshot_layout_returns_the_sealer");
}

#[test]
fn dropped_obligations_are_counted() {
    let root = RootKey::new([4; 32]);
    let mut auth = ForkAuthority::new(4);
    let image = golden(&mut auth, &root);
    let before = leaked_obligations();
    {
        let (_clone, _ticket) = image.fork(&mut auth).unwrap();
        let _sealer = auth.boot_sealer(&root).unwrap();
    }
    let after = leaked_obligations();
    let mut t = observe::start();
    t.words(&[before.tickets, after.tickets, before.sealers, after.sealers]);
    t.verdict("dropped_obligations_are_counted");
}
