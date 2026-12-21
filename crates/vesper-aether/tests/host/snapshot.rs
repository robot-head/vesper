use vesper_aether::*;
use vesper_loom_cas::{Domain, ObjectKind, Store, Tree, blob_id};
mod observe;

fn outcome<T>(t: &mut observe::Trace, result: Result<T, Error>) {
    t.bytes(format!("{:?}", result.err()).as_bytes());
}

fn private(vm: u64, slot_id: u32, gpa: u64, hva: u64, pages: Vec<PageMapping>) -> SlotSnapshot {
    SlotSnapshot {
        slot: MemorySlot {
            vm_id: vm,
            slot_id,
            guest_start: gpa,
            host_virtual_start: hva,
            byte_len: pages.len() as u64 * PAGE_SIZE_4K,
            permission: Permission::Private,
        },
        pages,
    }
}
fn ro(vm: u64, hva: u64, p: CasPage) -> SlotSnapshot {
    SlotSnapshot {
        slot: MemorySlot {
            vm_id: vm,
            slot_id: 0,
            guest_start: 0,
            host_virtual_start: hva,
            byte_len: PAGE_SIZE_4K,
            permission: Permission::ReadOnlyCas {
                object: p.object,
                object_len: p.object_len,
                offset: p.offset,
            },
        },
        pages: vec![PageMapping::ReadOnlyCas(p)],
    }
}
fn page() -> CasPage {
    CasPage {
        object: blob_id(Domain::Artifact, &[7; PAGE_BYTES]),
        object_len: PAGE_SIZE_4K,
        offset: 0,
    }
}
fn map(entries: &[SlotSnapshot]) -> Result<SnapshotMap, Error> {
    SnapshotMap::validate(entries, Limits::default())
}

#[test]
fn checked_half_open_range_boundaries() {
    let a = PageRange::new(0, PAGE_SIZE_4K).unwrap();
    let b = PageRange::new(PAGE_SIZE_4K, PAGE_SIZE_4K).unwrap();
    let mut t = observe::start();
    t.words(&[
        a.contains(0).into(),
        a.contains(4095).into(),
        a.contains(4096).into(),
        a.overlaps(b).into(),
    ]);
    for (start, len) in [(u64::MAX - 4095, 4096), (0, 0), (1, 4096), (0, 4097)] {
        outcome(&mut t, PageRange::new(start, len));
    }
    t.verdict("checked_half_open_range_boundaries");
}
#[test]
fn independently_rejects_guest_and_host_overflow() {
    let mut s = private(1, 0, 0, 4096, vec![PageMapping::Zero]);
    s.slot.guest_start = u64::MAX - 4095;
    let mut t = observe::start();
    outcome(&mut t, map(std::slice::from_ref(&s)));
    s.slot.guest_start = 0;
    s.slot.host_virtual_start = u64::MAX - 4095;
    outcome(&mut t, map(&[s]));
    t.verdict("independently_rejects_guest_and_host_overflow");
}
#[test]
fn duplicate_guest_and_host_conflicts_are_distinct() {
    let a = private(1, 0, 0, 4096, vec![PageMapping::Zero]);
    let mut b = private(1, 0, 4096, 8192, vec![PageMapping::Zero]);
    let mut t = observe::start();
    outcome(&mut t, map(&[a.clone(), b.clone()]));
    b.slot.slot_id = 1;
    b.slot.guest_start = 0;
    outcome(&mut t, map(&[a.clone(), b.clone()]));
    b.slot.vm_id = 2;
    b.slot.host_virtual_start = 4096;
    outcome(&mut t, map(&[a.clone(), b.clone()]));
    b.slot.host_virtual_start = 8192;
    t.words(&[map(&[a, b]).unwrap().slot_count() as u64]);
    t.verdict("duplicate_guest_and_host_conflicts_are_distinct");
}
#[test]
fn explicit_exact_immutable_sharing_only() {
    let a = ro(1, 4096, page());
    let mut b = ro(2, 4096, page());
    let mut t = observe::start();
    t.words(&[map(&[a.clone(), b.clone()]).unwrap().slot_count() as u64]);
    let different = CasPage {
        object: blob_id(Domain::Artifact, &[8; PAGE_BYTES]),
        ..page()
    };
    b = ro(2, 4096, different);
    outcome(&mut t, map(&[a.clone(), b]));
    let mut b = private(2, 0, 0, 4096, vec![PageMapping::Zero]);
    outcome(&mut t, map(&[a.clone(), b.clone()]));
    // A mutable COW page cannot alias a shared immutable HVA either.
    b.pages[0] = PageMapping::PrivateCow(page());
    outcome(&mut t, map(&[a, b]));
    t.verdict("explicit_exact_immutable_sharing_only");
}
#[test]
fn partial_readonly_overlap_is_conservatively_rejected() {
    let p = CasPage {
        object: blob_id(Domain::Artifact, &[9; PAGE_BYTES * 2]),
        object_len: 8192,
        offset: 0,
    };
    let mut a = ro(1, 4096, p);
    a.slot.byte_len = 8192;
    a.pages
        .push(PageMapping::ReadOnlyCas(CasPage { offset: 4096, ..p }));
    let b = ro(2, 8192, CasPage { offset: 4096, ..p });
    let mut t = observe::start();
    outcome(&mut t, map(&[a, b]));
    t.verdict("partial_readonly_overlap_is_conservatively_rejected");
}
#[test]
fn complete_mapping_and_permission_checks() {
    let mut s = private(1, 0, 0, 4096, vec![PageMapping::Zero]);
    s.pages.clear();
    let mut t = observe::start();
    outcome(&mut t, map(std::slice::from_ref(&s)));
    s.pages = vec![PageMapping::Zero; 2];
    outcome(&mut t, map(&[s]));
    let mut s = ro(1, 4096, page());
    s.pages[0] = PageMapping::Zero;
    outcome(&mut t, map(std::slice::from_ref(&s)));
    s.pages[0] = PageMapping::PrivateCow(page());
    outcome(&mut t, map(&[s]));
    let s = private(1, 0, 0, 4096, vec![PageMapping::ReadOnlyCas(page())]);
    outcome(&mut t, map(&[s]));
    t.verdict("complete_mapping_and_permission_checks");
}
#[test]
fn malformed_and_wrong_identity_metadata_fails_before_resolution() {
    let mut t = observe::start();
    for p in [
        CasPage {
            offset: 1,
            ..page()
        },
        CasPage {
            offset: 4096,
            ..page()
        },
        CasPage {
            object_len: 4097,
            ..page()
        },
        CasPage {
            offset: u64::MAX - 4095,
            ..page()
        },
    ] {
        t.words(&[map(&[ro(1, 4096, p)]).is_err().into()]);
    }
    for domain in [Domain::Source, Domain::Interface] {
        let p = CasPage {
            object: blob_id(domain, &[7; PAGE_BYTES]),
            ..page()
        };
        outcome(&mut t, map(&[ro(1, 4096, p)]));
    }
    let mut p = page();
    p.object.kind = ObjectKind::Tree;
    outcome(&mut t, map(&[ro(1, 4096, p)]));
    let p = CasPage {
        offset: 4096,
        object_len: 8192,
        ..page()
    };
    let mut s = ro(1, 4096, p);
    s.pages[0] = PageMapping::ReadOnlyCas(CasPage { offset: 0, ..p });
    outcome(&mut t, map(&[s]));
    t.verdict("malformed_and_wrong_identity_metadata_fails_before_resolution");
}
#[test]
fn resource_budgets_precede_copy_and_io() {
    let mut trace = observe::start();
    let s = private(1, 0, 0, 4096, vec![PageMapping::Zero; 2]);
    for limits in [
        Limits {
            slots: 0,
            ..Limits::default()
        },
        Limits {
            pages: 1,
            ..Limits::default()
        },
        Limits {
            guest_bytes: 4096,
            ..Limits::default()
        },
        Limits {
            blob_bytes: u64::MAX,
            ..Limits::default()
        },
    ] {
        outcome(
            &mut trace,
            SnapshotMap::validate(std::slice::from_ref(&s), limits),
        );
    }
    let t = private(2, 0, 0, 16384, vec![PageMapping::Zero]);
    outcome(
        &mut trace,
        SnapshotMap::validate(
            &[s, t],
            Limits {
                pair_checks: 0,
                ..Limits::default()
            },
        ),
    );
    let p = CasPage {
        object_len: 8192,
        ..page()
    };
    outcome(
        &mut trace,
        SnapshotMap::validate(
            &[ro(1, 4096, p)],
            Limits {
                blob_bytes: 4096,
                ..Limits::default()
            },
        ),
    );
    outcome(&mut trace, map(&[]));
    trace.verdict("resource_budgets_precede_copy_and_io");
}
#[test]
fn holes_unknown_vms_and_endpoints_never_silently_zero() {
    let mut t = observe::start();
    let temp = tempfile::tempdir().unwrap();
    let store = Store::open(temp.path()).unwrap();
    let m = map(&[
        private(1, 0, 0, 16384, vec![PageMapping::Zero]),
        private(1, 1, 8192, 24576, vec![PageMapping::Zero]),
    ])
    .unwrap();
    for (vm, address) in [(2, 0), (1, 4096), (1, 8191), (1, 12288), (1, u64::MAX)] {
        outcome(&mut t, m.resolve(&store, vm, address));
    }
    let p = m.resolve(&store, 1, 4095).unwrap();
    t.words(&[p.page_gpa()]);
    t.bytes(format!("{:?}", p.action()).as_bytes());
    t.bytes(p.bytes());
    t.verdict("holes_unknown_vms_and_endpoints_never_silently_zero");
}
#[test]
fn small_interval_model_matches_point_enumeration() {
    let mut t = observe::start();
    for a in 0..8 {
        for al in 1..4 {
            for b in 0..8 {
                for bl in 1..4 {
                    let x = PageRange::new(a * 4096, al * 4096).unwrap();
                    let y = PageRange::new(b * 4096, bl * 4096).unwrap();
                    t.words(&[x.overlaps(y).into()]);
                    for p in 0..12 {
                        t.words(&[
                            x.contains(p * PAGE_SIZE_4K).into(),
                            y.contains(p * PAGE_SIZE_4K).into(),
                        ]);
                    }
                }
            }
        }
    }
    t.verdict("small_interval_model_matches_point_enumeration");
}

#[cfg(any(unix, windows))]
mod actual_cas {
    use super::*;
    use std::fs;
    #[cfg(unix)]
    use std::os::unix::fs::PermissionsExt;
    fn setup() -> (tempfile::TempDir, Store, CasPage) {
        let temp = tempfile::tempdir().unwrap();
        let store = Store::open(temp.path()).unwrap();
        let mut bytes = vec![3; PAGE_BYTES];
        bytes.extend_from_slice(&[7; PAGE_BYTES]);
        let id = store.put_blob(Domain::Artifact, &bytes).unwrap().id;
        (
            temp,
            store,
            CasPage {
                object: id,
                object_len: 8192,
                offset: 4096,
            },
        )
    }
    fn replace(store: &Store, p: CasPage, bytes: &[u8], readonly: bool) {
        let path = store.object_path(&p.object);
        remove(&path);
        fs::write(&path, bytes).unwrap();
        #[cfg(unix)]
        fs::set_permissions(
            path,
            fs::Permissions::from_mode(if readonly { 0o444 } else { 0o644 }),
        )
        .unwrap();
        #[cfg(windows)]
        windows_readonly(&path, readonly);
    }
    #[cfg(windows)]
    fn windows_readonly(path: &std::path::Path, readonly: bool) {
        let mut permissions = fs::metadata(path).unwrap().permissions();
        permissions.set_readonly(readonly);
        fs::set_permissions(path, permissions).unwrap();
    }
    fn remove(path: &std::path::Path) {
        #[cfg(windows)]
        windows_readonly(path, false);
        fs::remove_file(path).unwrap();
    }
    fn identity(t: &mut observe::Trace, page: CasPage) {
        t.bytes(page.object.to_string().as_bytes());
        t.words(&[page.object_len, page.offset]);
    }

    fn action(t: &mut observe::Trace, value: UffdPageAction) {
        match value {
            UffdPageAction::ZeroPage4K => t.bytes(b"ZeroPage4K"),
            UffdPageAction::ContinueSharedCas { identity: p } => {
                t.bytes(b"ContinueSharedCas");
                identity(t, p);
            }
            UffdPageAction::CopyPrivateCow { identity: p } => {
                t.bytes(b"CopyPrivateCow");
                identity(t, p);
            }
        }
    }
    #[test]
    fn actual_temp_cas_owned_readonly_and_private_pages() {
        let (_t, store, p) = setup();
        let m = map(&[
            ro(1, 4096, p),
            private(2, 0, 0, 8192, vec![PageMapping::PrivateCow(p)]),
        ])
        .unwrap();
        let a = m.resolve(&store, 1, 42).unwrap();
        let b = m.resolve(&store, 2, 4095).unwrap();
        let mut t = observe::start();
        t.bytes(a.bytes());
        t.bytes(b.bytes());
        identity(&mut t, p);
        action(&mut t, a.action());
        action(&mut t, b.action());
        t.words(&[a.vm_id(), a.slot_id().into(), a.page_gpa()]);
        // Mutation/replacement after verification cannot change the owned output.
        replace(&store, p, &[1; PAGE_BYTES * 2], true);
        t.bytes(a.bytes());
        outcome(&mut t, m.resolve(&store, 1, 0));
        t.verdict("actual_temp_cas_owned_readonly_and_private_pages");
    }
    #[test]
    fn slot_source_resolves_sparse_and_shared_pages_and_rechecks_cas() {
        use vesper_aether::page_source::PageSource;

        let (_temp, store, last) = setup();
        let first = CasPage { offset: 0, ..last };
        let mut pages = vec![PageMapping::Zero; 1025];
        let positions = [0, 1, 255, 256, 257, 512, 767, 1024];
        for &i in &positions {
            pages[i] = PageMapping::PrivateCow(if i % 2 == 0 { first } else { last });
        }
        let m = map(&[
            ro(1, PAGE_SIZE_4K, last),
            private(2, 0, 0, PAGE_SIZE_4K * 2, pages),
        ])
        .unwrap();
        let shared = m.slot_source(&store, 1, 0).unwrap();
        let mut t = observe::start();
        t.words(&[shared.page_count() as u64]);
        t.bytes(
            shared
                .fill(0)
                .unwrap()
                .bytes()
                .map_or(&[], |b| b.as_slice()),
        );
        outcome(&mut t, shared.fill(1));
        let source = m.slot_source(&store, 2, 0).unwrap();
        t.words(&[source.page_count() as u64]);
        for i in 0..source.page_count() {
            let page = source.fill(i).unwrap();
            t.bytes(page.bytes().map_or(&[], |b| b.as_slice()));
        }
        for i in [source.page_count(), usize::MAX] {
            outcome(&mut t, source.fill(i));
        }
        replace(&store, last, &[1; PAGE_BYTES * 2], true);
        outcome(&mut t, source.fill(0));
        outcome(&mut t, shared.fill(0));
        t.bytes(
            source
                .fill(2)
                .unwrap()
                .bytes()
                .map_or(&[], |b| b.as_slice()),
        );
        t.verdict("slot_source_resolves_sparse_and_shared_pages_and_rechecks_cas");
    }

    #[test]
    fn rejects_missing_wrong_length_corrupt_and_writable_objects() {
        let (_t, store, p) = setup();
        let m = map(&[ro(1, 4096, p)]).unwrap();
        replace(&store, p, &[8; PAGE_BYTES * 2], true);
        let mut t = observe::start();
        outcome(&mut t, m.resolve(&store, 1, 0));
        replace(&store, p, &[7; PAGE_BYTES], true);
        outcome(&mut t, m.resolve(&store, 1, 0));
        replace(&store, p, &[7; PAGE_BYTES * 3], true);
        outcome(&mut t, m.resolve(&store, 1, 0));
        replace(&store, p, &[7; PAGE_BYTES * 2], false);
        outcome(&mut t, m.resolve(&store, 1, 0));
        remove(&store.object_path(&p.object));
        outcome(&mut t, m.resolve(&store, 1, 0));
        t.verdict("rejects_missing_wrong_length_corrupt_and_writable_objects");
    }
    #[test]
    #[cfg(unix)]
    fn rejects_symlink_hardlink_directory_and_fifo_without_blocking() {
        use std::os::unix::fs::symlink;
        let (t, store, p) = setup();
        let m = map(&[ro(1, 4096, p)]).unwrap();
        let path = store.object_path(&p.object);
        let alias = t.path().join("alias");
        fs::hard_link(&path, &alias).unwrap();
        let mut trace = observe::start();
        outcome(&mut trace, m.resolve(&store, 1, 0));
        fs::remove_file(&path).unwrap();
        symlink(&alias, &path).unwrap();
        trace.words(&[m.resolve(&store, 1, 0).is_err().into()]);
        fs::remove_file(&path).unwrap();
        fs::create_dir(&path).unwrap();
        outcome(&mut trace, m.resolve(&store, 1, 0));
        fs::remove_dir(&path).unwrap();
        // External command creates a FIFO; resolver's O_NONBLOCK prevents hangs.
        assert!(
            std::process::Command::new("mkfifo")
                .arg(&path)
                .status()
                .unwrap()
                .success()
        );
        outcome(&mut trace, m.resolve(&store, 1, 0));
        trace.verdict("rejects_symlink_hardlink_directory_and_fifo_without_blocking");
    }
    #[test]
    fn metadata_rejects_real_tree_before_attempting_blob_read() {
        let (_t, store, mut p) = setup();
        p.object = store.put_tree(&Tree::new(Domain::Artifact)).unwrap().id;
        let mut t = observe::start();
        outcome(&mut t, map(&[ro(1, 4096, p)]));
        t.verdict("metadata_rejects_real_tree_before_attempting_blob_read");
    }
}

#[test]
fn touching_guest_and_host_ranges_are_distinct_in_both_input_orders() {
    let a = private(1, 0, 0, PAGE_SIZE_4K, vec![PageMapping::Zero]);
    let b = private(
        1,
        1,
        PAGE_SIZE_4K,
        2 * PAGE_SIZE_4K,
        vec![PageMapping::Zero],
    );
    let mut t = observe::start();
    t.words(&[
        map(&[a.clone(), b.clone()]).unwrap().slot_count() as u64,
        map(&[b, a]).unwrap().slot_count() as u64,
    ]);
    t.verdict("touching_guest_and_host_ranges_are_distinct_in_both_input_orders");
}
