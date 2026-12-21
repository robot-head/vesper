//! The Vesper guest-RAM layout planner and GPA resolver against the Rust
//! reference in both the default and `vesper-port` builds.

mod observe;
use vesper_aether::guest_mem::{GuestMemory, MAX_GUEST_RAM_BYTES, MAX_GUEST_REGIONS};

#[test]
fn layout_and_locate_match_rust() {
    let valid_layouts: &[&[(u64, u64)]] = &[
        &[(0, 4096)],
        &[(0x1000_0000, 8192), (0, 4096)],
        // Touching regions must be accepted as non-overlapping.
        &[(0, 4096), (4096, 8192), (16384, 4096)],
    ];
    let mut t = observe::start();
    for layout in valid_layouts {
        let port = GuestMemory::new(layout);
        let reference = GuestMemory::new_reference(layout);
        t.bytes(format!("{:?}", port.as_ref().map(GuestMemory::layout)).as_bytes());
        t.bytes(format!("{:?}", reference.as_ref().map(GuestMemory::layout)).as_bytes());
        if let (Ok(port), Ok(reference)) = (port, reference) {
            for (gpa, len) in port.layout() {
                t.words(&[
                    port.contains(gpa, len).into(),
                    reference.locate_reference(gpa, len).is_ok().into(),
                    port.contains(gpa + 16, 64).into(),
                ]);
            }
        }
    }

    let invalid_layouts: Vec<Vec<(u64, u64)>> = vec![
        vec![],
        vec![(0, 4096); MAX_GUEST_REGIONS + 1],
        vec![(0, 0)],
        vec![(128, 4096)],
        vec![(0, 4097)],
        vec![(u64::MAX - 4095, 8192)],
        vec![(0, 8192), (4096, 4096)],
        vec![(0, MAX_GUEST_RAM_BYTES), (MAX_GUEST_RAM_BYTES, 4096)],
    ];
    for layout in &invalid_layouts {
        t.bytes(format!("{:?}", GuestMemory::new(layout).err()).as_bytes());
        t.bytes(format!("{:?}", GuestMemory::new_reference(layout).err()).as_bytes());
    }
    t.verdict("layout_and_locate_match_rust");
}

#[test]
fn out_of_bounds_and_overflow_match_rust() {
    let layout = [(0x1000, 0x2000), (0x8000, 0x1000)];
    let mem = GuestMemory::new(&layout).unwrap();
    let reference = GuestMemory::new_reference(&layout).unwrap();
    let probes = [
        (0x0, 0x1000),
        (0x1000, 0x2000),
        (0x1000, 0x2001),
        (0x2ff0, 0x20),
        (0x3000, 0x5000),
        (0x8000, 0x1000),
        (0x8ff0, 0x20),
        (u64::MAX - 4, 16),
    ];
    let mut t = observe::start();
    for (gpa, len) in probes {
        t.words(&[
            mem.contains(gpa, len).into(),
            reference.locate_reference(gpa, len).is_ok().into(),
        ]);
    }
    t.verdict("out_of_bounds_and_overflow_match_rust");
}
