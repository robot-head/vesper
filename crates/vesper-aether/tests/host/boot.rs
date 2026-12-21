//! PVH direct boot and the VM Generation ID device, without KVM.
mod observe;
use observe::Trace;
use vesper_aether::devices::vmgenid::*;
use vesper_aether::fork::VmGenId;
use vesper_aether::guest_mem::GuestMemory;

fn debug(obs: &mut Trace, result: impl std::fmt::Debug) {
    obs.bytes(format!("{result:?}").as_bytes());
}
use vesper_aether::pvh::*;

const CODE: [u8; 10] = [0x8B, 0x03, 0xE6, 0x10, 0x8B, 0x43, 0x04, 0xE6, 0x10, 0xF4];
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
const ENTRY: u32 = 0x18_0000;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
const HOTSET_PAGES: usize = 1024;

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn prefetch_sets() -> [vesper_aether::hotset::HotSet; 3] {
    let sparse: Vec<_> = (0..701).chain([712, 714, HOTSET_PAGES - 1]).collect();
    let full: Vec<_> = (0..HOTSET_PAGES).collect();
    [vec![], sparse, full]
        .map(|pages| vesper_aether::hotset::HotSet::new(HOTSET_PAGES, &pages).unwrap())
}

fn mem() -> GuestMemory {
    GuestMemory::new(&[(0, 2 << 20), (0x1000_0000, 1 << 20)]).unwrap()
}

#[test]
fn pvh_loads_segments_start_info_memmap_and_cmdline() {
    let mut m = mem();
    let elf = build_test_pvh_elf(0x10_0000, &CODE);
    let image = parse_pvh_elf(&elf, &m).unwrap();
    let mut obs = observe::start();
    obs.words(&[image.entry as u64, image.segments.len() as u64]);
    let cpu = load_pvh(&image, &elf, &mut m, "console=hvc0 quiet").unwrap();
    // Code is at the entry.
    let mut code = [0u8; 10];
    m.read(0x10_0000, &mut code).unwrap();
    obs.bytes(&code);
    for (address, count) in [
        (START_INFO_GPA, 52),
        (MEMMAP_GPA, 40),
        (CMDLINE_GPA, 20),
        (BOOT_GDT_GPA, 24),
    ] {
        let mut data = vec![0; count];
        m.read(address, &mut data).unwrap();
        obs.bytes(&data);
    }
    obs.words(&[
        cpu.rip,
        cpu.rbx,
        cpu.cr0,
        cpu.cr4,
        cpu.efer,
        cpu.rflags,
        cpu.cs.base,
        cpu.cs.limit as u64,
        cpu.cs.kind as u64,
        cpu.cs.db as u64,
        cpu.cs.s as u64,
        cpu.cs.present as u64,
        cpu.cs.g as u64,
        cpu.cs.l as u64,
        cpu.data.base,
        cpu.data.limit as u64,
        cpu.data.kind as u64,
        cpu.tr.kind as u64,
        cpu.tr.limit as u64,
        cpu.tr.s as u64,
        cpu.gdt_base,
    ]);
    obs.verdict("pvh_loads_segments_start_info_memmap_and_cmdline");
}

fn patch(elf: &mut [u8], at: usize, bytes: &[u8]) {
    elf[at..at + bytes.len()].copy_from_slice(bytes);
}

#[test]
fn pvh_rejects_malformed_images() {
    let m = mem();
    let good = build_test_pvh_elf(0x10_0000, &CODE);
    let ph_load = 64;
    let ph_note = 64 + 56;
    let mut obs = observe::start();
    let mut check = |elf: &[u8]| debug(&mut obs, parse_pvh_elf(elf, &m).unwrap_err());
    check(&good[..40]);
    let mut e = good.clone();
    e[0] = 0;
    check(&e);
    let mut e = good.clone();
    e[4] = 1;
    check(&e);
    let mut e = good.clone();
    patch(&mut e, 18, &183u16.to_le_bytes());
    check(&e);
    let mut e = good.clone();
    patch(&mut e, 56, &0u16.to_le_bytes());
    check(&e);
    let mut e = good.clone();
    patch(&mut e, 32, &u64::MAX.to_le_bytes());
    check(&e);
    // Segment file range past the end of the file.
    let mut e = good.clone();
    patch(&mut e, ph_load + 32, &10_000u64.to_le_bytes());
    patch(&mut e, ph_load + 40, &10_000u64.to_le_bytes());
    check(&e);
    // Segment outside guest RAM.
    let mut e = good.clone();
    patch(&mut e, ph_load + 24, &0x8000_0000u64.to_le_bytes());
    check(&e);
    // Segment over the start_info page.
    let mut e = good.clone();
    patch(&mut e, ph_load + 24, &0x6000u64.to_le_bytes());
    check(&e);
    // memsz < filesz.
    let mut e = good.clone();
    patch(&mut e, ph_load + 40, &1u64.to_le_bytes());
    check(&e);
    // Missing PVH note (rename the note owner).
    let mut e = good.clone();
    let note_off = u64::from_le_bytes(e[ph_note + 8..ph_note + 16].try_into().unwrap()) as usize;
    patch(&mut e, note_off + 12, b"Xex\0");
    check(&e);
    // Note descriptor size not 4 or 8.
    let mut e = good.clone();
    patch(&mut e, note_off + 4, &2u32.to_le_bytes());
    check(&e);
    // Note running past its segment.
    let mut e = good.clone();
    patch(&mut e, note_off, &1000u32.to_le_bytes());
    check(&e);
    // Entry outside the executable segment.
    let mut e = good.clone();
    patch(&mut e, note_off + 16, &0x20_0000u32.to_le_bytes());
    check(&e);
    // Non-executable segment holding the entry.
    let mut e = good.clone();
    patch(&mut e, ph_load + 4, &4u32.to_le_bytes());
    check(&e);
    // Duplicate PVH note: make the LOAD header a second copy of the note
    // header's note range (a PT_NOTE twice).
    let mut e = good.clone();
    let note_hdr = e[ph_note..ph_note + 56].to_vec();
    patch(&mut e, ph_load, &note_hdr);
    check(&e);
    // 8-byte descriptor above 4 GiB.
    let mut note = Vec::new();
    for v in [4u32, 8, XEN_ELFNOTE_PHYS32_ENTRY] {
        note.extend_from_slice(&v.to_le_bytes());
    }
    note.extend_from_slice(b"Xen\0");
    note.extend_from_slice(&(1u64 << 32).to_le_bytes());
    let mut e = good.clone();
    let start = e.len();
    e.extend_from_slice(&note);
    patch(&mut e, ph_note + 8, &(start as u64).to_le_bytes());
    patch(&mut e, ph_note + 32, &(note.len() as u64).to_le_bytes());
    check(&e);
    // Command line limits.
    let mut m2 = mem();
    let img = parse_pvh_elf(&good, &m2).unwrap();
    debug(
        &mut obs,
        load_pvh(&img, &good, &mut m2, &"x".repeat(5000)).unwrap_err(),
    );
    debug(
        &mut obs,
        load_pvh(&img, &good, &mut m2, "a\0b").unwrap_err(),
    );
    // RAM that does not cover the boot structures.
    let high = GuestMemory::new(&[(0x10_0000, 1 << 20)]).unwrap();
    let mut high2 = high.clone();
    let img = parse_pvh_elf(&good, &high).unwrap();
    debug(&mut obs, load_pvh(&img, &good, &mut high2, "").unwrap_err());
    obs.verdict("pvh_rejects_malformed_images");
}

#[test]
fn pvh_never_panics_on_truncations_or_byte_flips() {
    let m = mem();
    let good = build_test_pvh_elf(0x10_0000, &CODE);
    let mut obs = observe::start();
    obs.words(&[good.len() as u64]);
    for n in 0..good.len() {
        let result = parse_pvh_elf(&good[..n], &m);
        obs.words(&[result.is_ok() as u64]);
    }
    for i in 0..good.len() {
        for bit in 0..8 {
            let mut e = good.clone();
            e[i] ^= 1 << bit;
            match parse_pvh_elf(&e, &m) {
                Ok(img) => {
                    let mut mm = mem();
                    let result = load_pvh(&img, &e, &mut mm, "");
                    obs.bytes(b"parse");
                    obs.words(&[result.is_ok() as u64]);
                }
                Err(_) => obs.bytes(b"reject"),
            }
        }
    }
    obs.verdict("pvh_never_panics_on_truncations_or_byte_flips");
}

#[test]
fn guest_memory_layout_is_validated() {
    let mut obs = observe::start();
    for regions in [
        &[][..],
        &[(0, 0)],
        &[(1, 4096)],
        &[(0, 8192), (4096, 4096)],
        &[(u64::MAX - 4095, 8192)],
        &[(0, 2 << 30)],
    ] {
        debug(&mut obs, GuestMemory::new(regions).unwrap_err());
    }
    let mut m = GuestMemory::new(&[(0, 4096), (8192, 4096)]).unwrap();
    debug(&mut obs, m.write(4000, &[0; 200]).unwrap_err());
    debug(&mut obs, m.read(u64::MAX - 2, &mut [0; 8]).unwrap_err());
    m.write(8192, &[9; 16]).unwrap();
    obs.words(&[m.read_u64(8192).unwrap()]);
    obs.verdict("guest_memory_layout_is_validated");
}

#[test]
fn vmgenid_publishes_before_notifying_and_never_reuses() {
    let mut m = mem();
    let mut obs = observe::start();
    for address in [0x7004, 0x7ff8] {
        debug(&mut obs, VmGenIdDevice::new(address, 5).unwrap_err());
    }
    let mut d = VmGenIdDevice::new(0x9000, 5).unwrap();
    obs.words(&d.acpi_addr_package().map(u64::from));
    let node = d.device_tree_node();
    obs.bytes(node.compatible.as_bytes());
    obs.words(&[node.reg_address, node.reg_size, u64::from(node.interrupt)]);
    let g1 = VmGenId { lo: 1, hi: 77 };
    d.boot(&mut m, g1).unwrap();
    obs.words(&[d.take_notification() as u64]);
    obs.bytes(&d.read_guest(&m).unwrap());
    obs.bytes(&VmGenIdDevice::encode(g1));
    let g2 = VmGenId { lo: 2, hi: 77 };
    d.regenerate(&mut m, g2).unwrap();
    obs.words(&[d.take_notification() as u64]);
    obs.bytes(&d.read_guest(&m).unwrap());
    obs.bytes(&VmGenIdDevice::encode(g2));
    debug(&mut obs, d.regenerate(&mut m, g1).unwrap_err());
    debug(
        &mut obs,
        d.regenerate(&mut m, VmGenId { lo: 0, hi: 0 }).unwrap_err(),
    );
    let current = d.current().unwrap();
    obs.words(&[current.lo, current.hi, d.notifications()]);
    let mut far = VmGenIdDevice::new(0x4000_0000, 5).unwrap();
    debug(&mut obs, far.boot(&mut m, g1).unwrap_err());
    let wire = VmGenIdDevice::encode(VmGenId {
        lo: 0x0102_0304_0506_0708,
        hi: 0x1112_1314_1516_1718,
    });
    obs.bytes(&wire);
    obs.verdict("vmgenid_publishes_before_notifying_and_never_reuses");
}

/// A 32-bit PVH guest enables interrupts after posting one console TX
/// descriptor. The only IDT gate reports InterruptStatus and acknowledges
/// the interrupt. The resumed guest reports the cleared status before HLT.
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
fn console_irq_guest(entry: u32) -> Vec<u8> {
    const CONSOLE: u32 = 0xf0000000;
    const STATUS: u32 = CONSOLE + 0x60;
    const ACK: u32 = CONSOLE + 0x64;
    const VECTOR: u32 = 0x40;
    const GATE_BYTES: u32 = 8;
    const INTERRUPT_GATE: u16 = 0x8e00;
    const STACK_TOP: u32 = 0x10000;
    const IDTR: u32 = 0x8000;
    const IDT: u32 = 0x8100;
    const GATE: u32 = IDT + VECTOR * GATE_BYTES;
    const IDT_LIMIT: u32 = (VECTOR + 1) * GATE_BYTES - 1;
    const DESC: u32 = 0x3000;
    const AVAIL: u32 = 0x4000;
    const USED: u32 = 0x5000;
    const PAYLOAD: u32 = 0x9000;
    const ONE_POSTED: u32 = 1 << 16;
    const STORE_IMMEDIATE: [u8; 2] = [0xc7, 0x05];
    const LOAD_EAX: u8 = 0xa1;
    const REPORT_AL: [u8; 2] = [0xe6, 0x10];
    const LOAD_ESP: u8 = 0xbc;
    const LOAD_IDTR: [u8; 3] = [0x0f, 0x01, 0x1d];
    const STI_NOP: [u8; 2] = [0xfb, 0x90];
    const IRET: u8 = 0xcf;
    const HLT: u8 = 0xf4;
    const HANDLER_OFFSET: usize = 0x200;

    let store = |code: &mut Vec<u8>, address: u32, value: u32| {
        code.extend(STORE_IMMEDIATE);
        code.extend(address.to_le_bytes());
        code.extend(value.to_le_bytes());
    };
    let report_status = |code: &mut Vec<u8>| {
        code.push(LOAD_EAX);
        code.extend(STATUS.to_le_bytes());
        code.extend(REPORT_AL);
    };
    let handler = entry + HANDLER_OFFSET as u32;
    let mut code = vec![LOAD_ESP];
    code.extend(STACK_TOP.to_le_bytes());
    store(&mut code, IDTR, IDT_LIMIT);
    store(&mut code, IDTR + 2, IDT);
    store(
        &mut code,
        GATE,
        (u32::from(CODE_SELECTOR) << 16) | (handler & 0xffff),
    );
    store(
        &mut code,
        GATE + 4,
        (handler & 0xffff0000) | u32::from(INTERRUPT_GATE),
    );
    code.extend(LOAD_IDTR);
    code.extend(IDTR.to_le_bytes());
    store(&mut code, DESC, PAYLOAD);
    store(&mut code, DESC + 8, 1);
    store(&mut code, PAYLOAD, u32::from(b'!'));
    store(&mut code, AVAIL, ONE_POSTED);
    // Negotiate VERSION_1, enable queue one and kick it with IF clear.
    for (offset, value) in [
        (0x70, 1),
        (0x70, 3),
        (0x24, 1),
        (0x20, 1),
        (0x70, 11),
        (0x30, 1),
        (0x38, 4),
        (0x80, DESC),
        (0x90, AVAIL),
        (0xa0, USED),
        (0x44, 1),
        (0x70, 15),
        (0x50, 1),
    ] {
        store(&mut code, CONSOLE + offset, value);
    }
    code.extend(STI_NOP);
    report_status(&mut code);
    code.push(HLT);
    assert!(code.len() <= HANDLER_OFFSET);
    code.resize(HANDLER_OFFSET, 0);
    report_status(&mut code);
    store(&mut code, ACK, 1);
    code.push(IRET);
    build_test_pvh_elf(entry, &code)
}

#[cfg(all(
    target_os = "linux",
    target_arch = "x86_64",
    feature = "kvm",
    feature = "vesper-port"
))]
#[test]
fn caller_pvh_boot_matches_portable_ram_and_rejects_before_open() {
    use vesper_aether::host::{KvmError, PvhBacking, PvhBoot, PvhBootError, probe_kvm};
    let mut obs = observe::start();
    obs.words(&[std::env::var_os("VESPER_REQUIRE_HUGEPAGES").is_some() as u64]);
    const RAM: usize = 2 << 20;
    let elf = build_test_pvh_elf_reference(ENTRY, &CODE);
    let boot = PvhBoot {
        elf: &elf,
        ram_bytes: RAM as u64,
        command_line: "console=hvc0 quiet",
        backing: PvhBacking::Anonymous,
        irq: false,
    };
    let mut memory = GuestMemory::new_reference(&[(0, boot.ram_bytes)]).unwrap();
    let image = parse_pvh_elf_reference(&elf, &memory).unwrap();
    let cpu = load_pvh_reference(&image, &elf, &mut memory, boot.command_line).unwrap();
    let expected = memory.region_bytes(0).unwrap().1;
    let mut ram = vec![0xa5; RAM];
    obs.words(&[cpu.rip]);
    obs.bytes(expected);
    for backing in [
        PvhBacking::Anonymous,
        PvhBacking::Sealed,
        PvhBacking::RequireHuge,
    ] {
        ram.fill(0xa5);
        let result = PvhBoot { backing, ..boot }.load(&mut ram);
        match result {
            Ok(entry) => {
                obs.bytes(b"entry");
                obs.words(&[entry]);
            }
            Err(error) => debug(&mut obs, error),
        }
        obs.bytes(&ram);
    }
    ram.fill(0xa5);
    let hotset = vesper_aether::hotset::HotSet::new(RAM / vesper_aether::PAGE_BYTES, &[]).unwrap();
    debug(
        &mut obs,
        boot.load_with_hotset(&hotset, &mut ram).unwrap_err(),
    );
    debug(
        &mut obs,
        boot.run_with_hotset(&hotset, &Default::default(), &mut [], &mut [])
            .unwrap_err(),
    );
    debug(&mut obs, boot.load(&mut ram[..RAM - 1]).unwrap_err());
    for invalid in [
        PvhBoot {
            elf: &elf[..elf.len() - 1],
            ..boot
        },
        PvhBoot {
            command_line: "embedded\0nul",
            ..boot
        },
        PvhBoot {
            ram_bytes: 0,
            ..boot
        },
    ] {
        debug(&mut obs, invalid.load(&mut ram).unwrap_err());
        debug(&mut obs, invalid.run().unwrap_err());
    }
    obs.bytes(&ram);
    match probe_kvm() {
        Ok(_) => {
            let run = boot.run().unwrap();
            obs.bytes(b"live");
            obs.bytes(&run.port_bytes);
            obs.words(&[run.plan.regions()[0].memory_size]);
        }
        Err(reason) => {
            obs.bytes(b"denied");
            obs.words(&[std::env::var_os("VESPER_REQUIRE_KVM").is_some() as u64]);
            debug(&mut obs, boot.run().unwrap_err());
            debug(&mut obs, PvhBootError::Guest(KvmError::Unavailable(reason)));
        }
    }
    obs.verdict("caller_pvh_boot_matches_portable_ram_and_rejects_before_open");
}

#[cfg(all(
    target_os = "linux",
    target_arch = "x86_64",
    feature = "kvm",
    feature = "vesper-port"
))]
#[test]
fn concurrent_pvh_readers_match_rust_and_preserve_kernel_fault_refusal() {
    check_pvh_readers(2 << 20, &[None]);
}

#[cfg(all(
    target_os = "linux",
    target_arch = "x86_64",
    feature = "kvm",
    feature = "vesper-port"
))]
#[test]
fn pvh_hotsets_match_rust_and_reject_invalid_requests_before_boot() {
    let sets = prefetch_sets();
    check_pvh_readers(
        HOTSET_PAGES * vesper_aether::PAGE_BYTES,
        &sets.each_ref().map(Some),
    );
}

#[cfg(all(
    target_os = "linux",
    target_arch = "x86_64",
    feature = "kvm",
    feature = "vesper-port"
))]
fn check_pvh_readers(ram_bytes: usize, sets: &[Option<&vesper_aether::hotset::HotSet>]) {
    use vesper_aether::host::{PvhBacking, PvhBoot, PvhBootError, PvhDevices};
    let elf = build_test_pvh_elf_reference(ENTRY, &CODE);
    let mut memory = GuestMemory::new_reference(&[(0, ram_bytes as u64)]).unwrap();
    let image = parse_pvh_elf_reference(&elf, &memory).unwrap();
    let command_line = "console=hvc0 quiet";
    let cpu = load_pvh_reference(&image, &elf, &mut memory, command_line).unwrap();
    let expected = memory.region_bytes(0).unwrap().1;
    std::thread::scope(|scope| {
        for backing in [PvhBacking::DemandMinor, PvhBacking::DemandCopy] {
            let boot = PvhBoot {
                elf: &elf,
                command_line,
                ram_bytes: ram_bytes as u64,
                backing,
                irq: false,
            };
            scope.spawn(move || {
                let mut ram = vec![0xa5; ram_bytes];
                let devices = PvhDevices::default();
                let wrong = vesper_aether::hotset::HotSet::new(
                    ram_bytes / vesper_aether::PAGE_BYTES - 1,
                    &[],
                )
                .unwrap();
                let mut obs = observe::start();
                obs.words(&[ram_bytes as u64]);
                debug(
                    &mut obs,
                    boot.load_with_hotset(&wrong, &mut ram).unwrap_err(),
                );
                debug(
                    &mut obs,
                    boot.run_with_hotset(&wrong, &devices, &mut [], &mut [])
                        .unwrap_err(),
                );
                let failed = PvhBoot {
                    elf: &boot.elf[..boot.elf.len() - 1],
                    ..boot
                };
                debug(&mut obs, failed.load(&mut ram).unwrap_err());
                debug(&mut obs, failed.run().unwrap_err());
                obs.bytes(&ram);
                obs.verdict("pvh_fault_refusals");
                for &hotset in sets {
                    ram.fill(0xa5);
                    let loaded = if let Some(set) = hotset {
                        boot.load_with_hotset(set, &mut ram)
                    } else {
                        boot.load(&mut ram)
                    };
                    let mut obs = observe::start();
                    obs.words(&[
                        std::env::var_os("VESPER_REQUIRE_UFFD").is_some() as u64,
                        std::env::var_os("VESPER_AETHER_REQUIRE_DEMAND").is_some() as u64,
                        ram_bytes as u64,
                    ]);
                    if loaded == Err(PvhBootError::RestoreUnavailable) {
                        debug(&mut obs, loaded.unwrap_err());
                        eprintln!("userfaultfd unavailable for {backing:?}");
                        obs.verdict("pvh_demand_denied");
                        return;
                    }
                    obs.words(&[loaded.unwrap(), cpu.rip]);
                    obs.bytes(&ram);
                    obs.bytes(expected);
                    let run = if let Some(set) = hotset {
                        obs.words(&[1, set.page_count() as u64, set.len() as u64]);
                        for &page in set.pages() {
                            obs.words(&[page as u64]);
                        }
                        boot.run_with_hotset(set, &devices, &mut [], &mut [])
                            .map(|report| {
                                obs.bytes(b"report");
                                obs.words(&[
                                    report.faults.prefetch.prefetched,
                                    report.faults.served.faults,
                                    report.fault_order.len() as u64,
                                ]);
                                for page in report.fault_order {
                                    obs.words(&[page as u64]);
                                }
                                report.guest
                            })
                    } else {
                        obs.words(&[0]);
                        boot.run()
                    };
                    match run {
                        Ok(run) => {
                            obs.bytes(b"live");
                            obs.bytes(&run.port_bytes);
                            obs.words(&[run.plan.regions()[0].memory_size]);
                        }
                        Err(error) => {
                            debug(&mut obs, &error);
                            eprintln!("guest unavailable for {backing:?}: {error:?}");
                        }
                    }
                    obs.verdict("pvh_demand_run");
                }
            });
        }
    });
}

// Exercise the separately linked Vesper host, including ioctl replay.
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
#[ignore = "requires VESPER_AETHER_KVM pointing to the Vesper runner"]
fn vesper_pvh_matches_guest_memory() {
    use std::{fs, process::Command};

    const MIB: usize = 1 << 20;
    const LOAD: &str = "--load-pvh";
    const RUN: &str = "--pvh";
    const IRQ: &str = "--pvh-irq";
    const SHARED_LOAD: &str = "--load-shared-pvh";
    const HUGE_LOAD: &str = "--load-huge-pvh";
    const SHARED_RUN: &str = "--shared-pvh";
    const SHARED_IRQ: &str = "--shared-pvh-irq";
    const HOTSET: &str = "--hotset";
    const UFFD_LOAD: &str = "--load-uffd-pvh";
    const UFFD_RUN: &str = "--uffd-pvh";
    const COPY_LOAD: &str = "--load-copy-pvh";
    const COPY_RUN: &str = "--copy-pvh";
    const DEMAND_UFFD: &str = "--demand-uffd-pvh";
    const DEMAND_COPY: &str = "--demand-copy-pvh";
    const REPLAY_UFFD: &str = "--replay-demand-uffd-pvh";
    const REPLAY_COPY: &str = "--replay-demand-copy-pvh";
    const ELF_HEADER: usize = 64;
    const PHOFF: usize = 32;
    const PHNUM: usize = 56;
    const REQUIRE_UFFD: &str = "VESPER_REQUIRE_UFFD";
    const REQUIRE_KVM: &str = "VESPER_AETHER_REQUIRE_KVM";
    const REQUIRE_DEMAND: &str = "VESPER_AETHER_REQUIRE_DEMAND";
    const REQUIRE_HUGE: &str = "VESPER_REQUIRE_HUGEPAGES";
    const PROGRAM: usize = 56;
    const ORIGINAL_PROGRAMS: usize = 2;
    const FLAGS: usize = 4;
    const PADDR: usize = 24;
    const FILESZ: usize = 32;
    const MEMSZ: usize = 40;
    const READ: u32 = 4;
    const PAGE: u64 = 4096;

    let runner = std::env::var_os("VESPER_AETHER_KVM").expect("missing Vesper KVM runner");
    let dir = tempfile::tempdir().unwrap();
    let file = dir.path().join("guest.elf");
    let invoke = |mode: &str, elf: &[u8], cmdline: &str, mib: &str| {
        fs::write(&file, elf).unwrap();
        Command::new(&runner)
            .arg(mode)
            .arg(&file)
            .args([cmdline, mib])
            .output()
            .unwrap()
    };
    fn output(obs: &mut Trace, result: &std::process::Output) {
        obs.words(&[result.status.code().unwrap() as u64]);
        obs.bytes(&result.stdout);
    }
    let mut cli = observe::start();
    for flag in [REQUIRE_KVM, REQUIRE_UFFD, REQUIRE_DEMAND] {
        cli.words(&[std::env::var_os(flag).is_some() as u64]);
    }
    let compare = |case,
                   permission: &str,
                   original: &std::process::Output,
                   alternate: &std::process::Output| {
        let mut obs = observe::start();
        obs.words(&[std::env::var_os(permission).is_some() as u64]);
        output(&mut obs, original);
        output(&mut obs, alternate);
        obs.verdict(case);
    };
    let verify = |elf: &[u8], cmdline: &str, mib: usize| {
        let actual = invoke(LOAD, elf, cmdline, &mib.to_string());
        let shared = invoke(SHARED_LOAD, elf, cmdline, &mib.to_string());
        compare("pvh_shared", REQUIRE_UFFD, &actual, &shared);
        for mode in [UFFD_LOAD, COPY_LOAD] {
            let restored = invoke(mode, elf, cmdline, &mib.to_string());
            compare("pvh_restore", REQUIRE_UFFD, &actual, &restored);
        }
        let len = mib * MIB;
        let mut memory = GuestMemory::new(&[(0, len as u64)]).unwrap();
        let mut rust = memory.clone();
        let oracle = parse_pvh_elf_reference(elf, &rust)
            .and_then(|image| load_pvh_reference(&image, elf, &mut rust, cmdline));
        let public = parse_pvh_elf(elf, &memory)
            .and_then(|image| load_pvh(&image, elf, &mut memory, cmdline));
        let mut obs = observe::start();
        obs.words(&[len as u64]);
        debug(&mut obs, public);
        debug(&mut obs, oracle);
        for image in [&memory, &rust] {
            let (base, bytes) = image.region_bytes(0).unwrap();
            obs.words(&[base]);
            obs.bytes(bytes);
        }
        obs.verdict("pvh_public_reference");
        let mut obs = observe::start();
        obs.words(&[len as u64]);
        debug(&mut obs, oracle);
        output(&mut obs, &actual);
        if oracle.is_ok() {
            let mut reference = vec![0; len];
            memory.read(0, &mut reference).unwrap();
            obs.bytes(&reference);
        }
        obs.verdict("pvh_cli_reference");
    };

    let elf = build_test_pvh_elf(ENTRY, &CODE);
    verify(&elf, "", 2);
    verify(&elf, "", 3);

    // The same canonical AHS1 bytes used by the Rust prefetcher. A run
    // longer than 512 pages splits across two CONTINUE operations.
    let hot_file = dir.path().join("test.ahs");
    let prefetch = |mode: &str, encoded: &[u8]| {
        fs::write(&hot_file, encoded).unwrap();
        Command::new(&runner)
            .arg(HOTSET)
            .arg(&hot_file)
            .arg(mode)
            .arg(&file)
            .args(["", "4"])
            .output()
            .unwrap()
    };
    let cold = invoke(LOAD, &elf, "", "4");
    cli.words(&[cold.status.code().unwrap() as u64]);
    let encode = |indices: &[usize]| {
        vesper_aether::hotset::HotSet::new(HOTSET_PAGES, indices)
            .unwrap()
            .encode()
    };
    for set in prefetch_sets() {
        let encoded = set.encode();
        for mode in [UFFD_LOAD, COPY_LOAD] {
            let warm = prefetch(mode, &encoded);
            compare("pvh_prefetch", REQUIRE_UFFD, &cold, &warm);
        }
    }
    let wrong_size = vesper_aether::hotset::HotSet::new(HOTSET_PAGES - 1, &[])
        .unwrap()
        .encode();
    let mut duplicate = encode(&[0, 1]);
    duplicate.truncate(duplicate.len() - size_of::<u32>());
    duplicate.extend(0_u32.to_le_bytes());
    let mut extra = encode(&[]);
    extra.push(0);
    for malformed in [vec![], wrong_size, duplicate, extra] {
        let invalid = prefetch(UFFD_LOAD, &malformed);
        output(&mut cli, &invalid);
    }
    let misplaced = prefetch(LOAD, &encode(&[]));
    output(&mut cli, &misplaced);
    let unaligned = invoke(HUGE_LOAD, &elf, "", "3");
    output(&mut cli, &unaligned);
    let huge = invoke(HUGE_LOAD, &elf, "", "2");
    compare(
        "pvh_huge",
        REQUIRE_HUGE,
        &invoke(LOAD, &elf, "", "2"),
        &huge,
    );
    verify(&elf, "console=hvc0 quiet", 1);
    verify(&elf, &"a".repeat(CMDLINE_MAX_BYTES), 2);
    verify(&elf[..elf.len() - 1], "", 2);

    // Move the program table and add a non-executable data segment
    // backed by the same file bytes, with a zeroed tail and then pure BSS.
    let mut multi = elf.clone();
    let table = multi.len();
    multi.extend_from_slice(&elf[ELF_HEADER..ELF_HEADER + ORIGINAL_PROGRAMS * PROGRAM]);
    let data = multi.len();
    multi.extend_from_slice(&elf[ELF_HEADER..ELF_HEADER + PROGRAM]);
    patch(&mut multi, PHOFF, &(table as u64).to_le_bytes());
    patch(
        &mut multi,
        PHNUM,
        &((ORIGINAL_PROGRAMS + 1) as u16).to_le_bytes(),
    );
    patch(&mut multi, data + FLAGS, &READ.to_le_bytes());
    patch(&mut multi, data + PADDR, &0x30_0000u64.to_le_bytes());
    patch(&mut multi, data + MEMSZ, &PAGE.to_le_bytes());
    verify(&multi, "console=hvc0 quiet", 4);
    patch(&mut multi, data + FILESZ, &0u64.to_le_bytes());
    verify(&multi, &"x".repeat(CMDLINE_MAX_BYTES - 1), 4);
    patch(&mut multi, data + PADDR, &u64::from(ENTRY).to_le_bytes());
    verify(&multi, "", 4);
    patch(&mut multi, data + PADDR, &START_INFO_GPA.to_le_bytes());
    verify(&multi, "", 4);

    for size in ["0", "-1", "4MB", "1025"] {
        let invalid = invoke(LOAD, &elf, "", size);
        output(&mut cli, &invalid);
    }
    let failed = invoke(RUN, &multi, "", "4");
    output(&mut cli, &failed);
    for mode in [RUN, SHARED_RUN, UFFD_RUN, COPY_RUN] {
        output(&mut cli, &invoke(mode, &elf, "", "2"));
    }
    for mode in [REPLAY_UFFD, REPLAY_COPY] {
        let replay = Command::new(&runner).arg(mode).output().unwrap();
        output(&mut cli, &replay);
        let extra = Command::new(&runner)
            .args([mode, "extra"])
            .output()
            .unwrap();
        cli.words(&[extra.status.code().unwrap() as u64]);
    }
    for mode in [DEMAND_UFFD, DEMAND_COPY] {
        let malformed = invoke(mode, &multi, "", "4");
        cli.words(&[malformed.status.code().unwrap() as u64]);
        output(&mut cli, &invoke(mode, &elf, "", "2"));
    }
    let irq_guest = console_irq_guest(ENTRY);
    verify(&irq_guest, "", 2);
    for mode in [RUN, IRQ, SHARED_IRQ] {
        output(&mut cli, &invoke(mode, &irq_guest, "", "2"));
    }

    // Read DeviceID and the first byte of device configuration.
    // These are the MAC prefix, the guest CID and the disk's sector count.
    const MOV_EAX: u8 = 0xa1;
    const OUT_AL: [u8; 2] = [0xe6, 0x10];
    const HALT: u8 = 0xf4;
    let probe = |base: u32| {
        const DEVICE_ID: u32 = 8;
        const CONFIG: u32 = 0x100;
        let mut code = Vec::new();
        for offset in [DEVICE_ID, CONFIG] {
            code.push(MOV_EAX);
            code.extend((base + offset).to_le_bytes());
            code.extend(OUT_AL);
        }
        code.push(HALT);
        build_test_pvh_elf(ENTRY, &code)
    };
    const SOCKET_GPA: u32 = 0xf0003000;
    const NET_GPA: u32 = 0xf0002000;
    const DISK_GPA: u32 = 0xf0001000;
    output(&mut cli, &invoke(RUN, &probe(NET_GPA), "", "2"));
    output(&mut cli, &invoke(RUN, &probe(SOCKET_GPA), "", "2"));
    let image = dir.path().join("disk.img");
    fs::write(&file, probe(DISK_GPA)).unwrap();
    let with_disk = |options: &[&str]| {
        Command::new(&runner)
            .arg(RUN)
            .arg(&file)
            .args(["", "2"])
            .arg(&image)
            .args(options)
            .output()
            .unwrap()
    };
    fs::write(&image, [0x5a; 511]).unwrap();
    let invalid = with_disk(&[]);
    output(&mut cli, &invalid);
    const IMAGE: [u8; 1536] = [0x5a; 1536];
    fs::write(&image, IMAGE).unwrap();
    output(&mut cli, &with_disk(&[]));
    const READ_ONLY: &str = "--disk-read-only";
    const QUEUES: &str = "--disk-queues";
    let malformed: &[&[&str]] = &[
        &[READ_ONLY, READ_ONLY],
        &[QUEUES],
        &[QUEUES, "0"],
        &[QUEUES, "9"],
        &[QUEUES, "1", QUEUES, "2"],
        &[QUEUES, "1x"],
        &[READ_ONLY, "unknown"],
    ];
    for options in malformed {
        let invalid = with_disk(options);
        output(&mut cli, &invalid);
    }

    // Read the queue count as a halfword and the low features byte
    // directly from the device. BLK_SIZE is always set.
    const NUM_QUEUES: u32 = DISK_GPA + 0x122;
    const FEATURES: u32 = DISK_GPA + 0x10;
    const MOV_AX: [u8; 2] = [0x66, 0xa1];
    let mut code = Vec::from(MOV_AX);
    code.extend(NUM_QUEUES.to_le_bytes());
    code.extend(OUT_AL);
    code.push(MOV_EAX);
    code.extend(FEATURES.to_le_bytes());
    code.extend(OUT_AL);
    code.push(HALT);
    fs::write(&file, build_test_pvh_elf(ENTRY, &code)).unwrap();
    output(&mut cli, &with_disk(&[READ_ONLY, QUEUES, "8"]));
    output(&mut cli, &with_disk(&[QUEUES, "2", READ_ONLY]));
    output(&mut cli, &with_disk(&[QUEUES, "1"]));
    cli.bytes(&fs::read(&image).unwrap());
    cli.verdict("vesper_pvh_matches_guest_memory");
}
