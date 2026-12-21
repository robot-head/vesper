//! AIA virtualization: guest interrupt files and VS-level claims, `eidelivery`
//! 0x40000000 (the APLIC's direct outputs through the IMSIC's position),
//! and PCI `msi-map`/`msi-parent` routing with `dma-ranges`, on the
//! hand-written `vesper-aia-hyp` board, the QEMU 8.2.2 `virt` dumps and the
//! QEMU `virt` (AArch64, GICv3 ITS) dump. The register behaviour these
//! build on is cross-checked against QEMU in `tests/host/aia_qemu.rs`.

pub mod observations;
use std::cell::RefCell;
use std::rc::Rc;

use vesper_silicon::aia::{
    EIDELIVERY_EXTERNAL, EIDELIVERY_OFF, EIDELIVERY_ON, ISEL_EIDELIVERY, ISEL_EIE0, ISEL_EIP0,
    ISEL_EITHRESHOLD, ImsicFile,
};
use vesper_silicon::dtb::{DtbError, MsiRoute, Platform, requester_id};
use vesper_silicon::intc::{Ctl, IntcError, MEIP, Privilege, RiscvIntc, SEIP, SGEIP, VSEIP};
use vesper_silicon::ledger::Ledger;

const HYP: &[u8] = include_bytes!("../../fixtures/dtb/vesper-aia-hyp.dtb");
const GUESTS: &[u8] = include_bytes!("../../fixtures/dtb/qemu-riscv64-virt-aplic-imsic-guests.dtb");
const IMSIC: &[u8] = include_bytes!("../../fixtures/dtb/qemu-riscv64-virt-aplic-imsic.dtb");
const ARM: &[u8] = include_bytes!("../../fixtures/dtb/qemu-aarch64-virt-gicv3.dtb");

const M_DOMAIN: u64 = 0x0c00_0000;
const IDC0: u64 = M_DOMAIN + 0x4000;
const M_FILES: u64 = 0x2400_0000;
const S_FILES: u64 = 0x2800_0000;
const PCI0: &str = "/soc/pci@30000000";
const PCI1: &str = "/soc/pci@31000000";
const IMSIC_M: &str = "/soc/interrupt-controller@24000000";
const IMSIC_S: &str = "/soc/interrupt-controller@28000000";

fn hyp() -> Platform {
    Platform::from_dtb(HYP).unwrap()
}

#[test]
fn eidelivery_external_is_a_warl_value_of_wired_files_only() {
    observations::collect(
        "aia_hypervisor/eidelivery_external_is_a_warl_value_of_wired_files_only",
        || {
            let mut f = ImsicFile::with_external_delivery(63).unwrap();
            // Reset value when supported (§3.8.1).
            observations::sample("initial", &(f.csr_read(ISEL_EIDELIVERY).unwrap()));
            observations::sample("external", &f.delivers_external());
            for (w, r) in [
                (1, EIDELIVERY_ON),
                (0, EIDELIVERY_OFF),
                (0x4000_0000, EIDELIVERY_EXTERNAL),
                (0x4000_0001, EIDELIVERY_ON),
                (0xffff_fffe, EIDELIVERY_OFF),
            ] {
                f.csr_write(ISEL_EIDELIVERY, w).unwrap();
                observations::pair("write", &f.eidelivery(), &r);
            }
            // A file without the option (every guest file) keeps bit 0, as QEMU
            // 8.2.2's files do.
            let mut g = ImsicFile::new(63).unwrap();
            observations::sample("guest", &g.eidelivery());
            g.csr_write(ISEL_EIDELIVERY, 0x4000_0000).unwrap();
            observations::sample("enabled", &g.eidelivery());
            // With 0x40000000 the file acts as though eidelivery were 0, and
            // *topei is unaffected (§3.8.1).
            f.csr_write(ISEL_EIDELIVERY, 0x4000_0000).unwrap();
            f.csr_write(ISEL_EIE0, 1 << 3).unwrap();
            f.seteipnum(3);
            observations::sample("masked", &f.asserted());
            observations::sample("top", &f.topei());
            f.csr_write(ISEL_EIDELIVERY, 1).unwrap();
            observations::sample("active", &f.asserted());

            // Which files get the option: the hand-written board's M files share
            // their harts with the root APLIC's IDCs; its S files and every QEMU
            // file do not.
            let p = hyp();
            let ledger = Ledger::new();
            let intc = RiscvIntc::new(&p, Privilege::Machine, &ledger).unwrap();
            let h = intc.handle();
            for hart in 0..2 {
                observations::sample(
                    "machine",
                    &(h.imsic_csr_read(hart, Privilege::Machine, ISEL_EIDELIVERY)
                        .unwrap()),
                );
                observations::sample(
                    "supervisor",
                    &(h.imsic_csr_read(hart, Privilege::Supervisor, ISEL_EIDELIVERY)
                        .unwrap()),
                );
            }
            let q = Platform::from_dtb(IMSIC).unwrap();
            let qi = RiscvIntc::new(&q, Privilege::Machine, &ledger).unwrap();
            qi.handle()
                .imsic_csr_write(0, Privilege::Machine, ISEL_EIDELIVERY, 0x4000_0000)
                .unwrap();
            observations::sample(
                "qemu",
                &(qi.handle()
                    .imsic_csr_read(0, Privilege::Machine, ISEL_EIDELIVERY)
                    .unwrap()),
            );
        },
    );
}

#[test]
fn eidelivery_selects_between_the_file_and_the_direct_aplic() {
    observations::collect(
        "aia_hypervisor/eidelivery_selects_between_the_file_and_the_direct_aplic",
        || {
            let p = hyp();
            let ledger = Ledger::new();
            let mut intc = RiscvIntc::new(&p, Privilege::Machine, &ledger).unwrap();
            // Root domain in direct mode (DM = 0, it has both modes), source 20
            // level-high to IDC 0 (hart 0) at IPRIO 1.
            intc.write32(M_DOMAIN, 0x100).unwrap();
            observations::sample("domain", &(intc.read32(M_DOMAIN).unwrap()));
            intc.write32(M_DOMAIN + 4 * 20, 6).unwrap();
            intc.write32(M_DOMAIN + 0x3000 + 4 * 20, 1).unwrap();
            intc.write32(M_DOMAIN + 0x1edc, 20).unwrap();
            intc.write32(IDC0, 1).unwrap();
            intc.set_controller_line(Ctl::Aplic(0), 20, true).unwrap();
            observations::pair(
                "top",
                &(intc.read32(IDC0 + 0x18).unwrap()),
                &((20 << 16) | 1),
            );
            // eidelivery = 0x40000000 (reset): the IDC reaches MEIP.
            observations::sample("asserted", &intc.external_level(0, MEIP));
            observations::sample("other", &intc.external_level(1, MEIP));
            // eidelivery = 1: the file supplies MEIP; the IDC is still asserted
            // but does not reach the hart.
            intc.imsic_csr_write(0, Privilege::Machine, ISEL_EIDELIVERY, 1)
                .unwrap();
            observations::pair(
                "moved",
                &(intc.read32(IDC0 + 0x18).unwrap()),
                &((20 << 16) | 1),
            );
            observations::sample("blocked", &intc.external_level(0, MEIP));
            intc.imsic_csr_write(0, Privilege::Machine, ISEL_EIE0, 1 << 7)
                .unwrap();
            intc.msi_write(M_FILES, 7).unwrap();
            observations::sample("unmasked", &intc.external_level(0, MEIP));
            // eidelivery = 0: nothing.
            intc.imsic_csr_write(0, Privilege::Machine, ISEL_EIDELIVERY, 0)
                .unwrap();
            observations::sample("masked", &intc.external_level(0, MEIP));
            // mtopei does not depend on eidelivery.
            observations::sample("claim", &(intc.topei(0, Privilege::Machine).unwrap()));
            intc.imsic_csr_write(0, Privilege::Machine, ISEL_EIDELIVERY, 0x4000_0000)
                .unwrap();
            observations::sample("reasserted", &intc.external_level(0, MEIP));
            observations::pair(
                "acknowledged",
                &(intc.read32(IDC0 + 0x1c).unwrap()),
                &((20 << 16) | 1),
            );
            intc.set_controller_line(Ctl::Aplic(0), 20, false).unwrap();
            observations::sample("complete", &intc.external_level(0, MEIP));
        },
    );
}

#[test]
fn the_claim_loop_follows_eidelivery() {
    observations::collect("aia_hypervisor/the_claim_loop_follows_eidelivery", || {
        let p = hyp();
        let ledger = Ledger::new();
        let mut intc = RiscvIntc::new(&p, Privilege::Machine, &ledger).unwrap();
        let seen = Rc::new(RefCell::new(Vec::new()));
        let s2 = seen.clone();
        // An MSI handler switches hart 0's M file to eidelivery = 1.
        let msi = intc
            .install_msi(0, 4, move |e| s2.borrow_mut().push(e.source))
            .unwrap();
        observations::sample(
            "delivery",
            &(intc
                .imsic_csr_read(0, Privilege::Machine, ISEL_EIDELIVERY)
                .unwrap()),
        );
        intc.msi_write(msi.addr, msi.data).unwrap();
        observations::pair("seen", &(*seen.borrow()), &(vec![msi.data]));
        // A direct APLIC source on the same hart is held off while the file
        // delivers...
        intc.write32(M_DOMAIN, 0x100).unwrap();
        // Edge-triggered, so one claim retires it.
        intc.write32(M_DOMAIN + 4 * 21, 4).unwrap();
        intc.write32(M_DOMAIN + 0x3000 + 4 * 21, 2).unwrap();
        intc.write32(M_DOMAIN + 0x1edc, 21).unwrap();
        intc.write32(IDC0, 1).unwrap();
        intc.set_controller_line(Ctl::Aplic(0), 21, true).unwrap();
        observations::sample("unhandled", &(intc.stats().unhandled));
        observations::sample("external", &(intc.external_deliveries().len()));
        // ...and claimed through claimi once software selects 0x40000000 (no
        // handler is installed for it, so it is counted unhandled).
        intc.imsic_csr_write(0, Privilege::Machine, ISEL_EIDELIVERY, 0x4000_0000)
            .unwrap();
        let ext = intc.external_deliveries();
        observations::sample("count", &ext.len());
        observations::sample("controller", &ext[1].controller);
        observations::sample("source", &ext[1].number);
        observations::sample("total", &(intc.stats().unhandled));
        intc.set_controller_line(Ctl::Aplic(0), 21, false).unwrap();
    });
}

#[test]
fn wired_routes_and_msis_share_a_level_through_eidelivery() {
    observations::collect(
        "aia_hypervisor/wired_routes_and_msis_share_a_level_through_eidelivery",
        || {
            let p = hyp();
            let ledger = Ledger::new();
            let mut intc = RiscvIntc::new(&p, Privilege::Machine, &ledger).unwrap();
            let seen = Rc::new(RefCell::new(Vec::new()));
            let s2 = seen.clone();
            // A PLIC device on hart 1: the route selects eidelivery = 0x40000000.
            intc.install_isr(&p, "/soc/gpio@10001000", 1, 3, move |e| {
                s2.borrow_mut().push(e.source);
                e.intc.set_controller_line(Ctl::Plic(0), 3, false).unwrap();
            })
            .unwrap();
            observations::sample(
                "first",
                &(intc
                    .imsic_csr_read(1, Privilege::Machine, ISEL_EIDELIVERY)
                    .unwrap()),
            );
            intc.set_line(3, true).unwrap();
            observations::pair("direct", &(*seen.borrow()), &(vec![3]));
            // An MSI route on the same hart and level switches the file to
            // eidelivery = 1, after which the PLIC no longer reaches the hart...
            let msi = intc.install_msi(1, 3, |_| {}).unwrap();
            observations::sample(
                "routed",
                &(intc
                    .imsic_csr_read(1, Privilege::Machine, ISEL_EIDELIVERY)
                    .unwrap()),
            );
            intc.set_line(3, true).unwrap();
            observations::pair("claimed", &(*seen.borrow()), &(vec![3]));
            observations::sample("completed", &intc.external_level(1, MEIP));
            intc.set_line(3, false).unwrap();
            intc.msi_write(msi.addr, msi.data).unwrap();
            // ...and a new wired route is refused while the file delivers.
            observations::pair(
                "reserved",
                &(intc
                    .install_isr(&p, "/soc/gpio@10001000", 1, 3, |_| {})
                    .unwrap_err()),
                &(IntcError::ImsicOwnsLevel {
                    hart: 1,
                    cause: MEIP,
                }),
            );
        },
    );
}

#[test]
fn guest_csrs_follow_vgein_and_geilen() {
    observations::collect("aia_hypervisor/guest_csrs_follow_vgein_and_geilen", || {
        let p = Platform::from_dtb(GUESTS).unwrap();
        let ledger = Ledger::new();
        let mut intc = RiscvIntc::new(&p, Privilege::Supervisor, &ledger).unwrap();
        // guest-index-bits 2: three guest files per hart by default.
        observations::sample("capacity", &intc.geilen(0));
        intc.set_hgeie(0, u64::MAX);
        observations::sample("mask", &intc.hgeie(0));
        intc.limit_guest_files(2).unwrap();
        observations::sample("limited", &intc.geilen(0));
        // Enable bits of guests that are no longer implemented read zero.
        observations::sample("selected", &intc.hgeie(0));
        intc.set_hgeie(0, u64::MAX);
        observations::sample("writable", &intc.hgeie(0));
        observations::sample("invalid", &(intc.limit_guest_files(5)).err());
        // VGEIN 0, and 3 (past GEILEN), name no file.
        for v in [0, 3, 63] {
            intc.set_vgein(0, v);
            observations::pair(
                "guest",
                &intc.vs_imsic_csr_read(0, ISEL_EIDELIVERY),
                &Err(IntcError::NoGuestFile { hart: 0, vgein: v }),
            );
            observations::sample("pending", &(intc.vstopei(0).is_err()));
            observations::sample("claim", &(intc.claim_vstopei(0).is_err()));
        }
        // VGEIN is a 6-bit field.
        intc.set_vgein(0, 0x41);
        observations::sample("vgein", &intc.vgein(0));
        intc.vs_imsic_csr_write(0, ISEL_EIDELIVERY, 1).unwrap();
        intc.vs_imsic_csr_write(0, ISEL_EIE0, 1 << 9).unwrap();
        // The page past the last implemented guest file decodes to nothing.
        observations::sample("write", &(intc.msi_write(S_FILES + 0x3000, 9).is_err()));
        observations::sample("ip", &intc.hgeip(0));
        intc.msi_write(S_FILES + 0x1000, 9).unwrap();
        observations::sample("first", &intc.hgeip(0));
        observations::pair(
            "masked",
            &intc.hyp_pending(0),
            &((1 << SGEIP) | (1 << VSEIP)),
        );
        // A threshold at the identity silences hgeip; one above lets it pass.
        intc.vs_imsic_csr_write(0, ISEL_EITHRESHOLD, 9).unwrap();
        observations::sample("released", &intc.hgeip(0));
        intc.vs_imsic_csr_write(0, ISEL_EITHRESHOLD, 10).unwrap();
        observations::sample("second", &intc.hgeip(0));
        // hgeie gates SGEIP but not VSEIP.
        intc.set_hgeie(0, 0);
        observations::pair("armed", &intc.hyp_pending(0), &(1 << VSEIP));
        // Hart 1 and the hart's own S file are untouched.
        observations::sample("unrelated", &intc.hgeip(1));
        observations::sample("top", &(intc.topei(0, Privilege::Supervisor).unwrap()));
        observations::sample("guest_top", &(intc.vstopei(0).unwrap()));
        observations::sample("claimed", &(intc.claim_vstopei(0).unwrap()));
        observations::sample("cleared", &intc.hgeip(0));
        observations::sample("csr", &(intc.vs_imsic_csr_read(0, ISEL_EIP0).unwrap()));
        // A platform without guest files has GEILEN 0 and no writable hgeie.
        let q = Platform::from_dtb(IMSIC).unwrap();
        let mut qi = RiscvIntc::new(&q, Privilege::Supervisor, &ledger).unwrap();
        observations::sample("qemu", &qi.geilen(0));
        qi.set_hgeie(0, u64::MAX);
        observations::sample("qemu_mask", &qi.hgeie(0));
        qi.set_vgein(0, 1);
        observations::sample(
            "qemu_guest",
            &(qi.vs_imsic_csr_read(0, ISEL_EIDELIVERY).is_err()),
        );
    });
}

#[test]
fn vs_level_claims_run_the_guest_handlers() {
    observations::collect(
        "aia_hypervisor/vs_level_claims_run_the_guest_handlers",
        || {
            let p = Platform::from_dtb(GUESTS).unwrap();
            let ledger = Ledger::new();
            let mut intc = RiscvIntc::new(&p, Privilege::Supervisor, &ledger).unwrap();
            intc.limit_guest_files(2).unwrap();
            let seen = Rc::new(RefCell::new(Vec::new()));
            let mk = |tag: u32| {
                let seen = seen.clone();
                move |e: &vesper_silicon::intc::IrqEvent<'_>| {
                    seen.borrow_mut()
                        .push((tag, e.hart, e.cause, e.source, e.intc.vgein(e.hart)));
                }
            };
            let a = intc.install_guest_msi(0, 1, mk(1)).unwrap();
            let b = intc.install_guest_msi(0, 2, mk(2)).unwrap();
            let c = intc.install_guest_msi(1, 1, mk(3)).unwrap();
            observations::pair("first", &a.addr, &(S_FILES + 0x1000));
            observations::pair("second", &b.addr, &(S_FILES + 0x2000));
            observations::pair("third", &c.addr, &(S_FILES + 0x4000 + 0x1000));
            observations::pair("identities", &(a.data, b.data, c.data), &(1, 1, 1));
            observations::sample("enabled", &intc.hgeie(0));
            // The hypervisor's own VGEIN survives the VS-level claims.
            intc.set_vgein(0, 2);
            intc.msi_write(b.addr, b.data).unwrap();
            intc.msi_write(a.addr, a.data).unwrap();
            intc.msi_write(c.addr, c.data).unwrap();
            observations::pair(
                "handlers",
                &(*seen.borrow()),
                &(vec![
                    (2, 0, VSEIP, 1, 2),
                    (1, 0, VSEIP, 1, 1),
                    (3, 1, VSEIP, 1, 1),
                ]),
            );
            observations::sample("guest", &intc.vgein(0));
            observations::sample("pending", &intc.hgeip(0));
            let log = intc.guest_deliveries();
            observations::sample("count", &log.len());
            observations::pair(
                "guests",
                &(log[0].guest, log[1].guest, log[2].hart),
                &(2, 1, 1),
            );
            // While the hart's interrupts are masked, SGEIP waits; both guests
            // are served, lowest guest first, when it unmasks.
            seen.borrow_mut().clear();
            let guard = intc.cpu(0).unwrap().disable_local_save();
            intc.msi_write(b.addr, b.data).unwrap();
            intc.msi_write(a.addr, a.data).unwrap();
            observations::sample("cleared", &(seen.borrow().is_empty()));
            observations::sample("pending_after", &intc.hgeip(0));
            intc.cpu(0).unwrap().restore_local(guard).unwrap();
            let tags: Vec<u32> = seen.borrow().iter().map(|s| s.0).collect();
            observations::pair("order", &tags, &(vec![1, 2]));
            // Errors: guest 0 and past GEILEN; M-mode software.
            observations::pair(
                "zero",
                &(intc.install_guest_msi(0, 3, |_| {}).unwrap_err()),
                &(IntcError::NoSuchGuest { hart: 0, guest: 3 }),
            );
            observations::sample("high", &(intc.install_guest_msi(0, 0, |_| {}).is_err()));
            observations::sample("missing", &(intc.install_guest_msi(9, 1, |_| {}).is_err()));
            let mut m = RiscvIntc::new(&p, Privilege::Machine, &ledger).unwrap();
            observations::sample(
                "privilege",
                &(m.install_guest_msi(0, 1, |_| {}).unwrap_err()),
            );
            // Identities in one guest file are allocated lowest first and run out.
            let mut n = 1;
            loop {
                match intc.install_guest_msi(1, 2, |_| {}) {
                    Ok(msi) => {
                        observations::pair("identity", &msi.data, &n);
                        n += 1;
                    }
                    Err(e) => {
                        observations::pair(
                            "exhausted",
                            &e,
                            &(IntcError::NoFreeIdentity { hart: 1 }),
                        );
                        break;
                    }
                }
            }
            observations::sample("capacity", &(n - 1));
        },
    );
}

#[test]
fn msi_map_routes_requester_ids() {
    observations::collect("aia_hypervisor/msi_map_routes_requester_ids", || {
        let p = hyp();
        let route = |host: &str, rid: u32| p.pci_msi_route(host, rid);
        let r = |c: &str, id: u32, via: &str| MsiRoute {
            controller: c.to_string(),
            device_id: id,
            via: via.to_string(),
        };
        let rid = requester_id(0, 1, 0).unwrap();
        observations::sample("rid", &rid);
        observations::pair(
            "direct",
            &(route(PCI0, rid).unwrap()),
            &r(IMSIC_S, 0x108, PCI0),
        );
        // msi-map-mask 0x7fff drops bit 15 before matching.
        observations::pair(
            "masked",
            &(route(PCI0, 0x8008).unwrap()),
            &r(IMSIC_S, 0x108, PCI0),
        );
        let bus1 = requester_id(1, 0x1f, 7).unwrap();
        observations::sample("bus", &bus1);
        observations::pair(
            "route",
            &(route(PCI0, bus1).unwrap()),
            &r(IMSIC_M, 0xff, PCI0),
        );
        // Bus 2 has no entry: no MSI controller at all.
        observations::pair(
            "end",
            &(route(PCI0, 0x200).unwrap_err()),
            &(DtbError::NoMsiMapEntry {
                node: PCI0.to_string(),
                rid: 0x200,
            }),
        );
        // msi-parent passes the requester ID through.
        observations::pair(
            "mapped",
            &(route(PCI1, 0x1234).unwrap()),
            &r(IMSIC_S, 0x1234, PCI1),
        );
        observations::pair(
            "other",
            &(route("/soc/pci@32000000", 0).unwrap_err()),
            &(DtbError::NoMsiController {
                node: "/soc/pci@32000000".to_string(),
            }),
        );
        // Malformed maps are typed errors.
        for host in [
            "/soc/pci@33000000",
            "/soc/pci@34000000",
            "/soc/pci@35000000",
            "/soc/pci@37000000",
        ] {
            observations::sample("invalid", &(route(host, 0)).err());
        }
        observations::sample(
            "unknown",
            &(match route("/soc/pci@36000000", 0).err() {
                Some(DtbError::UnknownPhandle { phandle, .. }) => Some(phandle),
                _ => None,
            }),
        );
        // Bad inputs.
        observations::sample("wide", &(route(PCI0, 0x1_0000).is_err()));
        observations::sample("serial", &(route("/soc/serial@10000000", 0).is_err()));
        observations::sample("missing", &(route("/nope", 0).is_err()));
        observations::sample("device", &(requester_id(0, 32, 0).is_err()));
        observations::sample("function", &(requester_id(0, 0, 8).is_err()));
        let (entries, mask) = p.msi_map(PCI0).unwrap().unwrap();
        observations::sample("mask", &mask);
        observations::sample("entries", &entries.len());
        observations::sample("second", &(p.msi_map(PCI1).unwrap()));

        // QEMU 8.2.2 AArch64 virt: msi-map = <0 &its 0 0x10000> to the GICv3
        // ITS; the device ID is the requester ID.
        let a = Platform::from_dtb(ARM).unwrap();
        let host = a
            .tree()
            .nodes()
            .iter()
            .enumerate()
            .map(|(i, _)| a.tree().path(i))
            .find(|path| path.starts_with("/pcie@"))
            .unwrap();
        let its = a.pci_msi_route(&host, 0x0110).unwrap();
        observations::sample("its", &its.controller);
        observations::sample("vector", &its.device_id);
        // QEMU 8.2.2 riscv64 virt: msi-parent on the host to the S IMSIC.
        let q = Platform::from_dtb(IMSIC).unwrap();
        let s = q.pci_msi_route("/soc/pci@30000000", 0x08).unwrap();
        observations::sample("controller", &s.controller);
        observations::sample("identity", &s.device_id);
    });
}

#[test]
fn pci_msis_go_through_dma_ranges_into_guest_files() {
    observations::collect(
        "aia_hypervisor/pci_msis_go_through_dma_ranges_into_guest_files",
        || {
            let p = hyp();
            let ledger = Ledger::new();
            let mut intc = RiscvIntc::new(&p, Privilege::Supervisor, &ledger).unwrap();
            // The host's dma-ranges: bus 0xf000_0000 is the S IMSIC; bus 0 DRAM.
            let w = p.pci_dma_windows(PCI0).unwrap();
            observations::sample("windows", &w.len());
            observations::sample(
                "primary",
                &(p.pci_cpu_address(PCI0, 0xf000_1000, 4).unwrap()),
            );
            // A host without dma-ranges is identity.
            observations::pair(
                "secondary",
                &(p.pci_cpu_address(PCI1, S_FILES, 4).unwrap()),
                &S_FILES,
            );

            let seen = Rc::new(RefCell::new(Vec::new()));
            let s2 = seen.clone();
            let msi = intc
                .install_guest_msi(0, 1, move |e| s2.borrow_mut().push((e.cause, e.source)))
                .unwrap();
            observations::sample("address", &msi.addr);
            let bus = 0xf000_0000 + (msi.addr - S_FILES);
            let rid = requester_id(0, 2, 0).unwrap();
            let rec = intc.pci_msi_write(&p, PCI0, rid, bus, msi.data).unwrap();
            observations::pair("delivered", &(*seen.borrow()), &(vec![(VSEIP, msi.data)]));
            observations::sample("device", &rec.device_id);
            observations::pair("cpu", &rec.cpu_addr, &msi.addr);
            observations::pair("imsic", &rec.imsic.as_deref(), &Some(IMSIC_S));
            observations::pair("target", &(rec.hart, rec.guest), &(Some(0), Some(1)));
            observations::sample("parent", &rec.in_parent);
            // A bus address outside both windows.
            observations::sample(
                "outside",
                &(intc
                    .pci_msi_write(&p, PCI0, rid, 0x5000_0000, msi.data)
                    .err()),
            );
            // Bus 1 maps to the M IMSIC, but the write lands in an S file: it is
            // delivered (no IOMMU) and flagged.
            let stray = intc.pci_msi_write(&p, PCI0, 0x100, 0xf000_0000, 5).unwrap();
            observations::pair("controller", &stray.controller, &IMSIC_M);
            observations::sample("stray", &stray.in_parent);
            // A write into DRAM is no MSI: refused and counted lost. The CPU
            // address of the guest file, used as a bus address, is such a write
            // (bus 0x2800_1000 is DRAM 0xa800_1000 here).
            let before = intc.lost_msis().len();
            observations::sample(
                "unmapped",
                &(intc.pci_msi_write(&p, PCI0, rid, msi.addr, 5).err()),
            );
            observations::sample(
                "invalid",
                &(intc.pci_msi_write(&p, PCI0, rid, 0x1000, 5).is_err()),
            );
            observations::pair("lost", &(intc.lost_msis().len()), &(before + 2));
            // Misaligned, unrouted and unmodelled controllers.
            observations::sample(
                "unaligned",
                &(intc.pci_msi_write(&p, PCI0, rid, 0xf000_0002, 5)).err(),
            );
            observations::sample(
                "wrong",
                &(intc.pci_msi_write(&p, PCI0, 0x300, 0xf000_0000, 5).is_err()),
            );
            observations::sample("count", &(intc.pci_msis().len()));
            let a = Platform::from_dtb(ARM).unwrap();
            let host = a
                .tree()
                .nodes()
                .iter()
                .enumerate()
                .map(|(i, _)| a.tree().path(i))
                .find(|path| path.starts_with("/pcie@"))
                .unwrap();
            // The ITS is not modelled here (and the platform is not RISC-V).
            observations::sample(
                "architecture",
                &(RiscvIntc::new(&a, Privilege::Supervisor, &ledger).is_err()),
            );
            let _ = host;
            // On the QEMU riscv64 dump the host's msi-parent is the S IMSIC.
            let q = Platform::from_dtb(IMSIC).unwrap();
            let mut qi = RiscvIntc::new(&q, Privilege::Supervisor, &ledger).unwrap();
            qi.imsic_csr_write(0, Privilege::Supervisor, ISEL_EIDELIVERY, 1)
                .unwrap();
            qi.imsic_csr_write(0, Privilege::Supervisor, ISEL_EIE0, 1 << 9)
                .unwrap();
            let rec = qi
                .pci_msi_write(&q, "/soc/pci@30000000", 0x08, S_FILES, 9)
                .unwrap();
            observations::sample("route", &rec.in_parent);
            observations::sample("pending", &(qi.topei(0, Privilege::Supervisor).unwrap()));
            observations::sample("asserted", &qi.external_level(0, SEIP));
        },
    );
}
