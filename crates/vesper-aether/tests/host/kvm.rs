//! Gated KVM execution (§37.5). The cloud host and CI runners have no
//! `/dev/kvm`, so this records `Unavailable` there; the guest run is asserted
//! only where KVM actually opened. `VESPER_REQUIRE_KVM=1` makes absence fail.
mod observe;
use vesper_aether::host::*;
#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
use vesper_aether::slot_plan::KVM_MEM_READONLY;

const REQUIRED: &str = "VESPER_REQUIRE_KVM";
const VALUE: u8 = 42;

fn refusal(t: &mut observe::Trace, reason: &Unavailable, actual: KvmError) {
    t.words(&[
        0,
        std::env::var_os(REQUIRED).is_some() as u64,
        cfg!(target_os = "linux") as u64,
        cfg!(target_arch = "x86_64") as u64,
        std::path::Path::new("/dev/kvm").exists() as u64,
    ]);
    t.bytes(format!("{:?}", KvmError::Unavailable(reason.clone())).as_bytes());
    t.bytes(format!("{actual:?}").as_bytes());
}

#[test]
fn kvm_guest_writes_port_or_reports_unavailable() {
    let mut t = observe::start();
    match probe_kvm() {
        Err(reason) => {
            refusal(&mut t, &reason, run_port_write_guest(VALUE).unwrap_err());
            eprintln!("KVM UNAVAILABLE, no guest was run: {reason:?}");
        }
        Ok(limits) => {
            eprintln!("KVM available: {limits:?}");
            let run = run_port_write_guest(VALUE).expect("guest run");
            t.words(&[
                1,
                run.port as u64,
                run.value as u64,
                run.plan.regions().len() as u64,
                run.plan.regions()[1].flags as u64,
            ]);
            eprintln!("KVM guest ran: {run:?}");
        }
    }
    t.verdict("kvm_guest_writes_port_or_reports_unavailable");
}

#[test]
fn kvm_pvh_boot_or_reports_unavailable() {
    let mut t = observe::start();
    match probe_kvm() {
        Err(reason) => {
            refusal(&mut t, &reason, run_pvh_guest().unwrap_err());
            eprintln!("KVM UNAVAILABLE, no PVH guest was booted: {reason:?}");
        }
        Ok(_) => {
            let run = run_pvh_guest().expect("PVH guest run");
            // hvm_start_info.magic (0x336ec578) low byte, then version 1.
            t.words(&[1]);
            t.bytes(&run.port_bytes);
            eprintln!("KVM PVH guest ran: {run:?}");
        }
    }
    t.verdict("kvm_pvh_boot_or_reports_unavailable");
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[path = "../common/mod.rs"]
mod common;

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
mod runner {
    use super::*;
    use std::process::{Command, Output};
    use vesper_aether::slot_plan::{KvmHostLimits, KvmSlotPlan, PlanError, PlannedRegion};

    const LIVE: &str = "--host";
    const REPLAY: &str = "--replay-host";
    const PROBE: &str = "probe";
    const PORT: &str = "port";
    const PVH: &str = "pvh";
    const BLOCK: &str = "block";
    const PORT_SLOTS: u32 = 2;
    const PORT_NO: u16 = 0x10;
    const PVH_BYTES: &[u8] = &[0x78, 1];
    const NO_LIMITS: KvmHostLimits = KvmHostLimits {
        max_slots: 0,
        readonly_mem: false,
        guest_phys_bits: 0,
    };

    fn block_bytes() -> Vec<u8> {
        use vesper_aether::devices::block::{BlockDevice, SECTOR_BYTES};
        let disk = BlockDevice::new(vec![0x5a; 2 * SECTOR_BYTES as usize], false, "pvh").unwrap();
        common::block_guest(disk).0
    }

    fn runner() -> Command {
        Command::new(std::env::var_os("VESPER_AETHER_KVM").expect("missing Vesper KVM runner"))
    }

    fn invoke(mode: &str, args: &[&str]) -> Output {
        runner().arg(mode).args(args).output().unwrap()
    }

    struct Expected<'a> {
        limits: KvmHostLimits,
        regions: &'a [PlannedRegion],
        bytes: &'a [u8],
        errno: i32,
    }

    impl Expected<'_> {
        fn probe(limits: KvmHostLimits) -> Self {
            Self {
                limits,
                regions: &[],
                bytes: &[],
                errno: 0,
            }
        }

        fn record(&self, t: &mut observe::Trace, mode: &str, args: &[&str]) {
            let result = invoke(mode, args);
            t.words(&[result.status.code().unwrap() as u64]);
            t.bytes(&result.stdout);
            let replay = mode == REPLAY;
            let query = match args[0] {
                PROBE => 0,
                PORT => 1,
                PVH => 2,
                BLOCK => 3,
                other => panic!("unexpected query {other}"),
            };
            // Build the independent expected frame in two pieces. The Vesper
            // reader verifies the intervening exit count against the query.
            let mut expected = b"AKV1".to_vec();
            expected.extend([
                query,
                u8::from(replay),
                u8::from(self.limits.readonly_mem),
                self.limits.guest_phys_bits,
            ]);
            expected.extend(self.limits.max_slots.to_le_bytes());
            expected.extend(self.errno.to_le_bytes());
            t.bytes(&expected);
            expected.clear();
            let port = if self.bytes.is_empty() { 0 } else { PORT_NO };
            expected.extend(port.to_le_bytes());
            expected.extend([self.bytes.len() as u8, self.regions.len() as u8]);
            if !self.regions.is_empty() {
                KvmSlotPlan::from_regions(u64::from(query), self.regions.to_vec())
                    .unwrap()
                    .verify_reference(&self.limits)
                    .unwrap();
            }
            for slot in self.regions {
                expected.extend(slot.slot.to_le_bytes());
                expected.extend(slot.flags.to_le_bytes());
                expected.extend(slot.guest_phys_addr.to_le_bytes());
                expected.extend(slot.memory_size.to_le_bytes());
            }
            expected.extend(self.bytes);
            t.bytes(&expected);
        }
    }

    #[test]
    #[ignore = "requires VESPER_AETHER_KVM pointing to the Vesper runner"]
    fn structured_host_replays_port_domain_and_pvh() {
        let mut t = observe::start();
        let limits = KvmHostLimits::default();
        Expected::probe(limits).record(&mut t, REPLAY, &[PROBE]);
        let ram = PlannedRegion {
            slot: 0,
            flags: 0,
            guest_phys_addr: 0,
            memory_size: 2 << 20,
            userspace_addr: 0x10_0000,
        };
        Expected {
            limits: KvmHostLimits {
                readonly_mem: false,
                ..limits
            },
            regions: &[ram],
            bytes: PVH_BYTES,
            errno: 0,
        }
        .record(&mut t, REPLAY, &[PVH]);
        Expected {
            limits,
            regions: &[ram],
            bytes: &block_bytes(),
            errno: 0,
        }
        .record(&mut t, REPLAY, &[BLOCK]);
        let code = PlannedRegion {
            guest_phys_addr: 0x1000,
            memory_size: vesper_aether::PAGE_SIZE_4K,
            ..ram
        };
        let data = PlannedRegion {
            slot: 1,
            flags: KVM_MEM_READONLY,
            guest_phys_addr: 0x2000,
            userspace_addr: code.userspace_addr + code.memory_size,
            ..code
        };
        for value in u8::MIN..=u8::MAX {
            Expected {
                limits,
                regions: &[code, data],
                bytes: &[value],
                errno: 0,
            }
            .record(&mut t, REPLAY, &[PORT, &value.to_string()]);
        }
        for bad in [
            &[][..],
            &[PORT],
            &[PORT, ""],
            &[PORT, "256"],
            &[PORT, "-1"],
            &[PORT, "1x"],
            &[PORT, "0", "extra"],
            &[PVH, "1"],
            &[BLOCK, "1"],
            &[PROBE, "x"],
            &["unknown"],
        ] {
            let result = invoke(REPLAY, bad);
            t.words(&[result.status.code().unwrap() as u64]);
            t.bytes(&result.stdout);
        }
        t.verdict("structured_host_replays_port_domain_and_pvh");
    }

    #[test]
    #[ignore = "requires VESPER_AETHER_KVM pointing to the Vesper runner"]
    fn structured_host_matches_linux() {
        let mut t = observe::start();
        const LIVE_CASE: &str = "structured_host_matches_linux";
        let value = VALUE.to_string();
        let port_args = [PORT, &value];
        // The full ioctl replay, including the AF_UNIX frame exchanges,
        // must complete even on a host that refuses the live guests.
        let probe = probe_kvm();
        let smoke = runner().output().unwrap();
        t.bytes(&smoke.stdout);
        t.words(&[smoke.status.code().unwrap() as u64]);
        let both_guests = probe
            .as_ref()
            .is_ok_and(|limits| limits.readonly_mem && limits.max_slots >= PORT_SLOTS);
        let limits = match probe {
            Ok(limits) => limits,
            Err(reason) => {
                t.words(&[
                    0,
                    std::env::var_os(REQUIRED).is_some() as u64,
                    std::env::var_os("VESPER_AETHER_REQUIRE_KVM").is_some() as u64,
                ]);
                let errno = match reason {
                    Unavailable::DeviceAbsent { .. } => libc::ENOENT,
                    Unavailable::KernelRefused { errno, .. } => errno,
                    Unavailable::MissingFeature(_) => 0,
                    _ => panic!("unexpected Linux KVM probe error {reason:?}"),
                };
                let expected = Expected {
                    errno,
                    ..Expected::probe(NO_LIMITS)
                };
                for args in [&[PROBE][..], &port_args, &[PVH], &[BLOCK]] {
                    expected.record(&mut t, LIVE, args);
                }
                eprintln!("matched probe and guest refusal {reason:?}, live execution skipped");
                t.verdict(LIVE_CASE);
                return;
            }
        };
        t.words(&[1, limits.readonly_mem as u64, limits.max_slots as u64]);
        Expected::probe(limits).record(&mut t, LIVE, &[PROBE]);
        if both_guests {
            let guest = run_port_write_guest(VALUE).unwrap();
            t.words(&[guest.port as u64]);
            Expected {
                limits,
                regions: guest.plan.regions(),
                bytes: &[guest.value],
                errno: 0,
            }
            .record(&mut t, LIVE, &port_args);
        } else {
            let expected = if limits.readonly_mem {
                KvmError::Plan(PlanError::TooManyRegions {
                    count: PORT_SLOTS as usize,
                    max: limits.max_slots as usize,
                })
            } else {
                KvmError::Unavailable(Unavailable::MissingFeature("KVM_CAP_READONLY_MEM"))
            };
            let actual = run_port_write_guest(VALUE).unwrap_err();
            t.bytes(format!("{actual:?}").as_bytes());
            t.bytes(format!("{expected:?}").as_bytes());
            Expected::probe(limits).record(&mut t, LIVE, &port_args);
        }
        let guest = run_pvh_guest().unwrap();
        Expected {
            limits,
            regions: guest.plan.regions(),
            bytes: &guest.port_bytes,
            errno: 0,
        }
        .record(&mut t, LIVE, &[PVH]);
        Expected {
            limits,
            regions: guest.plan.regions(),
            bytes: &block_bytes(),
            errno: 0,
        }
        .record(&mut t, LIVE, &[BLOCK]);
        t.verdict(LIVE_CASE);
    }
}
