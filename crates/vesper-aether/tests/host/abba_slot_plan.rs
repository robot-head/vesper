//! ABBA benchmark of the Vesper slot-plan verifier against the Rust one:
//! verify a 32-slot plan, then the cross-VM check over four plans. Ignored
//! by default; run it with
//!
//! ```text
//! cargo test --release -p vesper-aether --features vesper-port \
//!     --test abba_slot_plan -- --ignored --nocapture
//! ```
#![cfg(feature = "vesper-port")]

use std::hint::black_box;

use vesper_aether::slot_plan::{
    KVM_MEM_READONLY, KvmHostLimits, KvmSlotPlan, PlannedRegion, VerifiedKvmSlotPlan,
    verify_cross_vm, verify_cross_vm_reference,
};
use vesper_bench::{BenchCase, Invocation, run_abba};

mod benchmark;
mod observe;

const SLOTS: u32 = 32;
const VMS: u64 = 4;

fn plan(vm: u64) -> KvmSlotPlan {
    // Slots in a shuffled order so the sorts do real work; slot 0 of every
    // VM shares one read-only page, the rest are private.
    let regions = (0..SLOTS)
        .map(|i| {
            let s = (i * 13) % SLOTS;
            let shared = s == 0;
            PlannedRegion {
                slot: s,
                flags: if shared { KVM_MEM_READONLY } else { 0 },
                guest_phys_addr: u64::from(s) * 0x20_0000,
                memory_size: 0x1000 * (1 + u64::from(s % 3)),
                userspace_addr: if shared {
                    0x1000_0000
                } else {
                    0x2000_0000 + (vm * 64 + u64::from(s)) * 0x10_0000
                },
            }
        })
        .collect();
    KvmSlotPlan::from_regions(vm, regions).unwrap()
}

fn plans() -> Vec<KvmSlotPlan> {
    (0..VMS).map(plan).collect()
}

fn workload(
    plans: &[KvmSlotPlan],
    verify: fn(KvmSlotPlan) -> VerifiedKvmSlotPlan,
    cross: fn(&[&VerifiedKvmSlotPlan]) -> bool,
) -> u64 {
    let verified: Vec<VerifiedKvmSlotPlan> = plans.iter().cloned().map(verify).collect();
    let refs: Vec<&VerifiedKvmSlotPlan> = verified.iter().collect();
    black_box(verified.len() as u64 + u64::from(cross(&refs)))
}

fn rust_workload(plans: &[KvmSlotPlan]) -> u64 {
    workload(
        plans,
        |p| p.verify_reference(&KvmHostLimits::default()).unwrap(),
        |r| verify_cross_vm_reference(r).is_ok(),
    )
}

fn vesper_workload(plans: &[KvmSlotPlan]) -> u64 {
    workload(
        plans,
        |p| p.verify(&KvmHostLimits::default()).unwrap(),
        |r| verify_cross_vm(r).is_ok(),
    )
}

struct Arm(fn(&[KvmSlotPlan]) -> u64, Vec<KvmSlotPlan>);

impl BenchCase for Arm {
    type Input = ();
    type Output = u64;
    type Error = ();
    fn setup(&mut self, _: Invocation) -> Result<(), ()> {
        Ok(())
    }
    fn run(&mut self, (): ()) -> Result<u64, ()> {
        let mut sum = 0;
        for _ in 0..64 {
            sum += (self.0)(&self.1);
        }
        Ok(sum)
    }
}

#[test]
fn both_builds_accept_the_workload() {
    let p = plans();
    let mut t = observe::start();
    t.words(&[rust_workload(&p), vesper_workload(&p)]);
    t.verdict("both_builds_accept_the_workload");
}

#[test]
#[ignore = "benchmark; run in release with --ignored --nocapture"]
fn abba_slot_plan() {
    let run = benchmark::RUN;
    let report = run_abba(
        run,
        &mut Arm(rust_workload, plans()),
        &mut Arm(vesper_workload, plans()),
    )
    .expect("ABBA run");
    benchmark::record("abba_slot_plan", &report);
}
