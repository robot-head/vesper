//! Zero-allocation evidence through the counting global allocator.
const BINARY: &str = "VESPER_BENCH_TEST";
const SUITE: &str = "bench-host";
#[path = "../../../../tests/integration/host/trace.rs"]
pub mod trace;
use trace::Trace;

use vesper_bench::{BenchCase, Invocation, RunConfig, run_abba_observed};
use vesper_bench_pmu::{
    AllocationCounts, AllocationObserver, CountingAllocator, counting_allocator_installed,
};

#[global_allocator]
static ALLOCATOR: CountingAllocator = CountingAllocator;

const BUFFER_BYTES: usize = 32;
const BOX_BYTES: usize = 48;
const THREAD_BYTES: usize = 4096;

struct Arith;
impl BenchCase for Arith {
    type Input = u64;
    type Output = u64;
    type Error = String;
    fn setup(&mut self, i: Invocation) -> Result<u64, String> {
        Ok(i.epoch as u64)
    }
    fn run(&mut self, x: u64) -> Result<u64, String> {
        Ok(std::hint::black_box(x).wrapping_mul(31).rotate_left(7))
    }
}
struct Allocating;
impl BenchCase for Allocating {
    type Input = ();
    type Output = usize;
    type Error = String;
    fn setup(&mut self, _: Invocation) -> Result<(), String> {
        Ok(())
    }
    fn run(&mut self, _: ()) -> Result<usize, String> {
        Ok(std::hint::black_box(vec![1u8; BUFFER_BYTES]).len())
    }
}

#[test]
fn counting_allocator_distinguishes_zero_alloc_from_allocating_windows() {
    let installed = counting_allocator_installed();
    let before = AllocationCounts::thread_now();
    let process = AllocationCounts::now();
    let boxed = std::hint::black_box(Box::new([0u8; BOX_BYTES]));
    let after = AllocationCounts::thread_now().since(before).unwrap();
    drop(boxed);
    let all = AllocationCounts::now().since(process).unwrap();
    // Another thread's allocations are not attributed to this one.
    let before = AllocationCounts::thread_now();
    std::thread::spawn(|| std::hint::black_box(vec![0u8; THREAD_BYTES]).len())
        .join()
        .unwrap();
    let spawned = AllocationCounts::thread_now().since(before).unwrap();
    let mut t = Trace::default();
    t.words(&[
        installed.into(),
        after.allocations,
        after.bytes,
        all.allocations,
        spawned.bytes,
    ]);

    let config = RunConfig {
        epochs: 3,
        warmup_epochs: 1,
        operations_per_window: 16,
        ..RunConfig::default()
    };
    let mut observer = AllocationObserver::open().unwrap();
    let run = run_abba_observed(config, &mut Arith, &mut Arith, &mut observer).unwrap();
    let (_, arithmetic) = run.into_parts();

    let mut observer = AllocationObserver::open().unwrap();
    let run = run_abba_observed(config, &mut Arith, &mut Allocating, &mut observer).unwrap();
    let (_, mixed) = run.into_parts();
    for windows in [arithmetic, mixed] {
        t.words(&[windows.len() as u64]);
        for w in windows {
            let counts = w.observation.counts;
            t.words(&[
                w.invocation.warmup.into(),
                (w.invocation.arm == vesper_bench::Arm::Candidate).into(),
                counts.allocations,
                counts.reallocations,
                counts.bytes,
                counts.is_zero_allocation().into(),
            ]);
        }
    }
    t.verdict("alloc");
}
