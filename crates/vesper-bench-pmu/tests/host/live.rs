//! Conditional live exercise, separate from ABI fixtures. An unavailable result
//! is explicitly logged and is NOT positive hardware-counter coverage.
const BINARY: &str = "VESPER_BENCH_TEST";
const SUITE: &str = "bench-host";
#[path = "../../../../tests/integration/host/trace.rs"]
mod trace;
use std::convert::Infallible;
use trace::Trace;

const PERF: &str = "PMU";
const USER: &str = "RDPMC";
const APPLE: &str = "KPC";
const EVENTS: &str = "EVENTS";

const OBSERVATIONS: &[u8] = b"observations";
const NO_PROVIDER: &[u8] = b"open";
const NO_SAMPLE: &[u8] = b"sample";
use vesper_bench::{BenchCase, Invocation, RunConfig, run_abba_observed};
use vesper_bench_pmu::PerfGroup;
struct Work;
impl BenchCase for Work {
    type Input = u64;
    type Output = u64;
    type Error = Infallible;
    fn setup(&mut self, _: Invocation) -> Result<u64, Infallible> {
        Ok(1)
    }
    fn run(&mut self, mut n: u64) -> Result<u64, Infallible> {
        for _ in 0..4096 {
            n = std::hint::black_box(n.wrapping_mul(13).wrapping_add(11));
        }
        Ok(n)
    }
}

fn unavailable(error: &vesper_bench_pmu::Unavailable) -> Trace {
    let mut t = Trace::default();
    t.bytes(NO_PROVIDER);
    t.bytes(format!("{:?}", error.reason).as_bytes());
    t
}

fn platform(t: &mut Trace) {
    t.bytes(std::env::consts::OS.as_bytes());
    t.bytes(std::env::consts::ARCH.as_bytes());
}

#[test]
fn live_provider_result_is_either_actual_counters_or_explicit_unavailable() {
    match PerfGroup::open() {
        Ok(group) => exercise(PERF, group),
        Err(error) => {
            eprintln!("LIVE_PMU_UNAVAILABLE: {error}");
            unavailable(&error).verdict(PERF);
        }
    }
}

#[cfg(not(all(
    target_os = "linux",
    target_pointer_width = "64",
    target_endian = "little",
    any(target_arch = "x86_64", target_arch = "aarch64")
)))]
#[test]
fn unsupported_target_reports_structured_unavailable() {
    const PLATFORM: &str = "unsupported";
    match PerfGroup::open() {
        Err(error) => unavailable(&error).verdict(PLATFORM),
        Ok(group) => exercise(PLATFORM, group),
    }
}

fn exercise<O>(name: &str, mut counters: O)
where
    O: vesper_bench::WindowObserver<
            Observation = vesper_bench_pmu::CounterDelta,
            Error = vesper_bench_pmu::Unavailable,
        >,
{
    let config = RunConfig {
        epochs: 1,
        warmup_epochs: 0,
        operations_per_window: 8,
        ..RunConfig::default()
    };
    let mut t = Trace::default();
    match run_abba_observed(config, &mut Work, &mut Work, &mut counters) {
        Ok(run) => {
            t.bytes(OBSERVATIONS);
            t.words(&[run.observations().len() as u64]);
            for w in run.observations() {
                t.words(&[
                    w.observation.cycles(),
                    w.observation.instructions(),
                    w.observation.enabled_nanos(),
                    w.observation.running_nanos(),
                ]);
            }
            t.verdict(name);
            eprintln!("LIVE_{name}_ACTUAL_COUNTERS: four real windows");
        }
        Err(error) => {
            eprintln!("LIVE_{name}_UNAVAILABLE_DURING_OBSERVATION: {error}");
            t.bytes(NO_SAMPLE);
            t.bytes(error.to_string().as_bytes());
            t.verdict(name);
        }
    }
}

#[test]
fn rdpmc_is_actual_counters_or_explicit_unavailable_with_a_host_reason() {
    use vesper_bench_pmu::{RdpmcCounters, host_pmu_status};
    let status = host_pmu_status();
    match RdpmcCounters::open() {
        Ok(counters) => exercise(USER, counters),
        Err(error) => {
            eprintln!("LIVE_RDPMC_UNAVAILABLE: {error}; host {status:?}");
            let mut t = unavailable(&error);
            platform(&mut t);
            t.words(&[
                usize::BITS.into(),
                cfg!(target_endian = "little").into(),
                (status.cpu_pmu_device == Some(false)).into(),
            ]);
            t.verdict(USER);
        }
    }
}

#[test]
fn kpc_is_actual_counters_or_explicit_unavailable() {
    use vesper_bench_pmu::KpcCounters;
    match KpcCounters::open() {
        Ok(counters) => exercise(APPLE, counters),
        Err(error) => {
            eprintln!("LIVE_KPC_UNAVAILABLE: {error}");
            let mut t = unavailable(&error);
            platform(&mut t);
            t.verdict(APPLE);
        }
    }
}

#[test]
fn extended_events_are_real_counts_or_reported_per_event() {
    use vesper_bench_pmu::{HardwareEvent, PerfEventSet};
    let mut set = match PerfEventSet::open(&HardwareEvent::ALL) {
        Ok(set) => set,
        Err(error) => {
            eprintln!("LIVE_EVENTS_UNAVAILABLE: {error}");
            unavailable(&error).verdict(EVENTS);
            return;
        }
    };
    for (event, why) in set.unavailable() {
        eprintln!("LIVE_EVENT_UNAVAILABLE: {} {why}", event.name());
    }
    let config = RunConfig {
        epochs: 1,
        warmup_epochs: 0,
        operations_per_window: 8,
        ..RunConfig::default()
    };
    let run = run_abba_observed(config, &mut Work, &mut Work, &mut set).unwrap();
    let mut t = Trace::default();
    t.bytes(OBSERVATIONS);
    t.words(&[
        run.observations().len() as u64,
        HardwareEvent::ALL.len() as u64,
    ]);
    for w in run.observations() {
        // One entry per distinct requested event, each a count or a reason.
        t.words(&[w.observation.values.len() as u64]);
        for (event, value) in &w.observation.values {
            match value {
                Ok(n) => eprintln!("LIVE_EVENT_COUNT: {} {n}", event.name()),
                Err(e) => eprintln!("LIVE_EVENT_WINDOW_UNAVAILABLE: {} {e}", event.name()),
            }
        }
    }
    t.verdict(EVENTS);
}
