//! Layout randomization: plans, real stack/heap placement and the survival test.
pub mod sample;

use std::convert::Infallible;
use vesper_bench::{
    BenchCase, Invocation, PairedSample, RunConfig,
    layout::{
        HeapShim, LayoutVerdict, OffsetBuffer, env_padding_value, layout_plan, layout_survival,
        run_randomized_layouts, with_stack_padding,
    },
};

#[test]
fn plans_are_deterministic_bounded_and_varied() {
    crate::sample::collect("layout/plans_are_deterministic_bounded_and_varied", || {
        let mut heaps = std::collections::BTreeSet::new();
        let mut stacks = std::collections::BTreeSet::new();
        let mut envs = std::collections::BTreeSet::new();
        for run in 0..64 {
            let plan = layout_plan(7, run);
            crate::sample::pair("repeat plan", &(plan), &(layout_plan(7, run)));
            crate::sample::ordering("heap bound", &(plan.heap_offset_bytes), &(4096));
            crate::sample::sample("heap alignment", &(plan.heap_offset_bytes % 16));
            crate::sample::ordering("stack bound", &(plan.stack_padding_bytes), &(4096));
            crate::sample::sample("stack alignment", &(plan.stack_padding_bytes % 64));
            crate::sample::ordering("environment bound", &(plan.env_padding_bytes), &(4096));
            heaps.insert(plan.heap_offset_bytes);
            stacks.insert(plan.stack_padding_bytes);
            envs.insert(plan.env_padding_bytes);
        }
        crate::sample::ordering("distinct heaps", &(heaps.len()), &(30));
        crate::sample::ordering("distinct stacks", &(stacks.len()), &(20));
        crate::sample::ordering("distinct environments", &(envs.len()), &(50));
        crate::sample::pair("changed seed", &(layout_plan(7, 0)), &(layout_plan(8, 0)));
        crate::sample::sample("padding", &(env_padding_value(5)));
        crate::sample::sample("padding cap", &(env_padding_value(10_000).len()));
    })
}

#[inline(never)]
fn stack_address() -> usize {
    let marker = std::hint::black_box(0u8);
    &marker as *const u8 as usize
}

#[test]
fn stack_padding_moves_the_benchmark_frame_by_at_least_the_padding() {
    crate::sample::collect(
        "layout/stack_padding_moves_the_benchmark_frame_by_at_least_the_padding",
        || {
            let base = with_stack_padding(0, stack_address);
            for bytes in [64u32, 640, 4032] {
                let padded = with_stack_padding(bytes, stack_address);
                // Stacks grow down on every supported target.
                crate::sample::ordering("stack displacement", &(base), &(padded + bytes as usize));
            }
            crate::sample::sample("return value", &(with_stack_padding(128, || 41 + 1)));
        },
    )
}

#[test]
fn offset_buffers_place_data_at_the_planned_page_offset() {
    crate::sample::collect(
        "layout/offset_buffers_place_data_at_the_planned_page_offset",
        || {
            for offset in [0u32, 16, 1008, 4080] {
                let mut buffer = OffsetBuffer::new(100, offset).unwrap();
                crate::sample::pair(
                    "buffer offset",
                    &(buffer.as_slice().as_ptr() as usize % 4096),
                    &(offset as usize),
                );
                crate::sample::sample("buffer length", &(buffer.as_slice().len()));
                buffer.as_mut_slice()[99] = 7;
                crate::sample::sample("stored byte", &(buffer.as_slice()[99]));
            }
            crate::sample::sample("past page", &(OffsetBuffer::new(1, 4096).is_err()));
            let shim = HeapShim::new(512).unwrap();
            crate::sample::sample("shim length", &(shim.len()));
            crate::sample::sample("empty shim", &(HeapShim::new(0).unwrap().is_empty()));
        },
    )
}

fn pairs(ratios: &[(u64, u64)]) -> Vec<PairedSample> {
    ratios
        .iter()
        .map(|&(b, c)| PairedSample::new(b, c, 10).unwrap())
        .collect()
}

#[test]
fn survival_requires_the_interval_to_exclude_no_difference() {
    crate::sample::collect(
        "layout/survival_requires_the_interval_to_exclude_no_difference",
        || {
            let slower = pairs(&[(100, 120); 8]);
            crate::sample::sample("slower", &(layout_survival(&slower).unwrap().verdict));
            let faster = pairs(&[
                (100, 80),
                (100, 85),
                (100, 90),
                (100, 82),
                (100, 88),
                (100, 81),
            ]);
            let result = layout_survival(&faster).unwrap();
            crate::sample::sample("faster", &(result.verdict));
            crate::sample::sample("survives", &(result.verdict.survives()));
            // A layout artifact: big wins in some layouts, losses in others.
            let mixed = pairs(&[
                (100, 70),
                (100, 130),
                (100, 75),
                (100, 125),
                (100, 72),
                (100, 128),
                (100, 101),
                (100, 99),
            ]);
            crate::sample::sample("mixed", &(layout_survival(&mixed).unwrap().verdict));
            crate::sample::sample(
                "few layouts",
                &(layout_survival(&pairs(&[(100, 120); 5])).unwrap().verdict),
            );
            crate::sample::sample("no layouts", &(layout_survival(&[]).is_err()));
            crate::sample::sample(
                "too many layouts",
                &(layout_survival(&pairs(&[(1, 1); 65])).is_err()),
            );
        },
    )
}

struct Spin(u64);
impl BenchCase for Spin {
    type Input = u64;
    type Output = u64;
    type Error = Infallible;
    fn setup(&mut self, _: Invocation) -> Result<u64, Infallible> {
        Ok(1)
    }
    fn run(&mut self, mut n: u64) -> Result<u64, Infallible> {
        for _ in 0..self.0 {
            n = std::hint::black_box(n.wrapping_mul(31).wrapping_add(7));
        }
        Ok(n)
    }
}

#[test]
fn randomized_runs_detect_a_real_algorithmic_difference() {
    crate::sample::collect(
        "layout/randomized_runs_detect_a_real_algorithmic_difference",
        || {
            let config = RunConfig {
                epochs: 6,
                warmup_epochs: 1,
                operations_per_window: 8,
                ..RunConfig::default()
            };
            // The candidate does eight times the work: no layout can hide that. Each
            // window spins long enough (a few hundred microseconds per baseline operation)
            // that a scheduler preemption on a loaded CI host cannot flip a layout's
            // totals, and sixteen layouts give a median interval at ranks 4..=13, so
            // up to three disturbed layouts still leave the verdict intact. With eight
            // tiny layouts the interval was [min, max] and one preempted microsecond
            // window turned the verdict into DoesNotSurvive.
            let report =
                run_randomized_layouts(config, 16, 3, &mut Spin(25_000), &mut Spin(200_000))
                    .unwrap();
            crate::sample::sample("run count", &(report.runs.len()));
            let interval = report.survival.analysis.interval.unwrap();
            crate::sample::sample("interval", &(interval.lower_rank, interval.upper_rank));
            for (i, run) in report.runs.iter().enumerate() {
                crate::sample::pair("plan", &(run.plan), &(layout_plan(3, i as u32)));
                crate::sample::sample("epochs", &(run.report.epochs().len()));
            }
            crate::sample::sample("slower", &(report.survival.verdict));
            crate::sample::sample(
                "empty run",
                &(run_randomized_layouts(config, 0, 3, &mut Spin(1), &mut Spin(1)).is_err()),
            );
            crate::sample::sample(
                "run limit",
                &(run_randomized_layouts(config, 65, 3, &mut Spin(1), &mut Spin(1)).is_err()),
            );
        },
    )
}

#[test]
fn offset_buffer_env_padding_and_verdict_helpers_cover_boundaries() {
    crate::sample::collect(
        "layout/offset_buffer_env_padding_and_verdict_helpers_cover_boundaries",
        || {
            for offset in [0u32, 1, 4095] {
                let buffer = OffsetBuffer::new(16, offset).unwrap();
                crate::sample::pair(
                    "page offset",
                    &(buffer.as_slice().as_ptr() as usize % 4096),
                    &(offset as usize),
                );
            }
            crate::sample::sample("past page", &(OffsetBuffer::new(1, 4096).is_err()));
            crate::sample::sample("maximum offset", &(OffsetBuffer::new(1, u32::MAX).is_err()));
            crate::sample::sample(
                "capacity overflow",
                &(OffsetBuffer::new(usize::MAX, 0).err()),
            );
            crate::sample::sample("empty", &(env_padding_value(0)));
            crate::sample::sample("one", &(env_padding_value(1)));
            crate::sample::sample("last", &(env_padding_value(4095).len()));
            crate::sample::sample("page cap", &(env_padding_value(4096).len()));
            crate::sample::sample("maximum cap", &(env_padding_value(u32::MAX).len()));
            crate::sample::pair(
                "padding bytes",
                &(env_padding_value(4095)),
                &("x".repeat(4095)),
            );
            crate::sample::sample("slow", &(LayoutVerdict::CandidateSlower.survives()));
            crate::sample::sample("fast", &(LayoutVerdict::CandidateFaster.survives()));
            crate::sample::sample(
                "does not survive",
                &(LayoutVerdict::DoesNotSurvive.survives()),
            );
            crate::sample::sample(
                "insufficient",
                &(LayoutVerdict::InsufficientLayouts.survives()),
            );
        },
    )
}
