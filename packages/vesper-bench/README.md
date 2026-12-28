# Vesper Metronome

`vesper bench` compiles two checked kernels into separate native libraries.
It warms them up and measures A, B, B, A on the same thread. A is the
baseline. B is the candidate. With no baseline argument, A is a separately
compiled copy of the candidate. The runner reports one pair of totals per
epoch. Each arm's operation count is twice `--iterations`.

## Run the Chapter 24 examples

Run these commands from the repository root with `vesper` and
`vesper-bench` installed together.

```text
vesper bench packages/vesper-bench/examples/ndjson.ves --input packages/vesper-bench/examples/telemetry.ndjson --samples 16 --iterations 8 --asm --causal --json
vesper bench packages/vesper-bench/examples/wal.ves --samples 8 --iterations 64 --causal --json
```

The [NDJSON kernel](examples/ndjson.ves) finds line endings with a
masked vector load. Each line must be `{"value":N}`, where N is an
unsigned integer with one to nine decimal digits and no leading zeros.
It accepts LF and CRLF. The [sample](examples/telemetry.ndjson) has
17 rows and ends in a partial vector. The kernel writes each value into
region-backed tiles and marks `parsed` after completing the input.
It checks zero heap allocation, vectorization and 16 entry offsets.

The [WAL kernel](examples/wal.ves) stages one linear transaction per
call. Its commit consumes the transaction and its page handle and
computes CRC-32C over a six-byte header. The payload length is 512
bytes. This example models framing without writing to disk.

Both examples run without PMU access. To try the hardware limits from
the chapter, add `max_instructions_per_byte = 2.2` to the NDJSON
annotation or `max_l1d_misses_per_op = 4` to the WAL annotation.
Choose thresholds for the actual input and target CPU before using
them in CI.

The examples are standalone kernels outside the package's `src` tree.
Use `vesper lint packages/vesper-bench/examples/ndjson.ves --isolated --json`
to check one with its benchmark prelude.

## Write a kernel

```vesper
@bench(zero_alloc = true, expect_vectorized = true, stabilizer_pages = 16)
fn count_zero[P: IsaProfile](in sample: AlignedSlice[u8, 64]) -> u64
    eff [BenchHarness, Isa[P]] {
    let bytes = black_box(sample.as_bytes());
    let mut count: u64 = 0;
    let mut at: u64 = 0;
    while at < bytes.len() {
        let mask: VMask[P, u8] = P::active_mask[u8](at, bytes.len());
        let chunk = VVec::load_masked(in bytes, at, mask, 0);
        let hits = chunk.simd_eq(VVec::splat[P, u8](0)).and(mask);
        count = count +% hits.count_ones();
        at = at +% P::lanes[u8](mask);
    }
    black_box(count)
}
```

Save the kernel in `count.ves` and supply a nonempty sample of up to
128 KiB. The runner records its size and BLAKE3 digest and builds the same
aligned bytes into both arms. The final mask excludes the inactive lanes.

```text
vesper bench count.ves --input sample.bin --samples 16 --asm --json
vesper bench count.ves --input sample.bin --compare git:HEAD --samples 16 --signed-rank
```

`--entry NAME` selects an entry when there are several annotations. With
one annotation it is selected automatically. Without annotations the default
is `main`. `--baseline FILE` reads another local source. `--compare git:REV`
uses the committed version of the candidate path and caches its archive in
the Loom CAS. The candidate's contract governs the run.

### Scratch storage and fallible input

A byte kernel can open one lexical region of up to 256 KiB. A
`TiledSeq` in that region stores flat copy rows with scalar fields.
The runner reuses private storage across calls. The compiler checks
the region loan, the helper and both branches of a fallible call.

```vesper
@bench(zero_alloc = true, expect_vectorized = true,
       max_instructions_per_byte = 2.2, stabilizer_pages = 16)
fn ingest[P: IsaProfile](in sample: AlignedSlice[u8, 64]) -> u32
    eff [BenchHarness, Isa[P], Fail[JsonError]] {
    Region::scoped(256.kib(), |cap scratch| {
        let mut tiles = TiledSeq::with_region[TelemetryPoint](in scratch, 1024);
        let input = black_box(sample.as_bytes());
        let count = ingest_ndjson_to_tiles[P, scratch](in scratch, in input, inout tiles)?;
        black_box(count)
    })
}
```

Define the row, error and helper in the same file. The
[live example](../../tests/cli/bench-live/src/metronome.ves) counts
newline delimiters with a masked load. Its helper takes
`in input: Slice[u8]` and `inout tiles: TiledSeq[TelemetryPoint, r]`,
declares `eff [Isa[P], r: Region]` and returns `Result[u32, JsonError]`.
The first `in scratch` lends the lexical region to that effect.
The equivalent call is
`ingest_ndjson_to_tiles[P, scratch: Region](in input, inout tiles)`.
The runner probes the selected function on the actual sample before
timing. A propagated error rejects the sample. Use a concrete scalar
or a copy enum with scalar fields for the error.

## Evidence and gates

A gate must pass on **both candidate windows of every measured epoch**.
The report excludes warmup. A failed gate or a requirement with missing
evidence yields a nonzero exit. The JSON `contract` object records the limits,
each gate decision, the sample counts and the largest observed window totals.

| Attribute | Evidence |
| --- | --- |
| `zero_alloc = true` | The compiler checks the reachable operations for heap growth. The kernel's allocation counters must also show zero bytes in the timed windows. |
| `expect_vectorized = true` | Optimized CLIF for the measured call graph must contain a vector mask operation. |
| `max_cycles = 100` | At most 100 measured CPU cycles per operation. |
| `max_instructions_per_byte = 2.2` | Retired instructions divided by bytes processed in the window. The decimal comparison uses exact integer products. |
| `max_l1d_misses_per_op = 4` | At most four L1 data-read misses per operation. |
| `stabilizer_pages = 16` | At least 16 distinct, verified entry offsets modulo 4096, each on a 64-byte boundary. |

For a fixed-size kernel with no sample parameter, use `--input-bytes N`
to declare the denominator per operation. With `--input FILE`, an explicit
count must match the file. Counter limits request the PMU automatically.
Linux uses a perf group by default. `--pmu-provider rdpmc` requests the
mapped user counter path on x86-64 or AArch64. `--pmu-provider kpc`
selects Apple Silicon's kperf fixed counters. Permission failures,
multiplexing or unavailable hardware can leave a gate inconclusive.
Elapsed time cannot substitute for missing counts.

`--asm` reports the optimized Cranelift IR from the measured library build.
The compiler resolves value aliases and counts each instruction with a
vector operand or result once. It also counts operations that use lane
masks for selection or reduction (`bitselect`, `vhigh_bits`, `vany_true`,
`vall_true`). The annotation requires at least one such mask operation.
The standalone `--expect-vectorized` flag also accepts unmasked SIMD.
Both checks follow direct calls from the timed entry. SIMD confined to
setup or teardown cannot satisfy either check. The BLAKE3 digest and
optional machine listing cover the whole object.

`black_box(value)` and `Metronome::black_box(sink value)` consume the
argument once and return the same value. The explicit form
`black_box[WriteTxn](sink tx)` checks the type argument. A returned
linear value still needs a consumer. The SSA barrier keeps the
computation live without a forced memory round trip. Register pressure
can still cause ordinary spills. The Loom package
`@vesper-bench/metronome` also exports `black_box`. A renamed import
uses a generic function wrapper around the same intrinsic.

`--deterministic` counts evaluator steps and replays a SimPulse schedule.
The result models work on the chosen input. It cannot certify a cycle
limit, a hardware event rate, native allocation or a layout requirement.

## Linear batches

```vesper
linear struct WriteTxn { id: u64, bytes: u64 }

fn stage(in arena: RegionCap, idx: usize) -> WriteTxn {
    WriteTxn { id: wrapping_u64(idx) +% arena.capacity, bytes: 512 }
}

fn commit(sink txn: WriteTxn) -> u64 {
    let WriteTxn { id, bytes } = txn;
    id *% 131 +% bytes
}

@bench(zero_alloc = true)
fn batch() -> PmuSampleWire eff [BenchHarness] {
    BenchHarness::iter_linear_batched(
        |in arena, idx| stage(in arena, idx),
        |sink tx: WriteTxn| { black_box(commit(sink tx)) },
    )
}
```

The standalone runner checks the original closures and each specialized
entry. Tickets are fixed-size linear structs with up to 64 scalar words.
They can contain other plain structs, including linear page handles.
The compiler checks the slot size against the native sequence layout.
Each loaded arm owns a private virtual memory reservation for one full
batch. Setup fills it in reverse index order. Each timed call pops one
ticket, so the consumer sees increasing indices. `RegionCap.capacity` and
`used` count slots. A third `|sink pending: WriteTxn| ...` closure can
dispose of any unconsumed suffix. By default the harness destructures
residual tickets recursively down to their scalar fields. A fallible
consumer can handle `Fail` locally and return a `Result`. The static
check covers both the return and error clauses. Setup and teardown run outside
the timing and counter edges, including on an early stop. Dispatch and
result storage are included.

Runs with counters, entry offsets or arena measurements record each
window in `pmu_events.pmu_sample_wire.samples`, including flagged warmups.
Each `wire_hex` encodes 64 little-endian bytes. The four windows of a
layout epoch share the same verified `icache_rand_offset_bytes` value.
Bit *i* of `available_mask` says whether field *i* was observed, in declaration
order. A missing reading encodes zero with its bit clear. For linear inputs,
`arena_bump_bytes` counts the payload staged before the opening edge.
For region-backed tiles it counts the scratch space reserved during the
window, including region metadata, alignment and column growth. An empty
lexical scope requires no backing.
`allocation.bytes` counts heap traffic inside the selected measured windows.

For a custom host, [`@vesper-bench/metronome`](metronome/src/lib.ves)
provides `BenchCtx::iter_linear`, `BatchHost` and the linear `BenchHarness`
effect. The host implements setup, observation edges, consumption and
teardown. A stopped consumer owns the ticket it receives. To reuse storage,
call `reserve_tickets` before warmup, lend the resulting `TicketArena` to
`BenchCtx::iter_linear_in` for each window, then consume it with
`close_tickets`. A request beyond the reservation fails before setup.

The [package tests](metronome/src/lib.ves) also show an explicit
`handle BenchHarness[Ticket, u64]` clause for the Vesper evaluator.
Native code generation restricts indirect callbacks while a linear
continuation is live. Use `BenchCtx` and `BatchHost` for a native custom
host. For an annotated benchmark, `vesper bench` compiles setup, the
timed body and teardown as separate entries and drives them directly.

## Layout and causal experiments

For native comparisons the loader verifies the linked entry addresses
before measurement. A seeded SplitMix64 shuffle selects a shared offset
for all four windows of an epoch. Linux and Windows pin the thread to an
allowed CPU and restore the previous affinity after measurement. The
report records the CPU where hard affinity is available. On macOS the
runner checks the identity of the measuring thread at both ends of the
run and reports a null CPU. A thread can migrate between cores.
`--randomize-layout N` launches 6 to 32 children with additional heap,
stack and environment variation. `--layout-seed` controls repeatability.
Each child records its offsets, configuration and gate evidence. A failed
or inconclusive child stops the comparison and its report is preserved.
The parent checks the source, revision, archive and input identities. It
counts every candidate window and reports the worst value per gate.
`--expect-zero-alloc`, `--expect-vectorized` and `--pmu-events` apply to
every child. The JSON report keeps each child's allocation and event
observations under `layout.runs`. With `--asm`, the parent compares both
object digests and the vector counts across all children before reporting
a single listing for each arm.
Signed-rank analysis uses one pair of aggregate totals per child.

`--causal` runs a separate cooperative Pulse shard experiment with the
candidate as the target and the baseline as a ready sibling. Each target
completion advances a virtual delay. Active siblings observe it at their
next effect boundary. The curve reports throughput, p99 request latency,
progress, sibling work and delay at 0, 20, 40, 60 and 80 percent virtual
speedup. The default progress point is the target return. A scalar or byte-input
entry can name that completion with
`BenchHarness::causal_progress_point(in "request")` immediately before
returning an already computed result. The runner rejects ambiguous,
conditional or empty markers. The curve
describes this workload and scheduling experiment. To measure application
fibers, use `runtime_tick_profiled` in `@vesper/pulse-native` with a
`PulseWorkerShard` and a monotonic clock.

## Bounded statistics

`@vesper/bench` supplies the pure statistics and gate functions.
`@vesper/bench-time` measures windows, `@vesper/bench-layout` runs the
layout experiments and `@vesper/bench-causal` profiles instrumented threads.

`paired_shift` computes a Hodges–Lehmann point estimate on up to 64
equal-operation pairs, including zeros and ties. The JSON
`hodges_lehmann.numerator / hodges_lehmann.denominator` is the signed
candidate-minus-baseline change per operation in the selected metric.
The denominator is four times the operations per arm. The estimate
retains fractional differences and stays separate from the ratio gate.

The standalone [arithmetic module](src/arithmetic.ves) contains the 48-bit
counter calculation and the signed distance used by the paired statistics.
From the repository root, extract the executable definitions and replay
the manuscript's two arithmetic theorems with Lean 4.37.1.

```text
vesper verify packages/vesper-bench/src/arithmetic.ves --extract-lean --proofs lean/MetronomeArithmetic.lean --theorem Vesper.MetronomeArithmetic.width48_modular_delta_exact --theorem Vesper.MetronomeArithmetic.paired_additive_drift_difference --allow-axiom propext --allow-axiom Quot.sound --allow-axiom Classical.choice --json
```

The proofs concern integer models. A modular delta is unambiguous only
within one counter period. Common additive drift cancels in a difference.
It can change a ratio. The proofs do not establish hardware access,
clock accuracy or correspondence between the models and native code.

## Exact paired differences

`exact_paired_differences` converts up to 32 `PairedSample`s into integer
candidate-minus-baseline differences per operation, using the totals' common
unit. It rejects fractional or out-of-range differences instead of rounding,
and returns no partial vector on error. The caller must establish common units,
measurement provenance, and any downstream inference assumptions. This bridge
does not change the existing ratio-based regression gate.

## Paired Hodges–Lehmann estimate

`hodges_lehmann_paired` accepts up to 32 caller-provided signed integer paired
differences. It returns the median Walsh average scaled by four, plus a
two-sided signed-rank interval with bounds scaled by two and exact nominal
coverage when a finite interval of at least 95% is available. Smaller samples
can return an estimate without an interval. Zeros, tied absolute differences,
and tied Walsh averages are rejected conservatively.

The interval's interpretation requires independent, identically distributed
continuous differences symmetric about their population location. The API
does not establish those assumptions or convert benchmark measurements into
differences. It is separate from the ratio-based regression gate below.

`gate_paired_difference` compares those unrounded interval bounds against a
maximum candidate-minus-baseline difference in the same units. It passes only
when the upper bound is at or below the threshold, reports a regression only
when the lower bound is above it, and otherwise returns an inconclusive result.
It retains the estimate and interval and uses the same assumptions and input
restrictions; it does not establish measurement provenance or operate the
existing ratio gate.

`mann_whitney_ranks(first, second)` separately computes exact Mann–Whitney U
rank counts for two bounded `u64` samples. Counts are doubled to represent tied
pairs without rounding. It returns no p-value, confidence interval or gate
decision. Independent-sample inference requires appropriate independence and
distribution assumptions; ABBA epoch measurements are paired and do not
automatically satisfy those assumptions.

`mann_whitney_exact(first, second)` computes the exact untied permutation
probability for two nonempty samples of at most 32 observations each. It rejects
repeated values anywhere in the combined samples. The returned fraction uses
twice the smaller inclusive tail, capped at one; it is not rounded. Its null
interpretation requires exchangeable observations, and it is not a paired ABBA
test or a confidence interval. It does not participate in the regression gate.

`mann_whitney_exact_with_ties(first, second)` also supports repeated values,
using pooled midranks and counting all physical label assignments. It calculates
both inclusive tails separately before doubling the smaller one, because ties
can produce an asymmetric permutation distribution. It uses the same sample
limits and exchangeability assumption and likewise does not operate the gate.

## Optional population-median confidence gate

`analyze_pairs(samples, max_regression_bp)` targets the population median of the
paired ratio **B_total/A_total**. It implements an exact binomial/order-statistic
interval, not Mann–Whitney, Hodges–Lehmann, a mean-speedup estimate or a causal
experiment. For n epochs, choose the largest 1-based rank k satisfying

```text
200 * sum(j=0..k-1, choose(n,j)) <= 5 * 2^n
interval = [sorted_ratio[k], sorted_ratio[n-k+1]]
confidence >= 1 - 2 * sum(j=0..k-1, choose(n,j)) / 2^n >= 95%
```

Coverage assumes independent, identically distributed epoch ratios and a fixed
population median. For continuous distributions the binomial bound is exact;
ties/discrete observations are retained and make coverage conservative. Repeated
stateful/cache-correlated callbacks, drift, order effects, optional stopping and
cherry-picking can invalidate those assumptions. Coverage is per comparison;
there is no multiple-comparison or optional-stopping correction. ABBA can mitigate some order or
linear drift effects, but the runner does not prove independence or automatic
noise cancellation. Even exactly common additive drift changes ratio
**denominators**; only an unnormalized difference cancels that common term.

A finite interval needs at least six epochs. Valid smaller samples are
`Inconclusive`; empty evidence is an error. The upper interval endpoint at/below
the allowed threshold yields `Pass`; the lower endpoint strictly above it yields
`Regression`; overlap yields `Inconclusive`. The threshold is basis points of
relative elapsed regression, where 100bp = +1%. Values below -9999bp are rejected.
Exact u128 cross-products compare ratios and thresholds without truncation.
Displayed basis points use explicit floor/ceiling bounds in i128. All sample,
binomial and count arithmetic is checked or widened to a provably sufficient
integer width. Statistical work/data is bounded by 64 epochs.

## Unavailable evidence and helpers

[`@vesper/bench-pmu`](../vesper-bench-pmu/README.md) supplies hardware
evidence. A caller with no observer can use `evaluate_evidence_requirement`
to describe an unavailable requirement. `audit_contract` consumes the
compiler, allocation and counter evidence for a candidate window.
`combine_gates` keeps the strongest failure across windows.

`modular_counter_delta(start,end,width)` is only checked arithmetic for an
explicit 1..=64-bit model. Raw values must fit the width. Its residue equals a
true continuously-running counter increment only if that increment is below
2^width and the counter was not reset/reconfigured. Endpoints cannot distinguish
zero from one or more full-modulus wraps. Counter metadata, multiplexing, scaling
and hardware permissions belong to a real provider; 48 bits is not universal.

`layout_offset_bytes(seed,epoch)` returns a single modeled cache-line
offset. The linked runner uses `code_offsets` to draw distinct offsets
without replacement before repeating the schedule.

## Exact paired signed-rank probability

`signed_rank_exact` accepts up to 32 caller-provided paired integer differences.
It discards zeros using the Wilcoxon convention, assigns exact doubled midranks
to tied magnitudes, and reports a two-sided sign-randomization probability as
an exact fraction. It also reports discarded zeros and tied magnitude groups.
An empty input, more than 32 pairs, or an all-zero input is an explicit error.

Its null interpretation requires independent, equiprobable signs conditional
on the observed nonzero magnitudes and zero pattern. The API does not establish
these assumptions or measurement provenance; it does not compute a confidence
interval or operate the existing regression gate.

`signed_rank_exact_paired_samples` accepts the existing `PairedSample` totals
directly and ranks candidate-minus-baseline differences per operation as exact
rational values. Equivalent fractions tie without rounding. It uses the same
zero convention and statistical assumptions; callers must establish common
units and provenance.

`vesper bench FILE --signed-rank` optionally includes this exact paired
signed-rank report for the selected measured metric. It supports up to 32
measured epochs, or up to 32 aggregate randomized-layout samples; it excludes
deterministic mode. All-zero differences report unavailable. The report does
not add a gate and explicitly states the conditional-sign assumption.

With `--json`, `signed_rank.twice_w_positive` is twice the sum of positive
midranks. The two-sided probability is an exact fraction. Its numerator
and denominator are decimal strings, with one outcome per sign assignment
in the denominator (2 raised to the number of nonzero pairs). For example,
six positive differences give `2/64`. The report identifies the sample
source and unit, counts ties and discarded zeros, and omits the probability
when every difference is zero. `--max-regression-bp` still uses the paired
median interval.

## PMU sample records

`wire_encode` and `wire_decode` convert a `PmuSampleWire` to and from its exact
64-byte little-endian form. The record has no room for an availability flag, so
`wire_from_values(values, present)` zeroes the fields whose mask bit is clear
and the caller keeps the mask beside the record.
`wire_from_complete_values(values, present)` refuses a sample with any
unavailable field and names the missing ones.

## Running a benchmark in Lens

Select **Run benchmark** above an eligible scalar, SIMD, byte-slice,
progress or linear batch entry. Lens passes the open text and entry name to
`vesper bench` in a private directory. The document URI never becomes a
filesystem path. The compiler checks the finite kernel restrictions before
running it. Listing lenses does no measurement.

For an annotated byte-slice entry, set `VESPER_LENS_BENCH_INPUT` to an
absolute path before starting `vesper lsp`. Use a regular file containing
1 to 131072 bytes. Lens refuses a symlink, copies the sample to the private
directory and checks its length and BLAKE3 digest against the report.
The command accepts no file path. The result shows the bytes per call.

`vesper.runBenchmark` takes one object containing `uri`, `version` and
`function`. It runs at least six paired epochs with a separately compiled copy of
the same source as the control and a 20-second process timeout. A layout
contract can increase the epoch count. The result includes signed-rank
evidence for up to 32 epochs, the contract decision when requested, or
an unavailable status and reason. The latest measured function shows candidate total
nanoseconds divided by total operations, rounded up. Clients supporting
`workspace/codeLens/refresh` receive a refresh request. Editing the source
invalidates the timing.

Lens uses its own executable by default. Set `VESPER_LENS_COMPILER` in the
server environment to the absolute path of another trusted `vesper` to run
benchmarks with it instead.

## Verifying hardware measurements

`aspect acceptance check-benchmarks --binary /absolute/path/to/vesper`
checks the exact probabilities independently and exercises the time,
cycles and instructions metrics with hardware observation enabled. Each
successful run must have positive cycles and instructions, equal positive
enabled and running times, and pairs that sum the actual ABBA windows.
On restricted hosts the check accepts a structured reason for every
unavailable request. Mixed success and unavailability fail the check.

The Linux canonical protocol job also runs the provider probe. If it can
read counters, all three CLI runs must provide measurements. Set the
GitHub Actions variable or local environment variable `VESPER_REQUIRE_PMU=1`
to require hardware coverage even when the probe cannot open counters.

## Tied paired signed-rank confidence sets

`signed_rank_confidence_set` inverts the exact two-sided 5% Wilcoxon
signed-rank test for up to 32 caller-provided integer paired differences. It
visits every distinct Walsh breakpoint and the intervals between them, discards
centered zeros, and uses doubled midranks for tied absolute differences. Its
ordered segments can be disconnected, open, closed, singleton, or unbounded;
finite endpoints are stored as twice the location without rounding. A candidate
with all centered differences zero is not rejected.

Coverage of at least 95% requires independent, equiprobable signs conditional
on the centered nonzero magnitudes and zero pattern at the true location. The
API does not establish those assumptions or measurement provenance, and it does
not alter the existing regression gate.

`paired_samples_confidence_set` builds that set directly from up to 32
samples with the same operations-per-arm count. It inverts exact total
differences: divide each finite returned endpoint by twice that common count to
obtain the per-operation location. Different
operation counts and total differences outside `i64` are rejected, not rounded.
The caller must establish common measurement units, provenance, and the same
conditional-sign assumptions.

`classify_samples(segments, operations, max_difference)` compares that complete
set with an integer per-operation maximum using exact arithmetic, and
`classify_differences(segments, max_difference)` compares a set from
`signed_rank_confidence_set` with a maximum difference in the same units. Each
returns 0 (pass) when every retained location is at or below the maximum, 1
(regression) when every location is strictly above it, 2 for an empty set and 3
for a set that does not separate the threshold. Open, closed and unbounded
endpoints keep their exact meaning, and the classification inherits the set's
stated assumptions.

## Tied Walsh point estimates

`walsh_pseudomedian` returns the Hodges–Lehmann point estimate for up to 32
caller-provided integer paired differences, retaining zeros and tied Walsh
averages with their full multiplicity. The result is scaled by four so even
medians and half-unit Walsh averages are exact. It uses bounded stack storage
and returns an explicit error for empty or oversized input. It does not return a
confidence interval or regression decision and does not establish measurement
provenance.
