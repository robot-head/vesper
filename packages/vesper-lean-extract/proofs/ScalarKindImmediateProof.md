# Chapter 1: scalar emitter integer-kind boundary immediates

Part of the [Chapter 1 implementation obligations](https://github.com/robot-head/vesper/issues/7802).
This standalone proof concerns exact pure immediate/width helpers
in `packages/vesper-codegen-scalar/emit/src/lib.ves`.
The planner's documented integer-kind numbering establishes
the intended one-word table: 1..5 unsigned u8/u16/u32/u64/usize,
6..10 signed i8/i16/i32/i64/isize. The latter machine-width
kinds are 64-bit under this scalar emitter contract.

The actual `kind_unsigned` predicate is exactly the rank interval
1..5 for every u64 input, and `narrow_kind` exactly 1..3 or 6..8.
On those admitted narrow kinds `kind_bits` returns the intended
8/16/32-bit width; `kind_mask` is the maximum unsigned narrow
mask only on 1..3, and `narrow_min` is the signed narrow minimum
only on 6..8.

For every valid one-word kind in 1..10, actual maximum and minimum
magnitudes equal the mathematical unsigned or signed limits.
The immediate for a full-width unsigned maximum (kind 4 or 5)
is -1 as a signed i64, whose modulo-2^64 bit pattern equals
2^64−1. All other maximums are the nonnegative mathematical
limit. Signed minima preserve their negative i64 value;
the minimum immediate's modulo-2^64 payload matches its
negative magnitude, and unsigned minima are zero. The proof
includes the exact i64 minimum magnitude 2^63 without using
a signed negation that would overflow.

The 128-bit kind tags 11 and 12 and all other unknown tags
are outside the one-word immediate theorem domain. The
proof of guards does not show arbitrary kinds are admitted
or that emitters select the correct helper. The narrow helper
defaults on out-of-domain tags are not width/limit semantics.
No complete arithmetic lowering, emitted instruction,
machine execution, native ABI or planner correspondence theorem
is claimed.

## Replay inputs and expected results

Use official Vesper bootstrap-vesper-4 Linux x86-64 executable
(SHA-256 `9221ead24b110205e5bc3f95bb6f670cf85be9a3c60835004060acae90adec38`)
and Lean 4.37.1 (commit `6be762c4573d467cf3159beda61a8e74cc269a36`).
The scratch input includes only the original pure declarations:
kind_unsigned, kind_bits, kind_mask, narrow_kind, narrow_min,
kind_max_imm, kind_min_imm, max_magnitude and min_magnitude.
Source checking expects empty diagnostics. Default emission folds
the constant expression -9223372036854775807 - 1 to the signed
minimum, while nonoptimized emission retains the subtraction.
The two generated modules therefore differ in bytes, but the
same complete proof and concrete controls expect kernel acceptance
independently against either module. The emitted module ScalarKindImmediateExtract
is imported by ScalarKindImmediateProof, whose finite admitted
kind proofs and arbitrary rank guard statements expect
kernel acceptance and only standard axioms.

Append ScalarKindImmediateControl.probe to the exact input.
Independent widened u128 arithmetic computes the mathematical
boundary magnitudes and signed immediate encodings. All
admitted word kinds and guarded unknown ranks are checked,
including deterministic full-width values. Evaluator and
native expect42 after 4365 kind checks.

Nine independent source substitutions alter unsigned/narrow
guard endpoints, width mask, signed minima and word-maximum
immediates/magnitudes. Each changed source expects empty
diagnostics, changed emission, kernel module compilation
and rejection of an unchanged concrete witness.
No complete symbolic mutant replay is asserted.
