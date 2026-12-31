# Chapter 1 item 24: reference guest 128-bit ordering

Part of #7802. This advances one source-to-semantics obligation of the
independent reference compiler. It is complementary to the independent
guest bit-extraction evidence, not a release acceptance or provenance
proof.

## Actual source path

Tested on main `15bbfbc004ab9d867bdd96fa0b03bf9687771f74`.
`tools/ddc-path-b/core/src/ops.ves::compare` emits
`(v_wcmp(left,right,sign) op 0)` for wide types, with sign computed
from the actual type. `tools/ddc-path-b/core/src/abi.ves::integers`
defines the C adapter `v_wcmp` through its delegate to
`wide::compare` in `tools/ddc-path-b/guest/src/wide.ves`, passing
both limbs of each argument and signedness. These source routes were
reviewed. The independent translator and CompCert compiler were not
rebuilt or executed, and no ABI/codegen correctness claim follows.

The actual guest `compare` flips only the high limb's sign bit in signed
mode, then compares the high limbs before the low limbs. Kernel proofs
over the actual emitted definitions establish:

* `less_exact`: exact unsigned mathematical 128-bit rank comparison
  for arbitrary limbs.
* `flip_nat`: high sign-bit XOR adds or subtracts exactly 2^63,
  derived from the actual low remainder and high quotient of XOR.
* `signed_key`: the flipped unsigned rank equals the true signed
  two's-complement rank plus 2^127.
* `unsigned_compare` and `signed_compare`: exact trinary (-1, 0, +1)
  result for arbitrary pairs in both modes.
* `unsigned_injective` and `signed_injective`: both ranks determine
  both original limbs.
* `trinary_zero` and `compare_zero`: equality is precisely zero,
  and the actual emitted function gives zero in either mode precisely
  for identical pairs of limbs.

This proves mathematical comparison at the guest source/extraction
boundary. It does not establish that the generated C adapter preserves
the layout, that the independent compiler is faithful, or that the
actual compiler release satisfies all build premises.

## Kernel replay

Use official `bootstrap-vesper-4` x86_64 Linux executable SHA-256
`9221ead24b110205e5bc3f95bb6f670cf85be9a3c60835004060acae90adec38`,
Lean 4.37.1 commit `6be762c4573d467cf3159beda61a8e74cc269a36`.
In scratch copy SIGN_BIT from guest lib.ves and the original
Pair/pair/zero/less/compare source declarations from wide.ves into
`compare.ves`:

```vesper
pub const SIGN_BIT: u64 = 9223372036854775808;

pub copy struct Pair {
    pub lo: u64,
    pub hi: u64,
}

fn pair(lo: u64, hi: u64) -> Pair {
    Pair { lo, hi }
}

fn zero(v: Pair) -> bool {
    v.lo == 0 && v.hi == 0
}

fn less(a: Pair, b: Pair) -> bool {
    a.hi < b.hi || (a.hi == b.hi && a.lo < b.lo)
}

@allow(adhoc_sentinel_protocol, reason = "-1 is the result of a three-way comparison")
pub fn compare(lo: u64, hi: u64, other_lo: u64, other_hi: u64, sign: bool) -> i32 {
    let flip = if sign { SIGN_BIT } else { 0 };
    let a = pair(lo, hi ^ flip);
    let b = pair(other_lo, other_hi ^ flip);
    if less(a, b) {
        -1
    } else if less(b, a) {
        1
    } else {
        0
    }
}
```

```sh
vesper check compare.ves --json
vesper emit compare.ves --emit lean > CompareExtract.lean
vesper emit compare.ves --emit lean --no-opt > CompareNoOpt.lean
cmp CompareExtract.lean CompareNoOpt.lean
LEAN_PATH=. lean -o CompareExtract.olean CompareExtract.lean
LEAN_PATH=. lean DdcWideCompareProof.lean
```

Check returned empty diagnostics. The emitted modules were identical
(SHA-256 `430135f01eca6929407c5fddd63b32e04994a1b6c7e03bc71692158bb07f2c12`).
Nine theorems and ten closed boundary controls passed. Every theorem
reports only `propext`, `Classical.choice`, and `Quot.sound`.
No native-decision axioms or admitted goals.

For each independent source mutant, copy compare.ves and the original
proof to a new scratch directory, then repeat the check, emission,
generated module compilation, and unchanged proof. All four mutated
source files checked, emitted, and kernel-compiled their generated
module; each was rejected by the unchanged proof and concrete controls:

1. `if sign { SIGN_BIT } else { 0 }` to `if sign { 0 } else { 0 }`.
2. `a.hi < b.hi || (a.hi == b.hi && a.lo < b.lo)` to
   `a.lo < b.lo || (a.lo == b.lo && a.hi < b.hi)`.
3. Replace the same less expression with `a.hi < b.hi`.
4. Return -1 instead of +1 in the second (greater-than) compare branch.

## Executable differential control

Use the complete unchanged guest `word`-wide source module
`tools/ddc-path-b/guest/src/wide.ves`, not the extraction projection.
Create a small scratch consumer with this manifest:

```toml
[package]
name = "@proof/ddc-wide-comparison"
version = "0.1.0"
edition = "2026"
capability_ceiling = ["Fail", "Alloc"]
```

Copy the complete original wide.ves into `consumer/src/wide.ves`.
For `consumer/src/main.ves` begin with

```vesper
use self::wide::compare;
```

append the complete original guest `tools/ddc-path-b/guest/src/lib.ves`
(constants only), then append these controls:

```vesper
fn packed(lo: u64, hi: u64) -> u128 {
    (widen_u128(hi) << 64) | widen_u128(lo)
}

fn check_pair(a_lo: u64, a_hi: u64, b_lo: u64, b_hi: u64) -> bool {
    let a = packed(a_lo, a_hi);
    let b = packed(b_lo, b_hi);
    let a_i = wrapping_i128(a);
    let b_i = wrapping_i128(b);
    let ucmp: i32 = if a < b { -1 } else if a > b { 1 } else { 0 };
    let icmp: i32 = if a_i < b_i { -1 } else if a_i > b_i { 1 } else { 0 };
    let seen_u = compare(a_lo, a_hi, b_lo, b_hi, false);
    let seen_i = compare(a_lo, a_hi, b_lo, b_hi, true);
    seen_u == ucmp && seen_i == icmp
        && (seen_u == 0) == (a == b)
        && (seen_i == 0) == (a_i == b_i)
}

pub fn main() -> i64 {
    let mut limbs = ChunkSeq::new[u64]();
    limbs.push(0);
    limbs.push(1);
    limbs.push(4294967295);
    limbs.push(4294967296);
    limbs.push(9223372036854775807);
    limbs.push(9223372036854775808);
    limbs.push(18446744073709551614);
    limbs.push(18446744073709551615);
    let mut count: u64 = 0;
    for a_hi in limbs.as_slice() {
        for a_lo in limbs.as_slice() {
            for b_hi in limbs.as_slice() {
                for b_lo in limbs.as_slice() {
                    if !check_pair(a_lo, a_hi, b_lo, b_hi) { return 1; }
                    count = count +% 1;
                }
            }
        }
    }
    if count == 4096 { 42 } else { 2 }
}
```

```sh
vesper check consumer --json
vesper run consumer
vesper build consumer -o consumer_bin
./consumer_bin
```

The actual full guest wide module passed empty diagnostics, evaluator
output 42 and Linux x86_64 native exit 42 against the primary compiler's
u128/i128 comparisons. All 4,096 ordered pairs of 128-bit values from
the eight-element limb boundary set were tested in both modes (8,192
trinary comparisons, with equality additionally checked). Both orders,
equal operands, high/low disagreement, values around the 32-bit limb
boundary and the sign threshold, signed minimum/maximum and all-ones
values occur in that Cartesian product. This is finite execution
evidence distinct from the universal kernel theorems.
