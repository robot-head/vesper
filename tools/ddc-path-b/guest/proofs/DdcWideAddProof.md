# Chapter 1 item 24: reference guest wrapping 128-bit add/subtract

Part of #7802. This is a source-to-semantics proof for the actual
reference guest wrapping addition and subtraction branches, not an
independent compiler or release acceptance theorem.

## Actual source route

`tools/ddc-path-b/core/src/ops.ves::arithmetic` emits
`v_wop(operation,mode,sign,left,right)` for wide operands.
Its behavior function maps `+%` and `-%` to the wrapping mode.
`tools/ddc-path-b/core/src/abi.ves::integers` defines the
`v_wop` pair adapter through the actual `wide::wide` function in
`tools/ddc-path-b/guest/src/wide.ves`. These source routes were
reviewed; the independent reference translator, CompCert build and
C adapter ABI were not rebuilt or proved.

The guest rank is low + 2^64 times high, with 128-bit modulus 2^128.
The exact Vesper source `wide` addition branch uses `add`;
subtraction uses `add(a,neg(b))`. The Lean proof imports the actual
emitted **complete** guest module (all other branches remain unproved)
and proves:

* The rank bound and the actual Boolean carry's numeric value.
* Exact low-word carry iff the mathematical low sum crosses 2^64.
* Exact 128-bit wrapping addition, two's-complement negation,
  and composed subtraction on arbitrary limb pairs.
* `wrap_add` and `wrap_sub`: the actual direct emitted `wide`
  dispatcher, at V_WRAP and V_ADD/V_SUB respectively, returns
  exactly the proved pair and the original fault word, for either
  signedness and arbitrary inputs.
* `wrap_add_rank` and `wrap_sub_rank`: the corresponding exact
  mathematical wrapping result and unchanged fault at the actual
  dispatcher boundary.

These ten universal theorems establish the wrapping operations,
including carry and borrow/negation at the low/high boundary. There
is no claim about checked or saturating arithmetic, division, other
wide operations, emitted C ABI layout, the faithful independent
compiler, complete release provenance, or release acceptance gates.

## Kernel replay

Use official `bootstrap-vesper-4` x86_64 Linux executable SHA-256
`9221ead24b110205e5bc3f95bb6f670cf85be9a3c60835004060acae90adec38`,
and Lean 4.37.1 commit `6be762c4573d467cf3159beda61a8e74cc269a36`.

The scratch file supplies the constants that `wide.ves` imports, so it
omits the module's `use self::{...}` import.

Write `full.ves` from these two parts of
`tools/ddc-path-b/guest/src`, separated by a blank line:

1. From `lib.ves`, the `pub const` lines for `WORD_BITS`, `WORD_MASK`,
   `SIGN_BIT`, `V_WRAP`, `V_SATURATE`, `V_CHECK`, `V_OVERFLOW`,
   `V_RUNTIME`, `V_ADD`, `V_SUB`, `V_MUL`, `V_DIV`, `V_REM`, `V_SHL`,
   `V_SHR`, `V_AND`, `V_OR` and `V_XOR`, in file order.
2. From `wide.ves`, everything from the `const WIDE_BITS` line to the
   end of the file.

Then run in the scratch directory:

```sh
vesper check full.ves --json
vesper emit full.ves --emit lean > WideAddExtract.lean
vesper emit full.ves --emit lean --no-opt > WideAddNoOpt.lean
cmp WideAddExtract.lean WideAddNoOpt.lean
LEAN_PATH=. lean -o WideAddExtract.olean WideAddExtract.lean
LEAN_PATH=. lean DdcWideAddProof.lean
```

The check prints empty diagnostics and the two emitted modules are
byte-identical. Lean accepts the ten theorems and ten closed dispatch
controls. The carry-value theorem is axiom-free and the other nine
report only `propext`, `Classical.choice`, `Quot.sound`, with no
native-decision axiom or admitted goal.

Apply each of these four mutations to a fresh copy of full.ves. Each
mutant checks and emits, its generated module compiles, and the
unchanged proof and changed-output `decide` controls reject it:

1. Replace `carry(lo < a.lo)` by `carry(lo > a.lo)`.
2. Replace `carry(v.lo == 0)` by `carry(v.lo != 0)`.
3. Replace `result = add(a, neg(b));` by `result = add(a, b);`.
4. Replace `if overflow && mode == V_CHECK` by
   `if overflow && mode == V_WRAP` (wrapping overflow must not
   overwrite fault).

## Executable differential control

Use the complete original guest `tools/ddc-path-b/guest/src/wide.ves`,
with original root `lib.ves` constants. In scratch consumer, use

```toml
[package]
name = "@proof/ddc-wide-add"
version = "0.1.0"
edition = "2026"
capability_ceiling = ["Fail", "Alloc"]
```

Copy complete original wide.ves into consumer/src/wide.ves. Create
consumer/src/main.ves beginning with

```vesper
use self::wide::wide;
```

append the complete guest lib.ves constants, and then these controls:

```vesper
const SENTINEL: u32 = 0xdeadbeef;

fn packed(lo: u64, hi: u64) -> u128 {
    (widen_u128(hi) << 64) | widen_u128(lo)
}

fn check_mode(a_lo: u64, a_hi: u64, b_lo: u64, b_hi: u64, sign: bool) -> bool {
    let a = packed(a_lo, a_hi);
    let b = packed(b_lo, b_hi);
    let expected_add = if sign {
        wrapping_u128(wrapping_i128(a) +% wrapping_i128(b))
    } else {
        a +% b
    };
    let expected_sub = if sign {
        wrapping_u128(wrapping_i128(a) -% wrapping_i128(b))
    } else {
        a -% b
    };
    let mut fault = SENTINEL;
    let seen_add = wide(V_ADD, V_WRAP, sign, a_lo, a_hi, b_lo, b_hi, inout fault);
    if fault != SENTINEL || packed(seen_add.lo, seen_add.hi) != expected_add {
        return false;
    }
    let seen_sub = wide(V_SUB, V_WRAP, sign, a_lo, a_hi, b_lo, b_hi, inout fault);
    fault == SENTINEL && packed(seen_sub.lo, seen_sub.hi) == expected_sub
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
                    if !check_mode(a_lo, a_hi, b_lo, b_hi, false) { return 1; }
                    if !check_mode(a_lo, a_hi, b_lo, b_hi, true) { return 2; }
                    count = count +% 1;
                }
            }
        }
    }
    if count == 4096 { 42 } else { 3 }
}
```

```sh
vesper check consumer --json
vesper run consumer --fuel 100000000
vesper build consumer -o consumer_bin
./consumer_bin
```

The unmodified guest wide module and the primary u128/i128 arithmetic
check with empty diagnostics, and both the evaluator (with 100 million
fuel) and the Linux x86_64 native binary give 42. The Cartesian
eight-value limb boundary set yields all 4,096 ordered four-limb
inputs, each compared in both signed and unsigned mode for addition
and subtraction (16,384 operation comparisons). After every actual
guest call the sentinel fault word is checked unchanged. This is
finite primary-compiler differential evidence, separate from the
universal actual guest wrapper proof.
