# Chapter 1 item 24: reference guest 64×64-to-128 multiplication

Part of #7802. This is one exact arithmetic correspondence at the
reference guest boundary, not an independent compiler fidelity or
release acceptance theorem.

## Actual source route

Tested on main `15bbfbc004ab9d867bdd96fa0b03bf9687771f74`.
`tools/ddc-path-b/core/src/builtins.ves` handles `mul_wide` by emitting
`v_mul64(a,b,&tuple.f0,&tuple.f1)`, with both arguments and tuple words
of u64 type. `tools/ddc-path-b/core/src/abi.ves::integers` obtains
the actual `wide::multiply` hook from the guest, calls it, and writes
its low/high result fields to the two arguments. These source links
were reviewed. The independent reference translator / CompCert
compilation and actual C calling/tuple layout are not rebuilt or proved.

The guest `tools/ddc-path-b/guest/src/wide.ves::multiply` decomposes
both inputs into two 32-bit halves, calculates four partial products,
adds the cross-product low halves and the low-product carry, and
assembles the high word. The low word is the intended wrapping u64
product. The kernel proof establishes the exact product for arbitrary
u64 inputs from the actual emitted definitions, without assuming
unverified no-wrap conditions.

The 12 theorems in the proof cover base B=2^32 and M=B^2:
* Bounded 32-bit partial products and full product bounds.
* Exact emitted fixed right shift (rotate-and-mask implementation,
  not an assumed logical shift) and low-32-bit mask.
* Polynomial limb expansion and the mathematical middle carry
  decomposition, using the quotient/remainder equations.
* Exact two-word model, low/high range bounds and low remainder.
* `multiply_exact`: actual returned low word + (M) times returned
  high word equals the exact mathematical product; the intermediate
  additions are reduced only after proving their bounds. The mathematical
  high word is below (M) since the product is below (M^2); every
  nonnegative high prefix is thus below (M). The middle prefix and
  full middle have their own bounds.
* `multiply_words`: actual low and high words are exactly remainder
  and quotient by (M), not merely a congruence modulo a word.

The actual primary `mul_wide` and the primary packed u128 product
are compared to the guest runtime in independent execution controls.
This is finite executable evidence in addition to the universal
guest theorem. No broader compiler, codegen, ABI or release proof is
claimed.

## Kernel replay

Use the official `bootstrap-vesper-4` x86_64 Linux executable SHA-256
`9221ead24b110205e5bc3f95bb6f670cf85be9a3c60835004060acae90adec38`
and Lean 4.37.1 commit `6be762c4573d467cf3159beda61a8e74cc269a36`.
Write the exact original HALF_BITS/HALF_MASK and Pair/pair/multiply
source declarations from wide.ves into scratch `multiply.ves`:

```vesper
const HALF_BITS: u32 = 32;
const HALF_MASK: u64 = 4294967295;

pub copy struct Pair {
    pub lo: u64,
    pub hi: u64,
}

fn pair(lo: u64, hi: u64) -> Pair {
    Pair { lo, hi }
}

pub fn multiply(a: u64, b: u64) -> Pair {
    let a0 = a & HALF_MASK;
    let b0 = b & HALF_MASK;
    let a1 = wrapping_shr_u64(a, HALF_BITS);
    let b1 = wrapping_shr_u64(b, HALF_BITS);
    let low = a0 *% b0;
    let first = a0 *% b1;
    let second = a1 *% b0;
    let middle = wrapping_shr_u64(low, HALF_BITS) +% (first & HALF_MASK) +% (second & HALF_MASK);
    let hi = a1 *% b1
        +% wrapping_shr_u64(first, HALF_BITS)
        +% wrapping_shr_u64(second, HALF_BITS)
        +% wrapping_shr_u64(middle, HALF_BITS);
    pair(a *% b, hi)
}
```

```sh
vesper check multiply.ves --json
vesper emit multiply.ves --emit lean > MultiplyExtract.lean
vesper emit multiply.ves --emit lean --no-opt > MultiplyNoOpt.lean
cmp MultiplyExtract.lean MultiplyNoOpt.lean
LEAN_PATH=. lean -o MultiplyExtract.olean MultiplyExtract.lean
LEAN_PATH=. lean DdcWideMultiplyProof.lean
```

Check yielded no diagnostics; the two emitted modules were byte-identical
SHA-256 `9a818b44ae2b50bcd005865297dd921441bc5d524386553849a15a0788e0f0f9`.
All 12 theorems and ten concrete extreme/carry controls passed. All
theorem axiom reports are subsets of `propext`, `Classical.choice`,
and `Quot.sound`; no native decision axioms or admitted goals.

Four independent actual source mutations (fresh copies of multiply.ves)
all checked (no diagnostics), emitted and kernel-compiled the generated
module. The unchanged proof was rejected for each, and concrete
`decide` checks detected changed outputs (not just proof-shape differences):

1. Drop `+% wrapping_shr_u64(middle, HALF_BITS)` from the high word.
2. Drop `+% (second & HALF_MASK)` from middle.
3. Return `pair(low, hi)` instead of `pair(a *% b, hi)`.
4. Use `let hi = a0 *% b1` instead of `let hi = a1 *% b1`.

## Executable differential control

Use the complete original guest
`tools/ddc-path-b/guest/src/wide.ves` and original guest
`tools/ddc-path-b/guest/src/lib.ves` (constants). Create scratch consumer
with this manifest:

```toml
[package]
name = "@proof/ddc-wide-multiply"
version = "0.1.0"
edition = "2026"
capability_ceiling = ["Fail", "Alloc"]
```

Copy wide.ves to consumer/src/wide.ves. For consumer/src/main.ves,
begin with

```vesper
use self::wide::multiply;
```

append the complete guest lib.ves constants, then these controls:

```vesper
fn check_pair(a: u64, b: u64) -> bool {
    let seen = multiply(a, b);
    let (lo, hi) = mul_wide(a, b);
    let expected = widen_u128(a) *% widen_u128(b);
    let packed = (widen_u128(seen.hi) << 64) | widen_u128(seen.lo);
    seen.lo == lo && seen.hi == hi && packed == expected
}

pub fn main() -> i64 {
    let mut words = ChunkSeq::new[u64]();
    words.push(0);
    words.push(1);
    words.push(4294967295);
    words.push(4294967296);
    words.push(9223372036854775807);
    words.push(9223372036854775808);
    words.push(18446744073709551614);
    words.push(18446744073709551615);
    let mut count: u64 = 0;
    for a in words.as_slice() {
        for b in words.as_slice() {
            if !check_pair(a, b) { return 1; }
            count = count +% 1;
        }
    }
    let mut state: u64 = 1;
    for i in 0..2048 {
        state = state *% 6364136223846793005 +% 1442695040888963407;
        let a = state;
        state = state *% 6364136223846793005 +% 1442695040888963407;
        let b = state;
        if !check_pair(a, b) { return 2; }
        count = count +% 1;
    }
    if count == 2112 { 42 } else { 3 }
}
```

```sh
vesper check consumer --json
vesper run consumer
vesper build consumer -o consumer_bin
./consumer_bin
```

Check returned empty diagnostics; evaluator output and Linux x86_64
native consumer exit both 42. These 2,112 actual tests include all
64 boundary pairs and 2,048 deterministic successive LCG pairs, each
compared to the real primary `mul_wide` tuple and the packed result of
a primary u128 product. In particular the boundary set includes zero,
one, low/high half maximum, sign-bit threshold and UINT64_MAX.
