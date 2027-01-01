# Chapter 1 item 24: independent DDC guest bit-extraction correspondence

Part of #7802. This is a bounded source-to-semantics result for the
reference translator's runtime hook, not a proof of an independently
built compiler or a release acceptance gate.

Tested on main `15bbfbc004ab9d867bdd96fa0b03bf9687771f74`.

## Actual call route

The independent reference translator in
`tools/ddc-path-b/core/src/parse.ves` recognizes the read form of
`bits{from ...; offset ..., width ...}` as a BITS node.
`tools/ddc-path-b/core/src/expr.ves::bits` evaluates the three
operands as u64 and emits `v_extract(x, at, bits, &option.value.c1.f0)`,
assigning its returned Boolean to the Option tag.
`tools/ddc-path-b/core/src/abi.ves::integers` delegates `v_extract`
to `word::extract` in the independent guest source
`tools/ddc-path-b/guest/src/word.ves`. These source links were reviewed;
the independent Vesper-to-C translator and CompCert compiler were not
rebuilt or run. CompCert is not installed in this test environment.

The proof below is on the actual emitted definition of that guest hook
(including its actual wrapping-shift helper), not a manually transcribed
specification. The current primary language sugar is independently
defined in `packages/vesper-std/bytes/src/bits.ves`. Actual executable
controls compare both source paths to an independent bit-at model.

Six kernel theorems establish:

* `tag_exact`: return true iff width is nonzero, offset <64, and the
  mathematical sum of offset and width is at most 64.
* `invalid_untouched`: rejection returns false and the original
  output word, including at UInt64 maxima.
* `shift_nat`: the **actual emitted rotate-and-mask implementation**
  of wrapping right shift equals mathematical unsigned division by the
  appropriate power of two under a count <64. No assumed direct shift
  or native-decision axiom is used.
* `cast32_nat`: the actual UInt32 conversion is exact for values
  below 2^32.
* `mask_nat`: on valid widths, the actual mask is 2^width−1.
* `valid_value`: on every legal interval, the extracted payload is
  (x / 2^offset) modulo 2^width, for arbitrary UInt64 input and initial
  output value.

This establishes the guest hook semantics. Correspondence to the
translator's C code, layout of the produced Option object, CompCert
compilation, faithful independent compiler, and full release inventory
remain separate obligations.

## Lean kernel replay

Use the official `bootstrap-vesper-4` executable x86_64 Linux SHA-256
`9221ead24b110205e5bc3f95bb6f670cf85be9a3c60835004060acae90adec38`
and Lean 4.37.1 commit `6be762c4573d467cf3159beda61a8e74cc269a36`.
Copy the exact WORD_BITS and WORD_MASK constants from
`tools/ddc-path-b/guest/src/lib.ves` and the exact two source function
bodies from `word.ves` into scratch `extract.ves`:

```vesper
pub const WORD_BITS: u64 = 64;
pub const WORD_MASK: u64 = 18446744073709551615;

fn mask_for(bits: u64) -> u64 {
    wrapping_shr_u64(WORD_MASK, wrapping_u32(WORD_BITS -% bits))
}

pub fn extract(x: u64, at: u64, bits: u64, inout value: u64) -> bool {
    if bits == 0 || at >= WORD_BITS || bits > WORD_BITS -% at {
        return false;
    }
    value = wrapping_shr_u64(x, wrapping_u32(at)) & mask_for(bits);
    true
}
```

```sh
vesper check extract.ves --json
vesper emit extract.ves --emit lean > Extract.lean
vesper emit extract.ves --emit lean --no-opt > ExtractNoOpt.lean
cmp Extract.lean ExtractNoOpt.lean
LEAN_PATH=. lean -o Extract.olean Extract.lean
LEAN_PATH=. lean DdcExtractProof.lean
```

Check returned empty diagnostics. Both output files were byte-identical
SHA-256 `eb19141ca1aba7cce0170c516b714503a7589d59431a5851de95dc2b24f73456`.
All six theorems and ten closed boundary controls passed. Each theorem
reported only `propext`, `Classical.choice`, and `Quot.sound`.

Five independent source mutations (fresh copies of extract.ves) all
checked, emitted and kernel-compiled the mutated generated module;
the unchanged proof suite rejected each:

1. Delete `bits == 0 ||` in the rejection guard.
2. Replace `bits > WORD_BITS -% at` with `bits >= WORD_BITS -% at`.
3. Replace `WORD_BITS -% bits` in mask_for with
   `WORD_BITS -% bits +% 1`.
4. Replace `wrapping_u32(at)` in the successful path with
   `wrapping_u32(at +% 1)`.
5. Insert `value = 0;` before the rejected branch's `return false;`.

## Executable differential control

In a scratch checkout on the exact base, create a consumer alongside
the `packages` directory (the original files remain unchanged).
Its manifest:

```toml
[package]
name = "@proof/ddc-bit-extract"
version = "0.1.0"
edition = "2026"
capability_ceiling = ["Fail", "Alloc"]
[dependencies]
"@vesper-std/bytes" = { version = "^0.1", path = "../packages/vesper-std/bytes" }
```

Copy the complete original
`tools/ddc-path-b/guest/src/word.ves` to `consumer/src/word.ves`.
For `consumer/src/main.ves`, start with

```vesper
use @vesper-std/bytes::bits::bits;
use self::word::extract;
```

append the complete original guest `tools/ddc-path-b/guest/src/lib.ves`
(constants only), followed by these controls:

```vesper
fn reference(x: u64, at: u64, n: u64) -> u64 {
    let mut result: u64 = 0;
    for i in 0..n {
        let bit = wrapping_shr_u64(x, wrapping_u32(at +% i)) & 1;
        result = result | wrapping_shl_u64(bit, wrapping_u32(i));
    }
    result
}

const SENTINEL: u64 = 0xdeadbeefdeadbeef;

fn valid_pattern(x: u64) -> bool {
    for at in 0..64 {
        for n in 1..(65 -% at) {
            let want = reference(x, at, n);
            let mut result = SENTINEL;
            if !extract(x, at, n, inout result) || result != want {
                return false;
            }
            let extracted = bits{ from x; offset at, width n };
            match extracted {
                Option::Some(actual) => { if actual != want { return false; } },
                Option::None => return false,
            }
        }
    }
    true
}

fn refuses(x: u64, at: u64, n: u64) -> bool {
    let mut result = SENTINEL;
    if extract(x, at, n, inout result) || result != SENTINEL {
        return false;
    }
    let extracted = bits{ from x; offset at, width n };
    match extracted {
        Option::Some(_) => false,
        Option::None => true,
    }
}

pub fn main() -> i64 {
    if !valid_pattern(0) || !valid_pattern(18446744073709551615)
        || !valid_pattern(0x123456789abcdef0) || !valid_pattern(0x8000000000000000)
        || !valid_pattern(0xaaaaaaaaaaaaaaaa) || !valid_pattern(0x5555555555555555)
        || !valid_pattern(1) || !valid_pattern(0xfedcba9876543210)
    { return 1; }
    let x: u64 = 0x123456789abcdef0;
    if !refuses(x, 0, 0) || !refuses(x, 64, 1) || !refuses(x, 63, 2)
        || !refuses(x, 1, 64) || !refuses(x, 18446744073709551615, 1)
        || !refuses(x, 0, 18446744073709551615)
        || !refuses(x, 18446744073709551615, 18446744073709551615)
    { return 2; }
    42
}
```

```sh
vesper check consumer --json
vesper run consumer --fuel 100000000
vesper build consumer -o consumer_bin
./consumer_bin
```

The actual checked-in guest module and bytes package pass empty
diagnostics, evaluator output 42 and Linux x86_64 native exit 42.
There are 2,080 legal (offset,width) pairs for each of eight input
patterns, 16,640 pairs in total; comparisons exercise both guest hook and
real primary sugar against a separate per-bit reconstruction loop.
The seven invalid intervals compare rejection and verify the guest does
not overwrite the sentinel. The default evaluator fuel was insufficient
for the full nested loop; the recorded successful run uses the explicit
100 million fuel budget. This is finite differential evidence, not a
measurement or a claim about an entire release build.
