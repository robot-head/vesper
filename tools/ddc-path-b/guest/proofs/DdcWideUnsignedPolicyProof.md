# Chapter 1 item 24: reference guest unsigned checked and saturating wide addition/subtraction

Part of #7802. The proof extends the source-to-semantics evidence for
the reference guest's wide runtime to unsigned checked and saturating
addition and subtraction. It is standalone; no pending proof PR is
needed. This is not a signed policy theorem, independent compiler
fidelity or release acceptance proof.

## Actual source route

Tested on main `15bbfbc004ab9d867bdd96fa0b03bf9687771f74`.
`tools/ddc-path-b/core/src/ops.ves::arithmetic` emits
`v_wop(operation,mode,sign,left,right)` for wide operands.
Its behavior selector maps `+|` and `-|` to V_SATURATE, and ordinary
`+` and `-` to V_CHECK. The adapter in
`tools/ddc-path-b/core/src/abi.ves::integers` delegates to
`wide::wide` in `tools/ddc-path-b/guest/src/wide.ves`.
These source routes are reviewed, not a proof of an independently
compiled C adapter or its ABI layout.

The 128-bit rank is lo + 2^64 * hi, with modulus W=2^128.
The complete original wide module is extracted (other branches are
not proved). The kernel proof gives 17 standalone theorems:

* Rank bounds, exact Boolean carry and low-word carry.
* Exact wrapping add, two's-complement negation and composed subtraction
  as supporting lemmas for the checked/saturating branches.
* Exact unsigned mathematical less-than, addition overflow iff the sum
  is at least W, and subtraction borrow iff the first rank is below the
  second.
* Four actual emitted `wide` dispatch equalities for unsigned
  V_CHECK/V_SATURATE V_ADD/V_SUB, including the exact returned pair and
  original or changed fault.
* Four numerical policy theorems. Checked add/subtract always return the
  exact wrapped payload even on overflow/borrow, with V_OVERFLOW (2)
  iff the relevant mathematical condition holds, and otherwise the
  original fault. Saturating add clamps at W−1; saturating sub clamps at
  zero. Both preserve the original fault word.

The theorem statements quantify arbitrary UInt64 limbs and UInt32
initial fault values with unsigned mode fixed false. No checked or
saturating signed arithmetic, other arithmetic operations, independent
compiler/CompCert build, C adapter layout, release gate or whole
compiler correctness is claimed.

## Kernel replay

Use official `bootstrap-vesper-4` x86_64 Linux executable SHA-256
`9221ead24b110205e5bc3f95bb6f670cf85be9a3c60835004060acae90adec38`
and Lean 4.37.1 commit `6be762c4573d467cf3159beda61a8e74cc269a36`.

To reproduce `full.ves` in a scratch directory, copy the original
constants and complete wide.ves source, omitting only the module's
`use self::{...}` import because those constants are supplied locally.
The following scratch-file preparation uses the exact checkout source;
it does not alter the repository. Set `REPO` to the tested checkout's
root before running:

```sh
python - "$REPO" <<'PY'
from pathlib import Path
import re, sys
guest = Path(sys.argv[1]) / "tools/ddc-path-b/guest/src"
lib = (guest / "lib.ves").read_text()
wide = (guest / "wide.ves").read_text()
constants = "\n".join(line for line in lib.splitlines()
    if re.match(r"^pub const (WORD_BITS|WORD_MASK|SIGN_BIT|V_(WRAP|SATURATE|CHECK|OVERFLOW|RUNTIME|ADD|SUB|MUL|DIV|REM|SHL|SHR|AND|OR|XOR))\b", line))
Path("full.ves").write_text(constants + "\n\n" + wide[wide.index("const WIDE_BITS"):])
PY

vesper check full.ves --json
vesper emit full.ves --emit lean > WidePolicyExtract.lean
vesper emit full.ves --emit lean --no-opt > WidePolicyNoOpt.lean
cmp WidePolicyExtract.lean WidePolicyNoOpt.lean
LEAN_PATH=. lean -o WidePolicyExtract.olean WidePolicyExtract.lean
LEAN_PATH=. lean DdcWideUnsignedPolicyProof.lean
```

Check returned empty diagnostics. Full emitted modules were identical
SHA-256 `856b64d743be8b922052f34e7c6eee7bda673a5850be7f060e45fe18199180bb`.
All 17 theorems and 12 actual dispatch boundary controls passed.
The carry-value theorem is axiom-free; the others use only
`propext`, `Classical.choice`, `Quot.sound`. No native-decision
axioms or admitted goals.

Each of these source mutations uses an independent fresh copy of
full.ves. All four checked, emitted and kernel-compiled their generated
module, then failed the unchanged theorem suite and concrete
changed-output `decide` controls:

1. Replace `less(result, a)` in the addition overflow check with
   `less(a, result)`.
2. Replace `less(a, b)` in the unsigned subtraction borrow branch
   with `less(b, a)`.
3. In `if overflow && mode == V_CHECK`, change the assignment from
   `fault = V_OVERFLOW;` to `fault = V_RUNTIME;`.
4. Replace `return if negative { minimum } else { maximum };`
   in the saturation branch with `return if negative { maximum }
   else { minimum };`.

## Actual executable differential control

Use the complete original guest `wide.ves` and original guest
`lib.ves` constants. Create a scratch consumer with this manifest:

```toml
[package]
name = "@proof/ddc-wide-unsigned-policy"
version = "0.1.0"
edition = "2026"
capability_ceiling = ["Fail", "Alloc"]
```

Copy guest wide.ves into consumer/src/wide.ves; create
consumer/src/main.ves with:

```vesper
use self::wide::wide;
```

Append the complete original guest lib.ves constants, then:

```vesper
const SENTINEL: u32 = 0xdeadbeef;

fn packed(lo: u64, hi: u64) -> u128 {
    (widen_u128(hi) << 64) | widen_u128(lo)
}

fn checked_add(a: u128, b: u128) -> Option[u128] {
    handle Fail[ArithOverflow] in {
        let result = a + b;
        Option::Some(result)
    } with {
        return v => v,
        raise(_, _) => Option::None,
    }
}

fn checked_sub(a: u128, b: u128) -> Option[u128] {
    handle Fail[ArithOverflow] in {
        let result = a - b;
        Option::Some(result)
    } with {
        return v => v,
        raise(_, _) => Option::None,
    }
}

fn check_pair(a_lo: u64, a_hi: u64, b_lo: u64, b_hi: u64) -> bool {
    let a = packed(a_lo, a_hi);
    let b = packed(b_lo, b_hi);
    let mut fault = SENTINEL;
    let sum = wide(V_ADD, V_CHECK, false, a_lo, a_hi, b_lo, b_hi, inout fault);
    let wrapped = a +% b;
    if packed(sum.lo, sum.hi) != wrapped {
        return false;
    }
    let sum_ok = match checked_add(a, b) {
        Option::Some(v) => fault == SENTINEL && v == wrapped,
        Option::None => fault == V_OVERFLOW,
    };
    if !sum_ok { return false; }

    fault = SENTINEL;
    let difference = wide(V_SUB, V_CHECK, false, a_lo, a_hi, b_lo, b_hi, inout fault);
    let wrapped_sub = a -% b;
    if packed(difference.lo, difference.hi) != wrapped_sub {
        return false;
    }
    let sub_ok = match checked_sub(a, b) {
        Option::Some(v) => fault == SENTINEL && v == wrapped_sub,
        Option::None => fault == V_OVERFLOW,
    };
    if !sub_ok { return false; }

    fault = SENTINEL;
    let sat_sum = wide(V_ADD, V_SATURATE, false, a_lo, a_hi, b_lo, b_hi, inout fault);
    if fault != SENTINEL || packed(sat_sum.lo, sat_sum.hi) != (a +| b) {
        return false;
    }
    let sat_sub = wide(V_SUB, V_SATURATE, false, a_lo, a_hi, b_lo, b_hi, inout fault);
    fault == SENTINEL && packed(sat_sub.lo, sat_sub.hi) == (a -| b)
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
vesper run consumer --fuel 100000000
vesper build consumer -o consumer_bin
./consumer_bin
```

Check returned empty diagnostics; evaluator output 42 and Linux x86_64
native exit 42. The 8-element limb boundary set gives 4,096 ordered
pairs of full-width operands. Each is tested in four actual guest
branches, 16,384 operations total. The real primary `Fail[ArithOverflow]`
handler supplies checked success/failure evidence. The actual guest
wrapped payload is independently compared to primary `+%`/`-%`
even on checked failure. The guest clamped payload is compared to
primary `+|`/`-|`. Fault is reset to a nonzero sentinel before each
relevant operation, and checked for V_OVERFLOW or preservation as
appropriate. This is finite primary compiler differential evidence,
separate from the universal actual emitted guest theorem.
