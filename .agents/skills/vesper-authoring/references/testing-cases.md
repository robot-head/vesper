# Parameterized boundary tests and execution evidence

Prefer a `test` block with named `// @case` rows when a set of inputs must exercise the same assertion. Each row is an independent call to its following test function. Put the argument expressions in the row, including call-site modes such as `in` for a borrowed `Str`. The test function must compare the actual result with an independently chosen expectation; avoid approving a changed overflow policy, a missing input, or a weakened ownership obligation by changing the expected value to match the implementation.

Save this complete standalone example as `cases.ves`:

```vesper
fn double(n: u64) -> Option[u64] {
    handle Fail[ArithOverflow] in {
        Option::Some(n * 2)
    } with {
        return value => value,
        raise(_, _) => Option::None,
    }
}

fn first_byte(in text: Str) -> Option[u8] {
    text.try_byte_at(0)
}

test {
    // @case zero(0, Option::Some(0))
    // @case ordinary(21, Option::Some(42))
    // @case last_success(9223372036854775807, Option::Some(18446744073709551614))
    // @case overflow(9223372036854775808, Option::None)
    fn test_checked_double(value: u64, expected: Option[u64]) -> bool {
        double(value) == expected
    }

    // @case empty(in "", Option::None)
    // @case ascii(in "A", Option::Some(65))
    // @case multibyte(in "é", Option::Some(195))
    fn test_first_byte(in text: Str, expected: Option[u8]) -> bool {
        first_byte(in text) == expected
    }
}
```

The checked doubling cases use the last representable doubled input and the first overflowing input, not just ordinary values. The failure handler maps the typed overflow to `Option::None`; valid zero must remain `Option::Some(0)`. The borrowed string example tests an empty slice, ASCII, and a multibyte UTF-8 string. It tests byte indexing, not Unicode scalar indexing.

## Run and inspect the actual outcomes

```text
vesper check cases.ves --json
vesper fmt --check cases.ves
vesper lint cases.ves --json
vesper test cases.ves --fail-not-run --json
vesper test cases.ves --filter test_checked_double::overflow --fail-not-run --json
vesper test cases.ves --filter test_first_byte --fail-not-run --json
```

Look for `total: 7`, `failed: 0`, `passed: true`, and the actual seven named row results in the complete unfiltered report. The first filtered command should run exactly one case, `test_checked_double::overflow`; the second should run the three named byte cases. Never describe a successful command as evidence that an intended case executed unless the expected case name and result appear. A nonexistent filter such as `does_not_exist` returns an error with `passed: false` on the pinned bootstrap compiler, rather than a seven-case report.

Use `--fail-not-run` when supported, but still inspect the engine and outcome of every row. On the bootstrap4 stage3-ddc compiler, even an explicit `--engines all` runs these rows only on the evaluator and warns that JIT runs and object checks are not implemented (#6606). An evaluator-only report is not native or Wasm evidence. Exercise the actual affected backend separately when the change requires it.

For a negative control, use a separate scratch copy of the same test:
- Change `n * 2` to `n *% 2`. The exact named overflow row must fail; the three admitted arithmetic cases and byte cases must still pass.
- Change `text.try_byte_at(0)` to `text.try_byte_at(1)`. The ASCII and multibyte rows must fail; the empty row must still pass.

Run the complete suite and specifically the failing selected row for the arithmetic mutant. A rejected mutation establishes only sensitivity to that particular change; it does not prove every implementation or case correct. Keep the original test and source unchanged when reporting these negatives.

See the production named cases in `packages/vesper-std/core/src/option.ves` and `packages/vesper-prism-h3/src/varint.ves` for additional source anchors, including typed Option values, multiple arguments, and borrowed strings. Use the repository's actual package, target, and engine acceptance conditions for real changes.
