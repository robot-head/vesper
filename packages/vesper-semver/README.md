# @vesper/semver: source interfaces and release-version policy

`vesper semver` uses this package to compare two source interfaces and
check a release number. `@vesper/tool-semver` handles the command line.
`@vesper/semver-core` reads the two interfaces into a shared word stream and text pool. `compare(in w, in t)` classifies the supported source contracts as `patch`, `minor`, `major` or `unknown` and records issues and required reborrow adapters in `Q`. The comparison is independent of the version numbers. See [package workflows](../../docs/package-workflows.md) for the commands and [Chapter 12](https://vesper-lang.org/docs/chapter-12.html) for the rules.

An interface can supply an inclusive constant range such as
`{"kind":"i64_range","min":0,"max":10}` or its `u64_range` counterpart.
The checker compares endpoints within the same integer type. Inputs are
contravariant, results covariant and `inout` types invariant. Reversed bounds
give `unknown`. For incompatible direct input or result ranges the witness
can name a distinguishing integer. The source exporter does not translate
general predicates into ranges. The comparison uses no SMT solver.

An effect capability can have a constant `ceiling`. Lowering an upper bound
is compatible and raising it is breaking. A bound on only one side of a
retained upper-bound capability gives `unknown`. With
`"grade_relation":"exact"`, the cost must stay equal. Removing the capability
or replacing the exact grade with an upper bound is breaking. An exact grade
without a value gives `unknown`. The checker does not prove inequalities
between symbolic costs.

Check which promises the two exports record. A literal grade can reach the
interface as `ceiling` and `grade_relation`. If the exported rows both omit
the meter, changing its limit can give `patch`. A standalone file export
also omits the package’s `heap_free` mark. For a release, compare two
directory exports made under the same package identity.

`release(in old, in new, classification)` checks the two version strings
against the comparison’s class. The result `R` identifies an invalid old or
new version on a parse error. Otherwise it records the numeric bump and
policy issues. The CLI combines these with the comparison in one report.

## Release policy 1

- The candidate must increase in SemVer precedence. Reports preserve build metadata, but changing only metadata leaves precedence unchanged.
- Patch, minor and major classifications require at least that numeric component increase. Larger bumps are allowed.
- The same rules apply before 1.0.0. A breaking change from `0.4.0` to `0.5.0` fails because the major component stays at zero.
- A prerelease on either side fails the policy.
- An unknown comparison cannot pass, even with a major bump.

An intentional major release can pass the policy with a breaking change.
The nested comparison still lists affected callers and any required
reborrow adapters. The command does not generate wrappers, check binary
compatibility or publish the package.

[`tests/goldens/semver`](../../tests/goldens/semver) replays recorded calls into this package with their expected results (`aspect acceptance test-goldens`).
