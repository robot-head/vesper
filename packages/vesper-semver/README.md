# @vesper/semver: source interfaces and release-version policy

`vesper semver` uses this package to compare two source interfaces and
check a release number. `@vesper/tool-semver` handles the command line.
`@vesper/semver-core` reads the two interfaces into a shared word stream and text pool. `compare(in w, in t)` classifies the supported source contracts as `patch`, `minor`, `major` or `unknown` and records issues and required reborrow adapters in `Q`. The comparison is independent of the version numbers. See [package workflows](../../docs/package-workflows.md) for the commands and [Chapter 12](https://vesper-lang.org/docs/chapter-12.html) for the rules.

## Source contracts

A mode is a usage name or an object with four ordered components.
`usage` is `copy`, `affine` or `linear`. The other components are
`portability` (`portable` or `pinned`), `contention` (`uncontended` or
`contended`) and `order` (`unordered` or `lifo`). A usage name implies
the first alternative on each of those axes. Compare the components
independently, reversing the order for generic bounds.

The file prelude has three built-in declarations with implicit type
bounds. On the binders of `std/core::type::Option`, `std/core::type::Result`
and `std/core::effect::Fail` (including `raise`), the compact `"linear"`
bound denotes `linear`, `pinned`, `contended` and `unordered`. An explicit
four-axis bound keeps its given components. A user declaration follows
the ordinary rule even when its last name is `Fail`.

Calling `Option::is_some` inside a function brings the option methods
into the checked program. Those methods belong to the prelude. Removing
the call preserves the function’s public contract. An extension method
defined by the library on `Option` belongs to that library. A public
signature using a prelude type such as `Box` records its `std/core`
identity, arity and mode in `external_types`.

A compiler-generated type for an ordering model follows the same
rule but keeps the model's package identity. Using `Canonical[Ord, u64]`
only inside a body adds no export. Using it in a public signature
records the brand. A `pub model` declaration has its own export.

A package may use a private `sys` module in a public function body.
Changing a constant there preserves the interface. With `visibility = "pub"` in
the module’s manifest entry, a caller can name the constant directly.
Its type and folded value then belong to the interface.

Check a generic result at the old type arguments. Relaxing the bound on
`T` from `copy` to `linear` in a function returning `T` still gives every
old caller a copyable result. A retained row variable likewise denotes
the caller's original row. An operation that repeats the effect's
binders uses the same arguments. Its local binders and signature must
stay fixed.

A default type argument must still resolve to the same model for an old instantiation.
A default effect row must keep the same capabilities. The exporter
sorts those capabilities and names earlier binders by position, so
reordering entries or renaming a binder preserves the default.
A call uses explicit arguments and inference before filling the remaining
defaults in declaration order. Later defaults can refer to earlier arguments.
For example, a caller of `as_option[T, U = T](in x: T) -> Option[U]` can
supply only `T`. The generated caller binds the result in a local before
returning it, so the return type cannot infer `U` in place of the default.

A method's parameters follow those of its enclosing `impl`. In
`impl [T] Holder[T]`, the method `pick[U = T, r: eff = [Fail[U]]]`
exports three parameters. The default for `U` refers to position zero
and the default row refers to position one. Renaming either type
parameter keeps these references. Requiring portability for `U`
constrains the method argument even if `T` is already portable.
If `pick` returns `Option[U]`, the unannotated `let x = item.pick()`
uses `U = T` and must establish that `T` is portable. In
`let x: Option[u64] = item.pick()`, the result fixes `U` to `u64`
so the bound holds independently of the receiver’s type argument.

The exporter expands aliases in defaults. Given `type Maybe[A] = Option[A];`,
`U = Maybe[T]` and `U = Option[T]` give the same default. Changing the
default to `U = T` removes one layer of `Option` from the result of
`read[T, U = Maybe[T]]() -> Option[U]` when the caller supplies only `T`
and leaves the result unannotated.

Inputs are contravariant and results covariant. An `out` parameter promises
its `ty` on return. An `inout` parameter accepts `ty` and promises
`output_ty`, which defaults to `ty`. Projections may narrow except for
`out`, which must initialize the same selection. A whole-place argument
uses the parameter's selection. An explicit tree at the call site has
to match the parameter exactly. Use `--caller` to check a client that
spells out its tree. It can lose that spelling even when a narrower
borrow preserves disjointness.

An inclusive range such as `{"kind":"i64_range","min":0,"max":10}` or its
`u64_range` counterpart compares by endpoints within the same integer type.
Reversed bounds give `unknown`. A direct range witness can name a
distinguishing integer.

The `requires` and `ensures` arrays are conjunctions. An atom
`{"lhs":1,"rhs":2,"bound":"0"}` means that column 1 minus column 2 is
at most zero. Column 0 is the origin, 1 the result, and each parameter
has an incoming and outgoing column starting with 2 and 3. This atom
therefore says `result <= first_argument`. A clause can also be
`{"any":[...atoms...]}`, a nonempty disjunction. Sundance checks
implication under the old inputs, including the integer domains and
definedness of checked offsets. A failed implication supplies an
assignment. Unsupported predicates or exhausted case splits give
`unknown`.

The input check uses only incoming values. A candidate that returns
`never` still has to accept every old input, even though no successful
return can violate the old postcondition. When the checker cannot
match the domains needed by an implication, the comparison gives
`unknown`.

A word clause such as `{"word":"$2 1 & 0 =="}` tests whether the first
input is even. Tokens are separated by one space. Operators follow their
operands. A column token `$k` takes its width and signedness from the
function signature. Precondition columns must name inputs and a
postcondition can also use the result or an updated place. Integer
literals are decimal with an optional minus sign and a magnitude that
fits in a `u64`. Boolean constants are `true` and `false`.

The reader accepts comparisons, `!`, `&&`, `||`, `~`, `&`, `|`, `^`,
`neg`, `+`, `-`, `*`, `/`, `%`, `+%`, `-%`, `*%`, `+|`, `-|`, `<<%` and
`>>%`. The word and integer clauses share one Sundance query. Checked
operations must be defined when evaluated. A short-circuited operand
places no such requirement on the input. The checker replays the
circuit after each simplification of a satisfying assignment. A
malformed clause, an unsupported operation at the specified width or
an exhausted query budget gives `unknown`.

The optional `proof_only_post` flag identifies a standalone verification
promise. Replacing a postcondition the caller can use at type checking
time with a verifier-only promise breaks that use. A generated caller
for the latter returns the Boolean test. A caller for an ordinary
refinement can require the test to produce `true`.

A capability's `ceiling` can be a number, a vector of nonnegative
coefficients or a pair of vectors for work and span. The first entry
is the fixed charge. Each following entry is the coefficient of one
parameter in declaration order. Omitted trailing entries are zero.
For example, `[1,2]` means `2 * n + 1` for a first parameter `n: u8`.
The maximum is 511. For a slice the same coefficient multiplies its
length, which has no finite maximum in the grade model.

The comparison tests the new upper bound at every input in the old
parameter domains. A scalar limit covers both work and span. A pair
must satisfy each limit separately. A bound on only one side of a
retained capability gives `unknown`. With `"grade_relation":"exact"`,
the cost must stay equal. The exporter infers the value of `@ exact`
from the checked body. Removing an exact charge breaks the contract.
Switching between equality and an upper bound in either direction
also breaks it, even when the two amounts agree. An exact grade
without a value gives `unknown`.

A named constant in an affine bound contributes its folded value.
File and directory exports preserve checked resource grades and
`heap_free` before lowering. A directory can also inherit a package
ceiling. For a release, compare two directory exports under the same
package identity.

## Enums

The `variants` map stores each positional payload as an array and each
named payload as a field map. Field order in a map is immaterial. Renaming
a field or changing a named field to a positional one breaks callers.
A closed enum keeps its variant set. An `open enum` permits additional
variants if the old wildcard can handle their payloads. A downstream
match needs a wildcard even if it names all the current variants.

A generic enum already takes on the restrictions of its type arguments.
Adding another field of type `T` leaves that contribution unchanged at
every old instantiation. A new linear field independent of `T` can still
take away the right to discard a value.

## Written declarations

A `signature` declaration compares by equality. Its normalized text
retains trait bounds, mixed access modes on projected fields, tensor
dimensions and default arguments. For example, changing
`budget.{inout work, cap}` to `budget.{work, inout cap}` transfers write
access to a different field. Reordering the branches while leaving
`inout` on `work` preserves the signature. A local `use model` inside
the function body leaves the declared model identity alone.

A public trait retains the mode bounds on its parameters and the mode
annotations on its methods. Consider the change from
`Stage[T: mod pinned]` to `Stage[T: mod portable]`. The two declarations
can have identical method lists. An implementation of `Stage[Local]` for
a pinned `Local` still breaks. The report gives `SV-Signature` and can
express the old requirement as a generic caller.

```vesper
fn semver_witness[T0: mod linear, Client: Stage[T0]](in item: Client) {}
```

The caller makes no portability promise for `T0`. Checking it against the
second declaration produces `E1596`. Renaming a parameter or reordering
its bounds preserves the signature.

A field can change which type arguments a record accepts even when the
record stays pinned. Consider this declaration.

```vesper
pub struct Slot[T] { prior: u64 @ pinned, next: T @ pinned }
```

Changing `next` to `T @ portable` rules out `Slot[Local]` for a pinned
`Local`. The exporter keeps the modes on both fields. The comparison
reports `major` under `SV-Signature`. Checking the generated constructor
against the changed declaration produces `E0105`. Reordering the fields
or renaming `T` preserves the signature.

A generator exposes its parameters, yield type and effect row. The
exporter resolves an omitted yield type before recording the signature.
An inherent method numbers the enclosing impl's parameters before its
own, so renaming either binder preserves the contract. A saved signature
with `yields _` or an unbound receiver argument gives `unknown`. Export
the source again to recover the missing type information.

Private frames, their continuation enums and compiler-generated methods
stay out of the comparison, including when a saved interface lists them.
The checker identifies frames by their reserved state field and follows
that field to the continuation. A similar public name stays visible.

A saved written baseline can match a structured candidate by its
complete spelling. The checker recognizes public records, enums and functions
without binders. It compares primitive, tuple and qualified named types,
ordinary parameters and empty or foreign-library rows including
`!Alloc`. A separate result restriction, predicate, projection, grade
or changed foreign capability prevents the match. A bare local name must
resolve to the same package, and a receiver must belong to the type
named by the method path. A structured baseline keeps
its independent obligations and requires a structured candidate.

A public type alias records the expanded target with positional type
parameters. A public constant records its declared type and any integer
or Boolean value that the compiler folds for use in patterns. A caller
can also use a nonnegative integer as an array length. Both
`pub const SIZE: u64 = 3;` and `pub const SIZE: u64 = 1 + 2;` give the
signature `const u64 = 3`. Value enum members have their own paths,
such as `@test/lib::const::State::Ready`. For other initializers, the
interface promises the declared type.

A `wire struct` keeps the layout checked by `@vesper/check-tensor-types`.
The signature records each field at its byte offset, including explicit
padding and the layouts of nested records. Reordering two four-byte
fields or changing `u32be` to `u32le` is a breaking change (`E0720`).

## Evidence

Every breaking issue describes a use in `caller_witness`. When the
baseline declaration and the obligation have a supported source form,
`caller_source` gives a Vesper client for that issue. For a failed
implication, its literals come from the same checked assignment as the
diagnostic. If a resource ceiling uses the same input, the caller uses
the literal in its own ceiling too. To demonstrate an increased charge
on a variable input, the caller keeps the baseline `where` condition.
Example generation is bounded and has no effect on the
classification. A contract can weaken even if the two bodies behave
identically on the example.

For a short export path such as `api::f`, the example imports `f` from
a sibling module with `use self::api::f;`. A package path such as
`@test/lib::fn::f` gives `use @test/lib::f;`. A standalone file export
includes the prelude and the example calls `f` in the same file.
A prelude name can mask a removal. The example for a local copyable
`Box` uses its argument twice. The prelude's affine `Box` can be consumed
at most once. A client requiring only `Stream[u64]` can still compile
when the prelude supplies the same trait. In that case the report
records a missing export and two successful caller checks.

For a method such as `Reader::size`, the example imports `Reader`
and qualifies the call with the type name. To show that a free
function is missing, a client can re-export it with `pub use` even if
a parameter has a private type. A package name such as
`@test/match-struct` is written `@test/r#match-r#struct` in the
import. The manifest uses the original spelling.

For a conformance to a trait in another module, the example uses the
qualified trait and type names in a generic bound and a call. Selecting
a named model also requires `use model`. If the type is private, the
report can describe the missing conformance even when the caller
cannot name the type directly.

A reaper runs implicitly. When the library exports a constructor for
the ticket and its escrow places, the example obtains a ticket and
uses `?` before returning it. The error path needs the reaper and its
resource budget. Removing the reaper can leave a linear ticket live,
and raising the cost can exceed the old caller's budget.

Use `vesper semver old.ves new.ves --caller client.ves --json` for a
compiler-checked example. An `SV-Caller` issue needs a successful baseline
and a candidate diagnostic in the unchanged caller. For package roots
the client imports the package as a downstream dependency. A caller
can also import types or effects from its direct or transitive local
path dependencies. The check follows nonoptional dependencies and
pins each import to its package version and directory. An import that
the candidate drops keeps its baseline pin.
For target-specific sources, `--target` selects the same package
directories for interface export, caller checks and native builds.

`vesper semver --abi old.o new.o --json` checks the source contracts and
native layouts in objects built with `vesper build --lib --embed-abi`.
A record covers the object bytes and identifies the target. The command
checks the external symbols and the private record before comparing
the declarations. A build's provenance is a separate assumption.
See [package workflows](../../docs/package-workflows.md) for reproducible
builds, producer-supplied export lists and comparisons against saved interfaces.

## Release numbers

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
reborrow adapters. A release decision leaves adapter generation and
publication to the maintainer.

[`tests/goldens/semver`](../../tests/goldens/semver) replays recorded calls into this package with their expected results (`aspect acceptance test-goldens`).
