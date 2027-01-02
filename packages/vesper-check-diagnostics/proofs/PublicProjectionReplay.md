# Public source/lowered argument replay — Chapter 1 item 7

This finite boundary connects actual checked source projections, direct local
binding occurrences, and the actual emitted Place IR arguments to the
binary-product model's `BorsOK`, `AllCompat`, and `TyS.call`. It does not
prove that every source program determines a valid PCG, actual heap
representation, version advancement or arbitrary reborrowing. In particular
the public IR omits the internal packed per-projection permission stream.
The model's full-root and resolved-signature premises remain explicit.

## Exact tools and source

- Main source/model: `3992a8b5a015c95759ac22b2f95da9dfec8a0957`.
- `lean/MetatheoryPlaces.lean` Git blob
  `3aeca58034d2f29c7e86c72228349c92200400f8`.
- Official bootstrap-vesper-4 (stage3-ddc), release target
  `8d49ce537fdc83b0f9ee1f9140ad4e4e300a0026`, Linux archive SHA-256
  `ecca1b5da4fbec45fdc50794e7cdf534e6289aac01f1987c1f518e6a9a44893d`,
  executable SHA-256
  `9221ead24b110205e5bc3f95bb6f670cf85be9a3c60835004060acae90adec38`.
- Lean 4.37.1, release commit `6be762c4573d467cf3159beda61a8e74cc269a36`;
  actual `MetatheoryPlaces.olean` built from the exact above model.
  `PublicProjectionReplay.lean` ran with `--trust=0`: 27 audited theorems,
  no warnings or errors, only standard `propext, Classical.choice,
  Quot.sound` (some equations need none).

The relevant source blobs were verified at both the pinned executable's
source and main, which differ:

| File | Bootstrap-4 Git blob | Main Git blob |
| --- | --- | --- |
| `packages/vesper-cli/src/tool_facts.ves` | c6f46309b19868956cc9d8012914159da7e1ee9a | 929ae06ed672bf8f9b0a114f5e7aebcba24ccf06 |
| `packages/vesper-check-lower-input/src/chroma.ves` | 5391f92fb7ce2b639bd3e10a9ce5cf834fc1c00b | d37b908b2cfdd024adeca8f6ca22ec36d4d913bd |
| `packages/vesper-cli/src/tool_facts_lint.ves` | 8efeb4d6ef7154c7bfbdedffb9e3d015a48b213c | 3ddf56b7a4d32c22c0254836348efe50fb31c3a6 |
| `packages/vesper-place-ir/src/json.ves` | 1dfcfb20a3500b0e95be3c4b6ed22803b56642f2 | afa8d7cb1c2a421b7a687b6906885c4e5b4402f3 |
| `packages/vesper-check-lower-input/src/lint_input.ves` | 1a61ea7539d7f9ddf2915c53a37f4a27b8a4f08c | e712292b30c2b66ef41be8de7a6e8323d0db14ce |

Main source locks for the internal, **not** directly observed packed-mode path:
`projections.ves` adc73ca1bf06af512080977864bcf2743769aa68,
`place-ir-lower/src/lower.ves` 35878f23fe501a34040244f3259e71e0b6d445af,
`check-lower-input/src/ircheck.ves` 5714180db6f0d4bd123d20d028d6fdc48f748b4f,
`ir-check/src/lib.ves` 09f3c81784d80ac98af48827440bb15a685ad323.

## Actual outcomes

The six accepted cases below all returned clean `check --json` (`[]`),
evaluator result 42, raw Place IR JSON (`--no-opt`), optimized IR JSON,
unannotated Chroma checked facts and lint facts. Neither JIT nor native
runtime nor current-main compiler rebuild was claimed.

| Case | Observed result |
| --- | --- |
| copy | 42; three declared mixed paths, written branch order reversed |
| copy_shadow | 42; inner slot is different from outer slot, later three reads target outer |
| postmove | 42; copy product inside linear holder borrowed, then holder destructured and ticket sunk |
| linear | 42; **homogeneous** projected linear root subsequently sunk |
| shadow_consumed | 42; same-name holders consumed before rebinding, both distinct slots |
| equal_copy | 42; equal-valued subproducts copied from same seed, exchange equal leaves, write only left.a, verify right.a and both untouched fields |
| shadow | E0302: live linear holder shadow would discard unconsumed binding |
| wrong_mode | E0308 |
| duplicate | E0308 |
| shared_write | E0307 |
| overlap | E0301 (two rows) |
| nested_array | generic pinned unsupported; Chroma fallback, no checked facts; lint declined |
| contract_13, contract_14 | both generic pinned unsupported; Chroma/lint declined, no stale-vs-sibling source distinction established |
| use_after, use_after_linear | generic pinned unsupported; no ownership diagnostic claim |

Chroma `--annotations` is unknown on this pinned executable (exit 1).
Unannotated Chroma's `linear_bindings` provides the lexical mint and use
spans from its scoped binding walker. Its `discharge` is the last recorded
occurrence heuristic (not a PCG consumption witness). The observed actual
`Sink` Read and Call, or actual destructuring Bind, were checked
independently before identifying a source occurrence as a sink. It is not
a direct observation of core checker's `ex_site` table.

Lint's declaration and written argument JSON exposes the actual
`projection_passes`/branch annotation pairs. Its access rows in the
implementation are built from the **uniform** Read pass and must not be
mistaken for per-projection packed permissions. For the mixed case
the formal list is
`[(first,Inout),(nested.second,Inout),(nested.guard,In)]`;
the source argument list is
`[(nested.guard,In),(nested.second,Inout),(first,Inout)]`.
The raw IR contains the formal **path order** and uniform Inout, with no
individual mode words. The exact permutation and source mode evidence is
therefore a public checked-source observation, not a packed-mode
correspondence proof. The rejected modes, overlapping paths and shared
mutation controls are the independent public checker evidence.

## Exact source-to-IR joins

The following source and Place IR spans are byte offsets, half-open.
`mint` is the source Let binding and actual lowered simple Bind pattern
span, `root` is the actual lowered fresh slot name. The source full
argument span matches the Read, and its call span matches the Call.
Actual Read.dest equals the argument value; read root/path equals
Call.args.place.root/path. The local oracle asserted unique matches,
source root name/spelling, the source branch (path,pass) permutation of
the callee declaration, and exact raw IR declaration order for projected
paths. Where Chroma reports a linear mint/use, the oracle joined the
source root occurrence and actual sink span to that same mint.
The constructor token Bind in postmove is a nested pattern, separately
verified below rather than a simple Let mint.

| Case | Call | Mint | Fresh slot | Root use | Read span | Call span | Dest/argument value | Pass | Base path |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| copy | edit | 397..398 | `$slot5_x` | 469..470 | 469..470 | 464..520 | 7 | Inout | <root> |
| copy_shadow | edit | 494..495 | `$slot12_x` | 570..571 | 570..571 | 565..621 | 14 | Inout | <root> |
| postmove | edit | 541..542 | `$slot8_h` | 659..660 | 659..665 | 654..715 | 10 | Inout | pair |
| postmove | finish | — | `$slot14_token` | 780..785 | 780..785 | 768..786 | 16 | Sink | <root> |
| linear | edit | 834..835 | `$slot8_x` | 957..958 | 957..958 | 952..1022 | 10 | Inout | <root> |
| linear | discharge | 834..835 | `$slot8_x` | 1046..1047 | 1046..1047 | 1031..1048 | 12 | Sink | <root> |
| shadow_consumed | edit | 744..745 | `$slot8_h` | 862..863 | 862..868 | 857..918 | 10 | Inout | pair |
| shadow_consumed | discharge | 744..745 | `$slot8_h` | 951..952 | 951..952 | 936..953 | 12 | Sink | <root> |
| shadow_consumed | edit | 967..968 | `$slot24_h` | 1085..1086 | 1085..1091 | 1080..1141 | 26 | Inout | pair |
| shadow_consumed | discharge | 967..968 | `$slot24_h` | 1174..1175 | 1174..1175 | 1159..1176 | 28 | Sink | <root> |
| equal_copy | exchange | 239..240 | `$slot8_p` | 296..297 | 296..304 | 281..322 | 10 | Inout | left.a |
| equal_copy | exchange | 239..240 | `$slot8_p` | 312..313 | 312..321 | 281..322 | 11 | Inout | right.a |

- The outer copy-shadow mint is 397..398 (`$slot5_x`); the inner
  mint 494..495 is `$slot12_x`. The mixed Call reads only inner.
  The three later outer root Reads remain on `$slot5_x`.
- Postmove's `$slot8_h` actual whole Sink Read 750..751, dest 12,
  is the input of actual Holder destructuring Bind. That Bind's token
  field pattern has span 740..745 and `$slot14_token`. Actual Sink Read
  780..785, dest 16, is the argument of `finish` at 768..786.
- Both shadowed linear holders have distinct Chroma mint rows and
  distinct actual fresh slots, two occurrences each. First whole Sink
  is 951..952, precedes second mint 967..968; second whole Sink
  is 1174..1175. No simultaneous live-linear shadowing is inferred.
- Equal-copy construction uses two actual seed Reads (dest 5 and 6)
  from `$slot3_seed` feeding separate `left` and `right` fields in
  Root Data dest 7. Exchange reads `left.a` and `right.a` as distinct
  places of the same `$slot8_p` into arguments 10 and 11. Afterward the
  sole Write (328..341) targets `$slot8_p.left.a`. Raw IR reads back
  `left.a,right.a,left.b,right.b` separately; optimized IR forwards
  just the left.a read. The evaluator result 42 checks right.a remains
  11 and both sibling fields remain 28 despite equality of initial
  subproducts. This is source-level observable non-aliasing, not an
  actual heap allocation/address proof.

The finite mappings in Lean use the declared field order of the concrete
binary records:
`Root = pair nat (pair nat nat)`; `Holder = pair Root hdl` with a
source Ticket abstracted to hdl; the homogeneous linear root maps to
`pair nat (pair nat (pair nat hdl))`; equal-copy `Root = pair (pair nat
nat) (pair nat nat)`. No arbitrary n-ary, numeric-index or representation
mapping is asserted. Lean proves the path conversion, associated
permissions, pairwise compatibility, resolved fields under explicit
initialized root, and the actual model's `TyS.call` conditional on the
callee's signature. It also proves the unused linear sibling lies
outside projected places, and the whole-sink typing under the explicit
full-root/callee-sink premises. It does not establish general source
root initialization or physical occurrence representation (distinct
obligations in #7802).

## Replay

Extract the exact source blocks below into the indicated names with the
final LF preserved. Run the official pinned executable as `VESPER`:
```sh
"$VESPER" check --json copy.ves
"$VESPER" run copy.ves
"$VESPER" emit copy.ves --emit ir --no-opt > copy.raw.ir.json
"$VESPER" tool-facts chroma --source copy.ves --out copy.chroma.json
printf '%s\n' "$PWD/copy.ves" > source-list.txt
"$VESPER" tool-facts lint --source source-list.txt --out copy.lint.json
```
Repeat with each source name. For declined/refused source, keep the exit
status, stdout and stderr; a Chroma fallback object is not checked facts.
For each successful case, compare source declaration/written modes in
lint JSON `programs[0].facts.functions`, mint/use spans in Chroma
`facts.linear_bindings`/hovers, and the actual raw IR
`functions.main.blocks[].instructions[]` as described in the exact table.
For the optimized contrast, omit `--no-opt`. From repo root, compile main
model (if not already compiled) and then check the Lean proof:
```sh
mkdir -p /tmp/public-projection-lean
lean --trust=0 -o /tmp/public-projection-lean/MetatheoryPlaces.olean lean/MetatheoryPlaces.lean
LEAN_PATH=/tmp/public-projection-lean lean --trust=0 packages/vesper-check-diagnostics/proofs/PublicProjectionReplay.lean
```

The two versioned source inputs are taken exactly from
[StableVersionPublicReplay.md](https://github.com/robot-head/vesper/blob/936af7ff8d8534b8ab9ee26d810641d3a4aea7e2/packages/vesper-check-diagnostics/proofs/StableVersionPublicReplay.md)
(#12463). The equal-copy case is a source boundary control for the
occurrence representation issue addressed by #12464. Neither PR is
imported by this Lean file.

## Exact Vesper source fixtures

### copy.ves

```vesper
copy struct Side { guard: u64, second: u64 }
copy struct Root { first: u64, nested: Side }

fn exchange(inout left: u64, inout right: u64) {
    let saved = left;
    left = right;
    right = saved;
}

fn edit(r.{inout first, inout nested.second, nested.guard}: Root) {
    if r.nested.guard == 3 {
        exchange(inout r.first, inout r.nested.second);
    }
}


fn main() -> u64 {
    let mut x = Root { first: 11, nested: Side { guard: 3, second: 42 } };
    edit(x.{nested.guard, inout nested.second, inout first});
    if x.first == 42 && x.nested.second == 11 && x.nested.guard == 3 {
        42
    } else {
        0
    }
}
```

### postmove.ves

```vesper
copy struct Side { guard: u64, second: u64 }
copy struct Root { first: u64, nested: Side }
linear struct Ticket { value: u64 }
struct Holder { pair: Root, token: Ticket }

fn exchange(inout left: u64, inout right: u64) {
    let saved = left;
    left = right;
    right = saved;
}
fn edit(r.{inout first, inout nested.second, nested.guard}: Root) {
    if r.nested.guard == 3 { exchange(inout r.first, inout r.nested.second); }
}
fn finish(sink ticket: Ticket) -> u64 { let Ticket { value } = ticket; value }
fn main() -> u64 {
    let mut h = Holder { pair: Root { first: 11, nested: Side { guard: 3, second: 42 } }, token: Ticket { value: 20 } };
    edit(h.pair.{nested.guard, inout nested.second, inout first});
    let Holder { pair, token } = h;
    let item = finish(sink token);
    if pair.first == 42 && pair.nested.second == 11 && pair.nested.guard == 3 && item == 20 { 42 } else { 0 }
}
```

### shadow.ves

```vesper
copy struct Side { guard: u64, second: u64 }
copy struct Root { first: u64, nested: Side }
linear struct Ticket { value: u64 }
struct Holder { pair: Root, token: Ticket }

fn exchange(inout left: u64, inout right: u64) {
    let saved = left;
    left = right;
    right = saved;
}
fn edit(r.{inout first, inout nested.second, nested.guard}: Root) {
    if r.nested.guard == 3 { exchange(inout r.first, inout r.nested.second); }
}
fn finish(sink ticket: Ticket) -> u64 { let Ticket { value } = ticket; value }
fn discharge(sink h: Holder) -> bool {
    let Holder { pair, token } = h;
    let value = finish(sink token);
    pair.first == 42 && pair.nested.second == 11 && pair.nested.guard == 3 && value == 20
}
fn main() -> u64 {
    let mut h = Holder { pair: Root { first: 11, nested: Side { guard: 3, second: 42 } }, token: Ticket { value: 20 } };
    let inner = {
        let mut h = Holder { pair: Root { first: 11, nested: Side { guard: 3, second: 42 } }, token: Ticket { value: 20 } };
        edit(h.pair.{nested.guard, inout nested.second, inout first});
        discharge(sink h)
    };
    edit(h.pair.{nested.guard, inout nested.second, inout first});
    let outer = discharge(sink h);
    if inner && outer { 42 } else { 0 }
}
```

### linear.ves

```vesper
linear struct Ticket { value: u64 }
struct Payload { second: u64, ticket: Ticket }
struct Side { guard: u64, payload: Payload }
struct Root { first: u64, nested: Side }

fn exchange(inout left: u64, inout right: u64) {
    let saved = left;
    left = right;
    right = saved;
}

fn edit(inout r.{first, nested.payload.second, nested.guard}: Root) {
    if r.nested.guard == 3 {
        exchange(inout r.first, inout r.nested.payload.second);
    }
}

fn finish(sink ticket: Ticket) -> u64 {
    let Ticket { value } = ticket;
    value
}

fn discharge(sink x: Root) -> bool {
    let Root { first, nested } = x;
    let Side { guard, payload } = nested;
    let Payload { second, ticket } = payload;
    let value = finish(sink ticket);
    first == 42 && second == 11 && guard == 3 && value == 20
}

fn main() -> u64 {
    let mut x = Root { first: 11, nested: Side { guard: 3, payload: Payload { second: 42, ticket: Ticket { value: 20 } } } };
    edit(x.{inout nested.guard, inout nested.payload.second, inout first});
    if discharge(sink x) { 42 } else { 0 }
}
```

### wrong_mode.ves

```vesper
copy struct Side { guard: u64, second: u64 }
copy struct Root { first: u64, nested: Side }

fn exchange(inout left: u64, inout right: u64) {
    let saved = left;
    left = right;
    right = saved;
}

fn edit(r.{inout first, inout nested.second, nested.guard}: Root) {
    if r.nested.guard == 3 {
        exchange(inout r.first, inout r.nested.second);
    }
}


fn main() -> u64 {
    let mut x = Root { first: 11, nested: Side { guard: 3, second: 42 } };
    edit(x.{inout nested.guard, nested.second, inout first});
    if x.first == 42 && x.nested.second == 11 && x.nested.guard == 3 {
        42
    } else {
        0
    }
}
```

### duplicate.ves

```vesper
copy struct Side { guard: u64, second: u64 }
copy struct Root { first: u64, nested: Side }

fn exchange(inout left: u64, inout right: u64) {
    let saved = left;
    left = right;
    right = saved;
}

fn edit(r.{inout first, inout nested.second, nested.guard}: Root) {
    if r.nested.guard == 3 {
        exchange(inout r.first, inout r.nested.second);
    }
}


fn main() -> u64 {
    let mut x = Root { first: 11, nested: Side { guard: 3, second: 42 } };
    edit(x.{nested.guard, inout nested.second, inout nested.second});
    if x.first == 42 && x.nested.second == 11 && x.nested.guard == 3 {
        42
    } else {
        0
    }
}
```

### shared_write.ves

```vesper
copy struct Side { guard: u64, second: u64 }
copy struct Root { first: u64, nested: Side }

fn exchange(inout left: u64, inout right: u64) {
    let saved = left;
    left = right;
    right = saved;
}

fn edit(r.{inout first, inout nested.second, nested.guard}: Root) {
    r.nested.guard = 3; if r.nested.guard == 3 {
        exchange(inout r.first, inout r.nested.second);
    }
}


fn main() -> u64 {
    let mut x = Root { first: 11, nested: Side { guard: 3, second: 42 } };
    edit(x.{nested.guard, inout nested.second, inout first});
    if x.first == 42 && x.nested.second == 11 && x.nested.guard == 3 {
        42
    } else {
        0
    }
}
```

### overlap.ves

```vesper
copy struct Side { guard: u64, second: u64 }
copy struct Root { first: u64, nested: Side }

fn exchange(inout left: u64, inout right: u64) {
    let saved = left;
    left = right;
    right = saved;
}

fn edit(r.{inout first, inout nested.second, nested.guard}: Root) {
    if r.nested.guard == 3 {
        exchange(inout r.first, inout r.first);
    }
}


fn main() -> u64 {
    let mut x = Root { first: 11, nested: Side { guard: 3, second: 42 } };
    edit(x.{nested.guard, inout nested.second, inout first});
    if x.first == 42 && x.nested.second == 11 && x.nested.guard == 3 {
        42
    } else {
        0
    }
}
```

### use_after.ves

```vesper
copy struct Side { guard: u64, second: u64 }
copy struct Root { first: u64, nested: Side }
linear struct Ticket { value: u64 }
struct Holder { pair: Root, token: Ticket }

fn exchange(inout left: u64, inout right: u64) {
    let saved = left;
    left = right;
    right = saved;
}
fn edit(r.{inout first, inout nested.second, nested.guard}: Root) {
    if r.nested.guard == 3 { exchange(inout r.first, inout r.nested.second); }
}
fn finish(sink ticket: Ticket) -> u64 { let Ticket { value } = ticket; value }
fn discharge(sink h: Holder) -> bool {
    let Holder { pair, token } = h;
    let value = finish(sink token);
    pair.first == 42 && pair.nested.second == 11 && pair.nested.guard == 3 && value == 20
}
fn main() -> u64 {
    let mut h = Holder { pair: Root { first: 11, nested: Side { guard: 3, second: 42 } }, token: Ticket { value: 20 } };
    let inner = {
        let mut h = Holder { pair: Root { first: 11, nested: Side { guard: 3, second: 42 } }, token: Ticket { value: 20 } };
        edit(h.pair.{nested.guard, inout nested.second, inout first});
        discharge(sink h)
    };
    edit(h.pair.{nested.guard, inout nested.second, inout first});
    let outer = discharge(sink h);
    if inner && outer && discharge(sink h) { 42 } else { 0 }
}
```

### equal_copy.ves

```vesper
copy struct Pair { a: u64, b: u64 }
copy struct Root { left: Pair, right: Pair }
fn exchange(inout a: u64, inout b: u64) {
    let saved = a;
    a = b;
    b = saved;
}
fn main() -> u64 {
    let seed = Pair { a: 11, b: 28 };
    let mut p = Root { left: seed, right: seed };
    exchange(inout p.left.a, inout p.right.a);
    p.left.a = 42;
    if p.left.a == 42 && p.right.a == 11 && p.left.b == 28 && p.right.b == 28 { 42 } else { 0 }
}
```

### nested_array.ves

```vesper
copy struct Root { left: [u64; 2], right: [u64; 2] }
fn exchange(inout a: u64, inout b: u64) {
    let saved = a;
    a = b;
    b = saved;
}
fn main() -> u64 {
    let mut p = Root { left: [11, 28], right: [42, 9] };
    exchange(inout p.left[0], inout p.right[0]);
    if p.left[0] == 42 && p.right[0] == 11 && p.left[1] == 28 && p.right[1] == 9 { 42 } else { 0 }
}
```

### contract_13.ves

```vesper
struct Pair { a: u8, b: u8 } fn read(inout a: u8 ~> { n: u8 | n == a }, in b: u8) {} fn main() -> { n: u8 | n == 3 } { let mut p = Pair { a: 3, b: 4 }; read(inout p.a, { p.a = 7; 1u8 }); p.a }
```

### contract_14.ves

```vesper
struct Pair { a: u8, b: u8 } fn read(inout a: u8 ~> { n: u8 | n == a }, in b: u8) {} fn main() -> { n: u8 | n == 3 } { let mut p = Pair { a: 3, b: 4 }; read(inout p.a, { p.b = 7; 1u8 }); p.a }
```

### shadow_consumed.ves

```vesper
copy struct Side { guard: u64, second: u64 }
copy struct Root { first: u64, nested: Side }
linear struct Ticket { value: u64 }
struct Holder { pair: Root, token: Ticket }

fn exchange(inout left: u64, inout right: u64) {
    let saved = left;
    left = right;
    right = saved;
}
fn edit(r.{inout first, inout nested.second, nested.guard}: Root) {
    if r.nested.guard == 3 { exchange(inout r.first, inout r.nested.second); }
}
fn finish(sink ticket: Ticket) -> u64 { let Ticket { value } = ticket; value }
fn discharge(sink h: Holder) -> bool {
    let Holder { pair, token } = h;
    let value = finish(sink token);
    pair.first == 42 && pair.nested.second == 11 && pair.nested.guard == 3 && value == 20
}
fn main() -> u64 {
    let mut h = Holder { pair: Root { first: 11, nested: Side { guard: 3, second: 42 } }, token: Ticket { value: 20 } };
    edit(h.pair.{nested.guard, inout nested.second, inout first});
    let outer = discharge(sink h);
    let mut h = Holder { pair: Root { first: 11, nested: Side { guard: 3, second: 42 } }, token: Ticket { value: 20 } };
    edit(h.pair.{nested.guard, inout nested.second, inout first});
    let inner = discharge(sink h);
    if inner && outer { 42 } else { 0 }
}
```

### copy_shadow.ves

```vesper
copy struct Side { guard: u64, second: u64 }
copy struct Root { first: u64, nested: Side }

fn exchange(inout left: u64, inout right: u64) {
    let saved = left;
    left = right;
    right = saved;
}

fn edit(r.{inout first, inout nested.second, nested.guard}: Root) {
    if r.nested.guard == 3 {
        exchange(inout r.first, inout r.nested.second);
    }
}


fn main() -> u64 {
    let mut x = Root { first: 11, nested: Side { guard: 3, second: 42 } };
    let inner = {
        let mut x = Root { first: 11, nested: Side { guard: 3, second: 42 } };
        edit(x.{nested.guard, inout nested.second, inout first});
        x.first == 42 && x.nested.second == 11 && x.nested.guard == 3
    };
    if inner && x.first == 11 && x.nested.second == 42 && x.nested.guard == 3 { 42 } else { 0 }
}
```

### use_after_linear.ves

```vesper
linear struct Ticket { value: u64 }
struct Payload { second: u64, ticket: Ticket }
struct Side { guard: u64, payload: Payload }
struct Root { first: u64, nested: Side }

fn exchange(inout left: u64, inout right: u64) {
    let saved = left;
    left = right;
    right = saved;
}

fn edit(inout r.{first, nested.payload.second, nested.guard}: Root) {
    if r.nested.guard == 3 {
        exchange(inout r.first, inout r.nested.payload.second);
    }
}

fn finish(sink ticket: Ticket) -> u64 {
    let Ticket { value } = ticket;
    value
}

fn discharge(sink x: Root) -> bool {
    let Root { first, nested } = x;
    let Side { guard, payload } = nested;
    let Payload { second, ticket } = payload;
    let value = finish(sink ticket);
    first == 42 && second == 11 && guard == 3 && value == 20
}

fn main() -> u64 {
    let mut x = Root { first: 11, nested: Side { guard: 3, payload: Payload { second: 42, ticket: Ticket { value: 20 } } } };
    edit(x.{inout nested.guard, inout nested.payload.second, inout first});
    let done = discharge(sink x);
    if done && discharge(sink x) { 42 } else { 0 }
}
```
