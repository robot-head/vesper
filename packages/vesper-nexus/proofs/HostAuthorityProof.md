# Chapter 1 item 22: Nexus host import authority

This is a source-linked, bounded part of the host-effect coverage obligation
(Refs #7802). It complements `lean/CompiledHostEffects.lean`, which starts
from decoded host-call graphs. No runtime implementation or loader policy is
changed.

## Source boundary

Tested on main `15bbfbc004ab9d867bdd96fa0b03bf9687771f74`.
`packages/vesper-nexus/src/component.ves` defines `capability` and
`authorize`; `link_granted` invokes `authorize` before linking the guest.
`packages/vesper-nexus/src/lib.ves` exposes `check_component_imports` as
the actual binary component loader entry. The IDs are from `blob.ves`,
`LINK_ERROR` from `binary.ves`, and grants and `permits_imports` from
`authority.ves` in the same package.

The proof imports the actual Vesper-generated Lean module. The projection below
copies the two source function bodies, original constants and `permits_imports`
unchanged, and retains only the three fields of decoded `Graph` read by
`authorize`. This is not a proof of parsing bytes into Graph. The compiler
emits the two unannotated for-loops in `authorize` as opaque partial CFG
definitions. Consequently **the proof does not establish the arbitrary-length
fold, its termination, decoder correctness, native host-call coverage,
or any other loader's policy**. The executable tests exercise the actual
loader separately. In particular, the bit-inclusion theorem assumes an
included bit in the accumulated requested mask; it does not assert that
the fold has included all decoded IDs.

Four kernel theorems establish:

* `dispatch_exact`: all UInt64 IDs, including unknown ones, map to the
  specified eight capability bits or fail with LINK_ERROR (2).
* `final_grant`: the actual emitted final grant block admits precisely
  requested masks included in granted, and returns CAPABILITY_DENIED (38)
  otherwise.
* `grant_union`: admission of an OR-combined mask is equivalent to admission
  of each constituent mask, for all three UInt64 arguments.
* `every_requested_bit`: a successful final grant check authorizes every
  bit included in the accumulated mask (conditional on mask inclusion).

## Kernel replay

Use official `bootstrap-vesper-4` (x86_64 Linux executable SHA256
`9221ead24b110205e5bc3f95bb6f670cf85be9a3c60835004060acae90adec38`)
and Lean 4.37.1 commit `6be762c4573d467cf3159beda61a8e74cc269a36`.
In a scratch directory with `HostAuthorityProof.lean`, write `auth.ves`:

```vesper
pub const CTOR: u64 = 1;
pub const TAG: u64 = 2;
pub const LEND: u64 = 3;
pub const RAW: u64 = 4;
pub const UNLEND: u64 = 5;
pub const CONSUME: u64 = 6;
pub const PEEK: u64 = 7;
pub const DROP: u64 = 8;
pub const LINK_ERROR: u64 = 2;
pub const CAP_CREATE: u64 = 1;
pub const CAP_TAG: u64 = 2;
pub const CAP_LEND: u64 = 4;
pub const CAP_RAW: u64 = 8;
pub const CAP_UNLEND: u64 = 16;
pub const CAP_CONSUME: u64 = 32;
pub const CAP_PEEK_RAW: u64 = 64;
pub const CAP_DROP: u64 = 128;
pub const ALL_HOST_IMPORTS: u64 = CAP_CREATE
    | CAP_TAG
    | CAP_LEND
    | CAP_RAW
    | CAP_UNLEND
    | CAP_CONSUME
    | CAP_PEEK_RAW
    | CAP_DROP;
pub const CAPABILITY_DENIED: u64 = 38;

// @verify ensures result ==> ((requested & granted) == requested)
// @verify ensures ((requested & granted) == requested) ==> result
pub fn permits_imports(requested: u64, granted: u64) -> bool {
    (requested & granted) == requested
}


struct Graph {
    imported: bool,
    symbols: ChunkSeq[u64],
    lowered: ChunkSeq[u64],
}

fn capability(symbol: u64) -> u64 eff [Fail[u64]] {
    match symbol {
        CTOR => CAP_CREATE,
        TAG => CAP_TAG,
        LEND => CAP_LEND,
        RAW => CAP_RAW,
        UNLEND => CAP_UNLEND,
        CONSUME => CAP_CONSUME,
        PEEK => CAP_PEEK_RAW,
        DROP => CAP_DROP,
        _ => Fail::raise(LINK_ERROR),
    }
}

fn authorize(in g: Graph, grants: u64) eff [Fail[u64]] {
    let mut requested: u64 = 0;
    if g.imported {
        for symbol in g.symbols.as_slice() {
            requested = requested | capability(symbol);
        }
    }
    for symbol in g.lowered.as_slice() {
        requested = requested | capability(symbol);
    }
    if !permits_imports(requested, grants) {
        Fail::raise(CAPABILITY_DENIED);
    }
}
```

```sh
vesper check auth.ves
vesper emit auth.ves --emit lean > AuthExtract.lean
vesper emit auth.ves --emit lean --no-opt > AuthNoOpt.lean
cmp AuthExtract.lean AuthNoOpt.lean
LEAN_PATH=. lean -o AuthExtract.olean AuthExtract.lean
LEAN_PATH=. lean HostAuthorityProof.lean
```

All commands succeeded. The two emitted files were byte-identical, SHA256
`e67ce8e7fcf27d7cf96d14bb70c140969bbb60c5ab28f1ada0b4291b06ab4c1d`.
Each of the four theorem axiom reports contains only `propext`,
`Classical.choice`, and `Quot.sound`. No native decision axioms or
admitted goals.

Three source mutation controls are independent copies of auth.ves. For each,
run the same check, emit and kernel compile commands, then attempt the
unchanged `HostAuthorityProof.lean`. All three mutated source files
checked, emitted and kernel-compiled the generated module, and all three
were rejected by the proof:

1. Replace `DROP => CAP_DROP` with `DROP => CAP_TAG`.
2. Replace the body expression `(requested & granted) == requested` with
   `(requested & granted) != 0` (or also update its comment contracts as
   in the tested textual replacement).
3. Replace `Fail::raise(CAPABILITY_DENIED)` with `Fail::raise(LINK_ERROR)`.

## Executable projection controls

Append this source to a separate copy of auth.ves, then run
`vesper check projection_controls.ves --json`,
`vesper run projection_controls.ves`, and
`vesper build projection_controls.ves -o projection && ./projection`.
Observed empty diagnostics, evaluator output 42, and native exit 42 on
Linux x86_64. The eight checks distinguish both active import sources,
each omitted constituent of a union, inactive declarations, unknown
active IDs 0 and UInt64.max, duplicate masks and empty graphs.

```vesper
fn status(in g: Graph, grants: u64) -> u64 {
    handle Fail[u64] in {
        authorize(in g, grants);
        0
    } with {
        return v => v,
        raise(code, _) => code,
    }
}
fn graph(imported: bool, symbol: u64, lower: u64) -> Graph {
    let mut symbols = ChunkSeq::new[u64]();
    symbols.push(symbol);
    let mut lowered = ChunkSeq::new[u64]();
    lowered.push(lower);
    Graph { imported: imported, symbols: symbols, lowered: lowered }
}
pub fn main() -> i64 {
    let both = graph(true, CTOR, DROP);
    if status(in both, CAP_CREATE | CAP_DROP) != 0 { return 1; }
    if status(in both, CAP_CREATE) != CAPABILITY_DENIED { return 2; }
    if status(in both, CAP_DROP) != CAPABILITY_DENIED { return 3; }
    let hidden = graph(false, 9, DROP);
    if status(in hidden, CAP_DROP) != 0 { return 4; }
    let invalid_declared = graph(true, 0, DROP);
    if status(in invalid_declared, ALL_HOST_IMPORTS) != LINK_ERROR { return 5; }
    let invalid_lowered = graph(false, CTOR, 18446744073709551615);
    if status(in invalid_lowered, ALL_HOST_IMPORTS) != LINK_ERROR { return 6; }
    let duplicate = graph(true, DROP, DROP);
    if status(in duplicate, CAP_DROP) != 0 { return 7; }
    let empty = Graph { imported: true, symbols: ChunkSeq::new[u64](), lowered: ChunkSeq::new[u64]() };
    if status(in empty, 0) != 0 { return 8; }
    42
}
```

## Real loader control

Use the unchanged fixture
`tests/executable/nexus-limits/data/plugin.wat` from the tested base.
The fixture declares seven host functions and uses canonical resource.drop.
Create a scratch consumer next to the repository's packages directory,
with that fixture copied as `consumer/plugin.wat` and this manifest at
`consumer/Loom.toml`:

```toml
[package]
name = "@proof/nexus-authority"
version = "0.1.0"
edition = "2026"
capability_ceiling = ["Fail", "Alloc"]
[dependencies]
"@vesper/nexus" = {version = "^0.1", path = "../packages/vesper-nexus"}
```

`consumer/src/main.ves`:

```vesper
use @vesper/nexus::{wasm_component_text, check_component_imports, ALL_HOST_IMPORTS, CAPABILITY_DENIED};
fn status(in bytes: Slice[u8], grants: u64) -> u64 {
    handle Fail[u64] in {
        check_component_imports(in bytes, grants);
        0
    } with {
        return value => value,
        raise(code, _) => code,
    }
}
pub fn main() -> i64 {
    let text = include_str("plugin.wat");
    handle Fail[u64] in {
        let bytes = wasm_component_text(in text.as_bytes());
        if status(in bytes.as_slice(), ALL_HOST_IMPORTS) != 0 { return 1; }
        let mut bit: u64 = 1;
        for i in 0..8 {
            if status(in bytes.as_slice(), ALL_HOST_IMPORTS ^ bit) != CAPABILITY_DENIED { return 2; }
            bit = bit << 1;
        }
        42
    } with {
        return v => v,
        raise(code, _) => 3,
    }
}
```

This is the actual package, not the projection. `wasm_component_text`
encodes the existing WAT into bytes and `check_component_imports` invokes
the binary linker with the supplied grant mask. It does not execute guest
host calls. The original fixture admits all eight bits; every omission
of one bit returns precisely CAPABILITY_DENIED.

```sh
vesper check consumer --json
vesper run consumer
vesper build consumer -o loader
./loader
```

The check returned empty diagnostics; evaluator output and native exit were
both 42. For an independent negative control in a disposable source copy,
mutate the actual production `component.ves` mapping from
`DROP => CAP_DROP` to `DROP => CAP_TAG` and rerun the unchanged consumer.
Evaluator output was 2 (the unexpected grant outcome), not 42. Restore
the original source afterwards. No malformed guest or denied host call
was executed.
