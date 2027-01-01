# Fission capture-root resolution

The fission checker uses `root(in a, place)` in capture resolution. Its
field and index edges follow the node's first child; names terminate the
walk, while other kinds (including a missing arena entry) return the
missing sentinel. This proof checks the compiler's emitted fuelled
function, not a handwritten replacement.

## Scope

* `widen_exact`, `read_present`, and `read_missing` relate the emitted
  arena lookup to a bounded array read, including the widening of the
  raw expression index and the zero-kind out-of-range fallback.
* `field_step` and `index_step` prove each emitted recursive step.
  `name_end` and `other_end` cover both terminal decisions.
* `finite_walk` relates the actual fuelled entry to the inductive
  finite walk relation, with fuel `extra + 8 + 5 * edges`.
  `invalid_read` establishes the missing sentinel for absent rows.

The walk relation requires a finite chain terminating in a name or
another kind. A malformed cycle is outside this premise. The proof
does not establish that the complete AST graph is acyclic, that
all callers establish the finite-chain premise, or that all capture
owners are disjoint. It does not cover the surrounding capture
admission or reaper decision. The Lean extraction represents
`ChunkSeq[T]` by an array; native layout and runtime memory
correspondence are separate obligations.

## Replay

Use the repository-pinned Vesper executable and Lean 4.37.1. Make
`root.ves` in a scratch directory from the following declarations.
The constants, `ExprNode`, `none`, `expr_at` and `read_expr` come
from `packages/vesper-ast/src/lib.ves`; `Arena` and its `at` method
come from `packages/vesper-std/arena/src/lib.ves`; `EX_INDEX` and
`root` come from `packages/vesper-check-diagnostics/src/fission.ves`.
The only record projection is to retain the real `Ast.exprs` field;
the selected declarations read no other `Ast` field. No lookup
or recursive behavior is replaced.

```vesper
pub const ABSENT_CHILD: u32 = 4294967295;

pub const EX_NAME: u8 = 2;

pub const EX_FIELD: u8 = 7;

pub fn none() -> u32 { ABSENT_CHILD }

pub copy struct ExprNode {
    kind: u8,
    start: u32,
    end: u32,
    a: u32,
    b: u32,
    c: u32,
    d: u32,
    e: u32,
}

pub struct Arena[T] {
    items: ChunkSeq[T],
}

impl [T: mod copy] Arena[T] {
    pub fn at(in self, k: u64) -> Option[T] {
        self.items.try_get(k)
    }
}

pub struct Ast {
    exprs: Arena[ExprNode],
}

pub fn expr_at(in a: Ast, i: u32) -> ExprNode {
    read_expr(in a.exprs, i)
}

pub fn read_expr(in exprs: Arena[ExprNode], i: u32) -> ExprNode {
    match exprs.at(widen_u64(i)) {
        Option::Some(node) => node,
        Option::None => ExprNode { kind: 0, start: 0, end: 0, a: 0, b: 0, c: 0, d: 0, e: 0 },
    }
}

const EX_INDEX: u8 = 8;

fn root(in a: Ast, id: u32) -> u32 {
    let x = expr_at(in a, id);
    if x.kind == EX_FIELD || x.kind == EX_INDEX {
        return root(in a, x.a);
    }
    if x.kind == EX_NAME { x.a } else { none() }
}
```

Run these commands from the scratch directory:

```text
vesper check root.ves
vesper emit root.ves --emit lean -o RootExtract.lean
vesper emit root.ves --emit lean --no-opt -o RootNoOpt.lean
lean -o RootExtract.olean RootExtract.lean
```

The two emitted files must agree byte-for-byte. Copy
`CaptureRoot.lean` into the scratch directory, set `LEAN_PATH` to
that directory and run `lean CaptureRoot.lean`. The nine printed
axiom reports must contain only `propext`, `Classical.choice` and
`Quot.sound` (or a subset), without `sorryAx` or generated
native-check axioms.

## Negative controls

The following concrete controls evaluate the emitted definitions
in the kernel:

```lean
import RootExtract
open Vesper
def row (k : UInt8) (a b : UInt32) : ExprNode := ⟨k,0,0,a,b,0,0,0⟩
def indexAst : Ast := ⟨⟨#[row 8 1 2, row 2 42 17, row 2 99 18]⟩⟩
def fieldAst : Ast := ⟨⟨#[row 7 1 2, row 2 42 17, row 2 99 18]⟩⟩
def otherAst : Ast := ⟨⟨#[row 0 1 2]⟩⟩
theorem index_control : «root$fuel» (m := Option) 13 indexAst 0 = some 42 := by decide
theorem field_control : «root$fuel» (m := Option) 13 fieldAst 0 = some 42 := by decide
theorem name_control : «root$fuel» (m := Option) 8 fieldAst 1 = some 42 := by decide
theorem other_control : «root$fuel» (m := Option) 8 otherAst 0 = some 4294967295 := by decide
theorem missing_control : «root$fuel» (m := Option) 8 otherAst 9 = some 4294967295 := by decide
```

In separate scratch directories, independently apply each source
mutation below, check and emit the altered `root.ves`, and compile its
`RootExtract.lean`. The unchanged general proof must fail to check.
With the same concrete fixtures, replace the corresponding original
control's expected result with the altered result below and check the
changed-behavior theorem with `decide`.

| Source mutation | Control | Altered result |
| --- | --- | --- |
| Remove `|| x.kind == EX_INDEX` | index | missing sentinel |
| Recurse on `x.b` rather than `x.a` | field | 99 |
| Return `x.b` for a name | name | 17 |
| Return `x.a` rather than `none()` for other kinds | other | 1 |
| Use `kind: EX_NAME` in the absent-row fallback | missing | 0 |
