# Fission capture admission

The fission checker admits a parameter capture using
`capture_place`. The current record must have a resolved owner; the
checker compares it with only the recorded prefix `0..before`, then
appends it if that prefix has no conflicting capture. Alternatives
already appended for the same parameter lie outside the frozen
prefix.

## Scope

`loop_exact` relates the compiler-emitted scan to `clearRows` with
fuel `extra + 2 + 7 * remaining` under the natural-index equation
and the bound `before.toNat ≤ captures.size`. `clearRows_iff` states
the corresponding universal nonconflict property of each present
row in the scanned interval. `entry_exact` covers the full emitted
entry: either a missing owner or any conflicting earlier capture
leaves the old array unchanged; otherwise the exact current record
is appended, retaining the entire preceding array including suffix
alternatives. Entry fuel is `extra + 8 + 7 * before.toNat`; for a
non-missing place the actual emitted root entry must return the owner
at fuel `extra + 5 + 7 * before.toNat`. No termination claim is made
for malformed cyclic ASTs.

The projection also lifts `reap_places` into a read-only Boolean
table for this one fixed place. The table's row indexed by each
prior capture's place (with missing rows reading false) must agree
with production `reap_places` for that fixed place and the scanned
prior place. This is an explicit premise, not a theorem establishing
source overlap or alias equivalence. The actual admission function,
root traversal, Arena access and conflict predicate remain unchanged.
The Lean array representation does not prove native collection layout
or allocation semantics.

## Replay

Use the repository-pinned Vesper and Lean 4.37.1. Copy the actual
declarations from the AST, Arena, fission, check-data types, and
fission_views packages, projecting Ast to its actual `exprs` field
plus the explicit read-only overlap table. This is the full source
unit `admissionTable.ves`. Only the `reap_places` function is
replaced with the fixed-place oracle read; `capture_place` is copied
verbatim.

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
    overlap: ChunkSeq[bool],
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

pub copy struct ParamNode {
    name: u32,
    pass: u8,
    projections: u32,
    projection_passes: u32,
    ty: u32,
    start: u32,
    end: u32,
}

pub enum TyPass: _ {
    In = 0,
    Inout = 1,
    Sink = 2,
    Out = 3,
    Escrow = 4,
}

pub copy struct ReapCapture {
    name: u32,
    owner: u32,
    place: u32,
    exclusive: bool,
}

pub fn reap_conflict(x: ReapCapture, y: ReapCapture, missing: u32, overlap: bool) -> bool {
    (x.exclusive || y.exclusive)
        && (x.name == y.name
            || (x.owner == y.owner && (x.place == missing || y.place == missing || overlap)))
}

// A fixed-left-place read-only overlap oracle for this projection.
fn reap_places(in a: Ast, left: u32, right: u32) -> bool {
    a.overlap.try_get(widen_u64(right)).unwrap_or(false)
}

fn capture_place(
    in a: Ast,
    inout captures: ChunkSeq[ReapCapture],
    before: u64,
    q: ParamNode,
    place: u32,
) -> bool {
    let owner = if place == none() {
        q.name
    } else {
        root(in a, place)
    };
    if owner == none() {
        return false;
    }
    let current = ReapCapture { name: q.name, owner, place, exclusive: q.pass != TyPass::In };
    for i in 0..before {
        if let Option::Some(prior) = captures.try_get(i) {
            if reap_conflict(current, prior, none(), reap_places(in a, place, prior.place)) {
                return false;
            }
        }
    }
    captures.push(current);
    true
}
```

Run the following from a scratch directory with the pinned tools:

```text
vesper check admissionTable.ves
vesper emit admissionTable.ves --emit lean -o TableExtract.lean
vesper emit admissionTable.ves --emit lean --no-opt -o TableNoOpt.lean
lean -o TableExtract.olean TableExtract.lean
```

The two emitted files must agree byte-for-byte. Copy
`CaptureAdmission.lean` to the scratch directory, set `LEAN_PATH`
to that directory and execute `lean CaptureAdmission.lean`.
The three printed theorem axiom lists must contain only
`propext`, `Classical.choice` and `Quot.sound` or a subset, never
`sorryAx` or generated native-check assumptions.

The concrete baseline controls below check the emitted function
directly with Lean's kernel:

```lean
import TableExtract
open Vesper
def ast : Ast := ⟨⟨#[]⟩,#[]⟩
def param : ParamNode := ⟨42,1,0,0,17,0,0⟩
def sentinel : UInt32 := 4294967295
def row : ReapCapture := ⟨42,42,sentinel,true⟩
def suffix : Array ReapCapture := #[row]
-- The fuelled function returns an ordinary product with updated captures.
theorem suffix_control :
    (match «capture_place$fuel» (m := Option) 20 ast suffix 0 param sentinel with
    | some (b, a) => b && a.size == 2
    | Option.none => false) = true := by decide
theorem exclusive_control :
    (match «capture_place$fuel» (m := Option) 20 ast #[] 0 param sentinel with
    | some (b, a) => b && (a[0]?.map ReapCapture.exclusive).getD false
    | Option.none => false) = true := by decide
theorem conflict_control :
    (match «capture_place$fuel» (m := Option) 20 ast suffix 1 param sentinel with
    | some (b, a) => !b && a.size == 1
    | Option.none => false) = true := by decide
theorem owner_control :
    (match «capture_place$fuel» (m := Option) 20 ast #[] 0 param sentinel with
    | some (b, a) => b && (a[0]?.map ReapCapture.owner).getD 0 == 42
    | Option.none => false) = true := by decide
```

For independent negative controls, separately replace
`0..before` with `0..captures.len()` and replace
`q.pass != TyPass::In` with `q.pass == TyPass::In`. Each mutated
source checks, emits and compiles its own generated Lean module,
while the unchanged general proof rejects it. In the suffix control
the changed expected result is `!b && a.size == 1`; in the
exclusive control it is `b && !(a[0]?.map ReapCapture.exclusive).getD true`.
Check those changed expectations with `decide`. Inverting the
conflict branch condition likewise causes the unchanged proof to
reject the altered emitted definitions.
