# Finite observed scalar parameter entry projection

This replay extends the ordinary Common source with a selected projection of
the initial five arena fields and ordered parameter preparation in
`verify_pass` in `packages/vesper-check-diagnostics/src/source_proof.ves`
(blob `50c405dba5d549578633d4dd3bfd522c913bd22a`). The selected original
parameter-loop source SHA-256 is
`e98c8a7ffb7ee937e57d82b432524a84729b38e5cba58651b43ef5a48f194e33`.
The five field initializer expressions are original. The projection uses
explicit finite parameter rows, the observed before/after type IDs and
nonerased branch, original shape/support/refined_option guards and
fresh_typed producer. It does not extract the full original verify_pass,
its AST accessors, full frame initialization, field assumptions, contracts
or solver. Other state fields are not asserted equal.

The existing `ProductionOrdinaryCapture.md` provides the raw captured
source parameter returns and metadata. ActualScalarObserved2, 3, 10 and 11
record the two ordinary scalar returns of each corresponding case. The
explicit finite Common Context and Prover adapters use the recorded five
arena arrays, inputs, cursor, falsity and selected fields; unrelated fields
are defaults, not inferred whole production state. The forward theorem
derives the concrete original producer result from its actual successful
guard and finite loop, before checking equality of constructed data.
Wire IDs are not numeric runtime values.

For the ordered two-parameter entry controls, case10 has source formal
names 22 and 25, pass tag 1, written types 5 and 11, before types 0 and 6,
after types 4 and 10, spans 8..58 and 60..110. Case11 has names 26 and 28,
pass tag 1, written types 7 and 13, before types 2 and 8, after types 6 and
12, spans 37..87 and 89..139. Actual reached original fresh calls establish
the nonerased branch. Unused projected-list fields remain abstract
arguments, not purported observed values. The two scalar results at finite
fuel 162 and 155 are combined by the projected ordered entry loop at fuel
184, with both original local publications and retained reach.
Missing-row, unsupported-shape and unknown-child projected failures
publish no local; the last retains the actual returned producer state.

## Exact normal emission

Use the pinned bootstrap and Common.ves construction in Proof.md.
Append the following Vesper block to the exact Common.ves bytes, including
the leading blank line and final LF. Appended text SHA-256
`130984dd4fe2f7a19ebbcaf5b4f600ee312f2bf2d847881b20e67105cd321589`; extended source SHA-256
`4c5d0d2c2988b3164974822e2bc353a8181871473f13691213ea7d1d4f7112be`. Check with
`vesper check EntryExtended.ves --json` and normally emit with
`vesper emit EntryExtended.ves --emit lean`.
Expected complete emitted SHA-256 `4a98f807b653082a7669cc29aba06cbe3497bb32707c394603054e96620dee49`.

Split the **complete emitted file**, including its header, into lines
retaining every LF. Concatenate the zero-based half-open line ranges
[212,234), [1910,1962), [3226,3267), in that order. This keeps the whole
new declarations, including their terminal structure delimiter.
The concatenation contains 115 lines with SHA-256
`e012d327d68859cf674ea9e3ae870560b0143aa75754480ebdedbcc9856a0468`. Removing these same ranges must reconstruct
the exact 3226-line original Common emission with SHA-256
`6ff774be46b114d57a73852cb36751700863915ace29db3462eeaf68b836df17`. No old emitted body is replaced.

Wrap the new declaration body with the three header lines
`import CommonHooksSplit`, `set_option linter.unusedVariables false`,
`namespace «Vesper»` (LF on each), then append the exact new body and
`end «Vesper»` plus LF. The resulting EntryProjectionEmitted.lean must
equal the checked-in module, SHA-256
`fe0c1f88be91c922f423272a67a9046f281d01dc4dd686872eb9cbdfbe94cc22`.
Compile with the other proof modules in Proof.md order and inspect the
named axiom reports. The existing ordinary captured source and native
controls are separate prior evidence; this is a finite kernel replay.

```vesper


// Scratch projection of the selected exact verify_pass initial literal.
// The five initial array fields match the source literal byte-for-byte.
struct Item7InitialArena {
    wires:ChunkSeq[u64],kids:ChunkSeq[Val],labels:ChunkSeq[u32],
    pending_kids:ChunkSeq[Val],pending_labels:ChunkSeq[u32],
}
fn item7_initial_arena()->Item7InitialArena {
    Item7InitialArena {
        wires: ChunkSeq::new[u64](),
        kids: ChunkSeq::new[Val](),
        labels: ChunkSeq::new[u32](),
        pending_kids: ChunkSeq::new[Val](),
        pending_labels: ChunkSeq::new[u32](),
    }
}

// Selected exact source parameter pass enum and unit/frame projection.
pub enum Item7TyPass: _ {
    In = 0,
    Inout = 1,
    Sink = 2,
    Out = 3,
    Escrow = 4,
}
const ITEM7_V_UNIT:u64=4;
fn item7_unit()->Val {Val{kind:ITEM7_V_UNIT,width:0,at:0}}
struct Item7Frame {locals:ChunkSeq[Local],reach:u64}
copy struct Item7ParamRow {
    pm:ParamNode,
    before_ty:u32,
    after_ty:u32,
    erased:bool,
}

// Actual source refined_update expression with explicit before/after
// metadata at this projection boundary. The underlying refined_option
// source body is original Common emission, not a fixture boolean.
fn item7_refined_update(in a:Ast,ty:u32,before_ty:u32,after_ty:u32)->bool {
    refined_option(in a,ty) || refined_option(in a,before_ty) || refined_option(in a,after_ty)
}

// Projection of one original verify_pass parameter iteration. The row
// is the actual observed parameter, before/after are read-only metadata,
// and erased is the explicit actual branch-classification adapter.
// Entry return means just this selected prefix succeeded, not a full
// source-contract decision.
fn item7_entry_step(in a:Ast,inout p:Prover,row:Item7ParamRow,
    inout entry:ChunkSeq[Local],inout fr:Item7Frame)->bool {
    let pm=row.pm;
    if row.erased {
        entry.push(Local { name: pm.name, val: item7_unit() });
        fr.locals.push(Local { name: pm.name, val: item7_unit() });
        return true;
    }
    let s = type_shape(in a,row.before_ty);
    if !supported(s)
        || (pm.pass != Item7TyPass::In && pm.pass != Item7TyPass::Inout && pm.pass != Item7TyPass::Sink)
        || (pm.pass == Item7TyPass::Inout && item7_refined_update(in a,pm.ty,row.before_ty,row.after_ty))
    {
        return false;
    }
    let v = fresh_typed(in a,inout p,row.before_ty,0);
    if v.kind == V_UNKNOWN {
        return false;
    }
    entry.push(Local { name: pm.name, val: v });
    fr.locals.push(Local { name: pm.name, val: v });
    true
}

// The original loop's ordered parameter traversal is projected from the
// finite actual parsed rows. Missing projected rows fail closed; no body,
// field assumption, precondition or postcondition is executed here.
fn item7_entry_prepare(in a:Ast,inout p:Prover,in rows:Slice[Item7ParamRow],
    inout entry:ChunkSeq[Local],inout fr:Item7Frame)->bool {
    for i in 0..rows.len() {
        let Option::Some(row)=rows.try_get(i) else{return false;};
        if !item7_entry_step(in a,inout p,row,inout entry,inout fr){return false;}
    }
    true
}
```
