# Expanded selected source event rows

This companion finite certificate extends [the ready-arena observation](ObservedReadyArena.md) with exact selected declaration expression rows and actual original operation records. It distinguishes the source producer's explicit operand association from the numeric valuation of a captured graph.

The native source-verifier component observes the same true ready, fresh, held, assumption and publication boundaries. At the actual predicate encoder it also records the predicate's original raw expression id and complete selected ExprNode fields, actual operator spelling, the two selected source name expressions and their actual spellings. The selected ordinary equality is between the result binder and the opposite old parameter in both accepted fixtures. The incorrect first predicate in fixture 13 selects the original left formal instead; it is not the desired exchange contract. The module decision for that fixture is failure, even though the separately probed caller executes the assumption path. The source records and graphs have distinct identities; an equal wire result id does not imply equal source metadata or equal graph.

Each graph snapshot additionally serializes every actual original Operation in order: kind, left/right wire vectors, and result vector. The ready snapshot has one WordEquality record (result8256); the two selected encoded postconditions append result8318 and8380. The before-holds encoded state is recorded separately from the after-holds/pre-assumption state even when their actual graph and operation arrays coincide. The second assumption publishes actual new gate row 94 (operands8318,8380, output8382). The first assumption reuses existing gate rows.

The independent Lean witness checks the captured selected source expressions and formal names, the actual operation operand-to-wire-segment association, appended record identities, exact pre/post-holds snapshots, ready/final graph prefixes, and finite reached held facts. The wrong-first source record is compared by its own actual operand rows, not interpreted using the accepted fixture's graph. This is an observed source-record certificate, not the complete Eq generated proof, an arbitrary solver theorem, or a proof of all of criterion 7. The dependent actual emitted source proof remains separate.

Replay the companion using the same pinned kernel and the original independent arena module in a local Lean import directory. No generated Summary or Eq model module is required.

## Reconstruct the expanded native source observation

Use the exact scratch observer recipe in [ObservedReadyArena.md](ObservedReadyArena.md), same original source commit and same support declarations, with the following explicit changes. The expanded observer is a separate temporary package, not a change to the original compiler source. Create sibling copies named vesper-check-diagnostics-events and ready-events. Keep the package names in the manifests unchanged. In the component manifest add the original direct package dependency immediately after the [dependencies] header, preserving the original order of all other entries:

```toml
"@vesper/cert" = { version = "^0.1", path = "../vesper-cert" }
```

In the harness manifest replace its local path ../vesper-check-diagnostics-ready with ../vesper-check-diagnostics-events. The resulting component manifest SHA-256 is `565cfef630310ae7e9c9410cec232ad98afe1d411524193a10e5f8b890f93350`, and the harness manifest SHA-256 is `bf2d89e6d4ff14fa1012ea29b8775214cc835b21e2821e4e7e51d0d6a1de05f4`.

At the very start of the scratch source_proof.ves prepend the following import:

```vesper
use @vesper/cert::word_range::RangeOp;
```

The actual Operation definition is in packages/vesper-cert/src/word_range.ves (original source blob `c3f324d5b177e5b5238da165f0edb3d6410470ec`), and the original Builder exposes its operation list in packages/vesper-sundance/src/bitvec.ves (blob `842a70e2903d9f88bc9e3c81e88f2cdae2370911`). The operation iteration uses an ordinary read-only loop over this actual list, with the same form as the original word-range prover.

In item7_pool immediately after its existing operation count statement:

```vesper
    buffer.push(item7_b(p.ctx.products));buffer.push(p.ctx.g.operations.len());
```

insert these lines:

```vesper
    for operation in p.ctx.g.operations {
        let kind = match operation.kind {
            RangeOp::Difference => 0u64,
            RangeOp::Quotient => 1u64,
            RangeOp::Sum => 2u64,
            RangeOp::UnsignedLess => 3u64,
            RangeOp::WordEquality => 4u64,
        };
        buffer.push(kind);
        item7_words(inout buffer,in operation.a.as_slice());
        item7_words(inout buffer,in operation.b.as_slice());
        item7_words(inout buffer,in operation.result.as_slice());
    }
```

Within the actual assume_pred function only, immediately before its encode_pred match insert:

```vesper
    item7_selected_expr(in a,inout p,in pred);
```

Immediately after that complete successful match and before the holds match, insert:

```vesper
    let item7_encoded_assumed = p.ctx.assumed;
    item7_assumption(inout p,19,reach,in pred,value,in old,in goal,U64_ALL_ONES,item7_encoded_assumed);
```

The existing post-holds tag20 and post-assume tag21 remain unchanged. Append a blank LF followed by this helper source (including its ending LF) at end of the scratch observer:

```vesper
fn item7_expr_row(inout buffer:ChunkSeq[u64],id:u32,node:ExprNode){
    buffer.push(widen_u64(id));buffer.push(widen_u64(node.kind));
    buffer.push(widen_u64(node.start));buffer.push(widen_u64(node.end));
    buffer.push(widen_u64(node.a));buffer.push(widen_u64(node.b));
    buffer.push(widen_u64(node.c));buffer.push(widen_u64(node.d));buffer.push(widen_u64(node.e));
}
fn item7_selected_expr(in a:Ast,inout p:Prover,in pred:Pred){
    let mut row=ChunkSeq::new[u64]();
    item7_pred(inout row,pred);
    let node=expr_at(in a,pred.expr);
    item7_expr_row(inout row,pred.expr,node);
    if node.kind==EX_BINARY{
        row.push(1);
        item7_spelling(in a,node.a,inout row);
        let left=expr_at(in a,node.b);
        let right=expr_at(in a,node.c);
        item7_expr_row(inout row,node.b,left);
        item7_expr_row(inout row,node.c,right);
        item7_spelling(in a,left.a,inout row);
        item7_spelling(in a,right.a,inout row);
        row.push(item7_b(left.kind==EX_NAME&&right.kind==EX_NAME));
    } else {row.push(0);}
    item7_record(inout p,18,in row.as_slice());
}
```

The resulting complete scratch source has SHA-256 `c6401122e8f576a86cc6a69b85297e938216c29022a9c867c098ed868f979224`. The original support source and entry wrapper remain exact.

In the harness source, keep only the fixture call rows for ids 10, 11 and 13; preserve the exact fixture strings and all other source. Change the exact header call item7_out_word(inout bytes,1); to item7_out_word(inout bytes,2);. The resulting harness source SHA-256 is `73d0811e91247f2f6941b12b4faa66d748bd5ad1750304b9032654a9c376e138`. Build the component from the scratch tree:

```
vesper build --no-opt packages/ready-events -o events-native
```

Execute the native observer and retain binary stdout. Expected format version 2, raw byte length 199,192, SHA-256 `be0bda96e52ca3be8a44bd9296f23226eaedf573980150885c17b9fb9b5635db`. Serializer exit42 is not a source contract decision.

The original version-1 binary record grammar is unchanged except that each pool operation count is followed by exactly that many operation records (kind and three length-prefixed word vectors); tag18 contains the exact predicate metadata, raw root node, optional binary marker, actual operator spelling, both selected nodes and name spellings, and direct-name flag as serialized by the helper; tag19 uses the same ordered assumption record structure as tags20/21. The format retains module decision and separately probed caller decision. Preserve strict length and tag decoding and require exact source ids. All old observation fields must remain identical when the added tags and operation records are removed; this is a trace-consumer equality check, not a new source-mutant suite.
