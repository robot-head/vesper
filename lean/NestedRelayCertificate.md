# Observed nested relay admission and return

This source-linked finite certificate covers actual selected source-verifier traces for a caller and relay, independently checked in their own symbolic arenas. The outer caller passes two named fields of one product, then two nested fields of one product. The selected relay receives separately initialized ordinary mutable scalar parameter locals and calls the contracted swap. Duplicate inner mutable admission refuses before ready.

The witness is not a theorem about all executions, a runtime address map, source-to-runtime PassedValue, or SMT soundness. Source parameter rows are actual raw AST storage identities. Descriptor offsets are arena-relative and not runtime addresses or global version IDs. The finite chosen valuation is independent per arena; agreement of bit lists under those witnesses demonstrates possible concrete value association only.

## Source replay

Use the original repository commit `0a8d588426680a69e41ece3ce2015af12d829984` and Vesper bootstrap-4 x86_64 Linux executable SHA-256 `9221ead24b110205e5bc3f95bb6f670cf85be9a3c60835004060acae90adec38`. The publicly accessible immutable [base source reconstruction recipe](https://github.com/robot-head/vesper/blob/1e9395343d9e424b57d46157bc3afe67095e07ee/lean/ObservedReadyArena.md#reconstruct-the-native-observation) specifies exact support module declarations and trace instrumentation; use its diagnostic component only, not its Lean certificate or previous harness. This is a named historical replay input, not an imported proof or a required merged branch. The original source proof remains exact apart from those explicit trace hooks and the following selected-function/entry trace extension. The original source locks are:

| Diagnostic source | Original blob |
| --- | --- |
| `ghost.ves` | `f535c3fed3f2e6b6ebac55d18ea113e45d7fcc6d` |
| `ghost_purity.ves` | `4bf17134d2c99297cddfd4af7ce41890b63aa877` |
| `linear.ves` | `2ba9b1f9144c597a3232af0b1a8a93d1dd8165be` |
| `atomics.ves` | `3e8d8715000c0f07e071b3d00f7849b8af98ac6e` |
| `fission.ves` | `0afd72352eff590c1ea9f5e261009b5c96b38709` |
| `modal_builtins.ves` | `7635ac7f8a8a3a69203d295732e902590cc51cdc` |
| `modes_4axis.ves` | `680d8d4ee612dcb7bd5d51138038427b2b7cf304` |
| `out_dest.ves` | `8d3c4b2aa56726fdca551e973acfadc369bac64c` |
| `pact_ast.ves` | `856af2a09970f2e0a62dd82ece75c63847d8d397` |
| `source_contracts.ves` | `a99ec19764a78386f7e7873bdd01b7460d2ec433` |
| `update_transfer.ves` | `76a7fd8b30266b80d4fdf332c0256f7ad0824f51` |
| `ghost_transfer.ves` | `350a166176579230b1d7478c362f6710982749d4` |
| `modal_rows.ves` | `b7ca8f1279627ee2d0865e1236348b0ce23b2951` |
| `unknown_types.ves` | `8f22cb353dfdeea0f209c0b84c25ca88d8fceb6c` |
| `modal_transfer.ves` | `460640aa6be2fdf8d29e198ea75ea5faa025116c` |
| `source_proof.ves` | `50c405dba5d549578633d4dd3bfd522c913bd22a` |
| `lib.ves` | `20ee9d1dd3aa5c59ca4aab5cf52925cf53232bea` |

Use scratch paths `packages/vesper-check-diagnostics-nested-observer` and `packages/ready-nested-observer`. Retain the base diagnostic manifest, selected supporting declarations, and original source with base recipe observer hooks. Its pre-extension source SHA-256 is `55b2287b68260e918afaf8aa81b94bc92d7522221c03e9ebb0370ffe198a5285`.

In the source observer's public wrapper, add `in target:Str` before the buffer parameter and replace only its selected-name comparison `named(in a,f.name,in "main")` with `named(in a,f.name,in target)`. In the diagnostic component `src/lib.ves`, expose and forward the target argument. Frame/arena records remain original. Within the base recipe's instrumented actual `verify_pass`, immediately before the actual verifier's statement `let value = evaluate(in a, inout p, inout fr, in entry, f.body, result_shape, 0);`, insert `item7_entry_observed(in a,inout p,in fr,f,in entry);` (same indentation), after formal initialization and entry freezing. Append the following exact trace-only helper directly to the complete base source (which ends in a blank line), including the fence's trailing LF:

```vesper

fn item7_entry_observed(in a:Ast,inout p:Prover,in fr:Frame,f:FnNode,in entry:ChunkSeq[Local]){
    let mut body=ChunkSeq::new[u64]();
    item7_spelling(in a,f.name,inout body);
    body.push(widen_u64(f.start));body.push(widen_u64(f.end));
    body.push(widen_u64(f.params));body.push(list_len(in a,f.params));
    for i in 0..list_len(in a,f.params){
        let id=list_at(in a,f.params,i);
        let Option::Some(pm)=a.params.get(idx_from_raw[ParamNode](id)) else {continue;};
        body.push(i);body.push(widen_u64(id));item7_spelling(in a,pm.name,inout body);
        body.push(widen_u64(pm.pass));body.push(widen_u64(pm.ty));
        body.push(widen_u64(before(in a,pm.ty)));body.push(widen_u64(after(in a,pm.ty)));
        item7_pred(inout body,pred_of(in a,before(in a,pm.ty)));
        item7_pred(inout body,pred_of(in a,after(in a,pm.ty)));
        item7_type(in a,before(in a,pm.ty),0,inout body);
    }
    item7_pool(inout body,in p);
    item7_frame(in a,in p,in fr,inout body);
    item7_locals(inout body,in entry.as_slice());
    item7_record(inout p,30,in body.as_slice());
}
```

The final source observer SHA-256 must be `c14d804b45b8b2b2f05da78ca445768d5a5cbba015350764b49c586ffeb71b35`; diagnostic entry SHA-256 `f3e9f84fe68aed2e74b7dc43d6a48b7401976e9309fa5a032f73bf7398605416`.

### Harness

Reuse the original base harness manifest with the diagnostic dependency path changed to `../vesper-check-diagnostics-nested-observer` and package name `@local/item7-ready-observer` retained. Expected manifest SHA-256 `12c3ed3913fa0ee2fce7d61a75a5de7336638f2d476a2cb29859966a0e08097e` (verify exact before replay).

```vesper
use @vesper/ast::lower::lower_source;
use @vesper/check-diagnostics::item7_ready_trace;
use @vesper-std/fs::{IoError,write_stdout};
const MAGIC:u64=73819044218;
fn item7_out_word(inout bytes:ChunkSeq[u8],x:u64){
    for i in 0..8{bytes.push(wrapping_u8(wrapping_shr_u64(x,wrapping_u32(i*%8))));}
}
fn item7_case(in source:Str,in target:Str,id:u64,inout rows:ChunkSeq[u64]){
    let parsed=lower_source(in source);
    let mut trace=ChunkSeq::new[u64]();
    let clean=parsed.p.d.code.is_empty();
    let recorded=if clean {item7_ready_trace(in parsed.ast,source.len(),in target,inout trace)} else {0};
    rows.push(id);rows.push(source.len());rows.push(if clean{1}else{0});rows.push(recorded);
    rows.push(trace.len());rows.extend(in trace.as_slice());
}
fn main()->i32 eff [Ffi[StdFs]] {
    let mut rows=ChunkSeq::new[u64]();
    item7_case(in "struct Pair { a: u8, b: u8 } fn swap(inout a: u8 ~> { n: u8 | n == b }, inout b: u8 ~> { n: u8 | n == a }) { let v = a; a = b; b = v; } fn relay(inout a: u8 ~> { n: u8 | n == b }, inout b: u8 ~> { n: u8 | n == a }) { swap(inout a, inout b); } fn main() -> { n: u8 | n == 42 } { let mut p = Pair { a: 3, b: 42 }; relay(inout p.a, inout p.b); if p.b == 3 { p.a } else { 0u8 } }",in "main",100,inout rows);
    item7_case(in "struct Pair { a: u8, b: u8 } fn swap(inout a: u8 ~> { n: u8 | n == b }, inout b: u8 ~> { n: u8 | n == a }) { let v = a; a = b; b = v; } fn relay(inout a: u8 ~> { n: u8 | n == b }, inout b: u8 ~> { n: u8 | n == a }) { swap(inout a, inout b); } fn main() -> { n: u8 | n == 42 } { let mut p = Pair { a: 3, b: 42 }; relay(inout p.a, inout p.b); if p.b == 3 { p.a } else { 0u8 } }",in "relay",101,inout rows);
    item7_case(in "struct Pair { a: u8, b: u8 } struct Outer { left: Pair, right: Pair } fn swap(inout a: u8 ~> { n: u8 | n == b }, inout b: u8 ~> { n: u8 | n == a }) { let v = a; a = b; b = v; } fn relay(inout a: u8 ~> { n: u8 | n == b }, inout b: u8 ~> { n: u8 | n == a }) { swap(inout a, inout b); } fn main() -> { n: u8 | n == 42 } { let mut p: Outer = Outer { left: Pair { a: 3, b: 42 }, right: Pair { a: 5, b: 6 } }; relay(inout p.left.a, inout p.left.b); if p.left.b == 3 && p.right.a == 5 && p.right.b == 6 { p.left.a } else { 0u8 } }",in "main",102,inout rows);
    item7_case(in "struct Pair { a: u8, b: u8 } struct Outer { left: Pair, right: Pair } fn swap(inout a: u8 ~> { n: u8 | n == b }, inout b: u8 ~> { n: u8 | n == a }) { let v = a; a = b; b = v; } fn relay(inout a: u8 ~> { n: u8 | n == b }, inout b: u8 ~> { n: u8 | n == a }) { swap(inout a, inout b); } fn main() -> { n: u8 | n == 42 } { let mut p: Outer = Outer { left: Pair { a: 3, b: 42 }, right: Pair { a: 5, b: 6 } }; relay(inout p.left.a, inout p.left.b); if p.left.b == 3 && p.right.a == 5 && p.right.b == 6 { p.left.a } else { 0u8 } }",in "relay",103,inout rows);
    item7_case(in "struct Pair { a: u8, b: u8 } fn swap(inout a: u8 ~> { n: u8 | n == b }, inout b: u8 ~> { n: u8 | n == a }) { let v = a; a = b; b = v; } fn relay(inout a: u8 ~> { n: u8 | n == b }, inout b: u8 ~> { n: u8 | n == a }) { swap(inout a, inout a); } fn main() -> { n: u8 | n == 42 } { let mut p = Pair { a: 3, b: 42 }; relay(inout p.a, inout p.b); if p.b == 3 { p.a } else { 0u8 } }",in "relay",104,inout rows);
    let mut bytes=ChunkSeq::new[u8]();
    item7_out_word(inout bytes,MAGIC);item7_out_word(inout bytes,1);
    item7_out_word(inout bytes,rows.len());
    for i in 0..rows.len(){item7_out_word(inout bytes,rows.try_get(i).unwrap_or(0));}
    handle Fail[IoError] in {write_stdout(in bytes.as_slice());42}
       with {return v=>v,raise(e,_)=>98,}
}
```

Expected harness SHA-256 `2791ef24977207db20210d92a24d9b5c8e0c88ca319a3caf7fb749bf76e06244`. Build in the scratch root:

```
vesper build --no-opt packages/ready-nested-observer -o nested-relay-native
```

Execute the harness; retain exact binary stdout. Serializer status 42 is not a source contract decision. Expected native stream is 287,416 bytes, SHA-256 `96681761d62b94934ef34952c4b0c4d8e0d9a2f53354433de0e35bc03ba2f3aa`. The supplied raw stream is in NestedRelayRaw.md. Decode the base64 gzip contents to raw bytes and verify the digest. The raw format is unchanged from the public base recipe apart from tag30 whose exact fields are given in the new helper. Require exact lengths, valid booleans and complete per-record consumption. Cases 100–104 in order; each performs an original module verification and separate selected function verification; case104 module failure does not imply its selected trace arose inside a successful module traversal.

## Finite certificate

```
lean --trust=0 lean/NestedRelayCertificate.lean
```

The certificate uses exact observations rather than rerunning the compiler inside Lean. Its finite raw-derived records include the ready, first publication and final cuts of each accepted case; actual loan row slot/first/count/write flags, saved/current descriptors, actual ordered child paths and actual selected formal storage IDs and names. The raw stream has all original event data. Compare each captured array against its exact tag and case before interpreting the witness. The separate finite literal evaluator stores only the derived gate values; reserved input variables are interpreted directly from the supplied finite enabled-index list. It refuses invalid bounds and zero variable references, applies the low inversion bit, and constructs gate values in the original stored operand order. It checks chosen input assignment, old/new words, reach, held/defined facts, final assumed truth, unswapped assignment failure, actual ordered first publication, and nested untouched-right descriptor/value. The caller loans use one physical-looking symbolic slot at distinct paths, whereas the independently probed relay uses separate source-local slots; this neither establishes nor assumes a runtime address mapping.

Expected results: case100/101 module and selected decision1, outer paths [0]/[1], inner []/[] at slots0/1. Case102/103 module and selected decision1, outer paths [0,0]/[0,1], inner two separate slots with empty paths. Main102 retains actual right descriptor (7,2,12) and words5/6. All four old words3/42 and renewed42/3 for the finite witnesses; all wrong unexchanged valuations fail. Case104 module and selected decision2, one admission row then refusal40, no ready5. The formal storage/name/mode rows of each outer call agree with the independently probed relay entry; the underlying arena descriptors and bit assignments remain separate. Replacing runtime PassedValue with this finite agreement would be unsound as a general proof.

No changes to compiler, manuscript gates, or solver behavior.
