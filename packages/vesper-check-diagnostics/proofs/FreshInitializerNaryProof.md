# Actual ordinary arbitrary-arity product packing

Chapter 1 item 7. The ordinary source initializer is not limited to the
two-field Lean place model. For resolved ordinary type metadata, it scans
the actual element count, obtains the actual child type/result and label
at each ordinal, and publishes the pending row using make_product.
A nonempty width at most 256 and a pre-publication kid-pool size at most
65536 are required. Zero width, width above 256 or a greater preexisting
pool size refuse through the actual abandon_product operation. In
particular the check bounds the pool **before** publication, not the
resulting aggregate length. A late refused child or over-wide row may
retain already-produced wire/arena effects; only the pending suffix is
abandoned.

The source locks and finite resolved metadata/Context projection are the
same as [FreshInitializerProof.md](FreshInitializerProof.md). No compiler
behavior changes. Special products, solver behavior, arbitrary parsed
source and physical graph ownership are outside scope.

## Kernel correspondence

FreshInitializerNary.lean imports the exact Atom.lean proof module.
publish_many_exact proves the actual make_product output is the full
ordered append for every admitted balanced finite row, restoring the
previous pending stacks. publish_many_ordinal and published_many_shape
prove actual kid and label reads at every valid ordinal, with explicit
balanced pool, width and nonwrapping address premises.

PackedRowsPlan is a finite actual child-production trace with supplied
resolved child type/label results, actual child initializer returns,
known child descriptor and actual append-only child prefix facts. It
does not assume a final product or a computed whole-loop result.
packed_rows_count proves exact contiguous ordinals; packed_rows_pending
proves actual child arena growth and the precise ordered pending arrays.
ordinary_product_dispatch_many and packed_rows_replay replay the actual
emitted blocks and exact residual fuel. actual_packed_rows_product
combines the actual ordinary dispatcher, finite trace, actual publication
and exact direct ordinal PackedShape for any admitted width 1 through 256.
Per-child actual result and prefix premises remain explicit in this
lower-level theorem. The separately composed ordinary recursive proof in
[FreshInitializerOrdinalProof.md](FreshInitializerOrdinalProof.md) derives
those facts for admitted finite ordinal schedules.

The three actual pack refusal equations cover zero, too wide, or too
large pre-publication pool, preserving the actual abandonment behavior.
They are symbolic statements about the actual normal emitted functions.

The existing main MetatheoryPlaces Ty/Val/Sh and Path are two-field/
List Bool. No direct n-ary model representation or physical owner graph
equivalence follows from this source-level correspondence. A separate
ordinal-path model or restricted virtual-node embedding would be
required for that interface.

## Replay

Reproduce the exact prior Full.lean and its proof modules through
Atom.lean as in FreshInitializerProof.md. Copy
FreshInitializerNary.lean to Nary.lean, compile against the same actual
modules, audit only standard Lean axioms.

Copy the complete Vesper block in
[FreshInitializerNaryReplay.md](FreshInitializerNaryReplay.md) to
NaryReplay.ves. Check, evaluator, JIT, and native build/execute expect
42. The independent expected state includes exact alternating bool/u8
child offsets, exact wire sequence and cursor, all ordinal child/label
reads, restored pending prefix and refusal state. Extra controls check
neighboring descriptor isolation and the existing-pool boundary.
Expected case coverage: width 0 (refuse), widths 1,2,3,7,16,255,256
(admit), width257 (refuse), late budget failure, current pool at 65536
(admit then next refusal), adjacent-row ordinal bound.

Normally emit exact NaryReplay.ves to NaryReplay.lean and kernel compile
with maxRecDepth 32000. The production fresh, fresh_val, fresh_typed,
intern, abandon_product, make_product and kid definitions (218 emitted
definition lines) must remain byte-identical to the original emitted
Full; compare extracted definitions, not the full fixture modules.
FreshInitializerNaryDirect.lean checks direct actual control widths
0,1,2,3,7,16, late resource refusal, and adjacent row isolation. Large
width direct recursive kernel controls are outside this direct proof
file; the symbolic general width theorem and native width boundary
controls cover that source scope.

## Source mutation controls

For each separate NaryReplay.ves copy, replace the first exact fragment
only within the named actual function, preserving the independent oracle.
The native expected result for the original is 42; each distinguishable
mutant must return a numbered failing case, not merely fail compilation.
Four selected genuine source mutants (1, 3, 12, 13) also have focused actual
normal-emission kernel tests. Apply each identical mutation to a fresh
NaryReplay.ves, normally emit to NaryMutationN.lean, compile the exact
NaryMutationN.olean and check FreshInitializerNaryMutationNControl.lean.
These check the corresponding full independent state control returns
false (mutation 12 is the pure neighboring-row check). The other ten
mutations in this suite are native-only.

### 0: fresh_typed

Original:
```vesper
let count = element_count(in a, ty);
```

Replace with:
```vesper
let count = 1u64;
```

### 1: fresh_typed

Original:
```vesper
element_type(in a, ty, i), depth +% 1
```

Replace with:
```vesper
element_type(in a, ty, 0), depth +% 1
```

### 2: fresh_typed

Original:
```vesper
p.pending_labels.push(element_label(in a, ty, i));
```

Replace with:
```vesper
p.pending_labels.push(123);
```

### 3: make_product

Original:
```vesper
width == 0 || width > MAX_KIDS
```

Replace with:
```vesper
width > MAX_KIDS
```

### 4: make_product

Original:
```vesper
width > MAX_KIDS
```

Replace with:
```vesper
width >= MAX_KIDS
```

### 5: make_product

Original:
```vesper
width > MAX_KIDS
```

Replace with:
```vesper
width > MAX_KIDS +% 1
```

### 6: make_product

Original:
```vesper
p.kids.len() > MAX_STORE
```

Replace with:
```vesper
p.kids.len() >= MAX_STORE
```

### 7: make_product

Original:
```vesper
p.kids.len() > MAX_STORE
```

Replace with:
```vesper
p.kids.len() > MAX_STORE +% 1
```

### 8: make_product

Original:
```vesper
p.kids.extend(in p.pending_kids[mark..end]);
```

Replace with:
```vesper
let _ = end;
```

### 9: make_product

Original:
```vesper
p.labels.extend(in p.pending_labels[mark..end]);
```

Replace with:
```vesper
let _ = end;
```

### 10: make_product

Original:
```vesper
p.pending_kids.truncate(mark);
```

Replace with:
```vesper
p.pending_kids.truncate(0);
```

### 11: make_product

Original:
```vesper
p.pending_labels.truncate(mark);
```

Replace with:
```vesper
p.pending_labels.truncate(0);
```

### 12: kid

Original:
```vesper
index >= v.width
```

Replace with:
```vesper
index > v.width
```

### 13: fresh_typed

Original:
```vesper
return abandon_product(inout p, mark);
```

Replace with:
```vesper
return unknown();
```
