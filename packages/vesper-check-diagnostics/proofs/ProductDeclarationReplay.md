# Actual finite product declaration and named-field route replay

This named-field source slice uses the complete captured actual metadata arrays from [ProductDeclarationObserverReplay.md](ProductDeclarationObserverReplay.md). It checks the actual direct selected site and both source postcondition rows, the callee unit result and actual refined-update flags, and production place_root, element_count/type/label and field_decl queries for the two actual named routes in both the distinct sibling and duplicate-field source. The two actual selected args are rooted at source name 33 with labels 22/24, or duplicate label 22; actual ordinals derive from named field declaration rows 0 and 1, not from a guessed mapping.

The finite adapter retains actual typed name/list/expression/field/variant tables, extends the existing declaration projection with finite array access in place of parser Arena reads, and preserves literal source branches for the named-field queries. The literal arena is empty in this finite replay because these admitted route observations are EX_FIELD over EX_NAME, not index expressions. The exact source literal query has the same missing-literal default, but no indexed-route theorem follows. No runtime physical owner relation, full parser/type-checker/alias/callee semantics or solver/criterion claim follows.

## Reconstruct and execute

Reconstruct the exact finite refined-update declaration source from [DeclarationC10RefinedReplay.md](DeclarationC10RefinedReplay.md), with its final fixture-only main. Insert the three exact finite raw structures below before the `struct Ast {` line:

```vesper
copy struct FieldNode {name:u32,ty:u32,modality:u8,temperature:u8}
copy struct VariantNode {name:u32,fields:u32,named:bool}
copy struct Lit {kind:u8,neg:bool,bits:u64,hi:u64}
```

Insert these exact fields after its existing `    suffixes:ChunkSeq[u32],` line:

```vesper
    fields:ChunkSeq[FieldNode],
    variants:ChunkSeq[VariantNode],
    lits:ChunkSeq[Lit],
```

Insert the exact additional source below before the final fixture-only main. The finite table bridge uses try_get at three original source accessor sites (variant, field row, and scanned field row) instead of Arena get/at; the remaining original production function definitions are unchanged for these admitted source projections.

```vesper
// Finite parser-row adapter: the two observed routes are named fields,
// not index literals. An unobserved literal table is empty in the replay.
const EX_FIELD:u8=7;
const EX_INDEX:u8=8;
const EX_LITERAL:u8=1;
const LIT_INT:u8=1;
const MAX_KIDS:u64=256;
const CELL_LABEL:u32=4294967294;
const BOX_LABEL:u32=4294967292;
fn lit_at(in a:Ast,i:u32)->Lit {
    a.lits.try_get(widen_u64(i)).unwrap_or(Lit{kind:0,neg:false,bits:0,hi:0})
}
copy struct Step {
    label: u32,
    index: u64,
}

fn place_root(in a: Ast, id: u32, inout steps: ChunkSeq[Step]) -> u32 {
    let e = expr_at(in a, id);
    if e.kind == EX_NAME {
        return e.a;
    }
    if let Option::Some(step) = place_step(in a, e) {
        let root = place_root(in a, e.a, inout steps);
        steps.push(step);
        return root;
    }
    none()
}

fn place_step(in a: Ast, e: ExprNode) -> Option[Step] {
    if e.kind == EX_FIELD {
        return Option::Some(Step { label: e.b, index: 0 });
    }
    if e.kind == EX_INDEX {
        let position = expr_at(in a, e.b);
        if position.kind == EX_LITERAL {
            let lit = lit_at(in a, position.a);
            if lit.kind == LIT_INT && !lit.neg && lit.hi == 0 && lit.bits < MAX_KIDS {
                return Option::Some(Step { label: none(), index: lit.bits });
            }
        }
    }
    Option::None
}

fn struct_variant(in a: Ast, adt: AdtNode) -> Option[VariantNode] {
    a.variants.try_get(widen_u64(list_at(in a, adt.variants, 0)))
}

// The element types of a product type: tuple items or struct fields.
fn element_count(in a: Ast, ty: u32) -> u64 {
    let node = type_at(in a, ty);
    if node.kind == TYPE_TUPLE {
        return list_len(in a, node.a);
    }
    if cell_type(in a, ty) || box_type(in a, ty) {
        return CELL_ARGS;
    }
    match find_struct(in a, node.a) {
        Option::Some(adt) => match struct_variant(in a, adt) {
            Option::Some(v) => list_len(in a, v.fields),
            Option::None => 0,
        },
        Option::None => 0,
    }
}

fn element_type(in a: Ast, ty: u32, index: u64) -> u32 {
    let node = type_at(in a, ty);
    if node.kind == TYPE_TUPLE {
        return list_at(in a, node.a, index);
    }
    if cell_type(in a, ty) || box_type(in a, ty) {
        return list_at(in a, node.b, 0);
    }
    match find_struct(in a, node.a) {
        Option::Some(adt) => match struct_variant(in a, adt) {
            Option::Some(v) =>
                match a.fields.try_get(widen_u64(list_at(in a, v.fields, index)))
            {
                Option::Some(f) => f.ty,
                Option::None => none(),
            },
            Option::None => none(),
        },
        Option::None => none(),
    }
}

// The label of an element: a struct field's name, none for a tuple item.
fn element_label(in a: Ast, ty: u32, index: u64) -> u32 {
    let node = type_at(in a, ty);
    if node.kind == TYPE_TUPLE {
        return none();
    }
    if cell_type(in a, ty) {
        return CELL_LABEL;
    }
    if box_type(in a, ty) {
        return BOX_LABEL;
    }
    match find_struct(in a, node.a) {
        Option::Some(adt) => match struct_variant(in a, adt) {
            Option::Some(v) =>
                match a.fields.try_get(widen_u64(list_at(in a, v.fields, index)))
            {
                Option::Some(f) => f.name,
                Option::None => none(),
            },
            Option::None => none(),
        },
        Option::None => none(),
    }
}

enum FieldDecl {
    // No field of that name has a predicate.
    FieldPlain,
    // Exactly one field has that name, with this declared type.
    FieldDeclared(u32),
    // Several fields share the name and one has a predicate: the place's
    // struct is unknown, so its predicate is too.
    FieldAmbiguous,
}

fn field_decl(in a: Ast, label: u32) -> FieldDecl {
    let mut count: u64 = 0;
    let mut refined: u64 = 0;
    let mut declared = none();
    for i in 0..a.fields.len() {
        if let Option::Some(f) = a.fields.try_get(i) {
            if f.name == label {
                count = count +% 1;
                declared = f.ty;
                if refined_type(in a, f.ty) || refined_option(in a, f.ty) {
                    refined = refined +% 1;
                }
            }
        }
    }
    if refined == 0 {
        return FieldDecl::FieldPlain;
    }
    if count == 1 {
        return FieldDecl::FieldDeclared(declared);
    }
    FieldDecl::FieldAmbiguous
}

```

Save as ProductDeclaration.ves, SHA-256 `5221528d14cf08f1424e3002301cdd965bf12b6a3cb5bee53d0aa6b59d572739`. For complete finite Replay.ves, remove the final fixture-only `fn main()->i32{42}` and following whitespace, append exact code blocks from [ProductDeclarationTableReplayA.md](ProductDeclarationTableReplayA.md) and [ProductDeclarationTableReplayB.md](ProductDeclarationTableReplayB.md) in order with their final newlines and no extra separator. Result SHA-256 `6491088f626c05ff013cfab10157c651920e088043312a85e2c497d0128e03a8`. Use the pinned official compiler, check, evaluator, JIT and no-opt native build; expected execution status/output 42, mismatches exit 111 or 114.

Normal `vesper emit ProductDeclaration.ves --emit lean -o ProductDeclaration.lean` has SHA-256 `6dee85b8e9c0ca308e7cacc8d5a9321e0fa64c2ee3a1b80002f6591dcd269fc3`. Insert only the exact reversible Shape typing instance identified in [DeclarationSourceProof.md](DeclarationSourceProof.md), at the same Pred structure location. Adapted SHA-256 `91e8440e456b0ebb6738a008114b4c3fc3e7f8d915ca6325e2614a6d35410100`. In a scratch import root, use Lean 4.37.1 trust 0. Save a scratch copy of DeclarationCuts.lean named ProductDeclarationCuts.lean replacing only its initial `import Declaration` with `import ProductDeclaration`; this is the same generic emitted composition proof, not a new theorem. Its expected SHA-256 is `33bc3a7fcafbeca9c1e827f67e9b7001292764bcdb622fda78ff60c4b1f99465`. Compile ProductDeclaration, C11ProductData, ProductDeclarationCuts, C11ProductProof in this order. The 18 concrete actual equations and one generic composition rerun admit only propext, Classical.choice and Quot.sound.

## Source mutation controls

For each independent copy of exact Replay.ves, replace exactly one occurrence of the original literal code as follows. Checker and no-opt build must succeed, native execution must refuse with status 111.

- `return Option::Some(Step { label: e.b, index: 0 });` → `return Option::Some(Step { label: e.a, index: 0 });`
- `Option::Some(f) => f.name,` → `Option::Some(f) => none(),`
- `return FieldDecl::FieldPlain;` → `return FieldDecl::FieldAmbiguous;`

The controls alter actual source routing, declared label access and plain-field classification, respectively. They are native finite-source controls; no emitted mutant kernel proof is required by this replay. All existing source locks plus the additional generators.ves lock are in [ProductDeclarationObserverReplay.md](ProductDeclarationObserverReplay.md).
