# Actual same-root field declaration observer

The real parser observer extends [DeclarationObserverReplay.md](DeclarationObserverReplay.md) with a direct annotated same-root sibling exchange and a duplicate sibling argument control. It retains the original selected declaration and call metadata producer. The literal production place_root/place_step, struct_variant, element_count/type/label, refined_update and field_decl queries recover the actual named field steps and ordinary source metadata. The additional observer finds the unique preceding typed root binding in the selected caller and uses the actual named declaration's field list. It does not assume the selected argument's field name is a physical owner address or prove runtime Frame.locals identity.

## Reconstruct and run

Use the same pinned bootstrap-vesper-4 compiler, exact native observer package manifest and dependency closure as [DeclarationObserverReplay.md](DeclarationObserverReplay.md). In its exact src/main.ves, add `FieldNode, VariantNode,` immediately after `FnNode,` in the first import. Add `EX_FIELD, EX_LITERAL, LIT_INT, lit_at,` immediately after `EX_BLOCK,` in that import. Add `use @vesper/ast::generators::EX_INDEX;` on its own line immediately before the lower import. Replace the final main function (from the exact line `fn main()->i32 eff [Ffi[StdFs]] {` through end of file) with a blank line and this exact Vesper code, including its terminal newline.

```vesper
const FORMAT_PRODUCT_DECLARATIONS:u64=4;
const MAX_KIDS:u64=256;
const CELL_LABEL:u32=4294967294;
const BOX_LABEL:u32=4294967292;

fn refined_type(in a: Ast, ty: u32) -> bool {
    let plain = resolve(in a, ty);
    base(in a, plain) != plain
}

fn refined_option(in a: Ast, ty: u32) -> bool {
    let payload = option_payload(in a, ty);
    if payload != none() {
        return refined_type(in a, payload);
    }
    let plain = base(in a, resolve(in a, ty));
    if box_type(in a, plain) {
        return refined_type(in a, list_at(in a, type_at(in a, plain).b, 0));
    }
    result_type(in a, ty)
        && (refined_type(in a, result_arg(in a, ty, RESULT_OK_ARG))
            || refined_type(in a, result_arg(in a, ty, RESULT_ERR_ARG)))
}

fn refined_update(in a: Ast, ty: u32) -> bool {
    refined_option(in a, ty)
        || refined_option(in a, before(in a, ty))
        || refined_option(in a, after(in a, ty))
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
    a.variants.get(idx_from_raw[VariantNode](list_at(in a, adt.variants, 0)))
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
                match a.fields.get(idx_from_raw[FieldNode](list_at(in a, v.fields, index)))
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
                match a.fields.get(idx_from_raw[FieldNode](list_at(in a, v.fields, index)))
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
        if let Option::Some(f) = a.fields.at(i) {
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


fn emit_field_routes(in a:Ast,case:u64,duplicate:bool,inout rows:ChunkSeq[u64])->bool {
    let mut call_count:u64=0;let mut call_id:u32=none();
    for i in 0..a.exprs.len(){
        let e=match a.exprs.at(i){Option::Some(x)=>x,Option::None=>return false,};
        if e.kind==EX_CALL {
            let callee=expr_at(in a,e.a);
            if callee.kind==EX_NAME && named(in a,callee.a,in "swap"){call_count=call_count+%1;call_id=wrapping_u32(i);}
        }
    }
    if call_count!=1{return false;}
    let call=expr_at(in a,call_id);
    let ar0=match arg_at(in a,call,0){Option::Some(x)=>x,Option::None=>return false,};
    let ar1=match arg_at(in a,call,1){Option::Some(x)=>x,Option::None=>return false,};
    let mut steps0=ChunkSeq::new[Step]();let mut steps1=ChunkSeq::new[Step]();
    let root0=place_root(in a,ar0.expr,inout steps0);let root1=place_root(in a,ar1.expr,inout steps1);
    if root0==none() || root0!=root1 || steps0.len()!=1 || steps1.len()!=1{return false;}
    let st0=match steps0.try_get(0){Option::Some(x)=>x,Option::None=>return false,};
    let st1=match steps1.try_get(0){Option::Some(x)=>x,Option::None=>return false,};
    if st0.label==none() || st1.label==none() || (st0.label==st1.label)!=duplicate{return false;}
    let mut found:u64=0;let mut ty:u32=none();let mut bind:u32=none();let mut caller:u64=0;let mut ordinal:u64=0;
    for i in 0..a.fns.len(){
        let f=match a.fns.at(i){Option::Some(x)=>x,Option::None=>return false,};
        let body=expr_at(in a,f.body);if body.kind!=EX_BLOCK{continue;}
        let mut caller_has_call=false;
        for j in 0..list_len(in a,body.a){
            let raw=list_at(in a,body.a,j);
            let s=match a.stmts.get(idx_from_raw[StmtNode](raw)){Option::Some(x)=>x,Option::None=>return false,};
            if s.kind==STMT_EXPR && s.value==call_id{caller_has_call=true;}
        }
        if !caller_has_call{continue;}
        for j in 0..list_len(in a,body.a){
            let raw=list_at(in a,body.a,j);
            let s=match a.stmts.get(idx_from_raw[StmtNode](raw)){Option::Some(x)=>x,Option::None=>return false,};
            if s.kind==STMT_EXPR && s.value==call_id{break;}
            if s.kind!=STMT_LET{continue;}
            let pt=match a.pats.get(idx_from_raw[PatNode](s.pat)){Option::Some(x)=>x,Option::None=>return false,};
            if pt.kind==PAT_BIND && pt.a==root0{found=found+%1;ty=s.ty;bind=raw;caller=i;ordinal=j;}
        }
    }
    if found!=1 || ty==none(){return false;}
    let plain=base(in a,resolve(in a,ty));let node=type_at(in a,plain);
    if node.kind!=TYPE_NAMED{return false;}
    let adt=match find_struct(in a,node.a){Option::Some(x)=>x,Option::None=>return false,};
    let v=match struct_variant(in a,adt){Option::Some(x)=>x,Option::None=>return false,};
    if !v.named || element_count(in a,plain)!=2{return false;}
    header(inout rows,14,case,11);
    word(inout rows,call_id);rows.push(caller);rows.push(ordinal);word(inout rows,bind);word(inout rows,root0);
    word(inout rows,ty);word(inout rows,plain);word(inout rows,node.a);
    word(inout rows,adt.variants);word(inout rows,list_at(in a,adt.variants,0));word(inout rows,v.fields);
    for i in 0..2 {
        let arg=if i==0{ar0}else{ar1};let step=if i==0{st0}else{st1};
        let mut count:u64=0;let mut hit:u64=0;
        for j in 0..element_count(in a,plain){
            if element_label(in a,plain,j)==step.label{count=count+%1;hit=j;}
        }
        if count!=1{return false;}
        let element=element_type(in a,plain,hit);
        if refined_update(in a,element){return false;}
        match field_decl(in a,step.label){FieldDecl::FieldPlain=>{},_=>return false,}
        header(inout rows,15,case,9);
        rows.push(i);word(inout rows,list_at(in a,call.c,i));word(inout rows,arg.expr);word(inout rows,root0);
        word(inout rows,step.label);rows.push(step.index);rows.push(hit);
        word(inout rows,list_at(in a,v.fields,hit));word(inout rows,element);
    }
    for i in 0..a.variants.len(){
        let var=match a.variants.at(i){Option::Some(x)=>x,Option::None=>return false,};
        header(inout rows,16,case,4);rows.push(i);word(inout rows,var.name);word(inout rows,var.fields);rows.push(if var.named{1}else{0});
    }
    for i in 0..a.fields.len(){
        let field=match a.fields.at(i){Option::Some(x)=>x,Option::None=>return false,};
        header(inout rows,17,case,5);rows.push(i);word(inout rows,field.name);word(inout rows,field.ty);
        rows.push(widen_u64(field.modality));rows.push(widen_u64(field.temperature));
    }
    true
}
fn observe_product(in source:Str,case:u64,duplicate:bool,inout rows:ChunkSeq[u64])->bool{
    let mut candidate=ChunkSeq::new[u64]();
    if !observe(in source,case,inout candidate){return false;}
    let parsed=lower_source(in source);
    if !parsed.p.d.code.is_empty(){return false;}
    let a=parsed.ast;
    if !emit_field_routes(in a,case,duplicate,inout candidate){return false;}
    rows.extend(in candidate.as_slice());true
}
fn main()->i32 eff [Ffi[StdFs]] {
    let mut rows=ChunkSeq::new[u64]();
    if !observe_product(in "struct Pair { a: u8, b: u8 } fn swap(inout left: u8 ~> { result: u8 | result == right }, inout right: u8 ~> { result: u8 | result == left }) { let saved = left; left = right; right = saved; } fn main() -> { n: u8 | n == 42 } { let mut p: Pair = Pair { a: 3, b: 42 }; swap(inout p.a, inout p.b); if p.b == 3 { p.a } else { 0u8 } }",11,false,inout rows){return 41;}
    if !observe_product(in "struct Pair { a: u8, b: u8 } fn swap(inout left: u8 ~> { result: u8 | result == right }, inout right: u8 ~> { result: u8 | result == left }) { let saved = left; left = right; right = saved; } fn main() -> { n: u8 | n == 42 } { let mut p: Pair = Pair { a: 3, b: 42 }; swap(inout p.a, inout p.a); p.a }",14,true,inout rows){return 44;}
    if observe_product(in "fn swap(inout left: u8 ~> { result: u8 | result == right }, inout right: u8 ~> { result: u8 | result == left }) { let saved = left; left = right; right = saved; } fn main() -> { n: u8 | n == 42 } { let mut x: u8 = 3; let mut y: u8 = 42; swap(inout x, inout y); if y == 3 { x } else { 0u8 } }",10,false,inout rows){return 40;}
    let mut bytes=ChunkSeq::new[u8]();
    push_word(inout bytes,MAGIC);push_word(inout bytes,FORMAT_PRODUCT_DECLARATIONS);push_word(inout bytes,rows.len());
    for i in 0..rows.len(){push_word(inout bytes,rows.try_get(i).unwrap_or(0));}
    answer(in bytes.as_slice())
}
```

The reconstructed source SHA-256 is `b2a038397ea336a6f8c05597479dfa4a44d907ddc8c590eb3aa812b4c80bd200`. Check the package, build without optimization and execute with binary stdout captured. Expected status 42, raw stream 22,144 bytes SHA-256 `343ae3678446c2f6d749271ce22df7421d51c36d74d116edee84b15df8f435cb`. Case 11 is the annotated sibling source; case 14 is the exact duplicate-field source control. Case 10, the direct scalar source, must be refused by the named-field-route classifier; its ordinary metadata is not rejected. A duplicate path is captured as a source route, not evidence that the actual compiler accepts it.

The format is unchanged little-endian unsigned 64-bit framing except version 4; tags 0–13 are the prior metadata records. Tags 14–17 capture the following actual source arrays/records:

- 14: selected call expression, caller function index, root binding statement ordinal and raw statement, root name, written and plain type IDs, owner name, variant-list ID, variant raw ID, field-list ID.
- 15: argument index, argument raw ID, expression ID, root name, actual Step label and index, actual selected field ordinal, raw field ID, field type ID.
- 16: complete raw variant rows with ID, name, fields pointer and named flag.
- 17: complete raw field rows with ID, name, type, modality and temperature.

In case 11 actual raw root/header record is `[25,1,0,3,33,20,20,21,2,0,1]`, selected arg route rows `[0,0,22,33,22,0,0,0,0]` and `[1,1,24,33,24,0,1,1,1]`. Case 14 has the same first route and actual second route `[1,1,24,33,22,0,0,0,0]`. The underlying declared raw rows have labels 22/24 and scalar type IDs 0/1. The raw IDs are independently determined by the selected real source pointers, not a name-to-number convention. The observed finite tables are in [ProductDeclarationTableReplayA.md](ProductDeclarationTableReplayA.md) and [ProductDeclarationTableReplayB.md](ProductDeclarationTableReplayB.md).

The 23 existing source/manifest locks in [DeclarationSourceProof.md](DeclarationSourceProof.md) remain applicable; the additional exact import lock is `packages/vesper-ast/src/generators.ves` blob `03f4c107561db525f508dc47fab6816103708c6a` (EX_INDEX constant).
