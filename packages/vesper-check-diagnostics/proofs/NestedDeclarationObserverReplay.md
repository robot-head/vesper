# Actual nested relay source declaration observation

Observe the actual parser and named source-place metadata separately for the caller's call to `relay`, the relay's call to `swap`, and a duplicate inner argument. Cases 102 and 103 are the same exact annotated nested source; the parser's complete source arrays must agree across both independent runs. Case 104 has an inferred outer Pair binding, but the selected *inner* call is resolved from actual ordinary relay formal parameter rows. No missing inferred outer binding type is supplied artificially.

The source query functions and finite metadata adapters are the existing [DeclarationObserverReplay.md](DeclarationObserverReplay.md) and [ProductDeclarationObserverReplay.md](ProductDeclarationObserverReplay.md) functions. The source observer's fixture selector is generalized to the explicitly requested target spelling. Actual named declaration field routes use production place_root/place_step, element_count/type/label and field_decl; root selection distinguishes preceding typed let storage (outer) from actual selected caller parameter storage (inner). Neither duplicate source-route observation nor a finite source metadata query establishes compiler admission.

## Reconstruct the observer

Use the same pinned bootstrap compiler, source dependency closure and manifest as [DeclarationObserverReplay.md](DeclarationObserverReplay.md). The manifest's exact SHA-256 is `3e2a0699b65674c5c9ebaa4d9f385362bfd66d39065eea17993760f8bc076ccf`. Reconstruct its exact source up to but excluding the final `fn main()->i32 eff [Ffi[StdFs]] {` and everything after. Make the import additions described in [ProductDeclarationObserverReplay.md](ProductDeclarationObserverReplay.md). Preserve all other source bytes except the following explicit fixture-target substitutions (each one occurrence, original spacing as in the original source):

- In the function header `fn selected_global(in a:Ast,callee:ExprNode)`, insert `,in target_name:Str` before the closing parenthesis. Its spelling guard changes `!named(in a,callee.a,in "swap")` to `!named(in a,callee.a,in target_name)`.
- In `fn emit_selected_call(in a:Ast,case:u64,fid:u64,inout rows:`, insert `in target_name:Str,` immediately before `inout rows:`. Change its target-name test `named(in a,c.a,in "swap")` to `named(in a,c.a,in target_name)`, and its `selected_global(in a,callee)` call to `selected_global(in a,callee,in target_name)`.
- In `fn observe(in source:Str,case:u64,inout rows:`, insert `in target_name:Str,` before `inout rows:`. Change its function-name guard `named(in a,f.name,in "swap")` to `named(in a,f.name,in target_name)`, and its `emit_selected_call(in a,case,fid,inout candidate)` to `emit_selected_call(in a,case,fid,in target_name,inout candidate)`.

Append the exact code from the ProductDeclarationObserverReplay Vesper block starting at its `const FORMAT_PRODUCT_DECLARATIONS` and ending immediately before `fn emit_field_routes`. Append the following exact replacement code, including terminal LF and no additional separator:

```vesper
fn nested_routes(in a:Ast,case:u64,in target_name:Str,outer:bool,duplicate:bool,inout rows:ChunkSeq[u64])->bool{
    let mut call_count:u64=0;let mut call_id:u32=none();
    for i in 0..a.exprs.len(){
        let e=match a.exprs.at(i){Option::Some(x)=>x,Option::None=>return false,};
        if e.kind==EX_CALL {
            let callee=expr_at(in a,e.a);
            if callee.kind==EX_NAME && named(in a,callee.a,in target_name){call_count=call_count+%1;call_id=wrapping_u32(i);}
        }
    }
    if call_count!=1{return false;}
    let call=expr_at(in a,call_id);
    let selected=match selected_global(in a,expr_at(in a,call.a),in target_name){Option::Some(x)=>x,Option::None=>return false,};
    if list_len(in a,selected.f.params)!=2{return false;}
    for i in 0..2{
        let pid=list_at(in a,selected.f.params,i);
        let pm=match a.params.get(idx_from_raw[ParamNode](pid)){Option::Some(x)=>x,Option::None=>return false,};
        if pm.pass!=1 || refined_update(in a,pm.ty){return false;}
        header(inout rows,18,case,6);
        rows.push(i);word(inout rows,pid);word(inout rows,pm.name);word(inout rows,pm.ty);
        word(inout rows,before(in a,pm.ty));word(inout rows,after(in a,pm.ty));
    }
    let mut caller_count:u64=0;let mut caller_idx:u64=0;let mut caller_f_body:u32=none();
    let mut caller_ordinal:u64=0;let mut caller_stmt_list:u32=none();
    for i in 0..a.fns.len(){
        let f=match a.fns.at(i){Option::Some(x)=>x,Option::None=>return false,};
        let body=expr_at(in a,f.body);if body.kind!=EX_BLOCK{continue;}
        for j in 0..list_len(in a,body.a){
            let raw=list_at(in a,body.a,j);
            let st=match a.stmts.get(idx_from_raw[StmtNode](raw)){Option::Some(x)=>x,Option::None=>return false,};
            if st.kind==STMT_EXPR && st.value==call_id{
                caller_count=caller_count+%1;caller_idx=i;caller_f_body=f.body;caller_ordinal=j;caller_stmt_list=body.a;
            }
        }
    }
    if caller_count!=1{return false;}
    let caller=match a.fns.at(caller_idx){Option::Some(x)=>x,Option::None=>return false,};
    let mut roots=ChunkSeq::new[u32]();
    for i in 0..2{
        let arg=match arg_at(in a,call,i){Option::Some(x)=>x,Option::None=>return false,};
        let mut steps=ChunkSeq::new[Step]();
        let root=place_root(in a,arg.expr,inout steps);roots.push(root);
        let expected:u64=if outer{2}else{0};
        if root==none() || steps.len()!=expected{return false;}
        let mut root_count:u64=0;let mut root_ty:u32=none();let mut root_row:u32=none();let mut source_ordinal:u64=0;
        if outer{
            for j in 0..caller_ordinal{
                let raw=list_at(in a,caller_stmt_list,j);
                let st=match a.stmts.get(idx_from_raw[StmtNode](raw)){Option::Some(x)=>x,Option::None=>return false,};
                if st.kind!=STMT_LET{continue;}
                let pt=match a.pats.get(idx_from_raw[PatNode](st.pat)){Option::Some(x)=>x,Option::None=>return false,};
                if pt.kind==PAT_BIND && pt.a==root {root_count=root_count+%1;root_ty=st.ty;root_row=raw;source_ordinal=j;}
            }
        }else{
            for j in 0..list_len(in a,caller.params){
                let raw=list_at(in a,caller.params,j);
                let pm=match a.params.get(idx_from_raw[ParamNode](raw)){Option::Some(x)=>x,Option::None=>return false,};
                if pm.name==root && pm.pass==1{root_count=root_count+%1;root_ty=before(in a,pm.ty);root_row=raw;source_ordinal=j;}
            }
        }
        if root_count!=1 || root_ty==none(){return false;}
        header(inout rows,19,case,10);
        rows.push(i);word(inout rows,call_id);rows.push(caller_idx);word(inout rows,caller_f_body);
        word(inout rows,list_at(in a,call.c,i));word(inout rows,arg.expr);word(inout rows,root);word(inout rows,root_row);
        rows.push(source_ordinal);word(inout rows,root_ty);
        let mut current=base(in a,resolve(in a,root_ty));
        for j in 0..steps.len(){
            let st=match steps.try_get(j){Option::Some(x)=>x,Option::None=>return false,};
            let node=type_at(in a,current);
            let adt=match find_struct(in a,node.a){Option::Some(x)=>x,Option::None=>return false,};
            let var=match struct_variant(in a,adt){Option::Some(x)=>x,Option::None=>return false,};
            if !var.named || element_count(in a,current)!=2{return false;}
            let mut matches:u64=0;let mut hit:u64=0;
            for k in 0..element_count(in a,current){
                if element_label(in a,current,k)==st.label{matches=matches+%1;hit=k;}
            }
            if matches!=1{return false;}
            let next=element_type(in a,current,hit);
            match field_decl(in a,st.label){FieldDecl::FieldPlain=>{},_=>return false,}
            if refined_update(in a,next){return false;}
            header(inout rows,20,case,11);
            rows.push(i);rows.push(j);word(inout rows,current);word(inout rows,node.a);
            word(inout rows,list_at(in a,adt.variants,0));word(inout rows,var.fields);word(inout rows,st.label);
            rows.push(st.index);rows.push(hit);word(inout rows,list_at(in a,var.fields,hit));word(inout rows,next);
            current=base(in a,resolve(in a,next));
        }
        if !scalar_metadata_path(in a,current){return false;}
        let s=type_shape(in a,current);
        if s.kind!=1 || s.width!=8{return false;}
        header(inout rows,21,case,4);rows.push(i);word(inout rows,current);rows.push(s.kind);rows.push(s.width);
    }
    let r0=roots.try_get(0).unwrap_or(none());let r1=roots.try_get(1).unwrap_or(none());
    if outer && r0!=r1{return false;}
    if !outer && ((r0==r1)!=duplicate){return false;}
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
fn observe_nested(in source:Str,case:u64,in target_name:Str,outer:bool,duplicate:bool,inout rows:ChunkSeq[u64])->bool{
    let mut candidate=ChunkSeq::new[u64]();
    if !observe(in source,case,in target_name,inout candidate){return false;}
    let parsed=lower_source(in source);
    if !parsed.p.d.code.is_empty(){return false;}
    if !nested_routes(in parsed.ast,case,in target_name,outer,duplicate,inout candidate){return false;}
    rows.extend(in candidate.as_slice());true
}
fn main()->i32 eff [Ffi[StdFs]] {
    let mut rows=ChunkSeq::new[u64]();
    if !observe_nested(in "struct Pair { a: u8, b: u8 } struct Outer { left: Pair, right: Pair } fn swap(inout a: u8 ~> { n: u8 | n == b }, inout b: u8 ~> { n: u8 | n == a }) { let v = a; a = b; b = v; } fn relay(inout a: u8 ~> { n: u8 | n == b }, inout b: u8 ~> { n: u8 | n == a }) { swap(inout a, inout b); } fn main() -> { n: u8 | n == 42 } { let mut p: Outer = Outer { left: Pair { a: 3, b: 42 }, right: Pair { a: 5, b: 6 } }; relay(inout p.left.a, inout p.left.b); if p.left.b == 3 && p.right.a == 5 && p.right.b == 6 { p.left.a } else { 0u8 } }",102,in "relay",true,false,inout rows){return 41;}
    if !observe_nested(in "struct Pair { a: u8, b: u8 } struct Outer { left: Pair, right: Pair } fn swap(inout a: u8 ~> { n: u8 | n == b }, inout b: u8 ~> { n: u8 | n == a }) { let v = a; a = b; b = v; } fn relay(inout a: u8 ~> { n: u8 | n == b }, inout b: u8 ~> { n: u8 | n == a }) { swap(inout a, inout b); } fn main() -> { n: u8 | n == 42 } { let mut p: Outer = Outer { left: Pair { a: 3, b: 42 }, right: Pair { a: 5, b: 6 } }; relay(inout p.left.a, inout p.left.b); if p.left.b == 3 && p.right.a == 5 && p.right.b == 6 { p.left.a } else { 0u8 } }",103,in "swap",false,false,inout rows){return 42;}
    if !observe_nested(in "struct Pair { a: u8, b: u8 } fn swap(inout a: u8 ~> { n: u8 | n == b }, inout b: u8 ~> { n: u8 | n == a }) { let v = a; a = b; b = v; } fn relay(inout a: u8 ~> { n: u8 | n == b }, inout b: u8 ~> { n: u8 | n == a }) { swap(inout a, inout a); } fn main() -> { n: u8 | n == 42 } { let mut p = Pair { a: 3, b: 42 }; relay(inout p.a, inout p.b); if p.b == 3 { p.a } else { 0u8 } }",104,in "swap",false,true,inout rows){return 43;}
    let mut bytes=ChunkSeq::new[u8]();
    push_word(inout bytes,MAGIC);push_word(inout bytes,5);push_word(inout bytes,rows.len());
    for i in 0..rows.len(){push_word(inout bytes,rows.try_get(i).unwrap_or(0));}
    answer(in bytes.as_slice())
}
```

The complete reconstructed source has SHA-256 `c3561a2cc9e649cf86d82568e85999fb07c1be9fbe189f46f9e7d75e3f5eb436`. Build the scratch observer with the pinned CLI:

```
vesper build packages/nested-declaration-observer --no-opt -o nested-declaration-native
```

Execute the native binary and save binary stdout. Expected serializer exit 42, exactly 49,728 bytes, SHA-256 `0ca3b02c8b917d4987bffee0e4dc05fce71224ed8144d353547133bb3cd34f9d`. The header is (73819044217,5,6213); tags 0–13,16–17 are unchanged. Tag18 is argument index/raw selected parameter row/name/ty/before/after; tag19 is argument index, actual call expression, caller function and body, actual argument storage/expression/root symbol, binding or formal raw storage, lexical ordinal, written root type. Tag20 is argument index, step ordinal, current parent type/name, raw variant and fields list, actual label and index, selected field ordinal/raw ID/next type. Tag21 is argument index, actual final scalar type, kind and width. Require exact payload counts, no trailing data, valid table indices and actual selected pointer relations.

Expected actual case102 call expr42 target fn1 relay raw31, parameter list15 rows2/3; arg list22 rows2/3 expr38/41; caller fn2 body68 and statement raw5; typed root p raw34, preceding binding raw4, written Outer type35. Actual routes are label26 then22/24, direct field ordinals [0,0]/[0,1]. The first field is actual raw field row2 under Outer; nested child fields raw0/1 under Pair. Both selected strong-update refined flags are false. Case103 call expr23 target fn0 swap raw28 parameter list9 rows0/1, arg list16 rows0/1 expr21/22; actual roots22/24 and caller's own formal raw2/3 before18/24; empty field paths. Case104 duplicate source root22 with formal raw2 and no field projections. This is a duplicate source route, not an acceptance claim. The actual source-verifier admission and independent arena values are separate evidence (#12551), not a premise or theorem of this source metadata package.

## Captured raw stream

Gzip base64, decompress and check exact SHA-256 above before interpreting.

```text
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
676QJ5fuC3ly6b6QJ5fuC3ly6b6QJ5fuC3ly6b6QJ5fuS0/sr1LrvpAnl+4LeXLpvpAnl+6Lek6aWveFPLl0X8iTS/eFPLl0X8iT
S/eFPLl0X8iTS/eFPLl0X8iTS/eFPLl0X8iTS/eFPLl0X8iTS/eFPLl0X8jDvFwq3Rfy5NJ9IU8u3Rfy5NJ9IU8u3Rfy5NJ9IU8u
3Rfy5NJ9IU8u3Rfy5NJ9IU8u3Rfy5NJ9IU8u3Rfy5NJ9IU8u3Rfy5NJ9IU8u3Rfy5NJ9IU8u3Rfy5NJ9IU8u3Rfy5NJ9IU8u3Rfy
5NJ9IU8u3Rfy5NJ9IU8u3Rfy5NJ9IU8u3Rfy5NJ9IU8u3Rfy5NJ9Ic/5iOtUui/kyaX7Qp5cui/kyaX7Qp5cui98HlvgvrAQzwdV
fV/dlzHU5/smq3jeUYjndQu4X14V+TTW43nLKVzXxvhWz0tT67ao56WpdVvU89L14tifUN0WnnPi/VJT3RbiptJtUedBY3Vb1HnQ
WN0WNX59dVvU+PXVbWH9UN0W1g/VbbHOFxQY3wOeOE11W9T5glDdFnW+IFS3xTpf4Kvbos4XhOq28BwU15VQ3Rbixeq2qHjivKV0
CqaNeOI8pc73zxjrzoLA4/rN51wF2jkHno64TumaqPVqwZiX5/H/trhetU/h8jyt6pel+6H4LN0PNR/76n6o+dhX90PNx766H2o+
9tX96Bv7FbX+D4r95YDgUzoXy2Id4rq7LvCUvSzdjx3Y11n2sHQ/xtFuvr8yHGgPpfsxDHso3Y9lsR9Suh+Xu/JG8PZF+1PpfvSF
/wtxXWrdj76It1jdj75Yd1LpfvSxTufW/ehj3cil+9FHf0J1P/pinbd0P/rgsXQ/+hj3b7buRx9+aKr70RfzVqzuB/0YqvtBP/rq
fvQRN7G6H32xT4nV/WA7Y3U/OD5z6X7Qr6G6Hxxnlu4H47yp7gd5Ld0Pxp+v7kffyBdcb/RvCby+ehjk5ftYh43rV/D7XUa8riIO
QvUw2O/N6LevHgbjcQv6davn+OZ5ltKwcwf7MEsPo49434px+lbVw+hj3tuG+fh/pYdBv/E84z74pW/knXzPh/aNPEFTnFYinHYi
nI64LwnF6Yr7xVAc2nurcV+rcJh3UjqtFs5QIjsPJ8IZSeSvUdip2xBnTPirG4gzLvw1EIizyTP+LJwJT7tYOJOJ/D6VCGc6UfzM
IH4mG+LMivgZDsSZE/EzEogzn8jOC4lwFhP5awn+mmmIsyz8NRqIsyL8NRaIs5povG9O5K8tify1Bn+tNMRZF/6aDMTZGjgftkXe
z7ouVEeC+0NLR6Iv8uhtkWftGu1kPrYl9mnk7Yo8FPNLipf7SeZ1VL3BQLt2Rd60EH5S9YfxO8+9zRjt5vsQk1g/FC/tuIB5dcng
HRP59WWj3riIi7ZRb1PDuJ8Q1ym7TOL3zZi/1kR97kdC9R3Y3+mGdprB9UpPoS/2AVW96jnFefBr6Pt0fbE/r3iq978uhn1ieain
cC541kUchfJwft2PvEUqu3E+PYR8wnwiHs4P+8GzLtaDUJ4BkU+8K3F/OK/fg3xcKh4+Z/mAK+9LHNfUU7gHPBvo91BD/3Ac3e/K
DybuD/UUPuTKD2N/F8vD59H3g2dDtCuUh3oK1XOKBzz94cvD9fAJV3458bxDPYWvufLJxHFAPYUnwLOOfk809A/1FJ5x5Y8T243r
909d+VzieYd6Cs+AZ13sK0N5qKdQ6Vy8gP1ibH+op/A7V/4+sd34ntmfXPlSYh7qKVR2exl2LRDfoTzUU/ilK1/xHC++PNRTGKne
oy7Tjh/mUyYqXYhIPQXyUE9hBDzr6PdyQ/9QT+Ek92V3pJ4CeZivORV6F61EPNRT2Fadj4MugK+Oh+JZQ7xVuhr7InVcyLMOnosd
/iWRugDkoQ5qxXMZ4m0+0m4893CFw78ycX+436x4rsL7y4uR/dmOebSKg3ejP0XkOrcDdrva4b83sd2op1DxXAM9hVi7HYf54Fr3
5bpIPRLyHI959GrwrKPfxzX0zwnwzwGHf0Ni/+yCfyqeQ2W9HbHj9ESs2/sdfh/r3K5InpMQB5XOzpFIvRjy7MbfFf4dON9+ksG3
YOSrTobdDjv8O2G33ZF224P7uveA53j48eSGcX0K+jPr8O8u6/v8PZ79GRD5zQL7bPWcYwz1ed6Rz80KkU/jecclsd9lPXXuhM8t
Bo18pjrXOSj4x7GPesDgKbG/KwTequjXg9inDxr5TEt/nfuYKq5eLerxNASe0POOg1gvLy2Ojet73rGyF9/HV7i+5x2reP+EK79u
4Pqed6zuH77hyp8jT6fGn+95R9YPPe/I+uq841bP+uq8I/WFRsTzkULYc0Jcp3CanndU752FnndU752Fnne03jujf/gcXeFY5x23
oz2jwFHnHatzyLcb+VmFR79tqfZtxv5t2ognzlvqfNa0EU+cp9S5phlj3Yk97ziJ6/icj9ep845qvfI979i0faXRvkmjX+q845Qx
r/qeW1TzqnVu8d+JX29kQMIAAA==
```
