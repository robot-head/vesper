# Refined update classification at the observed scalar site

The production predicate `refined_update` tests refined SUM payloads (Option, Box or Result), including the before and after sides. A scalar strong-update postcondition alone does not imply this predicate. This source replay checks the two actual ordinary scalar parameter type IDs from [DeclarationC10Replay.md](DeclarationC10Replay.md), not selected fixture flags. No arbitrary Option/Result or full checker theorem is implied by these two equations.

Use an independent scratch import root. Reconstruct the unit Declaration.ves exactly as in [DeclarationUnitReplay.md](DeclarationUnitReplay.md), then insert the following three literal production declarations directly before its final fixture-only main. They come from the locked actual source_proof.ves.

```vesper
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
```

The modified finite source is SHA-256 `fd4ebbea8c504b80263ae35477d5ffb55fd8eb88861e80399e2c7c312a6b002a`. Normal emission to Declaration.lean produces SHA-256 `15e2f3d642b810f48d33d6ddcdf0c38e65da4373611cefa6aeaf3fd97a45e845`; insert only the original reversible typing-only Shape instance before the same Pred declaration. The adapted generated SHA-256 is `2f206f8de7f6af53ba2aca5d7f6553a4baad1e45139f6c829fba4b1534303c68`. Build DeclarationC10Data and DeclarationC10Refined in this independent scratch root against that generated file; no cross-universe type cast or generated semantic edit. The same exact observed source arena data are reused, not duplicated.

For native replay, use the exact finite case 14 block from [DeclarationC10Replay.md](DeclarationC10Replay.md) after the modified declaration prefix and insert the following exact two lines immediately before the case's final `    true`:

```vesper
    if refined_option(in decl.core,selected.site.pm0.ty) || refined_option(in decl.core,before(in decl.core,selected.site.pm0.ty)) || refined_option(in decl.core,after(in decl.core,selected.site.pm0.ty)) || refined_update(in decl.core,selected.site.pm0.ty){return false;}
    if refined_option(in decl.core,selected.site.pm1.ty) || refined_option(in decl.core,before(in decl.core,selected.site.pm1.ty)) || refined_option(in decl.core,after(in decl.core,selected.site.pm1.ty)) || refined_update(in decl.core,selected.site.pm1.ty){return false;}
```

The reconstructed Replay.ves SHA-256 is `054f9a6560f54150ff7e9ee0aa346c3309822db600f28d47e8e3d00500803d2d`. Expected false for all six `refined_option` and both `refined_update`. Check and execute with the pinned compiler. These are actual source type-query observations, not a full source checker acceptance theorem.

## Real parsed refined Option controls

Reconstruct the native observer from [DeclarationObserverReplay.md](DeclarationObserverReplay.md) in its own scratch package. Replace its main function (from the line `fn main()->i32 eff [Ffi[StdFs]] {` to end of file) with the three original production declarations above, followed by a blank line and the exact Vesper block below. The reconstructed src/main.ves SHA-256 is `b96d0aa8d8b30785bd0ef137be9ef5d48b22b11a69dcda789112538d95c2305d`. The package dependency closure and source locks are unchanged. Check and build without optimization, then capture binary stdout. Expected exit 42 and 17,400 bytes SHA-256 `6662a0d5316a41a1e167cee3bdce8232f24182c84a28e04103f28ded849fd384`.

The raw output follows the same little-endian record framing; header magic 73819044217, format 3, payload 2172 words. Tags 1–6 retain the actual source arrays; tag 14 has 13 fields: selected function index, function parameter-list pointer, raw parameter storage index, selected parameter type ID, before type ID, after type ID, Option payload IDs at selected/before/after type, three refined-option flags and refined-update flag. All five source observations preserve exact parsed IDs and are reproduced by the five additional audited kernel equations in DeclarationC10Refined. They are a query classification, not a complete typechecker rejection or source execution claim.

| Case | Selected/before/after type IDs | Refined option flags | Refined update |
| --- | --- | --- | --- |
| ordinary scalar | 0/0/0 | false/false/false | false |
| refined scalar | 3/3/3 | false/false/false | false |
| plain Option | 1/1/1 | false/false/false | false |
| refined Option | 4/4/4 | true/true/true | true |
| strong update into refined Option | 7/1/6 | false/false/true | true |

```vesper
const FORMAT_REFINED_GUARDS:u64=3;

fn observe_guard(in source:Str,case:u64,expected:bool,inout rows:ChunkSeq[u64])->bool{
    let parsed=lower_source(in source);
    if !parsed.p.d.code.is_empty(){return false;}
    let a=parsed.ast;
    let mut count:u64=0;
    let mut fid:u64=0;
    for i in 0..a.fns.len(){
        let f=match a.fns.at(i){Option::Some(x)=>x,Option::None=>return false,};
        if named(in a,f.name,in "guard"){count=count+%1;fid=i;}
    }
    if count!=1{return false;}
    let f=match a.fns.at(fid){Option::Some(x)=>x,Option::None=>return false,};
    if list_len(in a,f.generics)!=0 || list_len(in a,f.params)!=1{return false;}
    let raw=list_at(in a,f.params,0);
    let pm=match a.params.get(idx_from_raw[ParamNode](raw)){Option::Some(x)=>x,Option::None=>return false,};
    if pm.pass!=1{return false;}
    let pre=before(in a,pm.ty);let post=after(in a,pm.ty);
    let payload=option_payload(in a,pm.ty);
    let before_payload=option_payload(in a,pre);
    let after_payload=option_payload(in a,post);
    let r=refined_update(in a,pm.ty);
    if r!=expected{return false;}
    header(inout rows,14,case,13);
    rows.push(fid);word(inout rows,f.params);word(inout rows,raw);
    word(inout rows,pm.ty);word(inout rows,pre);word(inout rows,post);
    word(inout rows,payload);word(inout rows,before_payload);word(inout rows,after_payload);
    rows.push(if refined_option(in a,pm.ty){1}else{0});
    rows.push(if refined_option(in a,pre){1}else{0});
    rows.push(if refined_option(in a,post){1}else{0});
    rows.push(if r{1}else{0});
    emit_tables(in a,case,inout rows)
}
fn main()->i32 eff [Ffi[StdFs]] {
    let mut rows=ChunkSeq::new[u64]();
    if !observe_guard(in "fn guard(inout x: u8) {} fn main()->i32{42}",0,false,inout rows){return 40;}
    if !observe_guard(in "fn guard(inout x: { n: u8 | n == 3 }) {} fn main()->i32{42}",1,false,inout rows){return 41;}
    if !observe_guard(in "fn guard(inout x: Option[u8]) {} fn main()->i32{42}",2,false,inout rows){return 45;}
    if !observe_guard(in "fn guard(inout x: Option[{ n: u8 | n == 3 }]) {} fn main()->i32{42}",3,true,inout rows){return 43;}
    if !observe_guard(in "fn guard(inout x: Option[u8] ~> Option[{ n: u8 | n == 3 }]) {} fn main()->i32{42}",4,true,inout rows){return 44;}
    let mut bytes=ChunkSeq::new[u8]();
    push_word(inout bytes,MAGIC);push_word(inout bytes,FORMAT_REFINED_GUARDS);push_word(inout bytes,rows.len());
    for i in 0..rows.len(){push_word(inout bytes,rows.try_get(i).unwrap_or(0));}
    answer(in bytes.as_slice())
}
```
