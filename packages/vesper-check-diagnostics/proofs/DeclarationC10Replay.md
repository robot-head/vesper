# Observed direct scalar exchange with refined-update guard

This extends the selected declaration replay with an actual scalar exchange source whose caller returns a refined u8 and whose selected callee has the raw empty-tuple result. It retains the original full parsed source arrays, selected parameter pointers and the exact raw call site. It does not supply the runtime Frame, assume that descriptor identity represents a numeric value, or prove source execution, solver soundness or Chapter 1 closure.

## Real source capture

Reconstruct the unchanged actual native observer from [DeclarationObserverReplay.md](DeclarationObserverReplay.md), then insert the following exact line immediately before the final `let mut bytes=ChunkSeq::new[u8]();` in its main function:

```vesper
    if !observe(in "fn swap(inout left: u8 ~> { result: u8 | result == right }, inout right: u8 ~> { result: u8 | result == left }) { let saved = left; left = right; right = saved; } fn main() -> { n: u8 | n == 42 } { let mut x: u8 = 3; let mut y: u8 = 42; swap(inout x, inout y); if y == 3 { x } else { 0u8 } }",14,inout rows){return 34;}
```

Use its same package, pinned compiler, and exact dependency locks. Check and build without optimization, capture binary stdout. Expected status 42, five positive and ten negative metadata classifications. Raw output is 55,408 bytes and SHA-256 `ade5561536b5b049e4a3db58221eb66932c2d53fae432b5e582d23d1f9161b5f`. Its records use the same format, including case 14. The selected callee raw parameter-list ID is 5, direct call argument-list ID 8, call expression 22, argument expressions 20 and 21, result type pointer 12, and actual formal names 22 and 25. These are source IDs, not symbolic fixture slot numbers. The observer also rejects nonempty parsed constants arrays; case 14 must pass this guard.

## Finite declaration replay

Reconstruct Declaration.ves exactly as in [DeclarationUnitReplay.md](DeclarationUnitReplay.md). Remove only the final fixture-only `fn main()->i32{42}` and following whitespace, then append the exact Vesper block below, preserving its terminating newline. The resulting Replay.ves SHA-256 is `80944eeb3933778cdb5a8b2b907e48a31883e0ead7eae844f377d4d7567e8c1c`. Check, run, JIT and build this finite replay with the same pinned Vesper CLI. Expected result 42 in each execution.

Emit the unit Declaration.ves normally and apply only the existing reversible typing instance as in [DeclarationUnitReplay.md](DeclarationUnitReplay.md). In the same scratch import root, compile DeclarationCuts, DeclarationC10Data and DeclarationC10 with Lean 4.37.1 trust 0. The five audited statements establish the actual selected site, both complete metadata rows, the composed result and the actual selected empty tuple result. The original declaration/unit proofs remain unchanged.

```vesper
fn actual_case_14()->bool {
    let mut a=Ast {names:ChunkSeq::new[NameRow](),name_bytes:ChunkSeq::new[u8](),types:ChunkSeq::new[TypeNode](),exprs:ChunkSeq::new[ExprNode](),type_aliases:ChunkSeq::new[TypeAliasNode](),adts:ChunkSeq::new[AdtNode](),lists:ChunkSeq::new[ListRef](),pool:ChunkSeq::new[u32](),suffixes:ChunkSeq::new[u32]()};
    a.names.push(NameRow{first:0,len:7});
    a.name_bytes.push(60);
    a.name_bytes.push(101);
    a.name_bytes.push(114);
    a.name_bytes.push(114);
    a.name_bytes.push(111);
    a.name_bytes.push(114);
    a.name_bytes.push(62);
    a.names.push(NameRow{first:7,len:0});
    a.names.push(NameRow{first:7,len:6});
    a.name_bytes.push(114);
    a.name_bytes.push(101);
    a.name_bytes.push(116);
    a.name_bytes.push(117);
    a.name_bytes.push(114);
    a.name_bytes.push(110);
    a.names.push(NameRow{first:13,len:6});
    a.name_bytes.push(82);
    a.name_bytes.push(101);
    a.name_bytes.push(103);
    a.name_bytes.push(105);
    a.name_bytes.push(111);
    a.name_bytes.push(110);
    a.names.push(NameRow{first:19,len:7});
    a.name_bytes.push(36);
    a.name_bytes.push(114);
    a.name_bytes.push(101);
    a.name_bytes.push(103);
    a.name_bytes.push(105);
    a.name_bytes.push(111);
    a.name_bytes.push(110);
    a.names.push(NameRow{first:26,len:9});
    a.name_bytes.push(119);
    a.name_bytes.push(105);
    a.name_bytes.push(100);
    a.name_bytes.push(101);
    a.name_bytes.push(110);
    a.name_bytes.push(95);
    a.name_bytes.push(117);
    a.name_bytes.push(51);
    a.name_bytes.push(50);
    a.names.push(NameRow{first:35,len:8});
    a.name_bytes.push(119);
    a.name_bytes.push(105);
    a.name_bytes.push(100);
    a.name_bytes.push(101);
    a.name_bytes.push(110);
    a.name_bytes.push(95);
    a.name_bytes.push(117);
    a.name_bytes.push(56);
    a.names.push(NameRow{first:43,len:3});
    a.name_bytes.push(100);
    a.name_bytes.push(121);
    a.name_bytes.push(110);
    a.names.push(NameRow{first:46,len:2});
    a.name_bytes.push(91);
    a.name_bytes.push(93);
    a.names.push(NameRow{first:48,len:1});
    a.name_bytes.push(42);
    a.names.push(NameRow{first:49,len:11});
    a.name_bytes.push(36);
    a.name_bytes.push(112);
    a.name_bytes.push(114);
    a.name_bytes.push(111);
    a.name_bytes.push(106);
    a.name_bytes.push(101);
    a.name_bytes.push(99);
    a.name_bytes.push(116);
    a.name_bytes.push(105);
    a.name_bytes.push(111);
    a.name_bytes.push(110);
    a.names.push(NameRow{first:60,len:4});
    a.name_bytes.push(36);
    a.name_bytes.push(97);
    a.name_bytes.push(110);
    a.name_bytes.push(121);
    a.names.push(NameRow{first:64,len:6});
    a.name_bytes.push(36);
    a.name_bytes.push(115);
    a.name_bytes.push(112);
    a.name_bytes.push(108);
    a.name_bytes.push(97);
    a.name_bytes.push(116);
    a.names.push(NameRow{first:70,len:3});
    a.name_bytes.push(108);
    a.name_bytes.push(101);
    a.name_bytes.push(110);
    a.names.push(NameRow{first:73,len:2});
    a.name_bytes.push(70);
    a.name_bytes.push(110);
    a.names.push(NameRow{first:75,len:5});
    a.name_bytes.push(70);
    a.name_bytes.push(110);
    a.name_bytes.push(77);
    a.name_bytes.push(117);
    a.name_bytes.push(116);
    a.names.push(NameRow{first:80,len:6});
    a.name_bytes.push(70);
    a.name_bytes.push(110);
    a.name_bytes.push(79);
    a.name_bytes.push(110);
    a.name_bytes.push(99);
    a.name_bytes.push(101);
    a.names.push(NameRow{first:86,len:5});
    a.name_bytes.push(98);
    a.name_bytes.push(114);
    a.name_bytes.push(101);
    a.name_bytes.push(97);
    a.name_bytes.push(107);
    a.names.push(NameRow{first:91,len:8});
    a.name_bytes.push(99);
    a.name_bytes.push(111);
    a.name_bytes.push(110);
    a.name_bytes.push(116);
    a.name_bytes.push(105);
    a.name_bytes.push(110);
    a.name_bytes.push(117);
    a.name_bytes.push(101);
    a.names.push(NameRow{first:99,len:3});
    a.name_bytes.push(102);
    a.name_bytes.push(111);
    a.name_bytes.push(114);
    a.names.push(NameRow{first:102,len:1});
    a.name_bytes.push(45);
    a.names.push(NameRow{first:103,len:4});
    a.name_bytes.push(115);
    a.name_bytes.push(119);
    a.name_bytes.push(97);
    a.name_bytes.push(112);
    a.names.push(NameRow{first:107,len:4});
    a.name_bytes.push(108);
    a.name_bytes.push(101);
    a.name_bytes.push(102);
    a.name_bytes.push(116);
    a.names.push(NameRow{first:111,len:2});
    a.name_bytes.push(117);
    a.name_bytes.push(56);
    a.names.push(NameRow{first:113,len:6});
    a.name_bytes.push(114);
    a.name_bytes.push(101);
    a.name_bytes.push(115);
    a.name_bytes.push(117);
    a.name_bytes.push(108);
    a.name_bytes.push(116);
    a.names.push(NameRow{first:119,len:5});
    a.name_bytes.push(114);
    a.name_bytes.push(105);
    a.name_bytes.push(103);
    a.name_bytes.push(104);
    a.name_bytes.push(116);
    a.names.push(NameRow{first:124,len:5});
    a.name_bytes.push(115);
    a.name_bytes.push(97);
    a.name_bytes.push(118);
    a.name_bytes.push(101);
    a.name_bytes.push(100);
    a.names.push(NameRow{first:129,len:4});
    a.name_bytes.push(109);
    a.name_bytes.push(97);
    a.name_bytes.push(105);
    a.name_bytes.push(110);
    a.names.push(NameRow{first:133,len:1});
    a.name_bytes.push(110);
    a.names.push(NameRow{first:134,len:3});
    a.name_bytes.push(109);
    a.name_bytes.push(117);
    a.name_bytes.push(116);
    a.names.push(NameRow{first:137,len:1});
    a.name_bytes.push(120);
    a.names.push(NameRow{first:138,len:1});
    a.name_bytes.push(121);
    a.names.push(NameRow{first:139,len:2});
    a.name_bytes.push(61);
    a.name_bytes.push(61);
    a.names.push(NameRow{first:141,len:18});
    a.name_bytes.push(36);
    a.name_bytes.push(115);
    a.name_bytes.push(117);
    a.name_bytes.push(98);
    a.name_bytes.push(115);
    a.name_bytes.push(101);
    a.name_bytes.push(116);
    a.name_bytes.push(95);
    a.name_bytes.push(114);
    a.name_bytes.push(101);
    a.name_bytes.push(102);
    a.name_bytes.push(105);
    a.name_bytes.push(110);
    a.name_bytes.push(101);
    a.name_bytes.push(109);
    a.name_bytes.push(101);
    a.name_bytes.push(110);
    a.name_bytes.push(116);
    a.names.push(NameRow{first:159,len:14});
    a.name_bytes.push(36);
    a.name_bytes.push(115);
    a.name_bytes.push(116);
    a.name_bytes.push(114);
    a.name_bytes.push(111);
    a.name_bytes.push(110);
    a.name_bytes.push(103);
    a.name_bytes.push(95);
    a.name_bytes.push(117);
    a.name_bytes.push(112);
    a.name_bytes.push(100);
    a.name_bytes.push(97);
    a.name_bytes.push(116);
    a.name_bytes.push(101);
    a.names.push(NameRow{first:173,len:1});
    a.name_bytes.push(61);
    a.types.push(TypeNode{kind:1,a:23,b:0,c:0,d:0});
    a.types.push(TypeNode{kind:1,a:23,b:0,c:0,d:0});
    a.types.push(TypeNode{kind:1,a:24,b:0,c:0,d:0});
    a.types.push(TypeNode{kind:7,a:2,b:0,c:0,d:0});
    a.types.push(TypeNode{kind:1,a:33,b:1,c:0,d:0});
    a.types.push(TypeNode{kind:1,a:34,b:2,c:0,d:0});
    a.types.push(TypeNode{kind:1,a:23,b:0,c:0,d:0});
    a.types.push(TypeNode{kind:1,a:23,b:0,c:0,d:0});
    a.types.push(TypeNode{kind:1,a:24,b:0,c:0,d:0});
    a.types.push(TypeNode{kind:7,a:5,b:0,c:0,d:0});
    a.types.push(TypeNode{kind:1,a:33,b:3,c:0,d:0});
    a.types.push(TypeNode{kind:1,a:34,b:4,c:0,d:0});
    a.types.push(TypeNode{kind:2,a:0,b:0,c:0,d:0});
    a.types.push(TypeNode{kind:5,a:0,b:0,c:0,d:0});
    a.types.push(TypeNode{kind:1,a:23,b:0,c:0,d:0});
    a.types.push(TypeNode{kind:1,a:28,b:0,c:0,d:0});
    a.types.push(TypeNode{kind:7,a:16,b:0,c:0,d:0});
    a.types.push(TypeNode{kind:1,a:33,b:7,c:0,d:0});
    a.types.push(TypeNode{kind:1,a:23,b:0,c:0,d:0});
    a.types.push(TypeNode{kind:1,a:23,b:0,c:0,d:0});
    a.lists.push(ListRef{first:0,len:0});
    a.lists.push(ListRef{first:0,len:3});
    a.pool.push(1);
    a.pool.push(2);
    a.pool.push(3);
    a.lists.push(ListRef{first:3,len:2});
    a.pool.push(0);
    a.pool.push(4);
    a.lists.push(ListRef{first:5,len:3});
    a.pool.push(7);
    a.pool.push(8);
    a.pool.push(9);
    a.lists.push(ListRef{first:8,len:2});
    a.pool.push(6);
    a.pool.push(10);
    a.lists.push(ListRef{first:10,len:2});
    a.pool.push(0);
    a.pool.push(1);
    a.lists.push(ListRef{first:12,len:3});
    a.pool.push(0);
    a.pool.push(1);
    a.pool.push(2);
    a.lists.push(ListRef{first:15,len:3});
    a.pool.push(14);
    a.pool.push(15);
    a.pool.push(16);
    a.lists.push(ListRef{first:18,len:2});
    a.pool.push(0);
    a.pool.push(1);
    a.lists.push(ListRef{first:20,len:3});
    a.pool.push(3);
    a.pool.push(4);
    a.pool.push(5);
    a.exprs.push(ExprNode{kind:2,start:41,end:47,a:24,b:4294967295,c:4294967295,d:4294967295,e:4294967295});
    a.suffixes.push(4294967295);
    a.exprs.push(ExprNode{kind:2,start:51,end:56,a:25,b:4294967295,c:4294967295,d:4294967295,e:4294967295});
    a.suffixes.push(4294967295);
    a.exprs.push(ExprNode{kind:11,start:41,end:56,a:32,b:0,c:1,d:4294967295,e:4294967295});
    a.suffixes.push(4294967295);
    a.exprs.push(ExprNode{kind:2,start:94,end:100,a:24,b:4294967295,c:4294967295,d:4294967295,e:4294967295});
    a.suffixes.push(4294967295);
    a.exprs.push(ExprNode{kind:2,start:104,end:108,a:22,b:4294967295,c:4294967295,d:4294967295,e:4294967295});
    a.suffixes.push(4294967295);
    a.exprs.push(ExprNode{kind:11,start:94,end:108,a:32,b:3,c:4,d:4294967295,e:4294967295});
    a.suffixes.push(4294967295);
    a.exprs.push(ExprNode{kind:2,start:126,end:130,a:22,b:4294967295,c:4294967295,d:4294967295,e:4294967295});
    a.suffixes.push(4294967295);
    a.exprs.push(ExprNode{kind:2,start:132,end:136,a:22,b:4294967295,c:4294967295,d:4294967295,e:4294967295});
    a.suffixes.push(4294967295);
    a.exprs.push(ExprNode{kind:2,start:139,end:144,a:25,b:4294967295,c:4294967295,d:4294967295,e:4294967295});
    a.suffixes.push(4294967295);
    a.exprs.push(ExprNode{kind:12,start:132,end:144,a:35,b:7,c:8,d:4294967295,e:4294967295});
    a.suffixes.push(4294967295);
    a.exprs.push(ExprNode{kind:2,start:146,end:151,a:25,b:4294967295,c:4294967295,d:4294967295,e:4294967295});
    a.suffixes.push(4294967295);
    a.exprs.push(ExprNode{kind:2,start:154,end:159,a:26,b:4294967295,c:4294967295,d:4294967295,e:4294967295});
    a.suffixes.push(4294967295);
    a.exprs.push(ExprNode{kind:12,start:146,end:159,a:35,b:10,c:11,d:4294967295,e:4294967295});
    a.suffixes.push(4294967295);
    a.exprs.push(ExprNode{kind:5,start:112,end:162,a:6,b:4294967295,c:4294967295,d:4294967295,e:4294967295});
    a.suffixes.push(4294967295);
    a.exprs.push(ExprNode{kind:2,start:186,end:187,a:28,b:4294967295,c:4294967295,d:4294967295,e:4294967295});
    a.suffixes.push(4294967295);
    a.exprs.push(ExprNode{kind:1,start:191,end:193,a:0,b:4294967295,c:4294967295,d:4294967295,e:4294967295});
    a.suffixes.push(4294967295);
    a.exprs.push(ExprNode{kind:11,start:186,end:193,a:32,b:14,c:15,d:4294967295,e:4294967295});
    a.suffixes.push(4294967295);
    a.exprs.push(ExprNode{kind:1,start:214,end:215,a:1,b:4294967295,c:4294967295,d:4294967295,e:4294967295});
    a.suffixes.push(4294967295);
    a.exprs.push(ExprNode{kind:1,start:233,end:235,a:2,b:4294967295,c:4294967295,d:4294967295,e:4294967295});
    a.suffixes.push(4294967295);
    a.exprs.push(ExprNode{kind:2,start:237,end:241,a:21,b:4294967295,c:4294967295,d:4294967295,e:4294967295});
    a.suffixes.push(4294967295);
    a.exprs.push(ExprNode{kind:2,start:248,end:249,a:30,b:4294967295,c:4294967295,d:4294967295,e:4294967295});
    a.suffixes.push(4294967295);
    a.exprs.push(ExprNode{kind:2,start:257,end:258,a:31,b:4294967295,c:4294967295,d:4294967295,e:4294967295});
    a.suffixes.push(4294967295);
    a.exprs.push(ExprNode{kind:6,start:237,end:259,a:19,b:0,c:8,d:4294967295,e:4294967295});
    a.suffixes.push(4294967295);
    a.exprs.push(ExprNode{kind:2,start:264,end:265,a:31,b:4294967295,c:4294967295,d:4294967295,e:4294967295});
    a.suffixes.push(4294967295);
    a.exprs.push(ExprNode{kind:1,start:269,end:270,a:3,b:4294967295,c:4294967295,d:4294967295,e:4294967295});
    a.suffixes.push(4294967295);
    a.exprs.push(ExprNode{kind:11,start:264,end:270,a:32,b:23,c:24,d:4294967295,e:4294967295});
    a.suffixes.push(4294967295);
    a.exprs.push(ExprNode{kind:2,start:273,end:274,a:30,b:4294967295,c:4294967295,d:4294967295,e:4294967295});
    a.suffixes.push(4294967295);
    a.exprs.push(ExprNode{kind:5,start:271,end:276,a:0,b:26,c:4294967295,d:4294967295,e:4294967295});
    a.suffixes.push(4294967295);
    a.exprs.push(ExprNode{kind:1,start:284,end:284,a:4,b:4294967295,c:4294967295,d:4294967295,e:4294967295});
    a.suffixes.push(4294967295);
    a.exprs.push(ExprNode{kind:10,start:284,end:287,a:6,b:28,c:4294967295,d:4294967295,e:4294967295});
    a.suffixes.push(23);
    a.exprs.push(ExprNode{kind:5,start:282,end:289,a:0,b:29,c:4294967295,d:4294967295,e:4294967295});
    a.suffixes.push(4294967295);
    a.exprs.push(ExprNode{kind:13,start:261,end:289,a:25,b:27,c:30,d:4294967295,e:4294967295});
    a.suffixes.push(4294967295);
    a.exprs.push(ExprNode{kind:5,start:196,end:291,a:9,b:31,c:4294967295,d:4294967295,e:4294967295});
    a.suffixes.push(4294967295);
    let pm0=ParamNode{name:22,pass:1,projections:0,projection_passes:0,ty:5,start:8,end:58};
    let pm1=ParamNode{name:25,pass:1,projections:0,projection_passes:0,ty:11,start:60,end:110};
    let view0=match project_metadata(in a,0,pm0,pm1){Option::Some(v)=>v,Option::None=>return false,};
    if !(view0.formal==22 && view0.other_formal==25 && view0.source_type==5 && view0.before_type==0 && view0.after_type==4 && view0.summary_type==1 && view0.before_shape.kind==1 && view0.before_shape.width==8 && view0.post.state==1 && view0.post.binder==24 && view0.post.expr==2 && view0.post.shape.kind==1 && view0.post.shape.width==8 && view0.post.ty==1 && view0.eq_root.a==32 && view0.eq_root.b==0 && view0.eq_root.c==1 && view0.eq_left.kind==2 && view0.eq_left.a==24 && view0.eq_right.kind==2 && view0.eq_right.a==25 && view0.eq_operator_code==36){return false;}
    let view1=match project_metadata(in a,1,pm1,pm0){Option::Some(v)=>v,Option::None=>return false,};
    if !(view1.formal==25 && view1.other_formal==22 && view1.source_type==11 && view1.before_type==6 && view1.after_type==10 && view1.summary_type==2 && view1.before_shape.kind==1 && view1.before_shape.width==8 && view1.post.state==1 && view1.post.binder==24 && view1.post.expr==5 && view1.post.shape.kind==1 && view1.post.shape.width==8 && view1.post.ty==7 && view1.eq_root.a==32 && view1.eq_root.b==3 && view1.eq_root.c==4 && view1.eq_left.kind==2 && view1.eq_left.a==24 && view1.eq_right.kind==2 && view1.eq_right.a==22 && view1.eq_operator_code==36){return false;}
    let mut decl=DeclAst{core:a,fns:ChunkSeq::new[FnNode](),params:ChunkSeq::new[ParamNode](),args:ChunkSeq::new[ArgNode](),stmts:ChunkSeq::new[StmtNode](),pats:ChunkSeq::new[PatNode]()};
    decl.fns.push(FnNode{name:21,fip:false,generics:0,params:5,result:12,effects:0,body:13,start:0,end:162});
    decl.fns.push(FnNode{name:27,fip:false,generics:0,params:0,result:17,effects:1,body:32,start:163,end:291});
    decl.params.push(ParamNode{name:22,pass:1,projections:0,projection_passes:0,ty:5,start:8,end:58});
    decl.params.push(ParamNode{name:25,pass:1,projections:0,projection_passes:0,ty:11,start:60,end:110});
    decl.args.push(ArgNode{pass:1,explicit:true,expr:20,projections:0});
    decl.args.push(ArgNode{pass:1,explicit:true,expr:21,projections:0});
    decl.stmts.push(StmtNode{kind:1,pat:0,ty:13,value:6,mutable:false});
    decl.stmts.push(StmtNode{kind:2,pat:4294967295,ty:4294967295,value:9,mutable:false});
    decl.stmts.push(StmtNode{kind:2,pat:4294967295,ty:4294967295,value:12,mutable:false});
    decl.stmts.push(StmtNode{kind:1,pat:1,ty:18,value:17,mutable:true});
    decl.stmts.push(StmtNode{kind:1,pat:2,ty:19,value:18,mutable:true});
    decl.stmts.push(StmtNode{kind:2,pat:4294967295,ty:4294967295,value:22,mutable:false});
    decl.pats.push(PatNode{kind:2,start:118,end:123,a:26,b:4294967295,c:4294967295});
    decl.pats.push(PatNode{kind:2,start:206,end:207,a:30,b:4294967295,c:4294967295});
    decl.pats.push(PatNode{kind:2,start:225,end:226,a:31,b:4294967295,c:4294967295});
    let selected=match direct_post_metadata(in decl){Option::Some(v)=>v,Option::None=>return false,};
    if !(selected.site.target.at==0 && selected.site.target.f.name==21 && selected.site.target.f.params==5 && selected.site.target.f.generics==0 && selected.site.pm0id==0 && selected.site.pm1id==1 && selected.site.call_id==22 && selected.site.call.a==19 && selected.site.callee.a==21 && selected.site.call.b==0 && selected.site.call.c==8 && selected.site.ar0id==0 && selected.site.ar1id==1 && selected.site.caller_id==1 && selected.site.caller.body==32 && selected.site.stmt_list==9){return false;}
    if !(selected.site.stmt_ordinal==2 && selected.site.stmt_raw==5 && selected.site.target.f.name==21 && selected.site.target.f.fip==false && selected.site.target.f.generics==0 && selected.site.target.f.params==5 && selected.site.target.f.result==12 && selected.site.target.f.effects==0 && selected.site.target.f.body==13 && selected.site.target.f.start==0 && selected.site.target.f.end==162 && selected.site.caller.name==27 && selected.site.caller.fip==false && selected.site.caller.generics==0 && selected.site.caller.params==0 && selected.site.caller.result==17){return false;}
    if !(selected.site.caller.effects==1 && selected.site.caller.body==32 && selected.site.caller.start==163 && selected.site.caller.end==291 && selected.site.pm0.name==22 && selected.site.pm0.pass==1 && selected.site.pm0.projections==0 && selected.site.pm0.projection_passes==0 && selected.site.pm0.ty==5 && selected.site.pm0.start==8 && selected.site.pm0.end==58 && selected.site.pm1.name==25 && selected.site.pm1.pass==1 && selected.site.pm1.projections==0 && selected.site.pm1.projection_passes==0 && selected.site.pm1.ty==11){return false;}
    if !(selected.site.pm1.start==60 && selected.site.pm1.end==110 && selected.site.ar0.pass==1 && selected.site.ar0.explicit==true && selected.site.ar0.expr==20 && selected.site.ar0.projections==0 && selected.site.ar1.pass==1 && selected.site.ar1.explicit==true && selected.site.ar1.expr==21 && selected.site.ar1.projections==0 && selected.site.call.kind==6 && selected.site.call.start==237 && selected.site.call.end==259 && selected.site.call.a==19 && selected.site.call.b==0 && selected.site.call.c==8){return false;}
    if !(selected.site.call.d==4294967295 && selected.site.call.e==4294967295 && selected.site.callee.kind==2 && selected.site.callee.start==237 && selected.site.callee.end==241 && selected.site.callee.a==21 && selected.site.callee.b==4294967295 && selected.site.callee.c==4294967295 && selected.site.callee.d==4294967295 && selected.site.callee.e==4294967295 && selected.first.formal==22 && selected.first.other_formal==25 && selected.first.source_type==5 && selected.first.before_type==0 && selected.first.after_type==4 && selected.first.summary_type==1){return false;}
    if !(selected.first.before_shape.kind==1 && selected.first.before_shape.width==8 && selected.first.post.state==1 && selected.first.post.binder==24 && selected.first.post.expr==2 && selected.first.post.shape.kind==1 && selected.first.post.shape.width==8 && selected.first.post.ty==1 && selected.first.eq_root.a==32 && selected.first.eq_root.b==0 && selected.first.eq_root.c==1 && selected.first.eq_left.kind==2 && selected.first.eq_left.a==24 && selected.first.eq_right.kind==2 && selected.first.eq_right.a==25 && selected.first.eq_operator_code==36){return false;}
    if !(selected.second.formal==25 && selected.second.other_formal==22 && selected.second.source_type==11 && selected.second.before_type==6 && selected.second.after_type==10 && selected.second.summary_type==2 && selected.second.before_shape.kind==1 && selected.second.before_shape.width==8 && selected.second.post.state==1 && selected.second.post.binder==24 && selected.second.post.expr==5 && selected.second.post.shape.kind==1 && selected.second.post.shape.width==8 && selected.second.post.ty==7 && selected.second.eq_root.a==32 && selected.second.eq_root.b==3){return false;}
    if !(selected.second.eq_root.c==4 && selected.second.eq_left.kind==2 && selected.second.eq_left.a==24 && selected.second.eq_right.kind==2 && selected.second.eq_right.a==22 && selected.second.eq_operator_code==36){return false;}
    if !unit_type(in decl.core,selected.site.target.f.result){return false;}
    true
}
fn main()->i32 {
    if !actual_case_14(){return 114;}
    42
}
```
