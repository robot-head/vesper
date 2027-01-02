# Actual source fresh wire arena replay

Copy the exact Vesper code block to `FreshArena.ves`. This fixture
supplies a finite Context and prior arena, exercises the original
allocation and intern functions, and checks every retained/new wire.
See [FreshArenaSourceProof.md](FreshArenaSourceProof.md) for scope.
The expected native process exit value is 42.

```vesper
// Exact source fresh/fresh_val/intern slice. Prover is the explicit ctx,wires projection; input Context is supplied (not asserting SAT or real context construction).
const V_OPAQUE: u64 = 8;

const V_UNKNOWN: u64 = 5;

pub const KIND_BOOL: u64 = 0;

pub const KIND_UNSIGNED: u64 = 1;

pub const KIND_SIGNED: u64 = 2;

pub const MAX_TERM_WIDTH: u64 = 128;

const LITERAL_RADIX:u64=2;

copy struct Shape {
    kind: u64,
    width: u64,
}

copy struct Val {
    kind: u64,
    width: u64,
    at: u64,
}

pub struct Term {
    pub kind: u64,
    // Least significant bit first; a Boolean has exactly one wire.
    pub bits: ChunkSeq[u64],
    // True exactly when every checked operation inside the term is defined.
    pub defined: u64,
}

copy struct EqRecord {width:u64,wire:u64}

struct Builder {
    inputs:u64,
    left:ChunkSeq[u64],
    right:ChunkSeq[u64],
    records:ChunkSeq[EqRecord],
    refused:u64,
}

struct Context {
    g: Builder,
    next: u64,
    falsity: u64,
    assumed: u64,
    products: bool,
}

struct Prover { ctx:Context, wires:ChunkSeq[u64] }

fn unknown() -> Val {
    Val { kind: V_UNKNOWN, width: 0, at: 0 }
}

fn opaque() -> Val {
    Val { kind: V_OPAQUE, width: 0, at: 0 }
}

fn typed(s: Shape) -> bool {
    s.kind == KIND_BOOL || s.kind == KIND_UNSIGNED || s.kind == KIND_SIGNED
}

pub fn opposite(lit: u64) -> u64 {
    lit ^ 1
}

pub fn truth(in ctx: Context) -> u64 {
    opposite(ctx.falsity)
}

fn make(kind: u64, sink bits: ChunkSeq[u64], defined: u64) -> Term {
    Term { kind, bits, defined }
}

pub fn input_bit(index: u64) -> u64 {
    (index +% 1) *% LITERAL_RADIX
}

pub fn fresh(inout ctx: Context, kind: u64, width: u64) -> Option[Term] {
    let wires = if kind == KIND_BOOL { 1 } else { width };
    if wires == 0
        || wires > MAX_TERM_WIDTH
        || (kind == KIND_BOOL && width != 1)
        || (ctx.next +% wires) > ctx.g.inputs
        || (ctx.next +% wires) < ctx.next
    {
        return Option::None;
    }
    let mut bits = ChunkSeq::new[u64]();
    for i in 0..wires {
        bits.push(input_bit(ctx.next +% i));
    }
    ctx.next = ctx.next +% wires;
    Option::Some(make(kind, sink bits, truth(in ctx)))
}

fn intern(inout p.{wires}: Prover, in t: Term) -> Val {
    let at = p.wires.len();
    p.wires.extend(in t.bits.as_slice());
    Val { kind: t.kind, width: t.bits.len(), at }
}

fn fresh_val(inout p.{ctx, wires}: Prover, s: Shape) -> Val {
    if s.kind == V_OPAQUE {
        return opaque();
    }
    if !typed(s) {
        return unknown();
    }
    match fresh(inout p.ctx, s.kind, s.width) {
        Option::Some(t) => intern(inout p, in t),
        Option::None => unknown(),
    }
}

fn shape(kind: u64, width: u64) -> Shape {
    Shape { kind, width }
}
fn seeded(start:u64,budget:u64,prefix:u64)->Prover {
    let g=Builder{inputs:budget,left:ChunkSeq::new[u64](),right:ChunkSeq::new[u64](),records:ChunkSeq::new[EqRecord](),refused:0};
    let ctx=Context{g,next:start,falsity:2,assumed:3,products:false};
    let mut wires=ChunkSeq::new[u64]();
    for i in 0..prefix {wires.push(901+%i);}
    Prover{ctx,wires}
}

fn prefix_matches(in p:Prover,prefix:u64)->bool {
    for i in 0..prefix {if p.wires.try_get(i)!=Option::Some(901+%i){return false;}}
    true
}

fn admitted(start:u64,width:u64,kind:u64,prefix:u64)->bool {
    let mut p=seeded(start,start+%width,prefix);
    let v=fresh_val(inout p,shape(kind,width));
    if v.kind!=kind || v.width!=width || v.at!=prefix || p.ctx.next!=start+%width
        || p.ctx.g.inputs!=start+%width || p.ctx.falsity!=2 || p.ctx.assumed!=3
        || p.ctx.g.left.len()!=0 || p.ctx.g.right.len()!=0 || p.wires.len()!=prefix+%width
        || !prefix_matches(in p,prefix){return false;}
    for i in 0..width {if p.wires.try_get(prefix+%i)!=Option::Some(input_bit(start+%i)){return false;}}
    true
}

fn refused(start:u64,budget:u64,width:u64,kind:u64,prefix:u64,expect:u64)->bool {
    let mut p=seeded(start,budget,prefix);
    let v=fresh_val(inout p,shape(kind,width));
    v.kind==expect && v.width==0 && v.at==0 && p.ctx.next==start
        && p.ctx.g.inputs==budget && p.ctx.falsity==2 && p.ctx.assumed==3
        && p.wires.len()==prefix && prefix_matches(in p,prefix)
}

fn main()->i32 {
    for width in 1..129 {
        for kind in 1..3 {
            for start in 0..4 {
                for prefix in 0..4 {
                    if !admitted(start,width,kind,prefix){return 121;}
                    if !refused(start,start+%width-%1,width,kind,prefix,V_UNKNOWN){return 122;}
                }
            }
        }
    }
    for prefix in 0..4 {
        if !admitted(3,1,KIND_BOOL,prefix){return 123;}
        if !refused(3,4,2,KIND_BOOL,prefix,V_UNKNOWN){return 124;}
        if !refused(3,4,0,KIND_UNSIGNED,prefix,V_UNKNOWN){return 125;}
        if !refused(3,200,129,KIND_SIGNED,prefix,V_UNKNOWN){return 126;}
        if !refused(18446744073709551615,18446744073709551615,2,KIND_UNSIGNED,prefix,V_UNKNOWN){return 127;}
        if !refused(3,4,1,9,prefix,V_UNKNOWN){return 128;}
        if !refused(3,4,1,V_OPAQUE,prefix,V_OPAQUE){return 129;}
    }
    42
}
```
