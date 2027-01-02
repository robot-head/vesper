# Component instance, canonical operation and authorization source replay

This is a **native/evaluator source replay**, not a Lean kernel proof of the full parser or grant fold. Its companion [name/signature proof](ComponentNameProof.md) identifies the exact smaller kernel-supported source closure and the unavailable bridge.

The fixture combines the exact production records and transition functions `instance_type`, `canonical`, `authorize` and their actual decoder/name/callable helpers. The standalone fixture includes the exact checked-in guard sugar declaration instead of its import (the same sugar expansion, unchanged production transition bodies). Inputs independently assemble component instance-declaration and canonical-operation byte subsequences. They supply the containing Graph's imported-state flag and canonical alias/resource/signature rows rather than claiming to decode the entire top-level component. On parser/canonical failure the observer reports only the Fail code, not speculative partial mutated state. On success it observes complete cursor, symbol/lowered arrays and alias records and the separate authorization status. Unknown and malformed controls exercise actual refusal, not host execution.

Expected: using official bootstrap-vesper-4 pin and complete fixture below as `Main.ves`, check JSON no diagnostics; evaluator, JIT and native executable return 42. The full normal Lean emitter is unsupported (iterative effectful CFG/tail returns); no claim of a complete decoder or authorization fold kernel theorem.

## Exact full source fixture

```vesper
pub sugar guard: stmt {
    rule (
        guard let Option::Some($name:ident) = $rhs:expr else {
            return $error:expr;
        }; $..rest:stmts
    ) => {
        let $name = match $rhs {
            Option::Some(payload) => payload,
            Option::None => {
                return $error;
            },
        };
        $..rest
    }
    rule (guard let $pat:pat = $rhs:expr else $diverge:block; $..rest:stmts) => {
        match $rhs {
            $pat => {
                $..rest
            },
            _ => {
                let rejected: Never = $diverge;
                rejected
            },
        }
    }
}

pub const INVALID: u64 = 1;

pub const LINK_ERROR: u64 = 2;

pub const MAX_IMPORTS: u64 = 32;

pub const WORD_BITS: u64 = 32;

pub const LONG_BITS: u64 = 64;

pub const LEB_BITS: u64 = 7;

pub const LEB_MASK: u8 = 127;

pub const LEB_SIGN: u8 = 64;

pub const LEB_MORE: u8 = 128;

pub const OCTET_BITS: u64 = 8;

pub const CTOR: u64 = 1;

pub const TAG: u64 = 2;

pub const LEND: u64 = 3;

pub const RAW: u64 = 4;

pub const UNLEND: u64 = 5;

pub const CONSUME: u64 = 6;

pub const PEEK: u64 = 7;

pub const DROP: u64 = 8;

pub const CAP_CREATE: u64 = 1;

pub const CAP_TAG: u64 = 2;

pub const CAP_LEND: u64 = 4;

pub const CAP_RAW: u64 = 8;

pub const CAP_UNLEND: u64 = 16;

pub const CAP_CONSUME: u64 = 32;

pub const CAP_PEEK_RAW: u64 = 64;

pub const CAP_DROP: u64 = 128;

pub const ALL_HOST_IMPORTS: u64 = CAP_CREATE
    | CAP_TAG
    | CAP_LEND
    | CAP_RAW
    | CAP_UNLEND
    | CAP_CONSUME
    | CAP_PEEK_RAW
    | CAP_DROP;

pub const CAPABILITY_DENIED: u64 = 38;

pub const TYPE_FUNC: u8 = 0x40;

pub const OWN: u8 = 0x69;

pub const BORROW: u8 = 0x68;

pub const BOOL: u8 = 0x7f;

pub const S32: u8 = 0x7a;

pub const U32: u8 = 0x79;

pub const U64: u8 = 0x77;

pub const DECL_TYPE: u8 = 1;

pub const DECL_EXPORT: u8 = 4;

pub const TYPE_KIND: u8 = 3;

pub const FUNCTION_KIND: u8 = 1;

pub const SUB_RESOURCE: u8 = 1;

pub const IMPORT_NAME: u8 = 0;

pub const SINGLE_RESULT: u8 = 0;

const BLOB: Str = "blob";

pub const LOWER: u8 = 1;

pub const RESOURCE_DROP: u8 = 3;

pub const LIFT: u8 = 0;

pub const SYNC: u8 = 0;

pub const POST_RETURN_OPTION: u8 = 5;

pub copy struct Cursor {
    pos: u64,
    end: u64,
}

pub copy struct Scope {
    name: Cursor,
    exports: Cursor,
}

pub copy struct Link {
    name: Cursor,
    kind: u64,
}

copy struct Type {
    kind: u8,
    input: u8,
    output: u8,
}

struct Graph {
    module: Cursor,
    adapters: Adapters,
    types: u64,
    instance_type: Option[u64],
    resource_type: Option[u64],
    signatures: ChunkSeq[LiftType],
    params: ChunkSeq[u8],
    imported: bool,
    instantiated: bool,
    names: ChunkSeq[Cursor],
    core_exports: ChunkSeq[Cursor],
    core_export: Cursor,
    cleanup: Cursor,
    exported: bool,
    symbols: ChunkSeq[u64],
    aliases: ChunkSeq[Callable],
    lowered: ChunkSeq[u64],
}

copy struct LiftType {
    id: Option[u64],
    params: Cursor,
    result: u8,
}

copy struct Callable {
    // The host function this alias names, or none for a guest function.
    host: Option[u64],
    core: Cursor,
    cleanup: Cursor,
    signature: LiftType,
}

pub struct Adapters {
    lists: ChunkSeq[Cursor],
    links: ChunkSeq[Link],
    arguments: ChunkSeq[Scope],
}

pub fn require(ok: bool) eff [Fail[u64]] {
    if !ok {
        Fail::raise(INVALID);
    }
}

pub fn read(in data: Slice[u8], inout c.{pos, end}: Cursor) -> u8 eff [Fail[u64]] {
    if c.pos >= c.end {
        return Fail::raise(INVALID);
    }
    let at = c.pos;
    c.pos = at +% 1;
    match data.try_get(at) {
        Option::Some(value) => value,
        Option::None => Fail::raise(INVALID),
    }
}

pub fn leb(in data: Slice[u8], inout c: Cursor, bits: u64, signed: bool) -> u64 eff [Fail[u64]] {
    let mut value: u64 = 0;
    let mut shift: u64 = 0;
    loop {
        if shift >= bits {
            return Fail::raise(INVALID);
        }
        let b = read(in data, inout c);
        let payload = b & LEB_MASK;
        let negative = signed && (payload & LEB_SIGN) != 0;
        let left = bits -% shift;
        if left < LEB_BITS {
            let width = if signed { left -% 1 } else { left };
            let top = wrapping_shr_u64(widen_u64(payload), wrapping_u32(width));
            let ones = wrapping_shr_u64(widen_u64(LEB_MASK), wrapping_u32(width));
            require(if negative { top == ones } else { top == 0 });
        }
        value = value | wrapping_shl_u64(widen_u64(payload), wrapping_u32(shift));
        shift = shift +% LEB_BITS;
        if (b & LEB_MORE) == 0 {
            if negative && shift < LONG_BITS {
                value = value | wrapping_shl_u64(0 -% 1, wrapping_u32(shift));
            }
            return if bits == WORD_BITS {
                widen_u64(wrapping_u32(value))
            } else {
                value
            };
        }
    }
}

pub fn index(in data: Slice[u8], inout c: Cursor) -> u64 eff [Fail[u64]] {
    leb(in data, inout c, WORD_BITS, false)
}

pub fn span(in data: Slice[u8], inout c: Cursor) -> Cursor eff [Fail[u64]] {
    let size = index(in data, inout c);
    let pos = c.pos;
    require(size <= c.end -% pos);
    c.pos = pos +% size;
    Cursor { pos, end: c.pos }
}

pub fn named(in data: Slice[u8], range: Cursor, in text: Str) -> bool {
    let bytes = text.as_bytes();
    if range.end -% range.pos != bytes.len() {
        return false;
    }
    for i in 0..bytes.len() {
        if data.try_get(range.pos +% i) != bytes.try_get(i) {
            return false;
        }
    }
    true
}

pub fn permits_imports(requested: u64, granted: u64) -> bool {
    (requested & granted) == requested
}

pub fn adapters() -> Adapters {
    Adapters {
        lists: ChunkSeq::new[Cursor](),
        links: ChunkSeq::new[Link](),
        arguments: ChunkSeq::new[Scope](),
    }
}

fn graph() -> Graph {
    let none = Cursor { pos: 0, end: 0 };
    Graph {
        module: none,
        adapters: adapters(),
        types: 0,
        instance_type: Option::None,
        resource_type: Option::None,
        signatures: ChunkSeq::new[LiftType](),
        params: ChunkSeq::new[u8](),
        imported: false,
        instantiated: false,
        names: ChunkSeq::new[Cursor](),
        core_exports: ChunkSeq::new[Cursor](),
        core_export: none,
        cleanup: none,
        exported: false,
        symbols: ChunkSeq::new[u64](),
        aliases: ChunkSeq::new[Callable](),
        lowered: ChunkSeq::new[u64](),
    }
}

pub fn expect(in bytes: Slice[u8], inout c: Cursor, tag: u8) eff [Fail[u64]] {
    require(read(in bytes, inout c) == tag);
}

fn matches_host(in bytes: Slice[u8], label: Cursor) -> u64 eff [Fail[u64]] {
    if named(in bytes, label, in "[constructor]blob") {
        CTOR
    } else if named(in bytes, label, in "[method]blob.tag") {
        TAG
    } else if named(in bytes, label, in "[method]blob.lend") {
        LEND
    } else if named(in bytes, label, in "[method]blob.raw") {
        RAW
    } else if named(in bytes, label, in "unlend") {
        UNLEND
    } else if named(in bytes, label, in "consume") {
        CONSUME
    } else if named(in bytes, label, in "peek-raw") {
        PEEK
    } else {
        Fail::raise(LINK_ERROR)
    }
}

fn capability(symbol: u64) -> u64 eff [Fail[u64]] {
    match symbol {
        CTOR => CAP_CREATE,
        TAG => CAP_TAG,
        LEND => CAP_LEND,
        RAW => CAP_RAW,
        UNLEND => CAP_UNLEND,
        CONSUME => CAP_CONSUME,
        PEEK => CAP_PEEK_RAW,
        DROP => CAP_DROP,
        _ => Fail::raise(LINK_ERROR),
    }
}

fn authorize(in g: Graph, grants: u64) eff [Fail[u64]] {
    let mut requested: u64 = 0;
    if g.imported {
        for symbol in g.symbols.as_slice() {
            requested = requested | capability(symbol);
        }
    }
    for symbol in g.lowered.as_slice() {
        requested = requested | capability(symbol);
    }
    if !permits_imports(requested, grants) {
        Fail::raise(CAPABILITY_DENIED);
    }
}

fn conforms(symbol: u64, t: Type) -> bool {
    if t.kind != TYPE_FUNC {
        return false;
    }
    if symbol == CTOR {
        t.input == U32 && t.output == OWN
    } else if symbol == TAG {
        t.input == BORROW && t.output == U32
    } else if symbol == LEND || symbol == RAW {
        t.input == BORROW && t.output == U64
    } else if symbol == UNLEND {
        t.input == U64 && t.output == BOOL
    } else if symbol == CONSUME {
        t.input == OWN && t.output == U32
    } else {
        symbol == PEEK && t.input == U64 && t.output == S32
    }
}

fn value_type(in bytes: Slice[u8], inout c: Cursor, in types: Slice[Type]) -> u8 eff [Fail[u64]] {
    let tag = read(in bytes, inout c);
    if tag == BOOL || tag == S32 || tag == U32 || tag == U64 {
        return tag;
    }
    guard let Option::Some(t) = types.try_get(widen_u64(tag)) else {
        return Fail::raise(LINK_ERROR);
    };
    require(t.kind == OWN || t.kind == BORROW);
    t.kind
}

fn contains(in sequence: Slice[u64], symbol: u64) -> bool {
    for i in 0..sequence.len() {
        if sequence.try_get(i) == Option::Some(symbol) {
            return true;
        }
    }
    false
}

fn instance_type(in bytes: Slice[u8], inout c: Cursor, inout symbols: ChunkSeq[u64])
    eff [Fail[u64]] {
    let mut types = ChunkSeq::new[Type]();
    let mut resource: Option[u64] = Option::None;
    let count = index(in bytes, inout c);
    require(count <= MAX_IMPORTS);
    for i in 0..count {
        let decl = read(in bytes, inout c);
        if decl == DECL_EXPORT {
            expect(in bytes, inout c, IMPORT_NAME);
            let name = span(in bytes, inout c);
            let kind = read(in bytes, inout c);
            if kind == TYPE_KIND {
                require(resource == Option::None && named(in bytes, name, in BLOB));
                expect(in bytes, inout c, SUB_RESOURCE);
                resource = Option::Some(types.len());
                types.push(Type { kind, input: 0, output: 0 });
            } else {
                require(kind == FUNCTION_KIND);
                let symbol = matches_host(in bytes, name);
                let n = index(in bytes, inout c);
                guard let Option::Some(t) = types.try_get(n) else {
                    return Fail::raise(LINK_ERROR);
                };
                if !conforms(symbol, t) || contains(in symbols.as_slice(), symbol) {
                    Fail::raise(LINK_ERROR);
                }
                symbols.push(symbol);
            }
        } else {
            require(decl == DECL_TYPE);
            let kind = read(in bytes, inout c);
            if kind == OWN || kind == BORROW {
                require(Option::Some(index(in bytes, inout c)) == resource);
                types.push(Type { kind, input: 0, output: 0 });
            } else {
                require(kind == TYPE_FUNC);
                require(index(in bytes, inout c) == 1);
                let _ = span(in bytes, inout c);
                let input = value_type(in bytes, inout c, in types.as_slice());
                expect(in bytes, inout c, SINGLE_RESULT);
                let output = value_type(in bytes, inout c, in types.as_slice());
                types.push(Type { kind, input, output });
            }
        }
    }
    require(resource != Option::None);
}

fn callable(in functions: Slice[Callable], n: u64) -> Callable eff [Fail[u64]] {
    match functions.try_get(n) {
        Option::Some(f) => f,
        Option::None => Fail::raise(LINK_ERROR),
    }
}

pub fn alias_name(in names: Slice[Cursor], base: u64, id: u64) -> Cursor eff [Fail[u64]] {
    require(id >= base);
    match names.try_get(id -% base) {
        Option::Some(name) => name,
        Option::None => Fail::raise(LINK_ERROR),
    }
}

fn signature(in available: Slice[LiftType], id: u64) -> LiftType eff [Fail[u64]] {
    for sig in available {
        if sig.id == Option::Some(id) {
            return sig;
        }
    }
    Fail::raise(LINK_ERROR)
}

fn canonical(
    in bytes: Slice[u8],
    inout c: Cursor,
    inout g.{aliases, lowered, resource_type, core_exports, signatures}: Graph,
) eff [Fail[u64]] {
    let kind = read(in bytes, inout c);
    if kind == LOWER {
        require(g.core_exports.len() < 1);
        expect(in bytes, inout c, SYNC);
        let f = callable(in g.aliases.as_slice(), index(in bytes, inout c));
        require(f.host.is_some() && index(in bytes, inout c) == 0);
        g.lowered.push(f.host.unwrap_or(0));
    } else if kind == RESOURCE_DROP {
        require(
            g.core_exports.len() < 1 && Option::Some(index(in bytes, inout c)) == g.resource_type
        );
        g.lowered.push(DROP);
    } else {
        require(kind == LIFT);
        expect(in bytes, inout c, SYNC);
        let base = g.lowered.len();
        let core = alias_name(in g.core_exports.as_slice(), base, index(in bytes, inout c));
        let options = index(in bytes, inout c);
        let mut cleanup = Cursor { pos: 0, end: 0 };
        if options != 0 {
            require(options == 1);
            expect(in bytes, inout c, POST_RETURN_OPTION);
            cleanup = alias_name(in g.core_exports.as_slice(), base, index(in bytes, inout c));
        }
        let sig = signature(in g.signatures.as_slice(), index(in bytes, inout c));
        g.aliases.push(Callable { host: Option::None, core, cleanup, signature: sig });
    }
    require(g.aliases.len() <= MAX_IMPORTS && g.lowered.len() <= MAX_IMPORTS);
}

const ASCII_ZERO: u64 = 0x30;
const ASCII_LOWER_A: u64 = 0x61;
const DECIMAL_DIGITS: u64 = 10;
const NIBBLE_BITS: u32 = 4;
fn hex_value(digit: u64) -> u64 {
    if digit >= ASCII_LOWER_A {
        (digit -% ASCII_LOWER_A) +% DECIMAL_DIGITS
    } else {
        digit -% ASCII_ZERO
    }
}
fn bytes_from_hex(in hex: Str) -> ChunkSeq[u8] {
    let mut r#out = ChunkSeq::new[u8]();
    let count = hex.as_bytes().len();
    let mut i: u64 = 0;
    while (i +% 1) < count {
        let high = hex_value(widen_u64(hex.as_bytes().try_get(i).unwrap_or(0)));
        let low = hex_value(widen_u64(hex.as_bytes().try_get(i +% 1).unwrap_or(0)));
        r#out.push(wrapping_u8(wrapping_shl_u64(high, NIBBLE_BITS) +% low));
        i = i +% 2;
    }
    r#out
}
fn words_from_hex(in text:Str)->ChunkSeq[u64] {
    let bytes=bytes_from_hex(in text);
    let mut words=ChunkSeq::new[u64]();
    for i in 0..(bytes.len()/8) {words.push(bytes.try_read_u64_le(i *% 8).unwrap_or(0));}
    words
}

fn same_words(in a:ChunkSeq[u64],in b:ChunkSeq[u64])->bool {
    if a.len()!=b.len(){return false;}
    for i in 0..a.len(){if a.try_get(i)!=b.try_get(i){return false;}}
    true
}
fn auth_status(in g:Graph,grants:u64)->u64 {
    handle Fail[u64] in {authorize(in g,grants);0} with {return v=>v,raise(code,_)=>code,}
}
fn push_word(inout obs:ChunkSeq[u64],v:Option[u64]) {
    match v {Option::Some(x)=>{obs.push(1);obs.push(x);},Option::None=>{obs.push(0);obs.push(0);}}
}
fn graph_observe(in g:Graph, c:Cursor, grants:u64)->ChunkSeq[u64] {
    let mut obs=ChunkSeq::new[u64]();
    obs.push(0);obs.push(c.pos);obs.push(c.end);obs.push(auth_status(in g,grants));
    obs.push(g.symbols.len());obs.extend(in g.symbols.as_slice());obs.push(g.lowered.len());obs.extend(in g.lowered.as_slice());
    obs.push(g.aliases.len());
    for a in g.aliases.as_slice() {push_word(inout obs,a.host);obs.push(a.core.pos);obs.push(a.core.end);obs.push(a.cleanup.pos);obs.push(a.cleanup.end);push_word(inout obs,a.signature.id);obs.push(a.signature.params.pos);obs.push(a.signature.params.end);obs.push(widen_u64(a.signature.result));}
    obs
}
fn instance_observe(in input:ChunkSeq[u8],start:u64,end:u64,imported:bool,grants:u64)->ChunkSeq[u64] {
    handle Fail[u64] in {
        let mut c=Cursor{pos:start,end};
        let mut g=graph();
        g.imported=imported;
        instance_type(in input.as_slice(),inout c,inout g.symbols);
        graph_observe(in g,c,grants)
    } with {
        return v=>v,
        raise(code,_)=>{let mut obs=ChunkSeq::new[u64]();obs.push(code);obs},
    }
}
fn canonical_observe(in input:ChunkSeq[u8],start:u64,end:u64,mode:u64,grants:u64)->ChunkSeq[u64] {
    handle Fail[u64] in {
        let mut c=Cursor{pos:start,end};
        let mut g=graph();
        let empty=Cursor{pos:0,end:0};
        let sig=LiftType{id:Option::Some(4),params:Cursor{pos:8,end:10},result:U32};
        g.resource_type=if mode==1{Option::None}else{Option::Some(7)};
        g.imported=mode!=2;
        if mode!=3 {g.symbols.push(CTOR);g.symbols.push(TAG);}
        g.signatures.push(sig);
        g.aliases.push(Callable{host:Option::Some(TAG),core:empty,cleanup:empty,signature:sig});
        g.aliases.push(Callable{host:Option::None,core:Cursor{pos:100,end:104},cleanup:empty,signature:sig});
        g.aliases.push(Callable{host:Option::Some(DROP),core:empty,cleanup:empty,signature:sig});
        if mode==4{g.aliases.push(Callable{host:Option::Some(99),core:empty,cleanup:empty,signature:sig});}
        if mode==5{g.core_exports.push(Cursor{pos:100,end:104});g.core_exports.push(Cursor{pos:200,end:205});g.lowered.push(TAG);}
        while c.pos<c.end {canonical(in input.as_slice(),inout c,inout g);}
        graph_observe(in g,c,grants)
    } with {
        return v=>v,
        raise(code,_)=>{let mut obs=ChunkSeq::new[u64]();obs.push(code);obs},
    }
}
fn auth_observe(imported:bool,in symbols:ChunkSeq[u64],in lowered:ChunkSeq[u64],grants:u64)->ChunkSeq[u64] {
    let mut g=graph();g.imported=imported;g.symbols.extend(in symbols.as_slice());g.lowered.extend(in lowered.as_slice());
    graph_observe(in g,Cursor{pos:0,end:0},grants)
}

// case 0: resource only
fn case_0()->bool {
    let input=bytes_from_hex("01040004626c6f620301");
    let actual=instance_observe(in input,0,10,true,0);
    let expected=words_from_hex("00000000000000000a000000000000000a000000000000000000000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 1: own and borrow only
fn case_1()->bool {
    let input=bytes_from_hex("03040004626c6f620301016900016800");
    let actual=instance_observe(in input,0,16,true,0);
    let expected=words_from_hex("0000000000000000100000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 2: instance host 1
fn case_2()->bool {
    let input=bytes_from_hex("05040004626c6f62030101690001680001400101787900010400115b636f6e7374727563746f725d626c6f620103");
    let actual=instance_observe(in input,0,46,true,1);
    let expected=words_from_hex("00000000000000002e000000000000002e0000000000000000000000000000000100000000000000010000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 3: host grant refused 1
fn case_3()->bool {
    let input=bytes_from_hex("05040004626c6f62030101690001680001400101787900010400115b636f6e7374727563746f725d626c6f620103");
    let actual=instance_observe(in input,0,46,true,0);
    let expected=words_from_hex("00000000000000002e000000000000002e0000000000000026000000000000000100000000000000010000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 4: instance host 2
fn case_4()->bool {
    let input=bytes_from_hex("05040004626c6f62030101690001680001400101780200790400105b6d6574686f645d626c6f622e7461670103");
    let actual=instance_observe(in input,0,45,true,2);
    let expected=words_from_hex("00000000000000002d000000000000002d0000000000000000000000000000000100000000000000020000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 5: host grant refused 2
fn case_5()->bool {
    let input=bytes_from_hex("05040004626c6f62030101690001680001400101780200790400105b6d6574686f645d626c6f622e7461670103");
    let actual=instance_observe(in input,0,45,true,0);
    let expected=words_from_hex("00000000000000002d000000000000002d0000000000000026000000000000000100000000000000020000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 6: instance host 3
fn case_6()->bool {
    let input=bytes_from_hex("05040004626c6f62030101690001680001400101780200770400115b6d6574686f645d626c6f622e6c656e640103");
    let actual=instance_observe(in input,0,46,true,4);
    let expected=words_from_hex("00000000000000002e000000000000002e0000000000000000000000000000000100000000000000030000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 7: host grant refused 3
fn case_7()->bool {
    let input=bytes_from_hex("05040004626c6f62030101690001680001400101780200770400115b6d6574686f645d626c6f622e6c656e640103");
    let actual=instance_observe(in input,0,46,true,0);
    let expected=words_from_hex("00000000000000002e000000000000002e0000000000000026000000000000000100000000000000030000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 8: instance host 4
fn case_8()->bool {
    let input=bytes_from_hex("05040004626c6f62030101690001680001400101780200770400105b6d6574686f645d626c6f622e7261770103");
    let actual=instance_observe(in input,0,45,true,8);
    let expected=words_from_hex("00000000000000002d000000000000002d0000000000000000000000000000000100000000000000040000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 9: host grant refused 4
fn case_9()->bool {
    let input=bytes_from_hex("05040004626c6f62030101690001680001400101780200770400105b6d6574686f645d626c6f622e7261770103");
    let actual=instance_observe(in input,0,45,true,0);
    let expected=words_from_hex("00000000000000002d000000000000002d0000000000000026000000000000000100000000000000040000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 10: instance host 5
fn case_10()->bool {
    let input=bytes_from_hex("05040004626c6f620301016900016800014001017877007f040006756e6c656e640103");
    let actual=instance_observe(in input,0,35,true,16);
    let expected=words_from_hex("00000000000000002300000000000000230000000000000000000000000000000100000000000000050000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 11: host grant refused 5
fn case_11()->bool {
    let input=bytes_from_hex("05040004626c6f620301016900016800014001017877007f040006756e6c656e640103");
    let actual=instance_observe(in input,0,35,true,0);
    let expected=words_from_hex("00000000000000002300000000000000230000000000000026000000000000000100000000000000050000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 12: instance host 6
fn case_12()->bool {
    let input=bytes_from_hex("05040004626c6f6203010169000168000140010178010079040007636f6e73756d650103");
    let actual=instance_observe(in input,0,36,true,32);
    let expected=words_from_hex("00000000000000002400000000000000240000000000000000000000000000000100000000000000060000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 13: host grant refused 6
fn case_13()->bool {
    let input=bytes_from_hex("05040004626c6f6203010169000168000140010178010079040007636f6e73756d650103");
    let actual=instance_observe(in input,0,36,true,0);
    let expected=words_from_hex("00000000000000002400000000000000240000000000000026000000000000000100000000000000060000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 14: instance host 7
fn case_14()->bool {
    let input=bytes_from_hex("05040004626c6f620301016900016800014001017877007a0400087065656b2d7261770103");
    let actual=instance_observe(in input,0,37,true,64);
    let expected=words_from_hex("00000000000000002500000000000000250000000000000000000000000000000100000000000000070000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 15: host grant refused 7
fn case_15()->bool {
    let input=bytes_from_hex("05040004626c6f620301016900016800014001017877007a0400087065656b2d7261770103");
    let actual=instance_observe(in input,0,37,true,0);
    let expected=words_from_hex("00000000000000002500000000000000250000000000000026000000000000000100000000000000070000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 16: all seven declared
fn case_16()->bool {
    let input=bytes_from_hex("11040004626c6f62030101690001680001400101787900010400115b636f6e7374727563746f725d626c6f62010301400101780200790400105b6d6574686f645d626c6f622e746167010401400101780200770400115b6d6574686f645d626c6f622e6c656e64010501400101780200770400105b6d6574686f645d626c6f622e7261770106014001017877007f040006756e6c656e6401070140010178010079040007636f6e73756d650108014001017877007a0400087065656b2d7261770109");
    let actual=instance_observe(in input,0,194,true,127);
    let expected=words_from_hex("0000000000000000c200000000000000c20000000000000000000000000000000700000000000000010000000000000002000000000000000300000000000000040000000000000005000000000000000600000000000000070000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 17: all seven missing grant
fn case_17()->bool {
    let input=bytes_from_hex("11040004626c6f62030101690001680001400101787900010400115b636f6e7374727563746f725d626c6f62010301400101780200790400105b6d6574686f645d626c6f622e746167010401400101780200770400115b6d6574686f645d626c6f622e6c656e64010501400101780200770400105b6d6574686f645d626c6f622e7261770106014001017877007f040006756e6c656e6401070140010178010079040007636f6e73756d650108014001017877007a0400087065656b2d7261770109");
    let actual=instance_observe(in input,0,194,true,126);
    let expected=words_from_hex("0000000000000000c200000000000000c20000000000000026000000000000000700000000000000010000000000000002000000000000000300000000000000040000000000000005000000000000000600000000000000070000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 18: import inactive
fn case_18()->bool {
    let input=bytes_from_hex("09040004626c6f62030101690001680001400101780200790400105b6d6574686f645d626c6f622e7461670103014001017877007f040006756e6c656e640104014001017877007a0400087065656b2d7261770105");
    let actual=instance_observe(in input,0,85,false,0);
    let expected=words_from_hex("0000000000000000550000000000000055000000000000000000000000000000030000000000000002000000000000000500000000000000070000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 19: duplicate declared symbol
fn case_19()->bool {
    let input=bytes_from_hex("07040004626c6f62030101690001680001400101780200790400105b6d6574686f645d626c6f622e746167010301400101780200790400105b6d6574686f645d626c6f622e7461670104");
    let actual=instance_observe(in input,0,74,true,255);
    let expected=words_from_hex("0200000000000000");
    same_words(in actual,in expected)
}

// case 20: duplicate resource
fn case_20()->bool {
    let input=bytes_from_hex("02040004626c6f620301040004626c6f620301");
    let actual=instance_observe(in input,0,19,true,255);
    let expected=words_from_hex("0100000000000000");
    same_words(in actual,in expected)
}

// case 21: missing resource
fn case_21()->bool {
    let input=bytes_from_hex("00");
    let actual=instance_observe(in input,0,1,true,255);
    let expected=words_from_hex("0100000000000000");
    same_words(in actual,in expected)
}

// case 22: own without resource
fn case_22()->bool {
    let input=bytes_from_hex("01016900");
    let actual=instance_observe(in input,0,4,true,255);
    let expected=words_from_hex("0100000000000000");
    same_words(in actual,in expected)
}

// case 23: own wrong reference
fn case_23()->bool {
    let input=bytes_from_hex("02040004626c6f620301016901");
    let actual=instance_observe(in input,0,13,true,255);
    let expected=words_from_hex("0100000000000000");
    same_words(in actual,in expected)
}

// case 24: wrong resource name
fn case_24()->bool {
    let input=bytes_from_hex("01040004426c6f620301");
    let actual=instance_observe(in input,0,10,true,255);
    let expected=words_from_hex("0100000000000000");
    same_words(in actual,in expected)
}

// case 25: wrong resource subkind
fn case_25()->bool {
    let input=bytes_from_hex("01040004626c6f620302");
    let actual=instance_observe(in input,0,10,true,255);
    let expected=words_from_hex("0100000000000000");
    same_words(in actual,in expected)
}

// case 26: unknown function label
fn case_26()->bool {
    let input=bytes_from_hex("05040004626c6f62030101690001680001400101787900010400115b636f6e7374727563746f725d426c6f620103");
    let actual=instance_observe(in input,0,46,true,255);
    let expected=words_from_hex("0200000000000000");
    same_words(in actual,in expected)
}

// case 27: label prefix not exact
fn case_27()->bool {
    let input=bytes_from_hex("05040004626c6f62030101690001680001400101787900010400125b636f6e7374727563746f725d626c6f62780103");
    let actual=instance_observe(in input,0,47,true,255);
    let expected=words_from_hex("0200000000000000");
    same_words(in actual,in expected)
}

// case 28: wrong ctor input
fn case_28()->bool {
    let input=bytes_from_hex("05040004626c6f62030101690001680001400101787700010400115b636f6e7374727563746f725d626c6f620103");
    let actual=instance_observe(in input,0,46,true,255);
    let expected=words_from_hex("0200000000000000");
    same_words(in actual,in expected)
}

// case 29: wrong ctor output
fn case_29()->bool {
    let input=bytes_from_hex("05040004626c6f62030101690001680001400101787900020400115b636f6e7374727563746f725d626c6f620103");
    let actual=instance_observe(in input,0,46,true,255);
    let expected=words_from_hex("0200000000000000");
    same_words(in actual,in expected)
}

// case 30: wrong tag input
fn case_30()->bool {
    let input=bytes_from_hex("05040004626c6f62030101690001680001400101780100790400105b6d6574686f645d626c6f622e7461670103");
    let actual=instance_observe(in input,0,45,true,255);
    let expected=words_from_hex("0200000000000000");
    same_words(in actual,in expected)
}

// case 31: wrong tag output
fn case_31()->bool {
    let input=bytes_from_hex("05040004626c6f62030101690001680001400101780200770400105b6d6574686f645d626c6f622e7461670103");
    let actual=instance_observe(in input,0,45,true,255);
    let expected=words_from_hex("0200000000000000");
    same_words(in actual,in expected)
}

// case 32: wrong lend signature
fn case_32()->bool {
    let input=bytes_from_hex("05040004626c6f62030101690001680001400101780200790400115b6d6574686f645d626c6f622e6c656e640103");
    let actual=instance_observe(in input,0,46,true,255);
    let expected=words_from_hex("0200000000000000");
    same_words(in actual,in expected)
}

// case 33: wrong raw signature
fn case_33()->bool {
    let input=bytes_from_hex("05040004626c6f62030101690001680001400101780100770400105b6d6574686f645d626c6f622e7261770103");
    let actual=instance_observe(in input,0,45,true,255);
    let expected=words_from_hex("0200000000000000");
    same_words(in actual,in expected)
}

// case 34: wrong unlend return
fn case_34()->bool {
    let input=bytes_from_hex("05040004626c6f6203010169000168000140010178770079040006756e6c656e640103");
    let actual=instance_observe(in input,0,35,true,255);
    let expected=words_from_hex("0200000000000000");
    same_words(in actual,in expected)
}

// case 35: wrong consume ownership
fn case_35()->bool {
    let input=bytes_from_hex("05040004626c6f6203010169000168000140010178020079040007636f6e73756d650103");
    let actual=instance_observe(in input,0,36,true,255);
    let expected=words_from_hex("0200000000000000");
    same_words(in actual,in expected)
}

// case 36: wrong peek sign
fn case_36()->bool {
    let input=bytes_from_hex("05040004626c6f62030101690001680001400101787700790400087065656b2d7261770103");
    let actual=instance_observe(in input,0,37,true,255);
    let expected=words_from_hex("0200000000000000");
    same_words(in actual,in expected)
}

// case 37: unknown value type
fn case_37()->bool {
    let input=bytes_from_hex("04040004626c6f6203010169000168000140010178760079");
    let actual=instance_observe(in input,0,24,true,255);
    let expected=words_from_hex("0200000000000000");
    same_words(in actual,in expected)
}

// case 38: wrong known type kind
fn case_38()->bool {
    let input=bytes_from_hex("04040004626c6f6203010169000168000140010178000079");
    let actual=instance_observe(in input,0,24,true,255);
    let expected=words_from_hex("0100000000000000");
    same_words(in actual,in expected)
}

// case 39: export out of bounds type
fn case_39()->bool {
    let input=bytes_from_hex("04040004626c6f620301016900016800040007636f6e73756d650109");
    let actual=instance_observe(in input,0,28,true,255);
    let expected=words_from_hex("0200000000000000");
    same_words(in actual,in expected)
}

// case 40: export resource not function
fn case_40()->bool {
    let input=bytes_from_hex("04040004626c6f620301016900016800040007636f6e73756d650100");
    let actual=instance_observe(in input,0,28,true,255);
    let expected=words_from_hex("0200000000000000");
    same_words(in actual,in expected)
}

// case 41: wrong decl kind
fn case_41()->bool {
    let input=bytes_from_hex("0106");
    let actual=instance_observe(in input,0,2,true,255);
    let expected=words_from_hex("0100000000000000");
    same_words(in actual,in expected)
}

// case 42: wrong function param count
fn case_42()->bool {
    let input=bytes_from_hex("02040004626c6f620301014002");
    let actual=instance_observe(in input,0,13,true,255);
    let expected=words_from_hex("0100000000000000");
    same_words(in actual,in expected)
}

// case 43: count exceeds cap
fn case_43()->bool {
    let input=bytes_from_hex("21");
    let actual=instance_observe(in input,0,1,true,255);
    let expected=words_from_hex("0100000000000000");
    same_words(in actual,in expected)
}

// case 44: unterminated LEB count
fn case_44()->bool {
    let input=bytes_from_hex("80");
    let actual=instance_observe(in input,0,1,true,255);
    let expected=words_from_hex("0100000000000000");
    same_words(in actual,in expected)
}

// case 45: nonminimal count valid
fn case_45()->bool {
    let input=bytes_from_hex("8100040004626c6f620301");
    let actual=instance_observe(in input,0,11,true,0);
    let expected=words_from_hex("00000000000000000b000000000000000b000000000000000000000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 46: LEB overflow count
fn case_46()->bool {
    let input=bytes_from_hex("ffffffff10");
    let actual=instance_observe(in input,0,5,true,255);
    let expected=words_from_hex("0100000000000000");
    same_words(in actual,in expected)
}

// case 47: truncated resource
fn case_47()->bool {
    let input=bytes_from_hex("01040004626c6f6203");
    let actual=instance_observe(in input,0,9,true,255);
    let expected=words_from_hex("0100000000000000");
    same_words(in actual,in expected)
}

// case 48: nonzero range origin
fn case_48()->bool {
    let input=bytes_from_hex("635807040004626c6f62030101690001680001400101787900010400115b636f6e7374727563746f725d626c6f62010301400101780200770400105b6d6574686f645d626c6f622e72617701044d");
    let actual=instance_observe(in input,2,77,true,9);
    let expected=words_from_hex("00000000000000004d000000000000004d00000000000000000000000000000002000000000000000100000000000000040000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 49: cursor bound before bytes end
fn case_49()->bool {
    let input=bytes_from_hex("01040004626c6f620301");
    let actual=instance_observe(in input,0,9,true,255);
    let expected=words_from_hex("0100000000000000");
    same_words(in actual,in expected)
}

// case 50: trailing bytes not instance body
fn case_50()->bool {
    let input=bytes_from_hex("01040004626c6f62030163");
    let actual=instance_observe(in input,0,11,true,0);
    let expected=words_from_hex("00000000000000000a000000000000000b000000000000000000000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 51: lower host alias
fn case_51()->bool {
    let input=bytes_from_hex("01000000");
    let actual=canonical_observe(in input,0,4,3,2);
    let expected=words_from_hex("000000000000000004000000000000000400000000000000000000000000000000000000000000000100000000000000020000000000000003000000000000000100000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000040000000000000008000000000000000a0000000000000079000000000000000000000000000000000000000000000064000000000000006800000000000000000000000000000000000000000000000100000000000000040000000000000008000000000000000a0000000000000079000000000000000100000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000040000000000000008000000000000000a000000000000007900000000000000");
    same_words(in actual,in expected)
}

// case 52: lower host alias denied
fn case_52()->bool {
    let input=bytes_from_hex("01000000");
    let actual=canonical_observe(in input,0,4,3,0);
    let expected=words_from_hex("000000000000000004000000000000000400000000000000260000000000000000000000000000000100000000000000020000000000000003000000000000000100000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000040000000000000008000000000000000a0000000000000079000000000000000000000000000000000000000000000064000000000000006800000000000000000000000000000000000000000000000100000000000000040000000000000008000000000000000a0000000000000079000000000000000100000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000040000000000000008000000000000000a000000000000007900000000000000");
    same_words(in actual,in expected)
}

// case 53: lower imported and drop
fn case_53()->bool {
    let input=bytes_from_hex("010000000307");
    let actual=canonical_observe(in input,0,6,0,131);
    let expected=words_from_hex("000000000000000006000000000000000600000000000000000000000000000002000000000000000100000000000000020000000000000002000000000000000200000000000000080000000000000003000000000000000100000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000040000000000000008000000000000000a0000000000000079000000000000000000000000000000000000000000000064000000000000006800000000000000000000000000000000000000000000000100000000000000040000000000000008000000000000000a0000000000000079000000000000000100000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000040000000000000008000000000000000a000000000000007900000000000000");
    same_words(in actual,in expected)
}

// case 54: lower guest refused
fn case_54()->bool {
    let input=bytes_from_hex("01000100");
    let actual=canonical_observe(in input,0,4,0,255);
    let expected=words_from_hex("0100000000000000");
    same_words(in actual,in expected)
}

// case 55: lower missing alias
fn case_55()->bool {
    let input=bytes_from_hex("01000900");
    let actual=canonical_observe(in input,0,4,0,255);
    let expected=words_from_hex("0200000000000000");
    same_words(in actual,in expected)
}

// case 56: lower nonzero options
fn case_56()->bool {
    let input=bytes_from_hex("01000001");
    let actual=canonical_observe(in input,0,4,0,255);
    let expected=words_from_hex("0100000000000000");
    same_words(in actual,in expected)
}

// case 57: lower bad sync
fn case_57()->bool {
    let input=bytes_from_hex("01010000");
    let actual=canonical_observe(in input,0,4,0,255);
    let expected=words_from_hex("0100000000000000");
    same_words(in actual,in expected)
}

// case 58: resource drop alone
fn case_58()->bool {
    let input=bytes_from_hex("0307");
    let actual=canonical_observe(in input,0,2,0,131);
    let expected=words_from_hex("00000000000000000200000000000000020000000000000000000000000000000200000000000000010000000000000002000000000000000100000000000000080000000000000003000000000000000100000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000040000000000000008000000000000000a0000000000000079000000000000000000000000000000000000000000000064000000000000006800000000000000000000000000000000000000000000000100000000000000040000000000000008000000000000000a0000000000000079000000000000000100000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000040000000000000008000000000000000a000000000000007900000000000000");
    same_words(in actual,in expected)
}

// case 59: resource missing
fn case_59()->bool {
    let input=bytes_from_hex("0307");
    let actual=canonical_observe(in input,0,2,1,255);
    let expected=words_from_hex("0100000000000000");
    same_words(in actual,in expected)
}

// case 60: resource wrong id
fn case_60()->bool {
    let input=bytes_from_hex("0306");
    let actual=canonical_observe(in input,0,2,0,255);
    let expected=words_from_hex("0100000000000000");
    same_words(in actual,in expected)
}

// case 61: resource inactive import
fn case_61()->bool {
    let input=bytes_from_hex("0307");
    let actual=canonical_observe(in input,0,2,2,128);
    let expected=words_from_hex("00000000000000000200000000000000020000000000000000000000000000000200000000000000010000000000000002000000000000000100000000000000080000000000000003000000000000000100000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000040000000000000008000000000000000a0000000000000079000000000000000000000000000000000000000000000064000000000000006800000000000000000000000000000000000000000000000100000000000000040000000000000008000000000000000a0000000000000079000000000000000100000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000040000000000000008000000000000000a000000000000007900000000000000");
    same_words(in actual,in expected)
}

// case 62: unknown host id
fn case_62()->bool {
    let input=bytes_from_hex("01000300");
    let actual=canonical_observe(in input,0,4,4,255);
    let expected=words_from_hex("00000000000000000400000000000000040000000000000002000000000000000200000000000000010000000000000002000000000000000100000000000000630000000000000004000000000000000100000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000040000000000000008000000000000000a0000000000000079000000000000000000000000000000000000000000000064000000000000006800000000000000000000000000000000000000000000000100000000000000040000000000000008000000000000000a0000000000000079000000000000000100000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000040000000000000008000000000000000a0000000000000079000000000000000100000000000000630000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000040000000000000008000000000000000a000000000000007900000000000000");
    same_words(in actual,in expected)
}

// case 63: lower raw drop alias
fn case_63()->bool {
    let input=bytes_from_hex("01000200");
    let actual=canonical_observe(in input,0,4,3,128);
    let expected=words_from_hex("000000000000000004000000000000000400000000000000000000000000000000000000000000000100000000000000080000000000000003000000000000000100000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000040000000000000008000000000000000a0000000000000079000000000000000000000000000000000000000000000064000000000000006800000000000000000000000000000000000000000000000100000000000000040000000000000008000000000000000a0000000000000079000000000000000100000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000040000000000000008000000000000000a000000000000007900000000000000");
    same_words(in actual,in expected)
}

// case 64: canonical invalid kind
fn case_64()->bool {
    let input=bytes_from_hex("09");
    let actual=canonical_observe(in input,0,1,0,255);
    let expected=words_from_hex("0100000000000000");
    same_words(in actual,in expected)
}

// case 65: core exports block lower
fn case_65()->bool {
    let input=bytes_from_hex("01000000");
    let actual=canonical_observe(in input,0,4,5,255);
    let expected=words_from_hex("0100000000000000");
    same_words(in actual,in expected)
}

// case 66: core exports block drop
fn case_66()->bool {
    let input=bytes_from_hex("0307");
    let actual=canonical_observe(in input,0,2,5,255);
    let expected=words_from_hex("0100000000000000");
    same_words(in actual,in expected)
}

// case 67: lift alias and signature
fn case_67()->bool {
    let input=bytes_from_hex("0000010004");
    let actual=canonical_observe(in input,0,5,5,3);
    let expected=words_from_hex("00000000000000000500000000000000050000000000000000000000000000000200000000000000010000000000000002000000000000000100000000000000020000000000000004000000000000000100000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000040000000000000008000000000000000a0000000000000079000000000000000000000000000000000000000000000064000000000000006800000000000000000000000000000000000000000000000100000000000000040000000000000008000000000000000a0000000000000079000000000000000100000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000040000000000000008000000000000000a0000000000000079000000000000000000000000000000000000000000000064000000000000006800000000000000000000000000000000000000000000000100000000000000040000000000000008000000000000000a000000000000007900000000000000");
    same_words(in actual,in expected)
}

// case 68: lift post-return
fn case_68()->bool {
    let input=bytes_from_hex("00000101050204");
    let actual=canonical_observe(in input,0,7,5,3);
    let expected=words_from_hex("00000000000000000700000000000000070000000000000000000000000000000200000000000000010000000000000002000000000000000100000000000000020000000000000004000000000000000100000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000040000000000000008000000000000000a0000000000000079000000000000000000000000000000000000000000000064000000000000006800000000000000000000000000000000000000000000000100000000000000040000000000000008000000000000000a0000000000000079000000000000000100000000000000080000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000040000000000000008000000000000000a0000000000000079000000000000000000000000000000000000000000000064000000000000006800000000000000c800000000000000cd000000000000000100000000000000040000000000000008000000000000000a000000000000007900000000000000");
    same_words(in actual,in expected)
}

// case 69: lift index below lowered base
fn case_69()->bool {
    let input=bytes_from_hex("0000000004");
    let actual=canonical_observe(in input,0,5,5,255);
    let expected=words_from_hex("0100000000000000");
    same_words(in actual,in expected)
}

// case 70: lift bad signature id
fn case_70()->bool {
    let input=bytes_from_hex("0000010005");
    let actual=canonical_observe(in input,0,5,5,255);
    let expected=words_from_hex("0200000000000000");
    same_words(in actual,in expected)
}

// case 71: lift bad option tag
fn case_71()->bool {
    let input=bytes_from_hex("00000101060204");
    let actual=canonical_observe(in input,0,7,5,255);
    let expected=words_from_hex("0100000000000000");
    same_words(in actual,in expected)
}

// case 72: lift bad options count
fn case_72()->bool {
    let input=bytes_from_hex("00000102050204");
    let actual=canonical_observe(in input,0,7,5,255);
    let expected=words_from_hex("0100000000000000");
    same_words(in actual,in expected)
}

// case 73: lower limit count
fn case_73()->bool {
    let input=bytes_from_hex("010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000010000000100000001000000");
    let actual=canonical_observe(in input,0,132,3,255);
    let expected=words_from_hex("0100000000000000");
    same_words(in actual,in expected)
}

// case 74: empty authority
fn case_74()->bool {
    let symbols=words_from_hex("");
    let lowered=words_from_hex("");
    let actual=auth_observe(false,in symbols,in lowered,0);
    let expected=words_from_hex("0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 75: all union
fn case_75()->bool {
    let symbols=words_from_hex("0100000000000000020000000000000003000000000000000400000000000000050000000000000006000000000000000700000000000000");
    let lowered=words_from_hex("0800000000000000");
    let actual=auth_observe(true,in symbols,in lowered,255);
    let expected=words_from_hex("000000000000000000000000000000000000000000000000000000000000000007000000000000000100000000000000020000000000000003000000000000000400000000000000050000000000000006000000000000000700000000000000010000000000000008000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 76: omitted capability 0
fn case_76()->bool {
    let symbols=words_from_hex("0100000000000000020000000000000003000000000000000400000000000000050000000000000006000000000000000700000000000000");
    let lowered=words_from_hex("0800000000000000");
    let actual=auth_observe(true,in symbols,in lowered,254);
    let expected=words_from_hex("000000000000000000000000000000000000000000000000260000000000000007000000000000000100000000000000020000000000000003000000000000000400000000000000050000000000000006000000000000000700000000000000010000000000000008000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 77: omitted capability 1
fn case_77()->bool {
    let symbols=words_from_hex("0100000000000000020000000000000003000000000000000400000000000000050000000000000006000000000000000700000000000000");
    let lowered=words_from_hex("0800000000000000");
    let actual=auth_observe(true,in symbols,in lowered,253);
    let expected=words_from_hex("000000000000000000000000000000000000000000000000260000000000000007000000000000000100000000000000020000000000000003000000000000000400000000000000050000000000000006000000000000000700000000000000010000000000000008000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 78: omitted capability 2
fn case_78()->bool {
    let symbols=words_from_hex("0100000000000000020000000000000003000000000000000400000000000000050000000000000006000000000000000700000000000000");
    let lowered=words_from_hex("0800000000000000");
    let actual=auth_observe(true,in symbols,in lowered,251);
    let expected=words_from_hex("000000000000000000000000000000000000000000000000260000000000000007000000000000000100000000000000020000000000000003000000000000000400000000000000050000000000000006000000000000000700000000000000010000000000000008000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 79: omitted capability 3
fn case_79()->bool {
    let symbols=words_from_hex("0100000000000000020000000000000003000000000000000400000000000000050000000000000006000000000000000700000000000000");
    let lowered=words_from_hex("0800000000000000");
    let actual=auth_observe(true,in symbols,in lowered,247);
    let expected=words_from_hex("000000000000000000000000000000000000000000000000260000000000000007000000000000000100000000000000020000000000000003000000000000000400000000000000050000000000000006000000000000000700000000000000010000000000000008000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 80: omitted capability 4
fn case_80()->bool {
    let symbols=words_from_hex("0100000000000000020000000000000003000000000000000400000000000000050000000000000006000000000000000700000000000000");
    let lowered=words_from_hex("0800000000000000");
    let actual=auth_observe(true,in symbols,in lowered,239);
    let expected=words_from_hex("000000000000000000000000000000000000000000000000260000000000000007000000000000000100000000000000020000000000000003000000000000000400000000000000050000000000000006000000000000000700000000000000010000000000000008000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 81: omitted capability 5
fn case_81()->bool {
    let symbols=words_from_hex("0100000000000000020000000000000003000000000000000400000000000000050000000000000006000000000000000700000000000000");
    let lowered=words_from_hex("0800000000000000");
    let actual=auth_observe(true,in symbols,in lowered,223);
    let expected=words_from_hex("000000000000000000000000000000000000000000000000260000000000000007000000000000000100000000000000020000000000000003000000000000000400000000000000050000000000000006000000000000000700000000000000010000000000000008000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 82: omitted capability 6
fn case_82()->bool {
    let symbols=words_from_hex("0100000000000000020000000000000003000000000000000400000000000000050000000000000006000000000000000700000000000000");
    let lowered=words_from_hex("0800000000000000");
    let actual=auth_observe(true,in symbols,in lowered,191);
    let expected=words_from_hex("000000000000000000000000000000000000000000000000260000000000000007000000000000000100000000000000020000000000000003000000000000000400000000000000050000000000000006000000000000000700000000000000010000000000000008000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 83: omitted capability 7
fn case_83()->bool {
    let symbols=words_from_hex("0100000000000000020000000000000003000000000000000400000000000000050000000000000006000000000000000700000000000000");
    let lowered=words_from_hex("0800000000000000");
    let actual=auth_observe(true,in symbols,in lowered,127);
    let expected=words_from_hex("000000000000000000000000000000000000000000000000260000000000000007000000000000000100000000000000020000000000000003000000000000000400000000000000050000000000000006000000000000000700000000000000010000000000000008000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 84: inactive invalid ignored
fn case_84()->bool {
    let symbols=words_from_hex("00000000000000006300000000000000ffffffffffffffff");
    let lowered=words_from_hex("0800000000000000");
    let actual=auth_observe(false,in symbols,in lowered,128);
    let expected=words_from_hex("0000000000000000000000000000000000000000000000000000000000000000030000000000000000000000000000006300000000000000ffffffffffffffff010000000000000008000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 85: active invalid precedence
fn case_85()->bool {
    let symbols=words_from_hex("01000000000000000000000000000000");
    let lowered=words_from_hex("0800000000000000");
    let actual=auth_observe(true,in symbols,in lowered,0);
    let expected=words_from_hex("0000000000000000000000000000000000000000000000000200000000000000020000000000000001000000000000000000000000000000010000000000000008000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 86: lowered invalid precedence
fn case_86()->bool {
    let symbols=words_from_hex("0100000000000000");
    let lowered=words_from_hex("08000000000000006300000000000000");
    let actual=auth_observe(false,in symbols,in lowered,0);
    let expected=words_from_hex("0000000000000000000000000000000000000000000000000200000000000000010000000000000001000000000000000200000000000000080000000000000063000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 87: duplicates and extra grant
fn case_87()->bool {
    let symbols=words_from_hex("02000000000000000200000000000000");
    let lowered=words_from_hex("020000000000000008000000000000000800000000000000");
    let actual=auth_observe(true,in symbols,in lowered,255);
    let expected=words_from_hex("000000000000000000000000000000000000000000000000000000000000000002000000000000000200000000000000020000000000000003000000000000000200000000000000080000000000000008000000000000000000000000000000");
    same_words(in actual,in expected)
}

// case 88: many duplicates
fn case_88()->bool {
    let symbols=words_from_hex("02000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000");
    let lowered=words_from_hex("02000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000");
    let actual=auth_observe(true,in symbols,in lowered,2);
    let expected=words_from_hex("00000000000000000000000000000000000000000000000000000000000000002000000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000002000000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000200000000000000020000000000000002000000000000000000000000000000");
    same_words(in actual,in expected)
}

fn main()->u64 {
    if !case_0(){return 100;}
    if !case_1(){return 101;}
    if !case_2(){return 102;}
    if !case_3(){return 103;}
    if !case_4(){return 104;}
    if !case_5(){return 105;}
    if !case_6(){return 106;}
    if !case_7(){return 107;}
    if !case_8(){return 108;}
    if !case_9(){return 109;}
    if !case_10(){return 110;}
    if !case_11(){return 111;}
    if !case_12(){return 112;}
    if !case_13(){return 113;}
    if !case_14(){return 114;}
    if !case_15(){return 115;}
    if !case_16(){return 116;}
    if !case_17(){return 117;}
    if !case_18(){return 118;}
    if !case_19(){return 119;}
    if !case_20(){return 120;}
    if !case_21(){return 121;}
    if !case_22(){return 122;}
    if !case_23(){return 123;}
    if !case_24(){return 124;}
    if !case_25(){return 125;}
    if !case_26(){return 126;}
    if !case_27(){return 127;}
    if !case_28(){return 128;}
    if !case_29(){return 129;}
    if !case_30(){return 130;}
    if !case_31(){return 131;}
    if !case_32(){return 132;}
    if !case_33(){return 133;}
    if !case_34(){return 134;}
    if !case_35(){return 135;}
    if !case_36(){return 136;}
    if !case_37(){return 137;}
    if !case_38(){return 138;}
    if !case_39(){return 139;}
    if !case_40(){return 140;}
    if !case_41(){return 141;}
    if !case_42(){return 142;}
    if !case_43(){return 143;}
    if !case_44(){return 144;}
    if !case_45(){return 145;}
    if !case_46(){return 146;}
    if !case_47(){return 147;}
    if !case_48(){return 148;}
    if !case_49(){return 149;}
    if !case_50(){return 150;}
    if !case_51(){return 151;}
    if !case_52(){return 152;}
    if !case_53(){return 153;}
    if !case_54(){return 154;}
    if !case_55(){return 155;}
    if !case_56(){return 156;}
    if !case_57(){return 157;}
    if !case_58(){return 158;}
    if !case_59(){return 159;}
    if !case_60(){return 160;}
    if !case_61(){return 161;}
    if !case_62(){return 162;}
    if !case_63(){return 163;}
    if !case_64(){return 164;}
    if !case_65(){return 165;}
    if !case_66(){return 166;}
    if !case_67(){return 167;}
    if !case_68(){return 168;}
    if !case_69(){return 169;}
    if !case_70(){return 170;}
    if !case_71(){return 171;}
    if !case_72(){return 172;}
    if !case_73(){return 173;}
    if !case_74(){return 174;}
    if !case_75(){return 175;}
    if !case_76(){return 176;}
    if !case_77(){return 177;}
    if !case_78(){return 178;}
    if !case_79(){return 179;}
    if !case_80(){return 180;}
    if !case_81(){return 181;}
    if !case_82(){return 182;}
    if !case_83(){return 183;}
    if !case_84(){return 184;}
    if !case_85(){return 185;}
    if !case_86(){return 186;}
    if !case_87(){return 187;}
    if !case_88(){return 188;}
    42
}
```

## Native mutation controls

Each independently replaced actual source hunk must fail the corresponding case's original expected vector. A compiled native entry that maps that selected case failure to 100 should return 100. Only the smaller subset named in the companion proof also has kernel mutation evidence.

### read_step (case 0)

Replace:

```vesper
c.pos = at +% 1;
```

With:

```vesper
c.pos = at +% 2;
```

### leb_payload (case 45)

Replace:

```vesper
let payload = b & LEB_MASK;
```

With:

```vesper
let payload = b;
```

### span_advance (case 0)

Replace:

```vesper
c.pos = pos +% size;
```

With:

```vesper
c.pos = pos +% size +% 1;
```

### named_size (case 27)

Replace:

```vesper
if range.end -% range.pos != bytes.len()
```

With:

```vesper
if range.end -% range.pos < bytes.len()
```

### named_byte (case 0)

Replace:

```vesper
if data.try_get(range.pos +% i) != bytes.try_get(i)
```

With:

```vesper
if data.try_get(range.pos +% i) == bytes.try_get(i)
```

### match_ctor (case 2)

Replace:

```vesper
if named(in bytes, label, in "[constructor]blob") {
        CTOR
```

With:

```vesper
if named(in bytes, label, in "[constructor]blob") {
        TAG
```

### match_tag (case 4)

Replace:

```vesper
} else if named(in bytes, label, in "[method]blob.tag") {
        TAG
```

With:

```vesper
} else if named(in bytes, label, in "[method]blob.tag") {
        RAW
```

### match_lend (case 6)

Replace:

```vesper
} else if named(in bytes, label, in "[method]blob.lend") {
        LEND
```

With:

```vesper
} else if named(in bytes, label, in "[method]blob.lend") {
        RAW
```

### match_raw (case 8)

Replace:

```vesper
} else if named(in bytes, label, in "[method]blob.raw") {
        RAW
```

With:

```vesper
} else if named(in bytes, label, in "[method]blob.raw") {
        LEND
```

### match_unlend (case 10)

Replace:

```vesper
} else if named(in bytes, label, in "unlend") {
        UNLEND
```

With:

```vesper
} else if named(in bytes, label, in "unlend") {
        TAG
```

### match_consume (case 12)

Replace:

```vesper
} else if named(in bytes, label, in "consume") {
        CONSUME
```

With:

```vesper
} else if named(in bytes, label, in "consume") {
        CTOR
```

### match_peek (case 14)

Replace:

```vesper
} else if named(in bytes, label, in "peek-raw") {
        PEEK
```

With:

```vesper
} else if named(in bytes, label, in "peek-raw") {
        UNLEND
```

### type_kind (case 2)

Replace:

```vesper
if t.kind != TYPE_FUNC {
```

With:

```vesper
if t.kind == TYPE_FUNC {
```

### ctor_input (case 28)

Replace:

```vesper
t.input == U32 && t.output == OWN
```

With:

```vesper
t.output == OWN
```

### ctor_output (case 29)

Replace:

```vesper
t.input == U32 && t.output == OWN
```

With:

```vesper
t.input == U32
```

### tag_input (case 30)

Replace:

```vesper
t.input == BORROW && t.output == U32
```

With:

```vesper
t.output == U32
```

### tag_output (case 31)

Replace:

```vesper
t.input == BORROW && t.output == U32
```

With:

```vesper
t.input == BORROW
```

### lend_raw_output (case 32)

Replace:

```vesper
t.input == BORROW && t.output == U64
```

With:

```vesper
t.input == BORROW
```

### unlend_output (case 34)

Replace:

```vesper
t.input == U64 && t.output == BOOL
```

With:

```vesper
t.input == U64
```

### consume_input (case 35)

Replace:

```vesper
t.input == OWN && t.output == U32
```

With:

```vesper
t.output == U32
```

### peek_output (case 36)

Replace:

```vesper
symbol == PEEK && t.input == U64 && t.output == S32
```

With:

```vesper
symbol == PEEK && t.input == U64
```

### resource_duplicate (case 20)

Replace:

```vesper
resource == Option::None && named(in bytes, name, in BLOB)
```

With:

```vesper
named(in bytes, name, in BLOB)
```

### resource_name (case 24)

Replace:

```vesper
resource == Option::None && named(in bytes, name, in BLOB)
```

With:

```vesper
resource == Option::None
```

### resource_reference (case 23)

Replace:

```vesper
require(Option::Some(index(in bytes, inout c)) == resource);
```

With:

```vesper
let _ = index(in bytes, inout c);
```

### resource_missing (case 21)

Replace:

```vesper
require(resource != Option::None);
```

With:

```vesper
require(true);
```

### declare_duplicate (case 19)

Replace:

```vesper
if !conforms(symbol, t) || contains(in symbols.as_slice(), symbol)
```

With:

```vesper
if !conforms(symbol, t)
```

### declare_conforms (case 28)

Replace:

```vesper
if !conforms(symbol, t) || contains(in symbols.as_slice(), symbol)
```

With:

```vesper
if contains(in symbols.as_slice(), symbol)
```

### contains_compare (case 16)

Replace:

```vesper
if sequence.try_get(i) == Option::Some(symbol)
```

With:

```vesper
if sequence.try_get(i) != Option::Some(symbol)
```

### lower_alias_kind (case 54)

Replace:

```vesper
require(f.host.is_some() && index(in bytes, inout c) == 0);
```

With:

```vesper
require(index(in bytes, inout c) == 0);
```

### lower_options (case 56)

Replace:

```vesper
require(f.host.is_some() && index(in bytes, inout c) == 0);
```

With:

```vesper
require(f.host.is_some());let _ = index(in bytes, inout c);
```

### lower_publish (case 51)

Replace:

```vesper
g.lowered.push(f.host.unwrap_or(0));
```

With:

```vesper
g.lowered.push(DROP);
```

### drop_resource (case 60)

Replace:

```vesper
g.core_exports.len() < 1 && Option::Some(index(in bytes, inout c)) == g.resource_type
```

With:

```vesper
g.core_exports.len() < 1 && index(in bytes, inout c) != 0
```

### drop_publish (case 58)

Replace:

```vesper
g.lowered.push(DROP);
```

With:

```vesper
g.lowered.push(TAG);
```

### lift_base (case 67)

Replace:

```vesper
let base = g.lowered.len();
```

With:

```vesper
let base = 0;
```

### lift_cleanup (case 68)

Replace:

```vesper
cleanup = alias_name(in g.core_exports.as_slice(), base, index(in bytes, inout c));
```

With:

```vesper
let _ = alias_name(in g.core_exports.as_slice(), base, index(in bytes, inout c));
```

### lift_signature (case 67)

Replace:

```vesper
if sig.id == Option::Some(id)
```

With:

```vesper
if sig.id != Option::Some(id)
```

### lower_limit (case 73)

Replace:

```vesper
g.aliases.len() <= MAX_IMPORTS && g.lowered.len() <= MAX_IMPORTS
```

With:

```vesper
g.aliases.len() <= MAX_IMPORTS
```

### authority_skip_declared (case 84)

Replace:

```vesper
if g.imported {
        for symbol in g.symbols.as_slice()
```

With:

```vesper
if !g.imported {
        for symbol in g.symbols.as_slice()
```

### authority_declared_or (case 76)

Replace:

```vesper
requested = requested | capability(symbol);
        }
```

With:

```vesper
requested = requested & capability(symbol);
        }
```

### authority_lowered_or (case 83)

Replace:

```vesper
requested = requested | capability(symbol);
    }
```

With:

```vesper
requested = requested & capability(symbol);
    }
```

### authority_grant (case 75)

Replace:

```vesper
if !permits_imports(requested, grants)
```

With:

```vesper
if permits_imports(requested, grants)
```

### authority_invalid (case 85)

Replace:

```vesper
_ => Fail::raise(LINK_ERROR),
    }
}

fn authorize
```

With:

```vesper
_ => 0,
    }
}

fn authorize
```

## Public actual package replay

Build a scratch consumer against the exact local `packages/vesper-nexus` source package and dependencies. Copy repository fixture `tests/executable/nexus-limits/data/plugin.wat` into `consumer/plugin.wat`. The consumer calls the actual package's `wasm_component_text` then `check_component_imports` on actual component bytes, using all grants, each one-bit omission, two first matching binary host-label corruptions and a truncated component. No guest host function is executed. Expected check JSON no diagnostics and Linux native return42.

`consumer/Loom.toml`:

```toml
[package]
name = "@proof/nexus-component-route"
version = "0.1.0"
edition = "2026"
capability_ceiling = ["Fail", "Alloc"]
[dependencies]
"@vesper/nexus" = {version = "^0.1", path = "../packages/vesper-nexus"}
```

`consumer/src/main.ves`:

```vesper
use @vesper/nexus::{wasm_component_text, check_component_imports, ALL_HOST_IMPORTS, CAPABILITY_DENIED};
fn status(in bytes:Slice[u8], grants:u64)->u64 {
    handle Fail[u64] in {check_component_imports(in bytes,grants);0} with {return v=>v,raise(code,_)=>code,}
}
fn first(in bytes:Slice[u8],in needle:Slice[u8])->Option[u64] {
    if needle.len()>bytes.len(){return Option::None;}
    for i in 0..(bytes.len()-% needle.len()+% 1) {
        let mut eq=true;
        for j in 0..needle.len(){if bytes.try_get(i +% j)!=needle.try_get(j){eq=false;break;}}
        if eq{return Option::Some(i);}
    }
    Option::None
}
fn change_first(inout bytes:ChunkSeq[u8],in needle:Str,offset:u64,value:u8)->bool {
    match first(in bytes.as_slice(),in needle.as_bytes()){
        Option::Some(at)=>bytes.try_set(at +% offset,value),Option::None=>false,
    }
}
pub fn main()->u64 {
    handle Fail[u64] in {
        let wat=include_str("plugin.wat");
        let original=wasm_component_text(in wat.as_bytes());
        if status(in original.as_slice(),ALL_HOST_IMPORTS)!=0 {return 1;}
        let mut bit:u64=1;
        for _ in 0..8 {
            if status(in original.as_slice(),ALL_HOST_IMPORTS ^ bit)!=CAPABILITY_DENIED{return 2;}
            bit=bit <<% 1;
        }
        let mut label=ChunkSeq::new[u8]();
        label.extend(in original.as_slice());
        if !change_first(inout label,in "[method]blob.tag",13,88){return 3;}
        if status(in label.as_slice(),ALL_HOST_IMPORTS)!=2{return 4;}
        let mut ctor=ChunkSeq::new[u8]();
        ctor.extend(in original.as_slice());
        if !change_first(inout ctor,in "[constructor]blob",13,88){return 5;}
        if status(in ctor.as_slice(),ALL_HOST_IMPORTS)!=2{return 6;}
        let mut truncated=ChunkSeq::new[u8]();
        truncated.extend(in original.as_slice());
        truncated.truncate(truncated.len() -% 1);
        if status(in truncated.as_slice(),ALL_HOST_IMPORTS)!=1{return 7;}
        42
    } with {return v=>v,raise(_code,_)=>8,}
}
```

The exact package/dependency and WAT fixture blob identities at the checked source revision are:

- `packages/vesper-nexus/Loom.toml`: `6eec879bff0f1123527e924bae309875023a5776`
- `packages/vesper-nexus/src/arrays.ves`: `953a0bac49c54a230057059e9f10660ef952ee2b`
- `packages/vesper-nexus/src/attach.ves`: `fd45bb3e2a9c2f26a0cde779930541273257ba85`
- `packages/vesper-nexus/src/authority.ves`: `0ee293316e6257b1c848b9bdd7b9e97cc59b1d6f`
- `packages/vesper-nexus/src/batch.ves`: `9bc5e75df28a8e800820ff7320e3720f4d1b11ca`
- `packages/vesper-nexus/src/binary.ves`: `5c014e8a14ceb50d43fdaa1a3bc9fcf436320265`
- `packages/vesper-nexus/src/blob.ves`: `1779f03aa6810b5b8fb675b03029cf68c981956c`
- `packages/vesper-nexus/src/blob_image.ves`: `8ce8865bf9a1b12f7c13fc511490d387dbb845cf`
- `packages/vesper-nexus/src/casts.ves`: `6ad076a7c3fad153b8fd49e10379028f8052e561`
- `packages/vesper-nexus/src/component.ves`: `4b4db93e2abece694a33c83168ba8c11e42ab897`
- `packages/vesper-nexus/src/component_text.ves`: `7a4a22766ac47d94524f47a44d72c4f2b1f3be85`
- `packages/vesper-nexus/src/component_types.ves`: `d69b4dd7896d602bd325d0037dc864566228374e`
- `packages/vesper-nexus/src/float.ves`: `00dece7263ac00fbfeacc9d21ce6a57dc27eb3d8`
- `packages/vesper-nexus/src/fused.ves`: `5e38bdedca10a4d7b93517cf51cc918de9c27105`
- `packages/vesper-nexus/src/handles.ves`: `33979e4bf08f1c126cf601b488a3d38dddb61552`
- `packages/vesper-nexus/src/heap.ves`: `27a07359d56023d568ed7fa49b0fce8cc0a54ec1`
- `packages/vesper-nexus/src/host.ves`: `f2a7fa5bca5f20803dde73c66974e1c96b91c139`
- `packages/vesper-nexus/src/images.ves`: `dbe85ff5180cba835a11a2680370eed18a3ca938`
- `packages/vesper-nexus/src/instances.ves`: `3d962021a5c5169cbacb168583997f250fe283f9`
- `packages/vesper-nexus/src/journal.ves`: `51386d487222ff59ebf412ec9c1baa6a0e17d84c`
- `packages/vesper-nexus/src/kv.ves`: `ce65aefebb38ba705c821ea6c65fb448b09258db`
- `packages/vesper-nexus/src/leases.ves`: `ba6ce687633edc770060dd5f272fc4b27bde4565`
- `packages/vesper-nexus/src/lib.ves`: `7b29751d706d3daa7e14d36a99c83db425affa65`
- `packages/vesper-nexus/src/lifecycle.ves`: `9a0037c717e2b7695616fa7835d55bfe76bfee9b`
- `packages/vesper-nexus/src/machine.ves`: `482901f839fa210763ad2d408a37c42035db666d`
- `packages/vesper-nexus/src/module.ves`: `cf3ea129709cae3eaaf8a5b11d82c5231e2cfb58`
- `packages/vesper-nexus/src/ops.ves`: `0ece5d8fb6289c4153dd44eeb517607526768aaf`
- `packages/vesper-nexus/src/ownership.ves`: `8c3399d492dc985e38920cf5ef08d079b22c2abf`
- `packages/vesper-nexus/src/prepaid.ves`: `93b2f88421b09562da35edf69165d1316e762453`
- `packages/vesper-nexus/src/resources.ves`: `68f4ca53ab725d07e778a1f79d06650096d1385c`
- `packages/vesper-nexus/src/ring.ves`: `bfdec78b5aaa03e793250de41a2526ffe679e346`
- `packages/vesper-nexus/src/schedule.ves`: `3460036fd6c628f8dada13b94df518f7799a73ca`
- `packages/vesper-nexus/src/simd_float.ves`: `797e37845e87c7994df51ca6ea909912f1b4d495`
- `packages/vesper-nexus/src/simd_int.ves`: `f89d964e7f656c1179149501ea6c9edd84bf4160`
- `packages/vesper-nexus/src/simd_relaxed.ves`: `cf370101f51cfd162a25337c8bc970f04d870b5a`
- `packages/vesper-nexus/src/stream.ves`: `74140632d4180a773f68a92d5abe47f81bdbb9c3`
- `packages/vesper-nexus/src/validate.ves`: `64ec0a369e1874ec111c8a39ae61b50f28a0cdc1`
- `packages/vesper-nexus/src/vectors.ves`: `946311de0ab02221028220190970641195b488b0`
- `packages/vesper-nexus/src/wat.ves`: `4cf7a844c9d041d51d09219ad687dfea2a54dcbc`
- `packages/vesper-nexus/src/wit.ves`: `fb7fca7e28d641f19d36200ca4354abecfc8688e`
- `packages/vesper-nexus/src/wit_check.ves`: `570c29ff4944c15b4411c0155af391d28f1f8be4`
- `packages/vesper-nexus/src/wit_diagnostics.ves`: `a93c65c3767b9be93687b1391d8b5da7dbc01edf`
- `packages/vesper-nexus/src/wit_emit.ves`: `d80a8f6b166c828a28b520cfb8b38ef5676a9567`
- `packages/vesper-nexus/src/wit_exports.ves`: `3fbb4fbaca467811dfa179b09f14ea56cc325b76`
- `packages/vesper-nexus/src/wit_host.ves`: `6545168606e4e82be65cc24dd08ca90ba0c96189`
- `packages/vesper-nexus/src/wit_lookup.ves`: `54142ffe875c9d4a9d7c6bd23855ac738b8394d8`
- `packages/vesper-nexus/src/wit_messages.ves`: `c974d93ceaeb1ab74a3b5d3548c195b5067dc273`
- `packages/vesper-nexus/src/wit_rust.ves`: `3e55478c60e52c3e229673b577c0cb5cfd841a5c`
- `packages/vesper-nexus/src/wit_types.ves`: `2c2356e00c18a41f8fc96cd1e3bbc1af00f1422f`
- `packages/vesper-json-doc/Loom.toml`: `0bb371d08a7f21c0d2ce47b4a1de724d6415e631`
- `packages/vesper-json-doc/src/json.ves`: `2ccc32d0ca159ce3bd913342e152f2ede3ece352`
- `packages/vesper-json-doc/src/lib.ves`: `db5379b2f88e7beec7952bbf3dc12e072c56ff4d`
- `packages/vesper-json-doc/src/numbers.ves`: `619fd8a76863c2112ed0ca55416e74698e53eaea`
- `packages/vesper-json-doc/src/raw.ves`: `c9a75843da1fd13f784e93489322b53b4be4123f`
- `packages/vesper-simpulse/Loom.toml`: `dc677081bc9c1e2d7e5ddbc9ca9fe18e69973868`
- `packages/vesper-simpulse/src/lib.ves`: `aaa7dcef952a49689b7567fc9033d2e46af55120`
- `packages/vesper-std/sugar/Loom.toml`: `588b8de95bff5c8624c628c0097c97e39cfcc4c5`
- `packages/vesper-std/sugar/src/lib.ves`: `4be55e0ce7e933fdab4a4c3a222dbde60529a975`
- `packages/vesper-std/bytes/Loom.toml`: `e195f411979731ee48170acd771d393de82d90ce`
- `packages/vesper-std/bytes/src/ascii.ves`: `bce250bfbb2865a40222ab06305d5fe95bfd0f1f`
- `packages/vesper-std/bytes/src/bits.ves`: `af5a8676bc5609414470825347d8b08f71800f41`
- `packages/vesper-std/bytes/src/ct.ves`: `de7c93b327feb81bb9a93e64d806bcc0dc9875e3`
- `packages/vesper-std/bytes/src/lib.ves`: `0380560058585d12c460c66e6e017faf2bad1efd`
- `packages/vesper-std/bytes/src/lit.ves`: `79200d9a4dbc340ac6ba37cd89e23f15b7917d69`
- `packages/vesper-std/bytes/src/views.ves`: `8deff19d29054d0509226eb56baaecf9338baae5`
- `tests/executable/nexus-limits/data/plugin.wat`: `e93e221823b3cc97424a089688541f80c2c9a1c2`
