# Native arithmetic route and call-target table correspondence

Chapter 1 items 5, 9 and 22 (#7802). This standalone actual-source proof covers native arithmetic fault route selection (inner, then outer, then forwarded), the exact updated fields of the selected route, environment/parent/abort-pointer predicates, concrete native operation and selector keys, scalar-handler first-hit interning, ordinary target and initialized import table publication. It also exercises typed/scoped callable/continuation interning, builder marking, import initialization and special target reuse on complete raw state observations. It does not prove that the caller supplies semantically equivalent payloads for equal keys, whole source handler elaboration, host authority, runtime fault/abort pointer correctness, arbitrary CFG, or platform/backend machine simulation.

## Actual production closure

- `packages/vesper-stage2-native/src/call_graph.ves` (`6dbd41fbc313a7c5704ab7eb8b7ef4e499b8ccea`)
- `packages/vesper-stage2-native/src/scoped_callable.ves` (`455b3c9e688db26b5035c9391e41aaa7557ba740`)
- `packages/vesper-stage2-native/src/region.ves` (`78c1969113838edd289a3ee6d6fdee3f57df6e3b`)
- `packages/vesper-stage2-native/src/realtime.ves` (`12f80f4f28d4cf640893441059b4fc6c0567f10d`)
- `packages/vesper-stage2-native/src/worker_job.ves` (`97e9adb274a85800a34288c197cc8220af169979`)
- `packages/vesper-stage2-native/src/worker_sequence.ves` (`1bdc9da6f20c96fbca272ffe2eb4e1c5e913e751`)
- `packages/vesper-stage2-native/src/deferred_resume.ves` (`e5ab990d2aad622dde33de8431b2aef97dd672fd`)
- `packages/vesper-stage2-native/src/typed_effect.ves` (`ec369f8152106b88f8909a6b9b106ac81b2450c5`)
- `packages/vesper-stage2-native/src/public_resume.ves` (`c7e13922f42d6fd54226ea6d2d9cff2a5971a045`)
- `packages/vesper-native-backend/src/scalar.ves` (`21a973b8775e7cb3316153fc2c11868037badc81`)
- `packages/vesper-check-data/src/util.ves` (`f59de950d6c3d7f6269e5cef8f6536c6ac6b8f25`)

The fixture contains the exact production records and selected helpers. The source-qualified `self::realtime::Scan` name is flattened to its same record in the fixture module; no source transition body is replaced. `NativeRouteProof.lean` establishes all branches of the complete arithmetic route decision with the exact capture count reset (not the other capture fields) and forwarding sentinel, as well as complete existing/new/missing ordinary symbol behavior, existing/new import behavior with a nonzero word length, exact operation/region/selector keys, and finite scalar-handler scan certificates. The latter always exist for a finite word-bound, identify the first matching pair of raised target and scalar parent or absence, and refine the emitted entry. `NativeRouteDirectProof.lean` checks all complete observed state vectors.

For a valid interpretation the caller supplies finite, complete tables whose lengths and returned indices fit the word without wrapping, correct resolved function/handler/clause/region identities and an already justified key-equivalence invariant: the deliberately selective equality keys omit some fields. Unknown/raw malformed contexts are the actual helper behavior, not claims of admitted language programs. A `None` outer clause and an explicit sentinel-valued outer target can coincide under the source key; the raw match predicates compare exactly the fields they state. Forwarding tests do not prove a host performs an abort or that a caller reconstructs a valid route. The initialized import table theorem assumes the actual word-size field is nonzero; initial allocation and bounds are also concrete controls. Native import code 0 is tested as a raw index, not an approved external operation.

## Replay

Use official bootstrap-vesper-4 pinned source `8d49ce537fdc83b0f9ee1f9140ad4e4e300a0026` and Lean 4.37.1. Form scratch `Main.ves` from the complete prefix below followed by the Vesper case blocks from [cases 0–39](NativeRouteCasesA.md) and [cases 40–73 and entry](NativeRouteCasesB.md). Expected: `vesper check Main.ves --json` no diagnostics; evaluator, JIT, native build/run return 42. Any observation failure returns its index plus 100.

For compact kernel replay retain the complete prefix below plus the complete case_0 function and append `fn main()->u64 {if case_0(){42}else{100}}` as scratch `Compact.ves`. All normal emitted non-case/non-entry definitions must agree between compact and full source. With the scratch directory on Lean's module search path:

```
vesper emit Compact.ves --emit lean -o NativeRouteExtract.lean
lean -o NativeRouteExtract.olean NativeRouteExtract.lean
lean NativeRouteProof.lean
lean NativeRouteDirectProof.lean
```

The proofs must kernel-check and audit only standard Lean logical axioms. The named replay fuel is a concrete or finite-scan allowance, not a general extraction termination theorem.

## Complete source prefix

```vesper
pub const NO_VALUE: u64 = 0xffffffffffffffff;

pub const TEXT_ORDER_FUNCTION: u64 = NO_VALUE - 1;

pub fn inc(value: u64) -> u64 {
    value +% 1
}

pub enum NativeImport: _ {
    None = 0,
    Fmod = 1,
    Fmodf = 2,
    Floor = 3,
    Floorf = 4,
    Ceil = 5,
    Ceilf = 6,
    Trunc = 7,
    Truncf = 8,
    Round = 9,
    Roundf = 10,
    Fma = 11,
    Fmaf = 12,
    Calloc = 13,
    Free = 14,
    Exit = 15,
    SeqMake = 16,
    SeqFree = 17,
    Memcpy = 18,
    SeqFault = 19,
    SeqGrow = 20,
    StrRelease = 21,
    StrPushStr = 22,
    StrPushChar = 23,
    Scalable = 24,
    RegionMessage = 25,
    RegionWrite = 26,
    TileGrow = 27,
    Memset = 28,
    Mmap = 29,
    Mprotect = 30,
    Munmap = 31,
    VirtualAlloc = 32,
    VirtualFree = 33,
    RegionDrain = 34,
    RegionDrainText = 35,
    Count = 36,
}

pub enum ArithmeticFault: _ {
    None = 0,
    Overflow = 1,
    DivisionByZero = 2,
}

pub copy struct RegionRoute {
    capability: u32,
    capacity: u64,
    brand: u32,
    fail_ty: u32,
    start: u64,
    count: u64,
}

pub copy struct CallTarget {
    function: u64,
    imported: u64,
    handler: Option[FailExit],
    operation: Option[TailOperation],
    continuation_return: u64,
    typed_scope: u64,
    // Bit positions refer to declared parameters before ABI lowering.
    pure_arguments: u64,
    scoped_arguments: u64,
    selector: Option[ScopedCallable],
    region: Option[RegionRoute],
    lexical_body: bool,
}

pub copy struct TailOperation {
    effect: u32,
    qualified: u32,
    clause: u64,
    captures: ClauseCaptures,
    state_kind: u8,
    // This nested clause receives a pointer to a proven local continuation.
    forwarded_clause: u64,
    peer: Option[TailPeer],
}

pub copy struct TailPeer {
    qualified: u32,
    clause: u64,
}

pub copy struct FailExit {
    normal: u64,
    raised: u64,
    label: u32,
    error_ty: u32,
    result_kind: u8,
    returned_captures: ClauseCaptures,
    raised_captures: ClauseCaptures,
    bind_normal: bool,
    bind_error: bool,
    unused_resume: bool,
    // Internal calls return their ordinary result until an operation clause
    // aborts. A hidden argument points to the caller's flag and result cell.
    propagating: bool,
    fault: u8,
    tag: u64,
    outer: Option[ArithmeticExit],
    // The caller handles this arithmetic fault and owns the abort record.
    forwarded_fault: u8,
    // Index of the lexical parent that can receive a labeled scalar raise.
    scalar_parent: u64,
    region_deferred: bool,
    // The normal clause runs after the handled scope has ended.
    return_uses_parent: bool,
}

pub copy struct ArithmeticExit {
    fault: u8,
    tag: u64,
    raised: u64,
    bind_error: bool,
    unused_resume: bool,
}

pub copy struct ClauseCaptures {
    first: u64,
    count: u64,
    singles: u64,
    doubles: u64,
}

pub copy struct ReadonlyText {
    symbol: u64,
    name: u32,
}

pub struct CallGraph {
    // Control-flow analyses over one function at a time reuse this queue.
    control: ChunkSeq[u64],
    scan_pending: ChunkSeq[Scan],
    scan_state: ChunkSeq[u8],
    worker: Option[WorkerBinding],
    rows: ChunkSeq[u32],
    box_callers: ChunkSeq[u32],
    indices: ChunkSeq[u64],
    imports: ChunkSeq[u64],
    pending: ChunkSeq[CallTarget],
    region_bindings: ChunkSeq[RegionBinding],
    // Reused when flattening aggregate writes into region sequences.
    region_fields: ChunkSeq[u64],
    readonly_text: ChunkSeq[ReadonlyText],
    scalar_handlers: ChunkSeq[FailExit],
    lexical_owners: ChunkSeq[bool],
    builder_symbols: ChunkSeq[bool],
    deferred_performs: ChunkSeq[Option[DeferredPerform]],
    typed_scopes: ChunkSeq[TypedScope],
    public_plan: Option[PublicResume],
    public_entry: Option[PublicEntry],
    // The `region` block the last refused function declared too small.
    region_shortfall: RegionShortfall,
}

pub copy struct ScopedCallable {
    fail: FailExit,
    operation: TailOperation,
}

pub copy struct RegionBinding {
    label: u32,
    brand: u32,
    capacity: u64,
}

pub copy struct RegionShortfall {
    needed: u64,
    capacity: u64,
}

pub copy struct Scan {
    function: u64,
    role: u8,
    finish: bool,
}

pub copy struct WorkerBinding {
    owner: u32,
    plan: WorkerSequencePlan,
}

pub copy struct DeferredPerform {
    qualified: u32,
    reply: u64,
}

pub copy struct TypedScope {
    parent: u64,
    depth: u64,
    argument: u32,
    result: u32,
    effect: u32,
    qualified: u32,
    clause: u64,
}

pub copy struct PublicResume {
    body: u64,
    finish: u64,
    clause: u64,
    perform: u64,
    resume_ty: u32,
}

pub copy struct PublicEntry {
    resume: PublicResume,
    // In the body, replace `perform` with GP argument zero; in the clause,
    // invoke the known continuation through the lexical frame loan.
    body_code: u64,
    clause_code: u64,
    finish_code: u64,
}

pub copy struct WorkerSequencePlan {
    constructor: u32,
    append: u32,
    moved: u32,
    capacity: u64,
    job_type: u32,
    job_value: u32,
    job_owner: u32,
    sequence_field: u64,
    atomic_field: u64,
    atomic_constructor: u32,
    atomic_read: u32,
    atomic_load: u32,
    schedule: u32,
    schedule_name: u32,
    worker_name: u32,
    release_block: u64,
}

fn peer_clause(peer: Option[TailPeer]) -> u64 {
    if let Option::Some(other) = peer {
        other.clause
    } else {
        NO_VALUE
    }
}

fn same_operation(left: Option[TailOperation], right: Option[TailOperation]) -> bool {
    if let Option::Some(left) = left {
        if let Option::Some(right) = right {
            return left.clause == right.clause
                && left.forwarded_clause == right.forwarded_clause
                && peer_clause(left.peer) == peer_clause(right.peer);
        }
        return false;
    }
    right.is_none()
}

fn outer_clause(route: FailExit) -> u64 {
    match route.outer {
        Option::Some(exit) => exit.raised,
        Option::None => NO_VALUE,
    }
}

pub fn needs_environment(route: FailExit) -> bool {
    route.returned_captures.count != 0 || route.raised_captures.count != 0
}

pub fn uses_parent_control(route: FailExit) -> bool {
    route.forwarded_fault != ArithmeticFault::None
        || route.return_uses_parent
        || route.scalar_parent != NO_VALUE
}

pub fn uses_abort_pointer(route: FailExit) -> bool {
    route.propagating || uses_parent_control(route)
}

pub fn arithmetic_route(handler: Option[FailExit], fault: u8) -> Option[FailExit] {
    if let Option::Some(route) = handler {
        if route.fault == fault {
            return Option::Some(route);
        }
        if let Option::Some(exit) = route.outer {
            if exit.fault == fault {
                let mut outer = route;
                outer.raised = exit.raised;
                outer.tag = exit.tag;
                outer.bind_error = exit.bind_error;
                outer.unused_resume = exit.unused_resume;
                outer.raised_captures.count = 0;
                return Option::Some(outer);
            }
        }
        if route.forwarded_fault == fault {
            let mut forwarded = route;
            forwarded.raised = NO_VALUE;
            return Option::Some(forwarded);
        }
    }
    Option::None
}

fn matches_region_route(existing: Option[FailExit], handler: Option[FailExit]) -> bool {
    if let Option::Some(left) = existing {
        if let Option::Some(right) = handler {
            return left.region_deferred
                && right.region_deferred
                && left.scalar_parent == right.scalar_parent;
        }
        return false;
    }
    handler.is_none()
}

pub fn same_scope(left: ScopedCallable, right: ScopedCallable) -> bool {
    left.fail.normal == right.fail.normal
        && left.fail.raised == right.fail.raised
        && left.fail.label == right.fail.label
        && left.fail.error_ty == right.fail.error_ty
        && left.fail.forwarded_fault == right.fail.forwarded_fault
        && left.operation.clause == right.operation.clause
}

impl CallGraph {
    pub fn discover_builder(inout self.{builder_symbols, indices, pending}, index: u64) -> u64 {
        let symbol = self.discover(index);
        if symbol == NO_VALUE {
            return NO_VALUE;
        }
        if symbol >= self.builder_symbols.len() {
            self.builder_symbols.resize(inc(symbol), false);
        }
        if !self.builder_symbols.try_set(symbol, true) {
            return NO_VALUE;
        }
        symbol
    }

    pub fn remember_scalar_handler(inout self.{scalar_handlers}, route: FailExit) -> u64 {
        for i in 0..self.scalar_handlers.len() {
            if let Option::Some(old) = self.scalar_handlers.try_get(i) {
                if old.raised == route.raised && old.scalar_parent == route.scalar_parent {
                    return i;
                }
            }
        }
        let id = self.scalar_handlers.len();
        self.scalar_handlers.push(route);
        id
    }

    pub fn bind_typed_scope(inout self.{typed_scopes}, scope: TypedScope) -> u64 {
        for i in 0..self.typed_scopes.len() {
            if let Option::Some(bound) = self.typed_scopes.try_get(i) {
                if bound.parent == scope.parent
                    && bound.clause == scope.clause
                    && bound.argument == scope.argument
                    && bound.result == scope.result
                {
                    return i;
                }
            }
        }
        let id = self.typed_scopes.len();
        self.typed_scopes.push(scope);
        id
    }

    pub fn with_typed_scope(inout self.{pending}, index: u64, scope: u64) -> u64 {
        for i in 0..self.pending.len() {
            if let Option::Some(target) = self.pending.try_get(i) {
                if target.function == index && target.typed_scope == scope {
                    return i;
                }
            }
        }
        let id = self.pending.len();
        self.pending.push(CallTarget {
            function: index,
            imported: NativeImport::None,
            handler: Option::None,
            operation: Option::None,
            continuation_return: NO_VALUE,
            typed_scope: scope,
            pure_arguments: 0,
            scoped_arguments: 0,
            selector: Option::None,
            region: Option::None,
            lexical_body: false,
        });
        id
    }

    pub fn scoped_selector(inout self.{pending}, index: u64, scope: ScopedCallable) -> u64 {
        for i in 0..self.pending.len() {
            if let Option::Some(target) = self.pending.try_get(i) {
                if target.function == index {
                    if let Option::Some(existing) = target.selector {
                        if same_scope(existing, scope) {
                            return i;
                        }
                    }
                }
            }
        }
        let id = self.pending.len();
        self.pending.push(CallTarget {
            function: index,
            imported: NativeImport::None,
            handler: Option::None,
            operation: Option::None,
            continuation_return: NO_VALUE,
            typed_scope: NO_VALUE,
            pure_arguments: 0,
            scoped_arguments: 0,
            selector: Option::Some(scope),
            region: Option::None,
            lexical_body: false,
        });
        id
    }

    pub fn handled(inout self.{pending}, index: u64, route: FailExit) -> u64 {
        self.scoped(index, route, Option::None, NO_VALUE)
    }

    pub fn scoped(
        inout self.{pending},
        index: u64,
        route: FailExit,
        operation: Option[TailOperation],
        finish: u64,
    ) -> u64 {
        self.scoped_with_pure(index, route, operation, finish, 0)
    }

    pub fn scoped_with_pure(
        inout self.{pending},
        index: u64,
        route: FailExit,
        operation: Option[TailOperation],
        finish: u64,
        pure_arguments: u64,
    ) -> u64 {
        self.scoped_with_callables(index, route, operation, finish, pure_arguments, 0)
    }

    pub fn scoped_with_callables(
        inout self.{pending},
        index: u64,
        route: FailExit,
        operation: Option[TailOperation],
        finish: u64,
        pure_arguments: u64,
        scoped_arguments: u64,
    ) -> u64 {
        for i in 0..self.pending.len() {
            if let Option::Some(target) = self.pending.try_get(i) {
                if target.function == index
                    && target.continuation_return == finish
                    && target.pure_arguments == pure_arguments
                    && target.scoped_arguments == scoped_arguments
                    && target.selector.is_none()
                    && target.typed_scope == NO_VALUE
                    && target.region.is_none()
                    && same_operation(target.operation, operation)
                {
                    if let Option::Some(existing) = target.handler {
                        if existing.normal == route.normal
                            && existing.raised == route.raised
                            && existing.error_ty == route.error_ty
                            && existing.label == route.label
                            && existing.propagating == route.propagating
                            && outer_clause(existing) == outer_clause(route)
                            && existing.forwarded_fault == route.forwarded_fault
                            && existing.scalar_parent == route.scalar_parent
                            && existing.region_deferred == route.region_deferred
                            && existing.return_uses_parent == route.return_uses_parent
                        {
                            return i;
                        }
                    }
                }
            }
        }
        let id = self.pending.len();
        self.pending.push(CallTarget {
            function: index,
            imported: NativeImport::None,
            handler: Option::Some(route),
            operation,
            continuation_return: finish,
            typed_scope: NO_VALUE,
            pure_arguments,
            scoped_arguments,
            selector: Option::None,
            region: Option::None,
            lexical_body: false,
        });
        id
    }

    pub fn with_operation(inout self.{indices, pending}, index: u64, op: TailOperation) -> u64 {
        self.with_pure_arguments(index, Option::Some(op), 0)
    }

    pub fn with_pure_arguments(
        inout self.{indices, pending},
        index: u64,
        operation: Option[TailOperation],
        pure_arguments: u64,
    ) -> u64 {
        self.with_exit_operation(index, operation, pure_arguments, false)
    }

    pub fn with_exit_operation(
        inout self.{indices, pending},
        index: u64,
        operation: Option[TailOperation],
        pure_arguments: u64,
        lexical_body: bool,
    ) -> u64 {
        if operation.is_none() && pure_arguments == 0 {
            return if lexical_body {
                NO_VALUE
            } else {
                self.discover(index)
            };
        }
        for i in 0..self.pending.len() {
            if let Option::Some(target) = self.pending.try_get(i) {
                if target.function == index
                    && target.handler.is_none()
                    && target.region.is_none()
                    && target.selector.is_none()
                    && target.typed_scope == NO_VALUE
                    && target.continuation_return == NO_VALUE
                    && target.pure_arguments == pure_arguments
                    && target.lexical_body == lexical_body
                    && same_operation(target.operation, operation)
                {
                    return i;
                }
            }
        }
        let id = self.pending.len();
        self.pending.push(CallTarget {
            function: index,
            imported: NativeImport::None,
            handler: Option::None,
            operation,
            continuation_return: NO_VALUE,
            typed_scope: NO_VALUE,
            pure_arguments,
            scoped_arguments: 0,
            selector: Option::None,
            region: Option::None,
            lexical_body,
        });
        id
    }

    pub fn continuation(inout self.{pending}, index: u64, finish: u64) -> u64 {
        for i in 0..self.pending.len() {
            if let Option::Some(target) = self.pending.try_get(i) {
                if target.function == index
                    && target.continuation_return == finish
                    && target.handler.is_none()
                    && target.region.is_none()
                    && target.selector.is_none()
                    && target.typed_scope == NO_VALUE
                {
                    return i;
                }
            }
        }
        let id = self.pending.len();
        self.pending.push(CallTarget {
            function: index,
            imported: NativeImport::None,
            handler: Option::None,
            operation: Option::None,
            continuation_return: finish,
            typed_scope: NO_VALUE,
            pure_arguments: 0,
            scoped_arguments: 0,
            selector: Option::None,
            region: Option::None,
            lexical_body: false,
        });
        id
    }

    pub fn discover(inout self.{indices, pending}, index: u64) -> u64 {
        let existing = self.indices.try_get(index).unwrap_or(NO_VALUE);
        if existing != NO_VALUE {
            return existing;
        }
        let id = self.pending.len();
        if !self.indices.try_set(index, id) {
            return NO_VALUE;
        }
        self.pending.push(CallTarget {
            function: index,
            imported: NativeImport::None,
            handler: Option::None,
            operation: Option::None,
            continuation_return: NO_VALUE,
            typed_scope: NO_VALUE,
            pure_arguments: 0,
            scoped_arguments: 0,
            selector: Option::None,
            region: Option::None,
            lexical_body: false,
        });
        id
    }

    pub fn discover_import(inout self.{imports, pending}, imported: u64) -> u64 {
        if self.imports.is_empty() {
            self.imports.resize(NativeImport::Count, NO_VALUE);
        }
        let existing = self.imports.try_get(imported).unwrap_or(NO_VALUE);
        if existing != NO_VALUE {
            return existing;
        }
        let id = self.pending.len();
        if !self.imports.try_set(imported, id) {
            return NO_VALUE;
        }
        self.pending.push(CallTarget {
            function: NO_VALUE,
            imported,
            handler: Option::None,
            operation: Option::None,
            continuation_return: NO_VALUE,
            typed_scope: NO_VALUE,
            pure_arguments: 0,
            scoped_arguments: 0,
            selector: Option::None,
            region: Option::None,
            lexical_body: false,
        });
        id
    }

    pub fn discover_text_order(inout self.{pending}) -> u64 {
        for i in 0..self.pending.len() {
            if let Option::Some(target) = self.pending.try_get(i) {
                if target.function == TEXT_ORDER_FUNCTION {
                    return i;
                }
            }
        }
        let id = self.pending.len();
        self.pending.push(CallTarget {
            function: TEXT_ORDER_FUNCTION,
            imported: NativeImport::None,
            handler: Option::None,
            operation: Option::None,
            continuation_return: NO_VALUE,
            typed_scope: NO_VALUE,
            pure_arguments: 0,
            scoped_arguments: 0,
            selector: Option::None,
            region: Option::None,
            lexical_body: false,
        });
        id
    }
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
fn fresh_graph(n:u64)->CallGraph {
    let mut indices=ChunkSeq::new[u64]();
    indices.resize(n,NO_VALUE);
    CallGraph {control:ChunkSeq::new[u64](),scan_pending:ChunkSeq::new[Scan](),scan_state:ChunkSeq::new[u8](),worker:Option::None,rows:ChunkSeq::new[u32](),box_callers:ChunkSeq::new[u32](),indices,imports:ChunkSeq::new[u64](),pending:ChunkSeq::new[CallTarget](),region_bindings:ChunkSeq::new[RegionBinding](),region_fields:ChunkSeq::new[u64](),readonly_text:ChunkSeq::new[ReadonlyText](),scalar_handlers:ChunkSeq::new[FailExit](),lexical_owners:ChunkSeq::new[bool](),builder_symbols:ChunkSeq::new[bool](),deferred_performs:ChunkSeq::new[Option[DeferredPerform]](),typed_scopes:ChunkSeq::new[TypedScope](),public_plan:Option::None,public_entry:Option::None,region_shortfall:RegionShortfall{needed:0,capacity:0}}
}
fn route(v:u64)->FailExit {
    let mut r=FailExit{normal:10,raised:11,label:12,error_ty:13,result_kind:14,returned_captures:ClauseCaptures{first:15,count:16,singles:17,doubles:18},raised_captures:ClauseCaptures{first:19,count:20,singles:21,doubles:22},bind_normal:true,bind_error:true,unused_resume:false,propagating:false,fault:ArithmeticFault::Overflow,tag:23,outer:Option::Some(ArithmeticExit{fault:ArithmeticFault::DivisionByZero,tag:24,raised:25,bind_error:false,unused_resume:true}),forwarded_fault:3,scalar_parent:26,region_deferred:false,return_uses_parent:false};
    if v==1 {r.normal=110;}
    if v==2 {r.raised=111;}
    if v==3 {r.label=112;}
    if v==4 {r.error_ty=113;}
    if v==5 {r.result_kind=114;}
    if v==6 {r.returned_captures.count=0;r.raised_captures.count=0;}
    if v==7 {r.bind_normal=false;r.bind_error=false;r.unused_resume=true;}
    if v==8 {r.propagating=true;}
    if v==9 {r.fault=ArithmeticFault::DivisionByZero;}
    if v==10 {r.tag=123;}
    if v==11 {r.outer=Option::None;}
    if v==12 {r.outer=Option::Some(ArithmeticExit{fault:ArithmeticFault::DivisionByZero,tag:24,raised:125,bind_error:false,unused_resume:true});}
    if v==13 {r.outer=Option::Some(ArithmeticExit{fault:ArithmeticFault::Overflow,tag:124,raised:25,bind_error:true,unused_resume:false});}
    if v==14 {r.forwarded_fault=ArithmeticFault::Overflow;}
    if v==15 {r.forwarded_fault=ArithmeticFault::DivisionByZero;}
    if v==16 {r.scalar_parent=NO_VALUE;}
    if v==17 {r.region_deferred=true;}
    if v==18 {r.return_uses_parent=true;}
    if v==19 {r.forwarded_fault=ArithmeticFault::None;r.scalar_parent=NO_VALUE;}
    if v==20 {r.outer=Option::None;r.forwarded_fault=ArithmeticFault::None;r.scalar_parent=NO_VALUE;r.return_uses_parent=true;}
    r
}
fn operation(v:u64)->Option[TailOperation] {
    let mut t=TailOperation{effect:30,qualified:31,clause:32,captures:ClauseCaptures{first:33,count:34,singles:35,doubles:36},state_kind:37,forwarded_clause:38,peer:Option::Some(TailPeer{qualified:39,clause:40})};
    if v==1{return Option::None;}
    if v==2{t.clause=132;}
    if v==3{t.forwarded_clause=138;}
    if v==4{t.peer=Option::None;}
    if v==5{t.peer=Option::Some(TailPeer{qualified:39,clause:140});}
    if v==6{t.peer=Option::Some(TailPeer{qualified:139,clause:40});}
    if v==7{t.effect=130;t.qualified=131;t.captures.count=0;t.state_kind=137;}
    Option::Some(t)
}
fn typed(v:u64)->TypedScope {
    let mut s=TypedScope{parent:50,depth:51,argument:52,result:53,effect:54,qualified:55,clause:56};
    if v==1{s.parent=150;}
    if v==2{s.clause=156;}
    if v==3{s.argument=152;}
    if v==4{s.result=153;}
    if v==5{s.depth=151;s.effect=154;s.qualified=155;}
    s
}
fn num(v:bool)->u64 {if v{1}else{0}}
fn put_captures(inout obs:ChunkSeq[u64],c:ClauseCaptures) {
    obs.push(c.first);obs.push(c.count);obs.push(c.singles);obs.push(c.doubles);
}
fn put_fail(inout obs:ChunkSeq[u64],r:Option[FailExit]) {
    match r {
        Option::None=>{obs.push(0);},
        Option::Some(v)=>{
            obs.push(1);obs.push(v.normal);obs.push(v.raised);obs.push(widen_u64(v.label));obs.push(widen_u64(v.error_ty));obs.push(widen_u64(v.result_kind));
            put_captures(inout obs,v.returned_captures);put_captures(inout obs,v.raised_captures);
            obs.push(num(v.bind_normal));obs.push(num(v.bind_error));obs.push(num(v.unused_resume));obs.push(num(v.propagating));obs.push(widen_u64(v.fault));obs.push(v.tag);
            match v.outer{Option::None=>{obs.push(0);},Option::Some(e)=>{obs.push(1);obs.push(widen_u64(e.fault));obs.push(e.tag);obs.push(e.raised);obs.push(num(e.bind_error));obs.push(num(e.unused_resume));}}
            obs.push(widen_u64(v.forwarded_fault));obs.push(v.scalar_parent);obs.push(num(v.region_deferred));obs.push(num(v.return_uses_parent));
        }
    }
}
fn put_operation(inout obs:ChunkSeq[u64],r:Option[TailOperation]) {
    match r {
        Option::None=>{obs.push(0);},
        Option::Some(v)=>{obs.push(1);obs.push(widen_u64(v.effect));obs.push(widen_u64(v.qualified));obs.push(v.clause);put_captures(inout obs,v.captures);obs.push(widen_u64(v.state_kind));obs.push(v.forwarded_clause);match v.peer{Option::None=>{obs.push(0);},Option::Some(e)=>{obs.push(1);obs.push(widen_u64(e.qualified));obs.push(e.clause);}}}
    }
}
fn put_typed(inout obs:ChunkSeq[u64],v:TypedScope) {
    obs.push(v.parent);obs.push(v.depth);obs.push(widen_u64(v.argument));obs.push(widen_u64(v.result));obs.push(widen_u64(v.effect));obs.push(widen_u64(v.qualified));obs.push(v.clause);
}
fn observe_route(v:u64,fault:u64)->ChunkSeq[u64] {
    let mut obs=ChunkSeq::new[u64]();
    let r=route(v);
    put_fail(inout obs,arithmetic_route(if v==21 {Option::None}else{Option::Some(r)},wrapping_u8(fault)));
    obs.push(num(needs_environment(r)));obs.push(num(uses_parent_control(r)));obs.push(num(uses_abort_pointer(r)));
    obs
}
fn observe_graph(in words:ChunkSeq[u64])->ChunkSeq[u64] {
    let mut g=fresh_graph(words.try_get(0).unwrap_or(0));
    let mut obs=ChunkSeq::new[u64]();
    let mut at:u64=1;
    while at<words.len() {
        let op=words.try_get(at).unwrap_or(0);
        let a=words.try_get(at +% 1).unwrap_or(0);
        let b=words.try_get(at +% 2).unwrap_or(0);
        let c=words.try_get(at +% 3).unwrap_or(0);
        let d=words.try_get(at +% 4).unwrap_or(0);
        let e=words.try_get(at +% 5).unwrap_or(0);
        let f=words.try_get(at +% 6).unwrap_or(0);
        let result=if op==0{g.discover(a)}
        else if op==1{g.discover_import(a)}
        else if op==2{g.discover_builder(a)}
        else if op==3{g.remember_scalar_handler(route(a))}
        else if op==4{g.bind_typed_scope(typed(a))}
        else if op==5{g.with_typed_scope(a,b)}
        else if op==6{g.scoped_with_callables(a,route(b),operation(c),d,e,f)}
        else if op==7{g.with_exit_operation(a,operation(b),c,d!=0)}
        else if op==8{g.continuation(a,b)}
        else if op==9{g.discover_text_order()}
        else if op==10{num(same_operation(operation(a),operation(b)))}
        else if op==12{match operation(c){Option::Some(t)=>g.scoped_selector(a,ScopedCallable{fail:route(b),operation:t}),Option::None=>NO_VALUE}}
        else {num(matches_region_route(if a==21{Option::None}else{Option::Some(route(a))},if b==21{Option::None}else{Option::Some(route(b))}))};
        obs.push(result);obs.push(g.pending.len());obs.push(g.scalar_handlers.len());obs.push(g.typed_scopes.len());
        at=at +% 7;
    }
    obs.push(g.indices.len());for v in g.indices.as_slice(){obs.push(v);}
    obs.push(g.imports.len());for v in g.imports.as_slice(){obs.push(v);}
    obs.push(g.builder_symbols.len());for v in g.builder_symbols.as_slice(){obs.push(num(v));}
    for v in g.scalar_handlers.as_slice(){put_fail(inout obs,Option::Some(v));}
    for v in g.typed_scopes.as_slice(){put_typed(inout obs,v);}
    for v in g.pending.as_slice(){
        obs.push(v.function);obs.push(v.imported);put_fail(inout obs,v.handler);put_operation(inout obs,v.operation);obs.push(v.continuation_return);obs.push(v.typed_scope);obs.push(v.pure_arguments);obs.push(v.scoped_arguments);
        match v.selector{Option::None=>{obs.push(0);},Option::Some(t)=>{obs.push(1);put_fail(inout obs,Option::Some(t.fail));put_operation(inout obs,Option::Some(t.operation));}}obs.push(num(v.region.is_some()));obs.push(num(v.lexical_body));
    }
    obs
}

```

## Mutation controls

For each independently selected replacement in the production region, preserve its indicated case and exact original expected vector. A native entry mapping the selected case failure to 100 must return 100, and the actual emitted changed state must establish its changed vector and original equality negation.

### inner_wrong_fault (case 0)

Replace:

```vesper
if route.fault == fault {
```

With:

```vesper
if route.fault != fault {
```

### outer_wrong_fault (case 1)

Replace:

```vesper
if exit.fault == fault {
```

With:

```vesper
if exit.fault != fault {
```

### outer_keep_raised (case 1)

Replace:

```vesper
outer.raised = exit.raised;
```

With:

```vesper
outer.raised = route.raised;
```

### outer_keep_tag (case 1)

Replace:

```vesper
outer.tag = exit.tag;
```

With:

```vesper
outer.tag = route.tag;
```

### outer_keep_bind (case 1)

Replace:

```vesper
outer.bind_error = exit.bind_error;
```

With:

```vesper
outer.bind_error = route.bind_error;
```

### outer_keep_resume (case 1)

Replace:

```vesper
outer.unused_resume = exit.unused_resume;
```

With:

```vesper
outer.unused_resume = route.unused_resume;
```

### outer_keep_captures (case 1)

Replace:

```vesper
outer.raised_captures.count = 0;
```

With:

```vesper
outer.raised_captures.count = route.raised_captures.count;
```

### forwarded_wrong_fault (case 2)

Replace:

```vesper
if route.forwarded_fault == fault {
```

With:

```vesper
if route.forwarded_fault != fault {
```

### forwarded_keep_raised (case 2)

Replace:

```vesper
forwarded.raised = NO_VALUE;
```

With:

```vesper
forwarded.raised = route.raised;
```

### parent_drop_fault (case 18)

Replace:

```vesper
route.forwarded_fault != ArithmeticFault::None
        || route.return_uses_parent
        || route.scalar_parent != NO_VALUE
```

With:

```vesper
route.return_uses_parent
        || route.scalar_parent != NO_VALUE
```

### parent_drop_return (case 16)

Replace:

```vesper
|| route.return_uses_parent
        || route.scalar_parent != NO_VALUE
```

With:

```vesper
|| route.scalar_parent != NO_VALUE
```

### abort_and (case 0)

Replace:

```vesper
route.propagating || uses_parent_control(route)
```

With:

```vesper
route.propagating && uses_parent_control(route)
```

### operation_ignore_clause (case 32)

Replace:

```vesper
return left.clause == right.clause
                && left.forwarded_clause
```

With:

```vesper
return left.forwarded_clause
```

### operation_ignore_forward (case 32)

Replace:

```vesper
&& left.forwarded_clause == right.forwarded_clause
                && peer_clause
```

With:

```vesper
&& peer_clause
```

### operation_ignore_peer (case 32)

Replace:

```vesper
&& peer_clause(left.peer) == peer_clause(right.peer)
```

With:

```vesper

```

### region_ignore_right (case 33)

Replace:

```vesper
&& right.region_deferred
                && left.scalar_parent
```

With:

```vesper
&& left.scalar_parent
```

### discover_default (case 24)

Replace:

```vesper
let existing = self.indices.try_get(index).unwrap_or(NO_VALUE);
```

With:

```vesper
let existing = self.indices.try_get(index).unwrap_or(0);
```

### discover_fail_index (case 24)

Replace:

```vesper
if !self.indices.try_set(index, id) {
            return NO_VALUE;
        }
```

With:

```vesper
let _ = self.indices.try_set(index, id);
```

### discover_id (case 24)

Replace:

```vesper
let existing = self.indices.try_get(index).unwrap_or(NO_VALUE);
        if existing != NO_VALUE {
            return existing;
        }
        let id = self.pending.len();
```

With:

```vesper
let existing = self.indices.try_get(index).unwrap_or(NO_VALUE);
        if existing != NO_VALUE {
            return existing;
        }
        let id = inc(self.pending.len());
```

### import_default (case 26)

Replace:

```vesper
let existing = self.imports.try_get(imported).unwrap_or(NO_VALUE);
```

With:

```vesper
let existing = self.imports.try_get(imported).unwrap_or(0);
```

### import_capacity (case 26)

Replace:

```vesper
self.imports.resize(NativeImport::Count, NO_VALUE);
```

With:

```vesper
self.imports.resize(NativeImport::Count -% 1, NO_VALUE);
```

### builder_false (case 27)

Replace:

```vesper
self.builder_symbols.try_set(symbol, true)
```

With:

```vesper
self.builder_symbols.try_set(symbol, false)
```

### scalar_raised (case 28)

Replace:

```vesper
old.raised == route.raised && old.scalar_parent == route.scalar_parent
```

With:

```vesper
old.scalar_parent == route.scalar_parent
```

### scalar_parent (case 28)

Replace:

```vesper
old.raised == route.raised && old.scalar_parent == route.scalar_parent
```

With:

```vesper
old.raised == route.raised
```

### typed_parent (case 29)

Replace:

```vesper
bound.parent == scope.parent
                    && bound.clause == scope.clause
```

With:

```vesper
bound.clause == scope.clause
```

### typed_clause (case 29)

Replace:

```vesper
&& bound.clause == scope.clause
                    && bound.argument
```

With:

```vesper
&& bound.argument
```

### typed_argument (case 29)

Replace:

```vesper
&& bound.argument == scope.argument
                    && bound.result
```

With:

```vesper
&& bound.result
```

### typed_result (case 29)

Replace:

```vesper
&& bound.result == scope.result
```

With:

```vesper

```

### typed_index (case 30)

Replace:

```vesper
target.function == index && target.typed_scope == scope
```

With:

```vesper
target.typed_scope == scope
```

### typed_scope (case 30)

Replace:

```vesper
target.function == index && target.typed_scope == scope
```

With:

```vesper
target.function == index
```

### scoped_normal (case 34)

Replace:

```vesper
existing.normal == route.normal
                            && existing.raised
```

With:

```vesper
existing.raised
```

### scoped_raised (case 35)

Replace:

```vesper
&& existing.raised == route.raised
```

With:

```vesper

```

### scoped_label (case 36)

Replace:

```vesper
&& existing.label == route.label
```

With:

```vesper

```

### scoped_error (case 37)

Replace:

```vesper
&& existing.error_ty == route.error_ty
```

With:

```vesper

```

### scoped_propagating (case 41)

Replace:

```vesper
&& existing.propagating == route.propagating
```

With:

```vesper

```

### scoped_outer (case 44)

Replace:

```vesper
&& outer_clause(existing) == outer_clause(route)
```

With:

```vesper

```

### scoped_forward (case 47)

Replace:

```vesper
&& existing.forwarded_fault == route.forwarded_fault
```

With:

```vesper

```

### scoped_parent (case 49)

Replace:

```vesper
&& existing.scalar_parent == route.scalar_parent
```

With:

```vesper

```

### scoped_region (case 50)

Replace:

```vesper
&& existing.region_deferred == route.region_deferred
```

With:

```vesper

```

### scoped_return (case 51)

Replace:

```vesper
&& existing.return_uses_parent == route.return_uses_parent
```

With:

```vesper

```

### scoped_pure (case 61)

Replace:

```vesper
&& target.pure_arguments == pure_arguments
                    && target.scoped_arguments == scoped_arguments
```

With:

```vesper
&& target.scoped_arguments == scoped_arguments
```

### scoped_args (case 61)

Replace:

```vesper
&& target.scoped_arguments == scoped_arguments
```

With:

```vesper

```

### exit_lexical (case 63)

Replace:

```vesper
&& target.lexical_body == lexical_body
```

With:

```vesper

```

### exit_delegate (case 62)

Replace:

```vesper
return if lexical_body {
                NO_VALUE
            } else {
                self.discover(index)
            };
```

With:

```vesper
return self.discover(index);
```

### continuation_finish (case 64)

Replace:

```vesper
target.function == index
                    && target.continuation_return == finish
                    && target.handler.is_none()
```

With:

```vesper
target.function == index
                    && target.handler.is_none()
```

### selector_normal (case 66)

Replace:

```vesper
left.fail.normal == right.fail.normal
        && left.fail.raised
```

With:

```vesper
left.fail.raised
```

### selector_raised (case 67)

Replace:

```vesper
&& left.fail.raised == right.fail.raised
```

With:

```vesper

```

### selector_clause (case 73)

Replace:

```vesper
&& left.operation.clause == right.operation.clause
```

With:

```vesper

```

## Public source controls

The five positives exercise normal exit, inner and outer typed arithmetic fault routing. Expected evaluator/JIT/native result 42. The negative lacks the declared checked-overflow effect and must refuse with E0401. These are actual source execution controls, not a whole native route simulation theorem.

### inner_overflow

```vesper
fn overflow(a: u64, b: u64) -> u64 eff [Fail[ArithOverflow]] { a + b }
fn main() -> u64 { handle Fail[ArithOverflow] in { overflow(18446744073709551615u64, 1u64) } with { return v => v, raise(e,k) => 42, } }
```

### division_zero

```vesper
fn divide(a: u64, b: u64) -> u64 eff [Fail[RuntimeError]] { a / b }
fn main() -> u64 { handle Fail[RuntimeError] in { divide(1u64,0u64) } with { return v => v, raise(e,k) => 42, } }
```

### outer_division

```vesper
fn divide(a: i64, b: i64) -> i64 eff [Fail[ArithOverflow], Fail[RuntimeError]] { a / b }
fn main() -> i64 { handle Fail[RuntimeError] in { handle Fail[ArithOverflow] in { divide(1,0) } with { return v => v, raise(e,k) => 1, } } with { return v => v, raise(e,k) => 42, } }
```

### outer_overflow

```vesper
fn add_checked(a: u64,b: u64)->u64 eff [Fail[ArithOverflow]] { a+b }
fn main()->u64 { handle Fail[ArithOverflow] in { handle Fail[RuntimeError] in { add_checked(18446744073709551615u64,1u64) } with {return v=>v,raise(e,k)=>1,} } with {return v=>v,raise(e,k)=>42,} }
```

### normal_exit

```vesper
fn add_checked(a:u64,b:u64)->u64 eff [Fail[ArithOverflow]]{a+b}
fn main()->u64 { handle Fail[ArithOverflow] in { add_checked(20,22) } with { return v=>v, raise(e,k)=>1, } }
```

### missing_effect

```vesper
fn main()->u64 { let a=18446744073709551615u64; a + 1u64 }
```
