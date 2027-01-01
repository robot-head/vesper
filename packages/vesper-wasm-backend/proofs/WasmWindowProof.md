# Source-linked Wasm host return windows (Chapter 1 items 3 and 22)

A wide-memory host call mirrors a portion of memory 0 into canonical
memory 1. The builder reserves one fixed-size return record per worker;
each worker's instance-local globals select its record. The static
data gap must not be emitted as initialized data. This proof concerns
the actual layout and instruction-emission seam, not all scheduling
or host-copy behavior.

## Actual source projection

The fixture retains the unchanged `Host` and `host_none`,
`abi_window`, `abi_per_thread`, `abi_wide`, `window_lo`,
`window_lo32` and `window_span` from
`packages/vesper-wasm-backend/src/host.ves`. The unchanged Builder,
type/global records, constructor, type interner, threaded setup, static
data packing/alignment, gap reservation, global append, data-end,
cell/slab/heap calculations and wide-heap predicate come from
`module.ves`. The actual Code, instruction encoders and signed/unsigned
LEB128 helpers come from `enc.ves` and opcode/value constants from
`element_code.ves`. Required Host field types and initializers come
from `preview3.ves`, `trace_host.ves`, and `wasm_imports.ves`.
The actual `worker_window` method body from `threads.ves` reads only
`self.host`: the fixture retains precisely that read-only structural
projection of the much larger lowering record L. It does not replace
any calculation or instruction in the method, and does not claim
the entire L lowering is extracted. The fixture's hex utility is from
`packages/vesper-disasm/src/text.ves`.

The fixture uses the actual Builder and Host constructors and data
append primitives, with the return area allocated as the actual
112-byte host return area. It supplies explicit preceding/following
static data and global seeds to exercise alignment and global-ID
encoding. It does not reconstruct the full effectful host import
discovery or component/module writer. The normal emitted
`abi_window` returns Unit, updated Host, updated Builder;
`Builder::reserve_gap` returns address and updated Builder, and
`L::worker_window` returns Unit and updated Code. No mutable element
alias lookup is needed by these functions.

## Semantics and proof premises

`WasmWindowProof.lean` states actual source-linked equations for
the global append state/index, end and packed addresses, gap
reservation using the actual alignment result, return-global and
wide-gap publication, narrow path and two worker-global initializers.
The gap reservation is called once with an initially valid Builder
layout; existing data remains in the backing array, while the gap
records the unwritten byte region. Treating modular addresses as
natural intervals requires nonwrapping size, cursor, multiplication
and additions, valid initial data/global arrays, representable
global indices, and canonical addresses below 2^32 when converted to
i32. The natural interval arithmetic consequences use one-based
worker IDs between 1 and workers, and record width 112. They are
separate arithmetic claims, not a general Wasm execution semantics
or an unbounded chunk/worker count theorem.

`WasmWindowDirectProof.lean` gives 24 exact complete state arrays
including worker count, data origin/length/gap, host addresses and
global IDs, ABI flags, post-gap address, end/segmentation/slab/heap
addresses, global count and relevant global types/initializers,
the complete physical static data buffer, then the actual four
instruction fragments as (instruction count, byte length, bytes).
The raw expected bytes and state are specified independently using
natural layout arithmetic and the Wasm instruction/LEB encodings.
The fixture checks narrow/wide threshold, zero and many workers,
unaligned static data, heap global absence, slab rounding and
clamping, and global indices which cross the ULEB128 single-byte
boundary. It does not prove every possible worker count, host import,
data mirror, complete generated module, all native backends or the
scheduler's authority and parallel behavior.

When the wide host has workers, the ordinary main instance initially
uses the static-data start and end-of-static host mirror range;
the worker start fragment updates the instance's lo, return,
and mirror-end globals to the worker's fixed record. For admitted
worker number i, the expected range is
[worker_returns + (i−1)×112, worker_returns + i×112).
The private ABI cursor starts after workers×112 bytes.
The intervals are disjoint and contained within that reserved gap if
the explicit nonwrapping and worker-index premises hold. A narrow
worker uses the separate return-global path, not this worker-window
fragment.

## Replay

Save the exact source below as `main.ves`. The pinned Vesper CLI
should check it; evaluator, JIT and linked native execution should
return 42. Emit the normal module
(`vesper emit main.ves --emit lean -o WasmWindowExtract.lean`).
Compile with Lean 4.37.1
(`lean -o WasmWindowExtract.olean WasmWindowExtract.lean`) and
load both proof files with the generated module on Lean's search
path. The finite direct replay uses named fuel; only ordinary Lean
axioms should appear.

```vesper
const NONE32: u32 = 4294967295;
pub const DATA_START: u64 = 16;
const DATA_ALIGN: u64 = 8;
pub const PAGE_BYTES: u64 = 65536;
pub const CELL_STACK_BYTES: u64 = 4194304;
const CELL_STACK_SHARE_BITS: u32 = 4;
const CELL_SLOT_MASK: u64 = 18446744073709551608;
const VT_I64: u8 = 126;
const OP_I32_CONST: u8 = 65;
const OP_I64_CONST: u8 = 66;
pub const WASM32_MAX_PAGES: u64 = 65536;
const DATA_SEGMENTS_WITH_GAP: u64 = 2;
pub const THREADED_DATA_START: u64 = 4096;
const WORKER_SLAB_MIN_BYTES: u64 = 4194304;
const WORKER_SLAB_MAX_BYTES: u64 = 268435456;
const WORKER_SLABS_SHARE_BITS: u32 = 2;
const PAGE_SHIFT: u32 = 16;
const TD_FUNC: u8 = 0;
const OP_I64_ADD: u8 = 124;
const OP_I64_SUB: u8 = 125;
const OP_I64_MUL: u8 = 126;
const OP_I32_WRAP_I64: u8 = 167;
const OP_I64_EXTEND_I32_U: u8 = 173;
pub const RET_AREA_BYTES: u64 = 112;
const NSLOT: u64 = 32;
const SLOT: u64 = 304;
pub const OP_LOCAL_GET: u8 = 32;
pub const OP_LOCAL_TEE: u8 = 34;
pub const OP_GLOBAL_GET: u8 = 35;
pub const OP_GLOBAL_SET: u8 = 36;
const ULEB_SINGLE_MAX: u64 = 128;
const SLEB_SINGLE_MIN: i64 = -64;
const SLEB_SINGLE_MAX: i64 = 64;
pub const VIEW_LEN_SHIFT: i64 = 32;
pub const WIDE_VIEW_LEN_SHIFT: i64 = 34;
const WORKER_ARG: u32 = 1;
const WORKER_RETURN_AREA: u32 = 5;
pub struct AsyncIo {
    enabled: bool,
    set_new: u32,
    set_wait: u32,
    set_drop: u32,
    join: u32,
    timer: u32,
    cancel_task: u32,
    drop_task: u32,
    cancel_read: u32,
    stream_new: u32,
    cli_read: u32,
    cli_drop: u32,
    fs_read: u32,
    fs_drop: u32,
}

pub fn async_io(enabled: bool) -> AsyncIo {
    AsyncIo {
        enabled,
        set_new: NONE32,
        set_wait: NONE32,
        set_drop: NONE32,
        join: NONE32,
        timer: NONE32,
        cancel_task: NONE32,
        drop_task: NONE32,
        cancel_read: NONE32,
        stream_new: NONE32,
        cli_read: NONE32,
        cli_drop: NONE32,
        fs_read: NONE32,
        fs_drop: NONE32,
    }
}

pub copy struct TraceImports {
    current_ctx: u32,
    start_span: u32,
    start_child: u32,
    emit_ok: u32,
    emit_err: u32,
    emit_attr: u32,
}

pub fn no_trace() -> TraceImports {
    TraceImports {
        current_ctx: NONE32,
        start_span: NONE32,
        start_child: NONE32,
        emit_ok: NONE32,
        emit_err: NONE32,
        emit_attr: NONE32,
    }
}

pub copy struct ImportCall {
    index: u64,
    function: u32,
}

pub copy struct ValTy {
    kind: u8,
    index: u32,
}

pub fn vt(kind: u8) -> ValTy {
    ValTy { kind, index: 0 }
}

pub fn append(inout r#out: ChunkSeq[u8], in bytes: ChunkSeq[u8]) {
    r#out.extend(in bytes.as_slice());
}

pub fn uleb(inout r#out: ChunkSeq[u8], value: u64) {
    if value < ULEB_SINGLE_MAX {
        r#out.push(wrapping_u8(value));
        return;
    }
    let mut rest = value;
    loop {
        let byte = wrapping_u8(rest & 127);
        rest = rest >> 7;
        if rest == 0 {
            r#out.push(byte);
            break;
        }
        r#out.push(byte | 128);
    }
}

pub fn sleb(inout r#out: ChunkSeq[u8], value: i64) {
    if value >= SLEB_SINGLE_MIN && value < SLEB_SINGLE_MAX {
        r#out.push(wrapping_u8(wrapping_u64(value) & 127));
        return;
    }
    let mut rest = value;
    loop {
        let byte = wrapping_u8(wrapping_u64(rest) & 127);
        rest = rest >> 7;
        let sign = (byte & 64) != 0;
        if (rest == 0 && !sign) || (rest == -1 && sign) {
            r#out.push(byte);
            break;
        }
        r#out.push(byte | 128);
    }
}

pub struct Code {
    bytes: ChunkSeq[u8],
    count: u64,
    address_bits: i64,
}

pub fn code_for(wide: bool) -> Code {
    Code {
        bytes: ChunkSeq::new[u8](),
        count: 0,
        address_bits: if wide {
            WIDE_VIEW_LEN_SHIFT
        } else {
            VIEW_LEN_SHIFT
        },
    }
}

impl Code {
pub fn op(inout self.{bytes, count}, op: u8) {
        self.bytes.push(op);
        self.count = self.count +% 1;
    }
pub fn op_u(inout self.{bytes, count}, op: u8, imm: u64) {
        self.bytes.push(op);
        uleb(inout self.bytes, imm);
        self.count = self.count +% 1;
    }
pub fn get(inout self.{bytes, count}, local_index: u32) {
        self.op_u(OP_LOCAL_GET, widen_u64(local_index));
    }
pub fn tee(inout self.{bytes, count}, local_index: u32) {
        self.op_u(OP_LOCAL_TEE, widen_u64(local_index));
    }
pub fn global_get(inout self.{bytes, count}, global_index: u32) {
        self.op_u(OP_GLOBAL_GET, widen_u64(global_index));
    }
pub fn global_set(inout self.{bytes, count}, global_index: u32) {
        self.op_u(OP_GLOBAL_SET, widen_u64(global_index));
    }
pub fn i64_const(inout self.{bytes, count}, value: i64) {
        self.bytes.push(OP_I64_CONST);
        sleb(inout self.bytes, value);
        self.count = self.count +% 1;
    }
pub fn u64_const(inout self.{bytes, count}, value: u64) {
        self.i64_const(wrapping_i64(value));
    }
pub fn i32_const(inout self.{bytes, count}, value: i64) {
        self.bytes.push(OP_I32_CONST);
        sleb(inout self.bytes, value);
        self.count = self.count +% 1;
    }
}

pub copy struct TypeDef {
    kind: u8,
    p0: u64,
    pn: u64,
    result_count: u64,
    func: u32,
}

pub copy struct ImportRow {
    // module and name: text[m0..m0+mn], text[n0..n0+nn]
    module_start: u64,
    module_len: u64,
    name_start: u64,
    name_len: u64,
    ty: u32,
}

pub copy struct FuncRow {
    ty: u32,
    // body bytes: bodies[b0..b0+bn]; `defined` once given
    body_start: u64,
    body_len: u64,
    defined: bool,
}

pub copy struct ExportRow {
    name_start: u64,
    name_len: u64,
    kind: u8,
    index: u32,
}

copy struct Global {
    ty: u8,
    init: i64,
}

pub struct Builder {
    imports: ChunkSeq[ImportRow],
    data: ChunkSeq[u8],
    // `gap` bytes of zeros after the first `gap_at` data bytes that no data
    // segment writes (`reserve_gap`; 0 for none).
    gap_at: u64,
    gap: u64,
    heap_global: u32,
    // Where static data starts: `DATA_START`, or `THREADED_DATA_START` in a
    // threaded module, whose first page is the control page (threads.ves).
    data_start: u64,
    // Worker threads of a threaded module (0: single-threaded).
    workers: u64,
    types: ChunkSeq[TypeDef],
    vals: ChunkSeq[ValTy],
    funcs: ChunkSeq[FuncRow],
    bodies: ChunkSeq[u8],
    globals: ChunkSeq[Global],
    table: ChunkSeq[u32],
    continuation_type: u32,
    declared: ChunkSeq[u32],
    tags: ChunkSeq[u32],
    exports: ChunkSeq[ExportRow],
    text: ChunkSeq[u8],
}

pub fn builder_new() -> Builder {
    Builder {
        imports: ChunkSeq::new[ImportRow](),
        data: ChunkSeq::new[u8](),
        gap_at: 0,
        gap: 0,
        heap_global: NONE32,
        data_start: DATA_START,
        workers: 0,
        types: ChunkSeq::new[TypeDef](),
        vals: ChunkSeq::new[ValTy](),
        funcs: ChunkSeq::new[FuncRow](),
        bodies: ChunkSeq::new[u8](),
        globals: ChunkSeq::new[Global](),
        table: ChunkSeq::new[u32](),
        continuation_type: NONE32,
        declared: ChunkSeq::new[u32](),
        tags: ChunkSeq::new[u32](),
        exports: ChunkSeq::new[ExportRow](),
        text: ChunkSeq::new[u8](),
    }
}

fn val_at(in vals: Slice[ValTy], i: u64) -> ValTy {
    match vals.try_get(i) {
        Option::Some(val) => val,
        Option::None => vt(0),
    }
}

fn same_val(lhs: ValTy, rhs: ValTy) -> bool {
    lhs.kind == rhs.kind && lhs.index == rhs.index
}

fn aligned_data_len(len: u64) -> u64 {
    (len +% (DATA_ALIGN -% 1)) & (0 -% DATA_ALIGN)
}

pub fn worker_slab_bytes(max_pages: u64, workers: u64) -> u64 {
    let mut share = wrapping_shr_u64(max_pages *% PAGE_BYTES, WORKER_SLABS_SHARE_BITS);
    // Divide by the workers, rounded up to a power of two.
    let mut k: u64 = 1;
    loop {
        if k >= workers {
            break;
        }
        k = k *% 2;
        share = wrapping_shr_u64(share, 1);
    }
    let bytes = if share < WORKER_SLAB_MIN_BYTES {
        WORKER_SLAB_MIN_BYTES
    } else if share > WORKER_SLAB_MAX_BYTES {
        WORKER_SLAB_MAX_BYTES
    } else {
        share
    };
    wrapping_shl_u64(wrapping_shr_u64(bytes, PAGE_SHIFT), PAGE_SHIFT)
}

pub fn wide_heap(max_pages: u64) -> bool {
    max_pages > WASM32_MAX_PAGES
}

impl Builder {
fn type_def(in self, i: u64) -> TypeDef {
        match self.types.try_get(i) {
            Option::Some(def) => def,
            Option::None => TypeDef { kind: TD_FUNC, p0: 0, pn: 0, result_count: 0, func: 0 },
        }
    }
pub fn func_type(inout self, in params: ChunkSeq[ValTy], in results: ChunkSeq[ValTy]) -> u32 {
        for i in 0..self.types.len() {
            let def = self.type_def(i);
            if def.kind == TD_FUNC && def.pn == params.len() && def.result_count == results.len() {
                let mut same = true;
                for j in 0..def.pn {
                    if !same_val(
                        val_at(in self.vals.as_slice(), def.p0 +% j),
                        val_at(in params.as_slice(), j),
                    ) {
                        same = false;
                        break;
                    }
                }
                if same {
                    for j in 0..def.result_count {
                        let val_index = (def.p0 +% def.pn) +% j;
                        if !same_val(
                            val_at(in self.vals.as_slice(), val_index),
                            val_at(in results.as_slice(), j),
                        ) {
                            same = false;
                            break;
                        }
                    }
                }
                if same {
                    return wrapping_u32(i);
                }
            }
        }
        let first_val = self.vals.len();
        for j in 0..params.len() {
            self.vals.push(val_at(in params.as_slice(), j));
        }
        for j in 0..results.len() {
            self.vals.push(val_at(in results.as_slice(), j));
        }
        let i = self.types.len();
        self.types.push(TypeDef {
            kind: TD_FUNC,
            p0: first_val,
            pn: params.len(),
            result_count: results.len(),
            func: 0,
        });
        wrapping_u32(i)
    }
pub fn data(inout self.{data, data_start, gap}, in bytes: ChunkSeq[u8]) -> u64 {
        self.align_data();
        let addr = self.packed_data(in bytes);
        self.align_data();
        addr
    }
pub fn packed_data_address(in self.{data, data_start, gap}) -> u64 {
        (self.data_start +% self.data.len()) +% self.gap
    }
pub fn packed_data(inout self.{data, data_start, gap}, in bytes: ChunkSeq[u8]) -> u64 {
        let addr = self.packed_data_address();
        append(inout self.data, in bytes);
        addr
    }
fn align_data(inout self.{data}) {
        let end = aligned_data_len(self.data.len());
        for _ in self.data.len()..end {
            self.data.push(0);
        }
    }
pub fn set_heap_global(inout self.{heap_global}, heap_global: u32) {
        self.heap_global = heap_global;
    }
fn data_end(in self) -> u64 {
        (self.data_start +% aligned_data_len(self.data.len())) +% self.gap
    }
pub fn set_threads(inout self, workers: u64) {
        self.workers = workers;
        self.data_start = THREADED_DATA_START;
        // The start function `finish` adds is a `() -> ()` that no other
        // function need share, so the type has to exist before `finish`.
        let none = ChunkSeq::new[ValTy]();
        let _ = self.func_type(in none, in none);
    }
pub fn worker_count(in self) -> u64 {
        self.workers
    }
pub fn slab_base(in self, max_pages: u64) -> u64 {
        self.data_end() +% self.cell_stack_bytes(max_pages)
    }
fn data_segments(in self) -> u64 {
        if self.gap == 0 {
            1
        } else {
            DATA_SEGMENTS_WITH_GAP
        }
    }
fn cell_stack_bytes(in self, max_pages: u64) -> u64 {
        let share = wrapping_shr_u64(max_pages *% PAGE_BYTES, CELL_STACK_SHARE_BITS);
        let bytes = if share < CELL_STACK_BYTES {
            share
        } else {
            CELL_STACK_BYTES
        };
        bytes & CELL_SLOT_MASK
    }
pub fn heap_start(in self, max_pages: u64) -> u64 {
        if self.heap_global == NONE32 {
            return self.data_end();
        }
        (self.slab_base(max_pages) +% (self.workers *% worker_slab_bytes(max_pages, self.workers)))
    }
pub fn reserve_gap(inout self, bytes: u64) -> u64 {
        self.align_data();
        let addr = self.data_end();
        self.gap_at = self.data.len();
        self.gap = bytes;
        addr
    }
pub fn global(inout self.{globals}, init: i64) -> u32 {
        self.globals.push(Global { ty: VT_I64, init });
        wrapping_u32(self.globals.len() -% 1)
    }
}

pub struct Host {
    builder_heap: bool,
    p3: AsyncIo,
    command_status_global: u32,
    i_receipt: u32,
    i_foreign: u32,
    i_foreign_next: u32,
    // The `link wasm_import` functions the program calls.
    import_calls: ChunkSeq[ImportCall],
    i_clock: u32,
    clock_slot: u32,
    trace_slot: u32,
    trace: TraceImports,
    stdout_slot: u32,
    stdin_slot: u32,
    i_stdin: u32,
    i_read_stream: u32,
    i_subscribe_input: u32,
    i_subscribe_duration: u32,
    i_poll: u32,
    i_drop_pollable: u32,
    i_drop_input: u32,
    i_drop_error: u32,
    env: bool,
    fs: bool,
    i_args: u32,
    i_environ: u32,
    i_cwd: u32,
    i_preopens: u32,
    i_open_at: u32,
    i_read: u32,
    i_write: u32,
    i_stat: u32,
    i_stat_at: u32,
    i_sync: u32,
    i_mkdir: u32,
    i_rmdir: u32,
    i_unlink: u32,
    i_rename: u32,
    i_readdir: u32,
    i_read_entry: u32,
    i_drop_desc: u32,
    i_drop_stream: u32,
    i_stdout: u32,
    i_stderr: u32,
    i_write_stream: u32,
    i_drop_out_stream: u32,
    // the canonical ABI's return area (112 bytes)
    ret_area: u64,
    // [0] preopens read, [8] the last resolved relative path (a view),
    // [16] the `vstd_fs_unique` counter, [24] the text "."
    misc: u64,
    // 37 `IoKind`s, then 37 errnos, by WASI `error-code`
    err_table: u64,
    // the preopen table: count, then 16 x (descriptor, name address,
    // name length)
    preopen_table: u64,
    names: u64,
    // NSLOT slots of SLOT bytes: a file is [descriptor + 1, position,
    // append]; a listing is [stream + 1, has a pending entry, its name
    // length, its kind, descriptor + 1, -] and the pending name at 48.
    slots: u64,
    // shim or helper function index + 1, by `ENV_*`/`FS_*`/`H_*`
    fns: ChunkSeq[u32],
    // Every instance owns its canonical memory and allocation cursor.
    abi_top: u32,
    abi_base: u64,
    // Only the fixed return records have matching shared heap addresses.
    worker_returns: u64,
    abi_lo_global: u32,
    mirror_end_global: u32,
    // A threaded heap gives every thread its own return area too (a host call
    // writes its result there, so a shared one would race): the per-instance
    // global holding its address, which starts as `ret_area` (NONE32 when the
    // module is not threaded).
    ret_global: u32,
}

pub fn host_none() -> Host {
    Host {
        builder_heap: false,
        p3: async_io(false),
        command_status_global: NONE32,
        i_receipt: NONE32,
        i_foreign: NONE32,
        i_foreign_next: NONE32,
        import_calls: ChunkSeq::new[ImportCall](),
        i_clock: NONE32,
        clock_slot: NONE32,
        trace_slot: NONE32,
        trace: no_trace(),
        stdout_slot: NONE32,
        stdin_slot: NONE32,
        i_stdin: NONE32,
        i_read_stream: NONE32,
        i_subscribe_input: NONE32,
        i_subscribe_duration: NONE32,
        i_poll: NONE32,
        i_drop_pollable: NONE32,
        i_drop_input: NONE32,
        i_drop_error: NONE32,
        env: false,
        fs: false,
        i_args: NONE32,
        i_environ: NONE32,
        i_cwd: NONE32,
        i_preopens: NONE32,
        i_open_at: NONE32,
        i_read: NONE32,
        i_write: NONE32,
        i_stat: NONE32,
        i_stat_at: NONE32,
        i_sync: NONE32,
        i_mkdir: NONE32,
        i_rmdir: NONE32,
        i_unlink: NONE32,
        i_rename: NONE32,
        i_readdir: NONE32,
        i_read_entry: NONE32,
        i_drop_desc: NONE32,
        i_drop_stream: NONE32,
        i_stdout: NONE32,
        i_stderr: NONE32,
        i_write_stream: NONE32,
        i_drop_out_stream: NONE32,
        ret_area: 0,
        misc: 0,
        err_table: 0,
        preopen_table: 0,
        names: 0,
        slots: 0,
        fns: ChunkSeq::new[u32](),
        abi_top: NONE32,
        abi_base: 0,
        worker_returns: 0,
        abi_lo_global: NONE32,
        mirror_end_global: NONE32,
        ret_global: NONE32,
    }
}

pub fn abi_window(
    inout host.{
        abi_base,
        abi_lo_global,
        abi_top,
        mirror_end_global,
        ret_global,
        worker_returns,
        ret_area
    }: Host,
    inout builder: Builder,
    wide: bool,
) {
    let workers = builder.worker_count();
    if workers != 0 {
        host.ret_global = builder.global(wrapping_i64(host.ret_area));
    }
    if !wide {
        return;
    }
    // Keep worker return records disjoint in the shared heap. The payload
    // starts after them at the same offset in each private memory 1.
    let records = workers *% RET_AREA_BYTES;
    host.worker_returns = builder.reserve_gap(records);
    host.abi_base = host.worker_returns +% records;
    host.abi_top = builder.global(wrapping_i64(host.abi_base));
    if workers != 0 {
        host.abi_lo_global = builder.global(wrapping_i64(THREADED_DATA_START));
        host.mirror_end_global = builder.global(wrapping_i64(host.worker_returns));
    }
}

pub fn abi_per_thread(in host: Host) -> bool {
    host.abi_lo_global != NONE32
}

pub fn abi_wide(in host: Host) -> bool {
    host.abi_top != NONE32
}

fn zeros(n: u64) -> ChunkSeq[u8] {
    let mut r#out = ChunkSeq::new[u8]();
    for _i in 0..n {
        r#out.push(0);
    }
    r#out
}

fn window_lo(inout code.{bytes, count}: Code, in host: Host) {
    if abi_per_thread(in host) {
        code.global_get(host.abi_lo_global);
    } else {
        code.u64_const(DATA_START);
    }
}

fn window_lo32(inout code.{bytes, count}: Code, in host: Host) {
    if abi_per_thread(in host) {
        code.global_get(host.abi_lo_global);
        code.op(OP_I32_WRAP_I64);
    } else {
        code.i32_const(wrapping_i64(DATA_START));
    }
}

fn window_span(inout code.{bytes, count}: Code, in host: Host) {
    if abi_per_thread(in host) {
        code.global_get(host.mirror_end_global);
    } else {
        code.u64_const(host.abi_base);
    }
    window_lo(inout code, in host);
    code.op(OP_I64_SUB);
    code.op(OP_I32_WRAP_I64);
}

// Read-only structural projection: this worker method addresses only self.host.
struct L { host: Host }
impl L {
fn worker_window(in self, inout code.{bytes, count}: Code) {
        code.get(WORKER_ARG);
        code.op(OP_I64_EXTEND_I32_U);
        code.i64_const(1);
        code.op(OP_I64_SUB);
        code.u64_const(RET_AREA_BYTES);
        code.op(OP_I64_MUL);
        code.u64_const(self.host.worker_returns);
        code.op(OP_I64_ADD);
        code.tee(WORKER_RETURN_AREA);
        code.global_set(self.host.abi_lo_global);
        code.get(WORKER_RETURN_AREA);
        code.global_set(self.host.ret_global);
        code.get(WORKER_RETURN_AREA);
        code.u64_const(RET_AREA_BYTES);
        code.op(OP_I64_ADD);
        code.global_set(self.host.mirror_end_global);
    }
}
pub fn bytes_from_hex(in hex: Str) -> ChunkSeq[u8] {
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
fn hex_value(digit: u64) -> u64 {
    if digit >= ASCII_LOWER_A {
        (digit -% ASCII_LOWER_A) +% DECIMAL_DIGITS
    } else {
        digit -% ASCII_ZERO
    }
}
const ASCII_ZERO: u64 = 0x30;
const ASCII_LOWER_A: u64 = 0x61;
const DECIMAL_DIGITS: u64 = 10;
const NIBBLE_BITS: u32 = 4;

fn pattern(n:u64)->ChunkSeq[u8] {
    let mut bytes=ChunkSeq::new[u8]();
    for i in 0..n {bytes.push(wrapping_u8((i % 251)+%1));}
    bytes
}
fn push_global(inout rows:ChunkSeq[u64],in builder:Builder,index:u32) {
    match builder.globals.try_get(widen_u64(index)) {
        Option::Some(g)=>{rows.push(widen_u64(g.ty));rows.push(wrapping_u64(g.init));},
        Option::None=>{rows.push(0);rows.push(0);},
    }
}
fn append_code(inout rows:ChunkSeq[u64],in code:Code) {
    rows.push(code.count);
    rows.push(code.bytes.len());
    for i in 0..code.bytes.len(){rows.push(widen_u64(code.bytes.try_get(i).unwrap_or(0)));}
}
fn observe(workers:u64,pages:u64,seeds:u64,pre:u64,extra:u64,post:u64,heap:bool)->ChunkSeq[u64] {
    let wide=wide_heap(pages);
    let mut builder=builder_new();
    if workers!=0 {builder.set_threads(workers);}
    for i in 0..seeds {let _=builder.global(wrapping_i64(i +% 16));}
    if heap {let hg=builder.global(0);builder.set_heap_global(hg);}
    let pa=builder.packed_data(in pattern(pre));
    let mut host=host_none();
    host.ret_area=builder.data(in zeros(RET_AREA_BYTES));
    let ea=builder.packed_data(in pattern(extra));
    abi_window(inout host,inout builder,wide);
    let post_addr=builder.packed_data(in pattern(post));
    let mut rows=ChunkSeq::new[u64]();
    rows.push(builder.worker_count());
    rows.push(builder.data_start);
    rows.push(builder.types.len());
    rows.push(builder.data.len());
    rows.push(builder.gap_at);
    rows.push(builder.gap);
    rows.push(host.ret_area);
    rows.push(host.worker_returns);
    rows.push(host.abi_base);
    rows.push(widen_u64(host.ret_global));
    rows.push(widen_u64(host.abi_top));
    rows.push(widen_u64(host.abi_lo_global));
    rows.push(widen_u64(host.mirror_end_global));
    rows.push(if abi_wide(in host){1}else{0});
    rows.push(if abi_per_thread(in host){1}else{0});
    rows.push(pa);
    rows.push(ea);
    rows.push(post_addr);
    rows.push(builder.data_end());
    rows.push(builder.data_segments());
    rows.push(worker_slab_bytes(pages,workers));
    rows.push(builder.cell_stack_bytes(pages));
    rows.push(builder.slab_base(pages));
    rows.push(builder.heap_start(pages));
    rows.push(widen_u64(builder.heap_global));
    rows.push(builder.globals.len());
    push_global(inout rows,in builder,host.ret_global);
    push_global(inout rows,in builder,host.abi_top);
    push_global(inout rows,in builder,host.abi_lo_global);
    push_global(inout rows,in builder,host.mirror_end_global);
    push_global(inout rows,in builder,builder.heap_global);
    push_global(inout rows,in builder,if seeds==0{NONE32}else{0});
    push_global(inout rows,in builder,if seeds==0{NONE32}else{wrapping_u32(seeds -% 1)});
    for i in 0..builder.data.len(){rows.push(widen_u64(builder.data.try_get(i).unwrap_or(0)));}
    let mut clo=code_for(wide);
    let mut clo32=code_for(wide);
    let mut cspan=code_for(wide);
    let mut cw=code_for(wide);
    if wide {
        window_lo(inout clo,in host);
        window_lo32(inout clo32,in host);
        window_span(inout cspan,in host);
    }
    let projected=L{host:host};
    if abi_per_thread(in projected.host) {
        projected.worker_window(inout cw);
    }
    append_code(inout rows,in clo);
    append_code(inout rows,in clo32);
    append_code(inout rows,in cspan);
    append_code(inout rows,in cw);
    rows
}
fn words_from_hex(in text:Str)->ChunkSeq[u64] {
    let bytes=bytes_from_hex(in text);
    let mut words=ChunkSeq::new[u64]();
    for i in 0..(bytes.len()/8) {
        words.push(bytes.try_read_u64_le(i *% 8).unwrap_or(0));
    }
    words
}
fn same_words(in a:Slice[u64],in b:Slice[u64])->bool {
    if a.len()!=b.len(){return false;}
    for i in 0..a.len(){if a.try_get(i).unwrap_or(0)!=b.try_get(i).unwrap_or(0){return false;}}
    true
}
// narrow single minimal
fn case_0()->bool {
    let expected=words_from_hex(in "000000000000000010000000000000000000000000000000700000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff0000000000000000000000000000000000000000100000000000000080000000000000008000000000000000800000000000000001000000000000000000400000000000001000000000000080100000000000008000000000000000ffffffff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000");
    let rows=observe(0,1,0,0,0,0,false);
    same_words(in rows,in expected)
}
// narrow padded static heap
fn case_1()->bool {
    let expected=words_from_hex(in "000000000000000010000000000000000000000000000000840000000000000000000000000000000000000000000000180000000000000000000000000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff0000000000000000000000000000000000000000100000000000000088000000000000008d0000000000000098000000000000000100000000000000000040000000000000000100000000009800010000000000980001000000000001000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007e0000000000000000000000000000007e0000000000000010000000000000007e00000000000000100000000000000001000000000000000200000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000200000000000000030000000000000004000000000000000500000000000000010000000000000002000000000000000300000000000000040000000000000005000000000000000600000000000000070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000");
    let rows=observe(0,16,1,3,5,7,true);
    same_words(in rows,in expected)
}
// narrow exact wide threshold
fn case_2()->bool {
    let expected=words_from_hex(in "000000000000000010000000000000000000000000000000790000000000000000000000000000000000000000000000180000000000000000000000000000000000000000000000ffffffff00000000ffffffff00000000ffffffff00000000ffffffff000000000000000000000000000000000000000010000000000000008800000000000000880000000000000090000000000000000100000000000000000000100000000000004000000000009000400000000000900040000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000002000000000000000300000000000000040000000000000005000000000000000600000000000000070000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000");
    let rows=observe(0,65536,0,8,0,1,true);
    same_words(in rows,in expected)
}
// wide single no worker return gap
fn case_3()->bool {
    let expected=words_from_hex(in "000000000000000010000000000000000000000000000000700000000000000070000000000000000000000000000000100000000000000080000000000000008000000000000000ffffffff000000000100000000000000ffffffff00000000ffffffff000000000100000000000000000000000000000010000000000000008000000000000000800000000000000080000000000000000100000000000000000000100000000000004000000000008000400000000000800040000000000000000000000000000200000000000000000000000000000000000000000000007e00000000000000800000000000000000000000000000000000000000000000000000000000000000000000000000007e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000020000000000000042000000000000001000000000000000010000000000000002000000000000004100000000000000100000000000000004000000000000000700000000000000420000000000000080000000000000000100000000000000420000000000000010000000000000007d00000000000000a70000000000000000000000000000000000000000000000");
    let rows=observe(0,65537,0,0,0,0,true);
    same_words(in rows,in expected)
}
// wide single padded pre/post
fn case_4()->bool {
    let expected=words_from_hex(in "000000000000000010000000000000000000000000000000870000000000000080000000000000000000000000000000180000000000000090000000000000009000000000000000ffffffff000000000300000000000000ffffffff00000000ffffffff000000000100000000000000000000000000000010000000000000008800000000000000900000000000000098000000000000000100000000000000000000100000000000004000000000009800400000000000980040000000000002000000000000000400000000000000000000000000000000000000000000007e00000000000000900000000000000000000000000000000000000000000000000000000000000000000000000000007e0000000000000000000000000000007e0000000000000010000000000000007e0000000000000011000000000000000100000000000000020000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000020000000000000003000000000000000400000000000000050000000000000000000000000000000000000000000000000000000000000001000000000000000200000000000000030000000000000004000000000000000500000000000000060000000000000007000000000000000100000000000000020000000000000042000000000000001000000000000000010000000000000002000000000000004100000000000000100000000000000004000000000000000700000000000000420000000000000090000000000000000100000000000000420000000000000010000000000000007d00000000000000a70000000000000000000000000000000000000000000000");
    let rows=observe(0,65537,2,3,5,7,true);
    same_words(in rows,in expected)
}
// wide single no heap global
fn case_5()->bool {
    let expected=words_from_hex(in "0000000000000000100000000000000000000000000000008b0000000000000088000000000000000000000000000000180000000000000098000000000000009800000000000000ffffffff000000000400000000000000ffffffff00000000ffffffff0000000001000000000000000000000000000000100000000000000088000000000000009800000000000000a000000000000000010000000000000000000010000000000000400000000000a000400000000000a000000000000000ffffffff000000000500000000000000000000000000000000000000000000007e0000000000000098000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007e0000000000000010000000000000007e00000000000000130000000000000001000000000000000200000000000000030000000000000004000000000000000500000000000000060000000000000007000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000200000000000000030000000000000004000000000000000500000000000000060000000000000007000000000000000800000000000000090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000020000000000000003000000000000000100000000000000020000000000000042000000000000001000000000000000010000000000000002000000000000004100000000000000100000000000000004000000000000000700000000000000420000000000000098000000000000000100000000000000420000000000000010000000000000007d00000000000000a70000000000000000000000000000000000000000000000");
    let rows=observe(0,1000000,4,7,9,3,false);
    same_words(in rows,in expected)
}
// narrow one worker ret global
fn case_6()->bool {
    let expected=words_from_hex(in "0100000000000000001000000000000001000000000000007000000000000000000000000000000000000000000000000010000000000000000000000000000000000000000000000100000000000000ffffffff00000000ffffffff00000000ffffffff0000000000000000000000000000000000000000001000000000000070100000000000007010000000000000701000000000000001000000000000000000000100000000000040000000000070104000000000007010400100000000000000000000000002000000000000007e0000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000");
    let rows=observe(1,1024,0,0,0,0,true);
    same_words(in rows,in expected)
}
// narrow three workers cell/slabs
fn case_7()->bool {
    let expected=words_from_hex(in "0300000000000000001000000000000001000000000000008400000000000000000000000000000000000000000000000810000000000000000000000000000000000000000000000300000000000000ffffffff00000000ffffffff00000000ffffffff0000000000000000000000000000000000000000001000000000000078100000000000007d10000000000000881000000000000001000000000000000000400000000000000040000000000088104000000000008810000100000000020000000000000004000000000000007e0000000000000008100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007e0000000000000000000000000000007e0000000000000010000000000000007e00000000000000110000000000000001000000000000000200000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000200000000000000030000000000000004000000000000000500000000000000010000000000000002000000000000000300000000000000040000000000000005000000000000000600000000000000070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000");
    let rows=observe(3,1024,2,3,5,7,true);
    same_words(in rows,in expected)
}
// narrow worker without heap global
fn case_8()->bool {
    let expected=words_from_hex(in "0200000000000000001000000000000001000000000000008200000000000000000000000000000000000000000000000810000000000000000000000000000000000000000000000000000000000000ffffffff00000000ffffffff00000000ffffffff0000000000000000000000000000000000000000001000000000000078100000000000007910000000000000881000000000000001000000000000000000800000000000000040000000000088104000000000008810000000000000ffffffff0000000001000000000000007e000000000000000810000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000002000000000000000300000000000000040000000000000005000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000001000000000000000200000000000000030000000000000004000000000000000500000000000000060000000000000007000000000000000800000000000000090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000");
    let rows=observe(2,1024,0,5,1,9,false);
    same_words(in rows,in expected)
}
// wide one worker exact return record
fn case_9()->bool {
    let expected=words_from_hex(in "01000000000000000010000000000000010000000000000070000000000000007000000000000000700000000000000000100000000000007010000000000000e01000000000000001000000000000000200000000000000030000000000000004000000000000000100000000000000010000000000000000100000000000007010000000000000e010000000000000e010000000000000020000000000000000000010000000000000400000000000e010400000000000e010401000000000000000000000000005000000000000007e0000000000000000100000000000007e00000000000000e0100000000000007e0000000000000000100000000000007e0000000000000070100000000000007e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000200000000000000230000000000000003000000000000000200000000000000030000000000000023000000000000000300000000000000a7000000000000000400000000000000060000000000000023000000000000000400000000000000230000000000000003000000000000007d00000000000000a70000000000000010000000000000001e0000000000000020000000000000000100000000000000ad00000000000000420000000000000001000000000000007d000000000000004200000000000000f00000000000000000000000000000007e000000000000004200000000000000f00000000000000020000000000000007c0000000000000022000000000000000500000000000000240000000000000003000000000000002000000000000000050000000000000024000000000000000100000000000000200000000000000005000000000000004200000000000000f00000000000000000000000000000007c0000000000000024000000000000000400000000000000");
    let rows=observe(1,65537,0,0,0,0,true);
    same_words(in rows,in expected)
}
// wide two workers separated payload
fn case_10()->bool {
    let expected=words_from_hex(in "02000000000000000010000000000000010000000000000087000000000000008000000000000000e000000000000000081000000000000080100000000000006011000000000000020000000000000003000000000000000400000000000000050000000000000001000000000000000100000000000000001000000000000078100000000000006011000000000000681100000000000002000000000000000000001000000000000040000000000068114000000000006811402000000000010000000000000006000000000000007e0000000000000008100000000000007e0000000000000060110000000000007e0000000000000000100000000000007e0000000000000080100000000000007e0000000000000000000000000000007e0000000000000010000000000000007e00000000000000100000000000000001000000000000000200000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000200000000000000030000000000000004000000000000000500000000000000000000000000000000000000000000000000000000000000010000000000000002000000000000000300000000000000040000000000000005000000000000000600000000000000070000000000000001000000000000000200000000000000230000000000000004000000000000000200000000000000030000000000000023000000000000000400000000000000a7000000000000000400000000000000060000000000000023000000000000000500000000000000230000000000000004000000000000007d00000000000000a70000000000000010000000000000001e0000000000000020000000000000000100000000000000ad00000000000000420000000000000001000000000000007d000000000000004200000000000000f00000000000000000000000000000007e000000000000004200000000000000800000000000000021000000000000007c0000000000000022000000000000000500000000000000240000000000000004000000000000002000000000000000050000000000000024000000000000000200000000000000200000000000000005000000000000004200000000000000f00000000000000000000000000000007c0000000000000024000000000000000500000000000000");
    let rows=observe(2,65537,1,3,5,7,true);
    same_words(in rows,in expected)
}
// wide three workers power-of-two slab share
fn case_11()->bool {
    let expected=words_from_hex(in "03000000000000000010000000000000010000000000000089000000000000008000000000000000500100000000000008100000000000008010000000000000d01100000000000003000000000000000400000000000000050000000000000006000000000000000100000000000000010000000000000000100000000000007810000000000000d011000000000000e011000000000000020000000000000000000010000000000000400000000000e011400000000000e011403000000000020000000000000007000000000000007e0000000000000008100000000000007e00000000000000d0110000000000007e0000000000000000100000000000007e0000000000000080100000000000007e0000000000000000000000000000007e0000000000000010000000000000007e0000000000000011000000000000000100000000000000020000000000000003000000000000000400000000000000050000000000000006000000000000000700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000200000000000000030000000000000004000000000000000500000000000000060000000000000007000000000000000800000000000000090000000000000001000000000000000200000000000000230000000000000005000000000000000200000000000000030000000000000023000000000000000500000000000000a7000000000000000400000000000000060000000000000023000000000000000600000000000000230000000000000005000000000000007d00000000000000a70000000000000010000000000000001e0000000000000020000000000000000100000000000000ad00000000000000420000000000000001000000000000007d000000000000004200000000000000f00000000000000000000000000000007e000000000000004200000000000000800000000000000021000000000000007c0000000000000022000000000000000500000000000000240000000000000005000000000000002000000000000000050000000000000024000000000000000300000000000000200000000000000005000000000000004200000000000000f00000000000000000000000000000007c0000000000000024000000000000000600000000000000");
    let rows=observe(3,65537,2,7,1,9,true);
    same_words(in rows,in expected)
}
// wide five workers
fn case_12()->bool {
    let expected=words_from_hex(in "05000000000000000010000000000000010000000000000097000000000000008800000000000000300200000000000008100000000000008810000000000000b81200000000000005000000000000000600000000000000070000000000000008000000000000000100000000000000010000000000000000100000000000007810000000000000b812000000000000c812000000000000020000000000000000000008000000000000400000000000c812400000000000c812402800000000040000000000000009000000000000007e0000000000000008100000000000007e00000000000000b8120000000000007e0000000000000000100000000000007e0000000000000088100000000000007e0000000000000000000000000000007e0000000000000010000000000000007e00000000000000130000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000200000000000000030000000000000004000000000000000500000000000000060000000000000007000000000000000800000000000000090000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000020000000000000003000000000000000400000000000000050000000000000006000000000000000700000000000000080000000000000009000000000000000a000000000000000b000000000000000c000000000000000d000000000000000e000000000000000f0000000000000001000000000000000200000000000000230000000000000007000000000000000200000000000000030000000000000023000000000000000700000000000000a7000000000000000400000000000000060000000000000023000000000000000800000000000000230000000000000007000000000000007d00000000000000a70000000000000010000000000000001e0000000000000020000000000000000100000000000000ad00000000000000420000000000000001000000000000007d000000000000004200000000000000f00000000000000000000000000000007e000000000000004200000000000000880000000000000021000000000000007c0000000000000022000000000000000500000000000000240000000000000007000000000000002000000000000000050000000000000024000000000000000500000000000000200000000000000005000000000000004200000000000000f00000000000000000000000000000007c0000000000000024000000000000000800000000000000");
    let rows=observe(5,65537,4,1,9,15,true);
    same_words(in rows,in expected)
}
// wide 127 workers bounded slab
fn case_13()->bool {
    let expected=words_from_hex(in "7f0000000000000000100000000000000100000000000000840000000000000080000000000000009037000000000000081000000000000080100000000000001048000000000000010000000000000002000000000000000300000000000000040000000000000001000000000000000100000000000000001000000000000078100000000000001048000000000000184800000000000002000000000000000000800000000000000040000000000018484000000000001848c03f00000000000000000000000005000000000000007e0000000000000008100000000000007e0000000000000010480000000000007e0000000000000000100000000000007e0000000000000080100000000000007e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000200000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000002000000000000000300000000000000040000000000000001000000000000000200000000000000230000000000000003000000000000000200000000000000030000000000000023000000000000000300000000000000a7000000000000000400000000000000060000000000000023000000000000000400000000000000230000000000000003000000000000007d00000000000000a70000000000000010000000000000001e0000000000000020000000000000000100000000000000ad00000000000000420000000000000001000000000000007d000000000000004200000000000000f00000000000000000000000000000007e000000000000004200000000000000800000000000000021000000000000007c0000000000000022000000000000000500000000000000240000000000000003000000000000002000000000000000050000000000000024000000000000000100000000000000200000000000000005000000000000004200000000000000f00000000000000000000000000000007c0000000000000024000000000000000400000000000000");
    let rows=observe(127,65537,0,2,3,4,true);
    same_words(in rows,in expected)
}
// wide 128 workers full ULEB index
fn case_14()->bool {
    let expected=words_from_hex(in "800000000000000000100000000000000100000000000000830000000000000080000000000000000038000000000000081000000000000080100000000000008048000000000000010000000000000002000000000000000300000000000000040000000000000001000000000000000100000000000000001000000000000078100000000000008048000000000000884800000000000002000000000000000000800000000000000040000000000088484000000000008848404000000000000000000000000005000000000000007e0000000000000008100000000000007e0000000000000080480000000000007e0000000000000000100000000000007e0000000000000080100000000000007e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000020000000000000003000000000000000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000020000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000200000000000000030000000000000001000000000000000200000000000000230000000000000003000000000000000200000000000000030000000000000023000000000000000300000000000000a7000000000000000400000000000000060000000000000023000000000000000400000000000000230000000000000003000000000000007d00000000000000a70000000000000010000000000000001e0000000000000020000000000000000100000000000000ad00000000000000420000000000000001000000000000007d000000000000004200000000000000f00000000000000000000000000000007e000000000000004200000000000000800000000000000021000000000000007c0000000000000022000000000000000500000000000000240000000000000003000000000000002000000000000000050000000000000024000000000000000100000000000000200000000000000005000000000000004200000000000000f00000000000000000000000000000007c0000000000000024000000000000000400000000000000");
    let rows=observe(128,65537,0,4,2,3,true);
    same_words(in rows,in expected)
}
// wide worker globals crossing ULEB 127
fn case_15()->bool {
    let expected=words_from_hex(in "02000000000000000010000000000000010000000000000083000000000000008000000000000000e0000000000000000810000000000000801000000000000060110000000000007e000000000000007f0000000000000080000000000000008100000000000000010000000000000001000000000000000010000000000000781000000000000060110000000000006811000000000000020000000000000000000010000000000000400000000000681140000000000068114020000000007d0000000000000082000000000000007e0000000000000008100000000000007e0000000000000060110000000000007e0000000000000000100000000000007e0000000000000080100000000000007e0000000000000000000000000000007e0000000000000010000000000000007e000000000000008c00000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000020000000000000003000000000000000100000000000000030000000000000023000000000000008000000000000000010000000000000002000000000000000400000000000000230000000000000080000000000000000100000000000000a700000000000000040000000000000008000000000000002300000000000000810000000000000001000000000000002300000000000000800000000000000001000000000000007d00000000000000a7000000000000001000000000000000200000000000000020000000000000000100000000000000ad00000000000000420000000000000001000000000000007d000000000000004200000000000000f00000000000000000000000000000007e000000000000004200000000000000800000000000000021000000000000007c00000000000000220000000000000005000000000000002400000000000000800000000000000001000000000000002000000000000000050000000000000024000000000000007e00000000000000200000000000000005000000000000004200000000000000f00000000000000000000000000000007c00000000000000240000000000000081000000000000000100000000000000");
    let rows=observe(2,65537,125,1,2,3,true);
    same_words(in rows,in expected)
}
// wide worker first global >=128
fn case_16()->bool {
    let expected=words_from_hex(in "03000000000000000010000000000000010000000000000089000000000000008000000000000000500100000000000008100000000000008010000000000000d01100000000000081000000000000008200000000000000830000000000000084000000000000000100000000000000010000000000000000100000000000007810000000000000d011000000000000e011000000000000020000000000000000000010000000000000400000000000e011400000000000e011403000000000800000000000000085000000000000007e0000000000000008100000000000007e00000000000000d0110000000000007e0000000000000000100000000000007e0000000000000080100000000000007e0000000000000000000000000000007e0000000000000010000000000000007e000000000000008f00000000000000010000000000000002000000000000000300000000000000040000000000000005000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000002000000000000000300000000000000040000000000000005000000000000000600000000000000070000000000000000000000000000000100000000000000020000000000000003000000000000000400000000000000050000000000000006000000000000000700000000000000080000000000000009000000000000000100000000000000030000000000000023000000000000008300000000000000010000000000000002000000000000000400000000000000230000000000000083000000000000000100000000000000a700000000000000040000000000000008000000000000002300000000000000840000000000000001000000000000002300000000000000830000000000000001000000000000007d00000000000000a7000000000000001000000000000000210000000000000020000000000000000100000000000000ad00000000000000420000000000000001000000000000007d000000000000004200000000000000f00000000000000000000000000000007e000000000000004200000000000000800000000000000021000000000000007c000000000000002200000000000000050000000000000024000000000000008300000000000000010000000000000020000000000000000500000000000000240000000000000081000000000000000100000000000000200000000000000005000000000000004200000000000000f00000000000000000000000000000007c00000000000000240000000000000084000000000000000100000000000000");
    let rows=observe(3,65537,128,5,7,9,true);
    same_words(in rows,in expected)
}
// wide worker without heap global
fn case_17()->bool {
    let expected=words_from_hex(in "02000000000000000010000000000000010000000000000087000000000000008000000000000000e0000000000000000810000000000000801000000000000060110000000000007e000000000000007f000000000000008000000000000000810000000000000001000000000000000100000000000000001000000000000078100000000000006011000000000000681100000000000002000000000000000000001000000000000040000000000068114000000000006811000000000000ffffffff0000000082000000000000007e0000000000000008100000000000007e0000000000000060110000000000007e0000000000000000100000000000007e000000000000008010000000000000000000000000000000000000000000007e0000000000000010000000000000007e000000000000008d000000000000000100000000000000020000000000000003000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000020000000000000003000000000000000400000000000000050000000000000000000000000000000000000000000000000000000000000001000000000000000200000000000000030000000000000004000000000000000500000000000000060000000000000007000000000000000100000000000000030000000000000023000000000000008000000000000000010000000000000002000000000000000400000000000000230000000000000080000000000000000100000000000000a700000000000000040000000000000008000000000000002300000000000000810000000000000001000000000000002300000000000000800000000000000001000000000000007d00000000000000a7000000000000001000000000000000200000000000000020000000000000000100000000000000ad00000000000000420000000000000001000000000000007d000000000000004200000000000000f00000000000000000000000000000007e000000000000004200000000000000800000000000000021000000000000007c00000000000000220000000000000005000000000000002400000000000000800000000000000001000000000000002000000000000000050000000000000024000000000000007e00000000000000200000000000000005000000000000004200000000000000f00000000000000000000000000000007c00000000000000240000000000000081000000000000000100000000000000");
    let rows=observe(2,65537,126,3,5,7,false);
    same_words(in rows,in expected)
}
// wide single global index 128
fn case_18()->bool {
    let expected=words_from_hex(in "000000000000000010000000000000000000000000000000830000000000000080000000000000000000000000000000180000000000000090000000000000009000000000000000ffffffff000000008100000000000000ffffffff00000000ffffffff000000000100000000000000000000000000000010000000000000008800000000000000900000000000000098000000000000000100000000000000000000100000000000004000000000009800400000000000980040000000000080000000000000008200000000000000000000000000000000000000000000007e00000000000000900000000000000000000000000000000000000000000000000000000000000000000000000000007e0000000000000000000000000000007e0000000000000010000000000000007e000000000000008f00000000000000010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000002000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000020000000000000003000000000000000100000000000000020000000000000042000000000000001000000000000000010000000000000002000000000000004100000000000000100000000000000004000000000000000700000000000000420000000000000090000000000000000100000000000000420000000000000010000000000000007d00000000000000a70000000000000000000000000000000000000000000000");
    let rows=observe(0,65537,128,1,2,3,true);
    same_words(in rows,in expected)
}
// narrow worker low pages slab minimum
fn case_19()->bool {
    let expected=words_from_hex(in "0100000000000000001000000000000001000000000000007d00000000000000000000000000000000000000000000000810000000000000000000000000000000000000000000000100000000000000ffffffff00000000ffffffff00000000ffffffff0000000000000000000000000000000000000000001000000000000078100000000000007a10000000000000801000000000000001000000000000000000400000000000000010000000000080101000000000008010500000000000000000000000000002000000000000007e0000000000000008100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000020000000000000001000000000000000200000000000000030000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000");
    let rows=observe(1,256,0,1,2,3,true);
    same_words(in rows,in expected)
}
// narrow workers near slab max
fn case_20()->bool {
    let expected=words_from_hex(in "0300000000000000001000000000000001000000000000008200000000000000000000000000000000000000000000000810000000000000000000000000000000000000000000000100000000000000ffffffff00000000ffffffff00000000ffffffff0000000000000000000000000000000000000000001000000000000078100000000000007b10000000000000881000000000000001000000000000000000001000000000000040000000000088104000000000008810403000000000000000000000000002000000000000007e0000000000000008100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000002000000000000000300000000000000040000000000000005000000000000000600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000002000000000000000300000000000000010000000000000002000000000000000300000000000000040000000000000005000000000000000600000000000000070000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000");
    let rows=observe(3,65536,0,6,3,7,true);
    same_words(in rows,in expected)
}
// wide no post-gap bytes
fn case_21()->bool {
    let expected=words_from_hex(in "02000000000000000010000000000000010000000000000080000000000000008000000000000000e000000000000000081000000000000080100000000000006011000000000000010000000000000002000000000000000300000000000000040000000000000001000000000000000100000000000000001000000000000078100000000000006011000000000000601100000000000002000000000000000000001000000000000040000000000060114000000000006011402000000000000000000000000005000000000000007e0000000000000008100000000000007e0000000000000060110000000000007e0000000000000000100000000000007e0000000000000080100000000000007e00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000020000000000000003000000000000000400000000000000050000000000000006000000000000000700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000200000000000000230000000000000003000000000000000200000000000000030000000000000023000000000000000300000000000000a7000000000000000400000000000000060000000000000023000000000000000400000000000000230000000000000003000000000000007d00000000000000a70000000000000010000000000000001e0000000000000020000000000000000100000000000000ad00000000000000420000000000000001000000000000007d000000000000004200000000000000f00000000000000000000000000000007e000000000000004200000000000000800000000000000021000000000000007c0000000000000022000000000000000500000000000000240000000000000003000000000000002000000000000000050000000000000024000000000000000100000000000000200000000000000005000000000000004200000000000000f00000000000000000000000000000007c0000000000000024000000000000000400000000000000");
    let rows=observe(2,1000000,0,7,1,0,true);
    same_words(in rows,in expected)
}
// wide aligned static boundary
fn case_22()->bool {
    let expected=words_from_hex(in "02000000000000000010000000000000010000000000000088000000000000008000000000000000e000000000000000081000000000000080100000000000006011000000000000020000000000000003000000000000000400000000000000050000000000000001000000000000000100000000000000001000000000000078100000000000006011000000000000681100000000000002000000000000000000001000000000000040000000000068114000000000006811402000000000010000000000000006000000000000007e0000000000000008100000000000007e0000000000000060110000000000007e0000000000000000100000000000007e0000000000000080100000000000007e0000000000000000000000000000007e0000000000000010000000000000007e000000000000001000000000000000010000000000000002000000000000000300000000000000040000000000000005000000000000000600000000000000070000000000000008000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000002000000000000000300000000000000040000000000000005000000000000000600000000000000070000000000000008000000000000000100000000000000020000000000000003000000000000000400000000000000050000000000000006000000000000000700000000000000080000000000000001000000000000000200000000000000230000000000000004000000000000000200000000000000030000000000000023000000000000000400000000000000a7000000000000000400000000000000060000000000000023000000000000000500000000000000230000000000000004000000000000007d00000000000000a70000000000000010000000000000001e0000000000000020000000000000000100000000000000ad00000000000000420000000000000001000000000000007d000000000000004200000000000000f00000000000000000000000000000007e000000000000004200000000000000800000000000000021000000000000007c0000000000000022000000000000000500000000000000240000000000000004000000000000002000000000000000050000000000000024000000000000000200000000000000200000000000000005000000000000004200000000000000f00000000000000000000000000000007c0000000000000024000000000000000500000000000000");
    let rows=observe(2,65537,1,8,8,8,true);
    same_words(in rows,in expected)
}
// wide partial extra alignment
fn case_23()->bool {
    let expected=words_from_hex(in "01000000000000000010000000000000010000000000000081000000000000008000000000000000700000000000000008100000000000008010000000000000f01000000000000001000000000000000200000000000000030000000000000004000000000000000100000000000000010000000000000000100000000000007810000000000000f010000000000000f810000000000000020000000000000000000010000000000000400000000000f810400000000000f810401000000000000000000000000005000000000000007e0000000000000008100000000000007e00000000000000f0100000000000007e0000000000000000100000000000007e0000000000000080100000000000007e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010000000000000001000000000000000200000000000000230000000000000003000000000000000200000000000000030000000000000023000000000000000300000000000000a7000000000000000400000000000000060000000000000023000000000000000400000000000000230000000000000003000000000000007d00000000000000a70000000000000010000000000000001e0000000000000020000000000000000100000000000000ad00000000000000420000000000000001000000000000007d000000000000004200000000000000f00000000000000000000000000000007e000000000000004200000000000000800000000000000021000000000000007c0000000000000022000000000000000500000000000000240000000000000003000000000000002000000000000000050000000000000024000000000000000100000000000000200000000000000005000000000000004200000000000000f00000000000000000000000000000007c0000000000000024000000000000000400000000000000");
    let rows=observe(1,65537,0,1,1,1,true);
    same_words(in rows,in expected)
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
    42
}

```

## Minimal Wasm execution boundary

For the selected fixture images below the emitted code fragments can
be placed, without rewriting their instruction bytes, in a minimal
valid standalone Wasm function with two i32 parameters (the second is
the one-based worker argument), four i64 locals (so local5 is the
worker return area) and mutable i64 globals with the observed IDs
and initial values. No imports, data or memory operations are needed
for this register-only fragment. For a worker, append the actual
worker-window sequence, actual lo sequence, global.get of the ret
and mirror-end global IDs, actual lo32 sequence and actual span
sequence, then end. The result types are i64, i64, i64, i32, i32.
For the single wide no-worker case, append only actual lo, lo32,
span and end, with result types i64, i32, i32. The expected result
for worker i is (base+(i−1)×112, same return address,
base+i×112, same lo as i32, 112), where base is worker_returns.
For the single-wide case it is (16,16,abi_base−16).

| Fixture | Workers | worker_returns | abi_base | ret ID | lo ID | mirror-end ID |
|---|---:|---:|---:|---:|---:|---:|
| case_3 | 0 | 128 | 128 | 4294967295 | 4294967295 | 4294967295 |
| case_9 | 1 | 4208 | 4320 | 1 | 3 | 4 |
| case_10 | 2 | 4224 | 4448 | 2 | 4 | 5 |
| case_12 | 5 | 4232 | 4792 | 5 | 7 | 8 |
| case_13 | 127 | 4224 | 18448 | 1 | 3 | 4 |
| case_14 | 128 | 4224 | 18560 | 1 | 3 | 4 |
| case_15 | 2 | 4224 | 4448 | 126 | 128 | 129 |
| case_16 | 3 | 4224 | 4560 | 129 | 131 | 132 |

The worker fragment byte array (in decimal) for each selected
worker case is:

- case_9: `[32,1,173,66,1,125,66,240,0,126,66,240,32,124,34,5,36,3,32,5,36,1,32,5,66,240,0,124,36,4]`.
- case_10: `[32,1,173,66,1,125,66,240,0,126,66,128,33,124,34,5,36,4,32,5,36,2,32,5,66,240,0,124,36,5]`.
- case_12: `[32,1,173,66,1,125,66,240,0,126,66,136,33,124,34,5,36,7,32,5,36,5,32,5,66,240,0,124,36,8]`.
- case_13: `[32,1,173,66,1,125,66,240,0,126,66,128,33,124,34,5,36,3,32,5,36,1,32,5,66,240,0,124,36,4]`.
- case_14: `[32,1,173,66,1,125,66,240,0,126,66,128,33,124,34,5,36,3,32,5,36,1,32,5,66,240,0,124,36,4]`.
- case_15: `[32,1,173,66,1,125,66,240,0,126,66,128,33,124,34,5,36,128,1,32,5,36,126,32,5,66,240,0,124,36,129,1]`.
- case_16: `[32,1,173,66,1,125,66,240,0,126,66,128,33,124,34,5,36,131,1,32,5,36,129,1,32,5,66,240,0,124,36,132,1]`.

These fragments concern only register/address selection, not actual
host memory copies or running the distributed worker protocol.

## Mutation controls

Apply a single replacement at a time to the production projection,
leaving the original fixture expectations. The indicated case
should reject the mutation. The changed observer words below give
the expected complete altered state and emitted code array; the
original direct equality should not hold.

### wrong_wide_threshold

Case `case_2`.

Before:
```vesper
max_pages > WASM32_MAX_PAGES
```
After:
```vesper
max_pages >= WASM32_MAX_PAGES
```

Changed observer words: `[0,16,0,121,120,0,24,136,136,4294967295,1,4294967295,4294967295,1,0,16,136,136,144,1,268435456,4194304,4194448,4194448,0,2,0,0,126,136,0,0,0,0,126,0,0,0,0,0,1,2,3,4,5,6,7,8,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,2,66,16,1,2,65,16,4,7,66,136,1,66,16,125,167,0,0]`.

### wrong_thread_start

Case `case_7`.

Before:
```vesper
self.data_start = THREADED_DATA_START;
```
After:
```vesper
self.data_start = DATA_START;
```

Changed observer words: `[3,16,1,132,0,0,24,0,0,3,4294967295,4294967295,4294967295,0,0,16,136,141,152,1,4194304,4194304,4194456,16777368,2,4,126,24,0,0,0,0,0,0,126,0,126,16,126,17,1,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,1,2,3,4,5,6,7,0,0,0,0,0,0,0,0]`.

### no_thread_count

Case `case_7`.

Before:
```vesper
self.workers = workers;
```
After:
```vesper
self.workers = 0;
```

Changed observer words: `[0,4096,1,132,0,0,4104,0,0,4294967295,4294967295,4294967295,4294967295,0,0,4096,4216,4221,4232,1,4194304,4194304,4198536,4198536,2,3,0,0,0,0,0,0,0,0,126,0,126,16,126,17,1,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,1,2,3,4,5,6,7,0,0,0,0,0,0,0,0]`.

### no_ret_global

Case `case_6`.

Before:
```vesper
host.ret_global = builder.global(wrapping_i64(host.ret_area));
```
After:
```vesper
host.ret_global = NONE32;
```

Changed observer words: `[1,4096,1,112,0,0,4096,0,0,4294967295,4294967295,4294967295,4294967295,0,0,4096,4208,4208,4208,1,16777216,4194304,4198512,20975728,0,1,0,0,0,0,0,0,0,0,126,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]`.

### ret_init_wrong

Case `case_6`.

Before:
```vesper
builder.global(wrapping_i64(host.ret_area))
```
After:
```vesper
builder.global(0)
```

Changed observer words: `[1,4096,1,112,0,0,4096,0,0,1,4294967295,4294967295,4294967295,0,0,4096,4208,4208,4208,1,16777216,4194304,4198512,20975728,0,2,126,0,0,0,0,0,0,0,126,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]`.

### narrow_reserve

Case `case_9`.

Before:
```vesper
if !wide {
        return;
    }
```
After:
```vesper
if wide {
        return;
    }
```

Changed observer words: `[1,4096,1,112,0,0,4096,0,0,1,4294967295,4294967295,4294967295,0,0,4096,4208,4208,4208,1,268435456,4194304,4198512,272633968,0,2,126,4096,0,0,0,0,0,0,126,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,66,16,1,2,65,16,4,6,66,0,66,16,125,167,0,0]`.

### record_stride

Case `case_10`.

Before:
```vesper
let records = workers *% RET_AREA_BYTES;
```
After:
```vesper
let records = workers *% 8;
```

Changed observer words: `[2,4096,1,135,128,16,4104,4224,4240,2,3,4,5,1,1,4096,4216,4240,4248,2,268435456,4194304,4198552,541069464,1,6,126,4104,126,4240,126,4096,126,4224,126,0,126,16,126,16,1,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,0,0,0,1,2,3,4,5,6,7,1,2,35,4,2,3,35,4,167,4,6,35,5,35,4,125,167,16,30,32,1,173,66,1,125,66,240,0,126,66,128,33,124,34,5,36,4,32,5,36,2,32,5,66,240,0,124,36,5]`.

### abi_base_wrong

Case `case_10`.

Before:
```vesper
host.abi_base = host.worker_returns +% records;
```
After:
```vesper
host.abi_base = host.worker_returns;
```

Changed observer words: `[2,4096,1,135,128,224,4104,4224,4224,2,3,4,5,1,1,4096,4216,4448,4456,2,268435456,4194304,4198760,541069672,1,6,126,4104,126,4224,126,4096,126,4224,126,0,126,16,126,16,1,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,0,0,0,1,2,3,4,5,6,7,1,2,35,4,2,3,35,4,167,4,6,35,5,35,4,125,167,16,30,32,1,173,66,1,125,66,240,0,126,66,128,33,124,34,5,36,4,32,5,36,2,32,5,66,240,0,124,36,5]`.

### mirror_init_wrong

Case `case_10`.

Before:
```vesper
host.mirror_end_global = builder.global(wrapping_i64(host.worker_returns));
```
After:
```vesper
host.mirror_end_global = builder.global(wrapping_i64(host.abi_base));
```

Changed observer words: `[2,4096,1,135,128,224,4104,4224,4448,2,3,4,5,1,1,4096,4216,4448,4456,2,268435456,4194304,4198760,541069672,1,6,126,4104,126,4448,126,4096,126,4448,126,0,126,16,126,16,1,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,0,0,0,1,2,3,4,5,6,7,1,2,35,4,2,3,35,4,167,4,6,35,5,35,4,125,167,16,30,32,1,173,66,1,125,66,240,0,126,66,128,33,124,34,5,36,4,32,5,36,2,32,5,66,240,0,124,36,5]`.

### lo_init_wrong

Case `case_10`.

Before:
```vesper
host.abi_lo_global = builder.global(wrapping_i64(THREADED_DATA_START));
```
After:
```vesper
host.abi_lo_global = builder.global(wrapping_i64(DATA_START));
```

Changed observer words: `[2,4096,1,135,128,224,4104,4224,4448,2,3,4,5,1,1,4096,4216,4448,4456,2,268435456,4194304,4198760,541069672,1,6,126,4104,126,4448,126,16,126,4224,126,0,126,16,126,16,1,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,0,0,0,1,2,3,4,5,6,7,1,2,35,4,2,3,35,4,167,4,6,35,5,35,4,125,167,16,30,32,1,173,66,1,125,66,240,0,126,66,128,33,124,34,5,36,4,32,5,36,2,32,5,66,240,0,124,36,5]`.

### no_gap

Case `case_10`.

Before:
```vesper
self.gap = bytes;
```
After:
```vesper
self.gap = 0;
```

Changed observer words: `[2,4096,1,135,128,0,4104,4224,4448,2,3,4,5,1,1,4096,4216,4224,4232,1,268435456,4194304,4198536,541069448,1,6,126,4104,126,4448,126,4096,126,4224,126,0,126,16,126,16,1,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,0,0,0,1,2,3,4,5,6,7,1,2,35,4,2,3,35,4,167,4,6,35,5,35,4,125,167,16,30,32,1,173,66,1,125,66,240,0,126,66,128,33,124,34,5,36,4,32,5,36,2,32,5,66,240,0,124,36,5]`.

### gap_start_wrong

Case `case_10`.

Before:
```vesper
self.gap_at = self.data.len();
```
After:
```vesper
self.gap_at = 0;
```

Changed observer words: `[2,4096,1,135,0,224,4104,4224,4448,2,3,4,5,1,1,4096,4216,4448,4456,2,268435456,4194304,4198760,541069672,1,6,126,4104,126,4448,126,4096,126,4224,126,0,126,16,126,16,1,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,0,0,0,1,2,3,4,5,6,7,1,2,35,4,2,3,35,4,167,4,6,35,5,35,4,125,167,16,30,32,1,173,66,1,125,66,240,0,126,66,128,33,124,34,5,36,4,32,5,36,2,32,5,66,240,0,124,36,5]`.

### gap_no_align

Case `case_23`.

Before:
```vesper
self.align_data();
        let addr = self.data_end();
```
After:
```vesper
let addr = self.data_end();
```

Changed observer words: `[1,4096,1,122,121,112,4104,4224,4336,1,2,3,4,1,1,4096,4216,4329,4336,2,268435456,4194304,4198640,272634096,0,5,126,4104,126,4336,126,4096,126,4224,126,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,1,2,35,3,2,3,35,3,167,4,6,35,4,35,3,125,167,16,30,32,1,173,66,1,125,66,240,0,126,66,128,33,124,34,5,36,3,32,5,36,1,32,5,66,240,0,124,36,4]`.

### packed_addr_no_gap

Case `case_10`.

Before:
```vesper
(self.data_start +% self.data.len()) +% self.gap
```
After:
```vesper
self.data_start +% self.data.len()
```

Changed observer words: `[2,4096,1,135,128,224,4104,4224,4448,2,3,4,5,1,1,4096,4216,4224,4456,2,268435456,4194304,4198760,541069672,1,6,126,4104,126,4448,126,4096,126,4224,126,0,126,16,126,16,1,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,0,0,0,1,2,3,4,5,6,7,1,2,35,4,2,3,35,4,167,4,6,35,5,35,4,125,167,16,30,32,1,173,66,1,125,66,240,0,126,66,128,33,124,34,5,36,4,32,5,36,2,32,5,66,240,0,124,36,5]`.

### data_end_no_gap

Case `case_10`.

Before:
```vesper
(self.data_start +% aligned_data_len(self.data.len())) +% self.gap
```
After:
```vesper
self.data_start +% aligned_data_len(self.data.len())
```

Changed observer words: `[2,4096,1,135,128,224,4104,4224,4448,2,3,4,5,1,1,4096,4216,4448,4232,2,268435456,4194304,4198536,541069448,1,6,126,4104,126,4448,126,4096,126,4224,126,0,126,16,126,16,1,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,0,0,0,1,2,3,4,5,6,7,1,2,35,4,2,3,35,4,167,4,6,35,5,35,4,125,167,16,30,32,1,173,66,1,125,66,240,0,126,66,128,33,124,34,5,36,4,32,5,36,2,32,5,66,240,0,124,36,5]`.

### slab_share_rounding

Case `case_12`.

Before:
```vesper
k = k *% 2;
        share = wrapping_shr_u64(share, 1);
```
After:
```vesper
k = k *% 2;
        share = share;
```

Changed observer words: `[5,4096,1,151,136,560,4104,4232,4792,5,6,7,8,1,1,4096,4216,4792,4808,2,268435456,4194304,4199112,1346376392,4,9,126,4104,126,4792,126,4096,126,4232,126,0,126,16,126,19,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,6,7,8,9,0,0,0,0,0,0,0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,1,2,35,7,2,3,35,7,167,4,6,35,8,35,7,125,167,16,30,32,1,173,66,1,125,66,240,0,126,66,136,33,124,34,5,36,7,32,5,36,5,32,5,66,240,0,124,36,8]`.

### heap_omit_slabs

Case `case_10`.

Before:
```vesper
(self.slab_base(max_pages) +% (self.workers *% worker_slab_bytes(max_pages, self.workers)))
```
After:
```vesper
self.slab_base(max_pages)
```

Changed observer words: `[2,4096,1,135,128,224,4104,4224,4448,2,3,4,5,1,1,4096,4216,4448,4456,2,268435456,4194304,4198760,4198760,1,6,126,4104,126,4448,126,4096,126,4224,126,0,126,16,126,16,1,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,0,0,0,1,2,3,4,5,6,7,1,2,35,4,2,3,35,4,167,4,6,35,5,35,4,125,167,16,30,32,1,173,66,1,125,66,240,0,126,66,128,33,124,34,5,36,4,32,5,36,2,32,5,66,240,0,124,36,5]`.

### global_wrong_index

Case `case_15`.

Before:
```vesper
wrapping_u32(self.globals.len() -% 1)
```
After:
```vesper
wrapping_u32(self.globals.len())
```

Changed observer words: `[2,4096,1,131,128,224,4104,4224,4448,127,128,129,130,1,1,4096,4216,4448,4456,2,268435456,4194304,4198760,541069672,126,130,126,4448,126,4096,126,4224,0,0,126,4104,126,16,126,140,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,0,0,0,0,0,0,1,2,3,1,3,35,129,1,2,4,35,129,1,167,4,8,35,130,1,35,129,1,125,167,16,32,32,1,173,66,1,125,66,240,0,126,66,128,33,124,34,5,36,129,1,32,5,36,127,32,5,66,240,0,124,36,130,1]`.

### lo_wrong_global

Case `case_10`.

Before:
```vesper
fn window_lo(inout code.{bytes, count}: Code, in host: Host) {
    if abi_per_thread(in host) {
        code.global_get(host.abi_lo_global);
```
After:
```vesper
fn window_lo(inout code.{bytes, count}: Code, in host: Host) {
    if abi_per_thread(in host) {
        code.global_get(host.ret_global);
```

Changed observer words: `[2,4096,1,135,128,224,4104,4224,4448,2,3,4,5,1,1,4096,4216,4448,4456,2,268435456,4194304,4198760,541069672,1,6,126,4104,126,4448,126,4096,126,4224,126,0,126,16,126,16,1,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,0,0,0,1,2,3,4,5,6,7,1,2,35,2,2,3,35,4,167,4,6,35,5,35,2,125,167,16,30,32,1,173,66,1,125,66,240,0,126,66,128,33,124,34,5,36,4,32,5,36,2,32,5,66,240,0,124,36,5]`.

### span_wrong_end

Case `case_10`.

Before:
```vesper
code.global_get(host.mirror_end_global);
```
After:
```vesper
code.global_get(host.abi_lo_global);
```

Changed observer words: `[2,4096,1,135,128,224,4104,4224,4448,2,3,4,5,1,1,4096,4216,4448,4456,2,268435456,4194304,4198760,541069672,1,6,126,4104,126,4448,126,4096,126,4224,126,0,126,16,126,16,1,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,0,0,0,1,2,3,4,5,6,7,1,2,35,4,2,3,35,4,167,4,6,35,4,35,4,125,167,16,30,32,1,173,66,1,125,66,240,0,126,66,128,33,124,34,5,36,4,32,5,36,2,32,5,66,240,0,124,36,5]`.

### span_wrong_op

Case `case_10`.

Before:
```vesper
window_lo(inout code, in host);
    code.op(OP_I64_SUB);
```
After:
```vesper
window_lo(inout code, in host);
    code.op(OP_I64_ADD);
```

Changed observer words: `[2,4096,1,135,128,224,4104,4224,4448,2,3,4,5,1,1,4096,4216,4448,4456,2,268435456,4194304,4198760,541069672,1,6,126,4104,126,4448,126,4096,126,4224,126,0,126,16,126,16,1,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,0,0,0,1,2,3,4,5,6,7,1,2,35,4,2,3,35,4,167,4,6,35,5,35,4,124,167,16,30,32,1,173,66,1,125,66,240,0,126,66,128,33,124,34,5,36,4,32,5,36,2,32,5,66,240,0,124,36,5]`.

### worker_wrong_local

Case `case_10`.

Before:
```vesper
code.get(WORKER_ARG);
```
After:
```vesper
code.get(WORKER_RETURN_AREA);
```

Changed observer words: `[2,4096,1,135,128,224,4104,4224,4448,2,3,4,5,1,1,4096,4216,4448,4456,2,268435456,4194304,4198760,541069672,1,6,126,4104,126,4448,126,4096,126,4224,126,0,126,16,126,16,1,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,0,0,0,1,2,3,4,5,6,7,1,2,35,4,2,3,35,4,167,4,6,35,5,35,4,125,167,16,30,32,5,173,66,1,125,66,240,0,126,66,128,33,124,34,5,36,4,32,5,36,2,32,5,66,240,0,124,36,5]`.

### worker_zero_based

Case `case_10`.

Before:
```vesper
code.i64_const(1);
        code.op(OP_I64_SUB);
```
After:
```vesper
code.i64_const(0);
        code.op(OP_I64_SUB);
```

Changed observer words: `[2,4096,1,135,128,224,4104,4224,4448,2,3,4,5,1,1,4096,4216,4448,4456,2,268435456,4194304,4198760,541069672,1,6,126,4104,126,4448,126,4096,126,4224,126,0,126,16,126,16,1,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,0,0,0,1,2,3,4,5,6,7,1,2,35,4,2,3,35,4,167,4,6,35,5,35,4,125,167,16,30,32,1,173,66,0,125,66,240,0,126,66,128,33,124,34,5,36,4,32,5,36,2,32,5,66,240,0,124,36,5]`.

### worker_wrong_base

Case `case_10`.

Before:
```vesper
code.u64_const(self.host.worker_returns);
```
After:
```vesper
code.u64_const(self.host.abi_base);
```

Changed observer words: `[2,4096,1,135,128,224,4104,4224,4448,2,3,4,5,1,1,4096,4216,4448,4456,2,268435456,4194304,4198760,541069672,1,6,126,4104,126,4448,126,4096,126,4224,126,0,126,16,126,16,1,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,0,0,0,1,2,3,4,5,6,7,1,2,35,4,2,3,35,4,167,4,6,35,5,35,4,125,167,16,30,32,1,173,66,1,125,66,240,0,126,66,224,34,124,34,5,36,4,32,5,36,2,32,5,66,240,0,124,36,5]`.

### worker_ret_wrong_global

Case `case_10`.

Before:
```vesper
code.global_set(self.host.ret_global);
```
After:
```vesper
code.global_set(self.host.abi_top);
```

Changed observer words: `[2,4096,1,135,128,224,4104,4224,4448,2,3,4,5,1,1,4096,4216,4448,4456,2,268435456,4194304,4198760,541069672,1,6,126,4104,126,4448,126,4096,126,4224,126,0,126,16,126,16,1,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,0,0,0,1,2,3,4,5,6,7,1,2,35,4,2,3,35,4,167,4,6,35,5,35,4,125,167,16,30,32,1,173,66,1,125,66,240,0,126,66,128,33,124,34,5,36,4,32,5,36,3,32,5,66,240,0,124,36,5]`.

### worker_mirror_wrong_global

Case `case_10`.

Before:
```vesper
code.global_set(self.host.mirror_end_global);
```
After:
```vesper
code.global_set(self.host.abi_lo_global);
```

Changed observer words: `[2,4096,1,135,128,224,4104,4224,4448,2,3,4,5,1,1,4096,4216,4448,4456,2,268435456,4194304,4198760,541069672,1,6,126,4104,126,4448,126,4096,126,4224,126,0,126,16,126,16,1,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,0,0,0,1,2,3,4,5,6,7,1,2,35,4,2,3,35,4,167,4,6,35,5,35,4,125,167,16,30,32,1,173,66,1,125,66,240,0,126,66,128,33,124,34,5,36,4,32,5,36,2,32,5,66,240,0,124,36,4]`.

### worker_wrong_return_stride

Case `case_10`.

Before:
```vesper
code.get(WORKER_RETURN_AREA);
        code.u64_const(RET_AREA_BYTES);
```
After:
```vesper
code.get(WORKER_RETURN_AREA);
        code.u64_const(8);
```

Changed observer words: `[2,4096,1,135,128,224,4104,4224,4448,2,3,4,5,1,1,4096,4216,4448,4456,2,268435456,4194304,4198760,541069672,1,6,126,4104,126,4448,126,4096,126,4224,126,0,126,16,126,16,1,2,3,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,0,0,0,1,2,3,4,5,6,7,1,2,35,4,2,3,35,4,167,4,6,35,5,35,4,125,167,16,29,32,1,173,66,1,125,66,240,0,126,66,128,33,124,34,5,36,4,32,5,36,2,32,5,66,8,124,36,5]`.

### op_u_wrong_count

Case `case_15`.

Before:
```vesper
uleb(inout self.bytes, imm);
        self.count = self.count +% 1;
```
After:
```vesper
uleb(inout self.bytes, imm);
        self.count = self.count +% 2;
```

Changed observer words: `[2,4096,1,131,128,224,4104,4224,4448,126,127,128,129,1,1,4096,4216,4448,4456,2,268435456,4194304,4198760,541069672,125,130,126,4104,126,4448,126,4096,126,4224,126,0,126,16,126,140,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,2,0,0,0,0,0,0,1,2,3,2,3,35,128,1,3,4,35,128,1,167,6,8,35,129,1,35,128,1,125,167,23,32,32,1,173,66,1,125,66,240,0,126,66,128,33,124,34,5,36,128,1,32,5,36,126,32,5,66,240,0,124,36,129,1]`.
