//! Read-only tables of a finalized Cranelift function. The Vesper backend
//! checks and their differential harness use the same CLIF layout. The
//! shim provides Cranelift's own verifier result and instruction facts.
//! Policy, call graph analysis and diagnostics belong to the Vesper caller.

use cranelift_codegen::entity::EntityRef;
use cranelift_codegen::ir::{
    self, BlockArg, ExternalName, Function, InstructionData as D, Opcode, Value, ValueDef,
    instructions::CallInfo,
};
use std::collections::HashMap;

pub trait ClifWriter {
    fn words(&mut self) -> &mut Vec<u64>;
    fn str(&mut self, text: &str);

    fn put(&mut self, value: u64) {
        self.words().push(value);
    }

    fn list(&mut self, list: &[u64]) {
        self.put(list.len() as u64);
        self.words().extend_from_slice(list);
    }
}

const RECORD: &[u8; 8] = b"VCLFACT1";
const WORD_BYTES: usize = size_of::<u64>();

// Each string replaces a word at the given position. This lets the caller
// intern all functions in a shared symbol table without retaining a module
// of builders on the Cranelift side.
#[derive(Default)]
struct Snapshot {
    words: Vec<u64>,
    strings: Vec<u8>,
    count: u64,
}

impl ClifWriter for Snapshot {
    fn words(&mut self) -> &mut Vec<u64> {
        &mut self.words
    }

    fn str(&mut self, text: &str) {
        self.strings
            .extend_from_slice(&(self.words.len() as u64).to_le_bytes());
        self.strings
            .extend_from_slice(&(text.len() as u64).to_le_bytes());
        self.strings.extend_from_slice(text.as_bytes());
        self.strings
            .resize(self.strings.len().next_multiple_of(WORD_BYTES), 0);
        self.words.push(0);
        self.count += 1;
    }
}

pub(crate) fn snapshot(func: &Function) -> Vec<u8> {
    let flags = cranelift_codegen::settings::Flags::new(cranelift_codegen::settings::builder());
    let verdict = cranelift_codegen::verify_function(func, &flags);
    let mut data = Snapshot::default();
    data.put(u64::from(verdict.is_err()));
    data.str(&verdict.err().map(|e| e.to_string()).unwrap_or_default());
    clif(&mut data, func);
    let mut bytes = RECORD.to_vec();
    // User references are captured before code generation. A relocation
    // table alone loses calls that the platform linker can resolve locally.
    let callees: Vec<_> = func
        .params
        .user_named_funcs()
        .values()
        .filter(|name| name.namespace == 0)
        .map(|name| u64::from(name.index))
        .collect();
    bytes.extend_from_slice(&(callees.len() as u64).to_le_bytes());
    for id in callees {
        bytes.extend_from_slice(&id.to_le_bytes());
    }
    bytes.extend_from_slice(&data.count.to_le_bytes());
    bytes.extend_from_slice(&data.strings);
    bytes.extend_from_slice(&(data.words.len() as u64).to_le_bytes());
    for word in data.words {
        bytes.extend_from_slice(&word.to_le_bytes());
    }
    bytes
}

/// The opcodes the verifiers distinguish; code = position + 1 (0: any other).
/// Mirrored by the `OP_*` constants of clif.ves.
pub const OPS: &[Opcode] = &[
    Opcode::Brif,
    Opcode::BrTable,
    Opcode::Udiv,
    Opcode::Sdiv,
    Opcode::Urem,
    Opcode::Srem,
    Opcode::StackAddr,
    Opcode::StackLoad,
    Opcode::StackStore,
    Opcode::AtomicRmw,
    Opcode::AtomicCas,
    Opcode::Fma,
    Opcode::Fadd,
    Opcode::Fsub,
    Opcode::Fmul,
    Opcode::Fdiv,
    Opcode::Sqrt,
    Opcode::Fmin,
    Opcode::Fmax,
    Opcode::Ceil,
    Opcode::Floor,
    Opcode::Trunc,
    Opcode::Nearest,
    Opcode::Fpromote,
    Opcode::Fdemote,
    Opcode::Fvdemote,
    Opcode::FvpromoteLow,
    Opcode::Extractlane,
    Opcode::Select,
    Opcode::SelectSpectreGuard,
    Opcode::Bitselect,
    Opcode::Splat,
    Opcode::ScalarToVector,
    Opcode::Vconst,
    Opcode::Bitcast,
    Opcode::Store,
    Opcode::AtomicStore,
    Opcode::Return,
];

pub fn op_code(op: Opcode) -> u64 {
    OPS.iter()
        .position(|o| *o == op)
        .map_or(0, |i| i as u64 + 1)
}

/// The opcode properties the verifiers read: bit 0 `is_call`, 1 `can_load`,
/// 2 `can_store`, 3 `can_trap` (mirrored by `IS_CALL`..`CAN_TRAP` of input.ves).
pub fn op_flags(op: Opcode) -> u64 {
    const LOAD_BIT: u32 = 1;
    const STORE_BIT: u32 = 2;
    const TRAP_BIT: u32 = 3;
    u64::from(op.is_call())
        | u64::from(op.can_load()) << LOAD_BIT
        | u64::from(op.can_store()) << STORE_BIT
        | u64::from(op.can_trap()) << TRAP_BIT
}

#[repr(u64)]
enum Format {
    Other,
    Load,
    LoadNoOffset,
    Store,
    StoreNoOffset,
    StackLoad,
    StackStore,
    DynamicStackLoad,
    DynamicStackStore,
    Call,
    CallIndirect,
    TryCall,
    TryCallIndirect,
    BinaryImm8,
    Binary,
    UnaryIeee32,
    UnaryIeee64,
    Unary,
    UnaryConst,
    FloatCompare,
}

/// Instruction formats the verifiers match on (mirrored by `FMT_*`).
pub fn format_code(d: &D) -> u64 {
    match d {
        D::Load { .. } => Format::Load as u64,
        D::LoadNoOffset { .. } => Format::LoadNoOffset as u64,
        D::Store { .. } => Format::Store as u64,
        D::StoreNoOffset { .. } => Format::StoreNoOffset as u64,
        D::StackLoad { .. } => Format::StackLoad as u64,
        D::StackStore { .. } => Format::StackStore as u64,
        D::DynamicStackLoad { .. } => Format::DynamicStackLoad as u64,
        D::DynamicStackStore { .. } => Format::DynamicStackStore as u64,
        D::Call { .. } => Format::Call as u64,
        D::CallIndirect { .. } => Format::CallIndirect as u64,
        D::TryCall { .. } => Format::TryCall as u64,
        D::TryCallIndirect { .. } => Format::TryCallIndirect as u64,
        D::BinaryImm8 { .. } => Format::BinaryImm8 as u64,
        D::Binary { .. } => Format::Binary as u64,
        D::UnaryIeee32 { .. } => Format::UnaryIeee32 as u64,
        D::UnaryIeee64 { .. } => Format::UnaryIeee64 as u64,
        D::Unary { .. } => Format::Unary as u64,
        D::UnaryConst { .. } => Format::UnaryConst as u64,
        D::FloatCompare { .. } => Format::FloatCompare as u64,
        _ => Format::Other as u64,
    }
}

const LANE_COUNT_SHIFT: u32 = 16;
const FLOAT_SHIFT: u32 = 40;

fn type_word(t: ir::Type) -> u64 {
    let lane = t.lane_type();
    u64::from(lane.bits())
        | (u64::from(t.lane_count()) << LANE_COUNT_SHIFT)
        | (u64::from(lane.is_float()) << FLOAT_SHIFT)
}

fn sig_has_float(sig: &ir::Signature) -> bool {
    sig.params
        .iter()
        .chain(&sig.returns)
        .any(|p| p.value_type.lane_type().is_float())
}

#[repr(u64)]
enum NameKind {
    User,
    TestCase,
    LibCall,
    KnownSymbol,
}

fn ext_name(e: &mut impl ClifWriter, func: &Function, name: &ExternalName) {
    let display = name.display(Some(&func.params)).to_string();
    match name {
        ExternalName::User(r) => {
            let u = &func.params.user_named_funcs()[*r];
            e.words().extend([
                NameKind::User as u64,
                u64::from(u.namespace),
                u64::from(u.index),
            ]);
            e.str(&display);
            e.str("");
        }
        ExternalName::TestCase(t) => {
            e.words().extend([NameKind::TestCase as u64, 0, 0]);
            e.str(&display);
            e.str(&t.to_string());
        }
        ExternalName::LibCall(l) => {
            e.words().extend([NameKind::LibCall as u64, 0, 0]);
            e.str(&display);
            e.str(&l.to_string());
        }
        ExternalName::KnownSymbol(k) => {
            e.words().extend([NameKind::KnownSymbol as u64, 0, 0]);
            e.str(&display);
            e.str(&format!("{k}"));
            e.str(&format!("{k:?}"));
            return;
        }
    }
    e.str("");
}

#[repr(u64)]
enum Comparison {
    Other,
    Unordered,
    NotEqual,
    Ordered,
    Equal,
}

#[repr(u64)]
enum CallKind {
    None,
    Direct,
    Indirect,
}

#[repr(u64)]
enum ArgKind {
    Value,
    Return,
    Exception,
}

/// One function's CLIF tables (clif.ves documents the layout).
pub fn clif(e: &mut impl ClifWriter, func: &Function) {
    let dfg = &func.dfg;
    e.str(&func.name.to_string());
    let nv = dfg.num_values();
    e.put(nv as u64);
    for i in 0..nv {
        let v = Value::new(i);
        let def = match dfg.value_def(v) {
            ValueDef::Result(inst, _) => inst.as_u32() as u64 + 1,
            _ => 0,
        };
        e.words().extend([
            dfg.resolve_aliases(v).as_u32() as u64,
            type_word(dfg.value_type(v)),
            def,
        ]);
    }
    let slots: Vec<u64> = func
        .sized_stack_slots
        .iter()
        .map(|(_, s)| u64::from(s.size))
        .collect();
    e.list(&slots);
    let blocks: Vec<ir::Block> = func.layout.blocks().collect();
    let pos: HashMap<ir::Block, u64> = blocks
        .iter()
        .enumerate()
        .map(|(i, b)| (*b, i as u64))
        .collect();
    e.put(blocks.len() as u64);
    for b in &blocks {
        let params: Vec<u64> = dfg
            .block_params(*b)
            .iter()
            .map(|v| v.as_u32() as u64)
            .collect();
        e.list(&params);
        let insts: Vec<ir::Inst> = func.layout.block_insts(*b).collect();
        e.put(insts.len() as u64);
        for inst in insts {
            let d = &dfg.insts[inst];
            let op = d.opcode();
            let flags = op_flags(op);
            e.words()
                .extend([inst.as_u32() as u64, op_code(op), flags, format_code(d)]);
            e.str(&op.to_string());
            let args: Vec<u64> = dfg
                .inst_args(inst)
                .iter()
                .map(|v| v.as_u32() as u64)
                .collect();
            e.list(&args);
            let results: Vec<u64> = dfg
                .inst_results(inst)
                .iter()
                .map(|v| v.as_u32() as u64)
                .collect();
            e.list(&results);
            // Extras: stack slot, immediate, float condition, constant bytes.
            let slot = match d {
                D::StackLoad { stack_slot, .. } | D::StackStore { stack_slot, .. } => {
                    stack_slot.as_u32() as u64
                }
                _ => 0,
            };
            let imm = match d {
                D::BinaryImm8 { imm, .. } => u64::from(*imm),
                D::UnaryIeee32 { imm, .. } => u64::from(imm.bits()),
                D::UnaryIeee64 { imm, .. } => imm.bits(),
                _ => 0,
            };
            let cond = match d {
                D::FloatCompare { cond, .. } => {
                    use crate::cranelift_codegen::ir::condcodes::FloatCC;
                    match cond {
                        FloatCC::Unordered => Comparison::Unordered as u64,
                        FloatCC::NotEqual => Comparison::NotEqual as u64,
                        FloatCC::Ordered => Comparison::Ordered as u64,
                        FloatCC::Equal => Comparison::Equal as u64,
                        _ => Comparison::Other as u64,
                    }
                }
                _ => 0,
            };
            e.words().extend([slot, imm, cond]);
            match d {
                D::UnaryConst {
                    constant_handle, ..
                } => {
                    let bytes = dfg.constants.get(*constant_handle).as_slice();
                    let words: Vec<u64> = bytes
                        .chunks(WORD_BYTES)
                        .map(|c| {
                            let mut b = [0u8; WORD_BYTES];
                            b[..c.len()].copy_from_slice(c);
                            u64::from_le_bytes(b)
                        })
                        .collect();
                    e.put(bytes.len() as u64);
                    e.list(&words);
                }
                _ => {
                    e.put(0);
                    e.put(0);
                }
            }
            match d.analyze_call(&dfg.value_lists, &dfg.exception_tables) {
                CallInfo::Direct(fr, cargs) | CallInfo::DirectWithSig(fr, _, cargs) => {
                    e.put(CallKind::Direct as u64);
                    let c: Vec<u64> = cargs.iter().map(|v| v.as_u32() as u64).collect();
                    e.list(&c);
                    let ext = &dfg.ext_funcs[fr];
                    e.put(u64::from(sig_has_float(&dfg.signatures[ext.signature])));
                    ext_name(e, func, &ext.name);
                }
                CallInfo::Indirect(sig, cargs) => {
                    e.put(CallKind::Indirect as u64);
                    let c: Vec<u64> = cargs.iter().map(|v| v.as_u32() as u64).collect();
                    e.list(&c);
                    e.put(u64::from(sig_has_float(&dfg.signatures[sig])));
                }
                CallInfo::NotACall => e.put(CallKind::None as u64),
            }
            // Silicon reads the callee of Call/TryCall straight from the data.
            match d {
                D::Call { func_ref, .. } | D::TryCall { func_ref, .. } => {
                    e.put(1);
                    ext_name(e, func, &dfg.ext_funcs[*func_ref].name);
                }
                _ => e.put(0),
            }
            let dests = d.branch_destination(&dfg.jump_tables, &dfg.exception_tables);
            e.put(dests.len() as u64);
            for call in dests {
                e.put(pos[&call.block(&dfg.value_lists)]);
                let args: Vec<BlockArg> = call.args(&dfg.value_lists).collect();
                e.put(args.len() as u64);
                for a in args {
                    match a {
                        BlockArg::Value(v) => {
                            e.words().extend([ArgKind::Value as u64, v.as_u32() as u64])
                        }
                        BlockArg::TryCallRet(_) => e.words().extend([ArgKind::Return as u64, 0]),
                        BlockArg::TryCallExn(_) => e.words().extend([ArgKind::Exception as u64, 0]),
                    }
                }
            }
            let loc = func.srcloc(inst);
            if loc.is_default() {
                e.words().extend([0, 0]);
            } else {
                e.words().extend([1, u64::from(loc.bits())]);
            }
        }
    }
    e.put(dfg.num_insts() as u64);
}
