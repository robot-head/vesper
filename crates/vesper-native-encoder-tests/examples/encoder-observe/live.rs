//! Invoke fixed System V x86-64 tapes and report the machine stack and
//! recovered DWARF values at every probe call.
use super::Result;
use vesper_native_encoder_tests::binding;

use gimli::{
    BaseAddresses, CfaRule, EhFrame, EndianSlice, LittleEndian, Register, RegisterRule,
    UnwindContext, UnwindSection,
};
use std::cell::RefCell;
use vesper_native_link::{Declaration, Executable, Function, Kind, Linkage, Relocation, Target};

const WORD_BYTES: usize = size_of::<u64>();
const RELOCATION_WORDS: usize = 3;
const CALL_DISPLACEMENT_ADDEND: i64 = -(size_of::<u32>() as i64);
const CODE_ALIGNMENT: usize = 16;
const PROBE_RESULT: u64 = 7;
const PROBE_SYMBOL: usize = 0;
const FUNCTION_SYMBOL: usize = 1;
const NAMESPACE_FUNCTIONS: usize = 0;

// Block-program records: (op, left, right, extra), after the two header words
// (argument count, result value).
const OP_ADD: u64 = 1;
const OP_CALL: u64 = 38;
const OP_ADD_IMMEDIATE: u64 = 52;
const OP_BRANCH_ZERO: u64 = 28;
const OP_EARLY_RETURN: u64 = 29;
const OP_STACK_SLOT: u64 = 30;
const OP_STACK_LOAD: u64 = 32;
const OP_STACK_STORE: u64 = 36;
const STACK_ALIGNMENT: u64 = 16;
const PROBE_INTERVAL: u64 = 4096;
const WIDTH: u64 = 64;

// DWARF numbers of the registers the backend may save, with the value the
// caller gives each before the call (rbx is read from the machine, since the
// compiler reserves it).
const SAVED: [(u16, &str, Option<u64>); 5] = [
    (3, "rbx", None),
    (12, "r12", Some(0x1212_1212_1212_1212)),
    (13, "r13", Some(0x1313_1313_1313_1313)),
    (14, "r14", Some(0x1414_1414_1414_1414)),
    (15, "r15", Some(0x1515_1515_1515_1515)),
];

struct Probe {
    eh_frame: Vec<u8>,
    start: u64,
    len: u64,
    rbx: *const u64,
    resume: *const u64,
    caller_sp: *const u64,
    calls: Vec<Call>,
}

thread_local!(static PROBE: RefCell<Option<Probe>> = const { RefCell::new(None) });

// The function's call lands here with the return address on top of the
// stack: pass it and the caller's stack pointer to `probe`.
std::arch::global_asm!(
    ".globl vesper_unwind_probe_stub",
    "vesper_unwind_probe_stub:",
    "mov rdi, [rsp]",
    "lea rsi, [rsp + 8]",
    "jmp {probe}",
    probe = sym probe,
);

unsafe extern "C" {
    fn vesper_unwind_probe_stub();
}

extern "C" fn probe(return_address: u64, stack_pointer: u64) -> u64 {
    PROBE.with(|cell| {
        let mut cell = cell.borrow_mut();
        let state = cell.as_mut().unwrap();
        // A return address is one past the call instruction.
        let pc = return_address - 1;
        let Some(call) = inspect(state, pc, stack_pointer) else {
            return 0;
        };
        state.calls.push(call);
        PROBE_RESULT
    })
}

struct Call {
    cfa_register: u16,
    cfa_offset: i64,
    return_matches: bool,
    saved: Vec<(&'static str, bool)>,
}

fn inspect(state: &Probe, pc: u64, stack_pointer: u64) -> Option<Call> {
    if pc < state.start || pc >= state.start + state.len {
        return None;
    }
    let section = EhFrame::new(&state.eh_frame, LittleEndian);
    let bases = BaseAddresses::default().set_eh_frame(0);
    let mut context = UnwindContext::new();
    let row = section
        .unwind_info_for_address(
            &bases,
            &mut context,
            pc,
            EhFrame::<EndianSlice<LittleEndian>>::cie_from_offset,
        )
        .ok()?;
    let CfaRule::RegisterAndOffset { register, offset } = row.cfa() else {
        return None;
    };
    let cfa = stack_pointer.checked_add_signed(*offset)?;
    // SAFETY: the assembly fills these caller locals before the call and
    // holds them live until the encoder's function returns.
    let (top, resume, rbx) = unsafe { (*state.caller_sp, *state.resume, *state.rbx) };
    if cfa != top {
        return None;
    }
    let slot = |at: i64| -> Option<u64> {
        let address = cfa.checked_add_signed(at)?;
        if address < stack_pointer
            || address.checked_add(WORD_BYTES as u64)? > top
            || !address.is_multiple_of(WORD_BYTES as u64)
        {
            return None;
        }
        // SAFETY: read only aligned word slots between the live probe
        // stack pointer and the stack pointer saved by the caller.
        Some(unsafe { *(address as *const u64) })
    };
    let mut saved = Vec::new();
    for (dwarf, name, value) in SAVED {
        if let RegisterRule::Offset(at) = row.register(Register(dwarf)) {
            saved.push((name, slot(at)? == value.unwrap_or(rbx)));
        }
    }
    Some(Call {
        cfa_register: register.0,
        cfa_offset: *offset,
        return_matches: slot(-(WORD_BYTES as i64))? == resume,
        saved,
    })
}

fn word(bytes: &[u8], at: usize) -> u64 {
    u64::from_le_bytes(bytes[at..at + WORD_BYTES].try_into().unwrap())
}

fn run(tape: &[u64], argument: u64) -> Result<()> {
    let packet = binding::x86_64_system_v_function(tape);
    if packet.is_empty() {
        return Err("the encoder declined the tape".into());
    }
    let code_len = word(&packet, 0) as usize;
    let code = packet[WORD_BYTES..WORD_BYTES + code_len].to_vec();
    let program_at = WORD_BYTES + code_len;
    let program_len = word(&packet, program_at) as usize;
    let program = &packet[program_at + WORD_BYTES..program_at + WORD_BYTES + program_len];
    let relocations = &packet[program_at + WORD_BYTES + program_len..];
    let relocs = relocations
        .chunks(RELOCATION_WORDS * WORD_BYTES)
        .map(|record| Relocation {
            offset: word(record, 0) as usize,
            addend: CALL_DISPLACEMENT_ADDEND,
            kind: Kind::X86CallPLTRel4,
            target: Target::User([NAMESPACE_FUNCTIONS, PROBE_SYMBOL]),
        })
        .collect();
    let declarations = [
        Declaration {
            symbol: "vesper_unwind_probe".into(),
            linkage: Linkage::Import,
        },
        Declaration {
            symbol: "vesper_unwind_function".into(),
            linkage: Linkage::Export,
        },
    ];
    let functions = [Function {
        func_id: FUNCTION_SYMBOL,
        alignment: CODE_ALIGNMENT,
        code,
        relocs,
    }];
    let stub = vesper_unwind_probe_stub as *const () as usize;
    let executable = Executable::link_module(&declarations, &functions, &[], &[], |name| {
        (name == "vesper_unwind_probe").then_some(stub)
    })
    .unwrap();
    let entry = executable.function(FUNCTION_SYMBOL).unwrap() as u64;
    let eh_frame =
        binding::x86_64_eh_frame(&[entry, code_len as u64, 0, program_len as u64], program);
    if eh_frame.is_empty() {
        return Err("empty frame encoding".into());
    }

    let mut caller_sp = 0u64;
    let mut rbx = 0u64;
    let mut resume = 0u64;
    PROBE.with(|cell| {
        *cell.borrow_mut() = Some(Probe {
            eh_frame,
            start: entry,
            len: code_len as u64,
            rbx: &raw const rbx,
            resume: &raw const resume,
            caller_sp: &raw const caller_sp,
            calls: Vec::new(),
        });
    });
    let result: u64;
    // SAFETY: `entry` is the linked function with the C ABI taking one
    // integer argument. The assembly records the caller's rbx and the
    // address the call returns to, loads recognizable values into the
    // other callee-saved registers, and the clobber list covers the rest.
    unsafe {
        std::arch::asm!(
            "mov [rcx], rsp",
            "mov [r8], rbx",
            "lea r11, [rip + 2f]",
            "mov [r9], r11",
            "mov r12, {r12}",
            "mov r13, {r13}",
            "mov r14, {r14}",
            "mov r15, {r15}",
            "call r10",
            "2:",
            r12 = const 0x1212_1212_1212_1212u64,
            r13 = const 0x1313_1313_1313_1313u64,
            r14 = const 0x1414_1414_1414_1414u64,
            r15 = const 0x1515_1515_1515_1515u64,
            in("rcx") &raw mut caller_sp,
            in("r8") &raw mut rbx,
            in("r9") &raw mut resume,
            in("r10") entry,
            in("rdi") argument,
            lateout("rax") result,
            out("r12") _,
            out("r13") _,
            out("r14") _,
            out("r15") _,
            clobber_abi("C"),
        );
    }
    let state = PROBE.with(|cell| cell.borrow_mut().take().unwrap());
    drop(executable);
    println!("{result} {}", state.calls.len());
    for call in state.calls {
        print!(
            "{} {} {}",
            call.cfa_register, call.cfa_offset, call.return_matches
        );
        for (name, matches) in call.saved {
            print!(" {name}={matches}");
        }
        println!();
    }
    Ok(())
}

fn frame_tape(size: u64) -> Vec<u64> {
    let offset = size - WORD_BYTES as u64;
    let mut tape = vec![1, 5];
    tape.extend([OP_STACK_SLOT, size, STACK_ALIGNMENT, 0]);
    tape.extend([OP_STACK_STORE, 0, 0, offset]);
    tape.extend([OP_CALL, PROBE_SYMBOL as u64, 0, 0]);
    tape.extend([OP_STACK_LOAD, 0, offset, WIDTH]);
    tape.extend([OP_ADD, 3, 4, WIDTH]);
    tape
}

fn pressure() -> Vec<u64> {
    const VALUES: u64 = 10;
    // Ten values stay live across the call, so the allocator uses the
    // callee-saved registers and saves them in the prologue.
    let mut tape = vec![1, VALUES * 2 + 1];
    for addend in 1..=VALUES {
        tape.extend([OP_ADD_IMMEDIATE, 0, addend, WIDTH]);
    }
    let call = VALUES + 1;
    tape.extend([OP_CALL, 0, 0, 0]);
    tape.extend([OP_ADD, 1, 2, WIDTH]);
    for next in 3..=VALUES {
        tape.extend([OP_ADD, call + next - 2, next, WIDTH]);
    }
    tape.extend([OP_ADD, VALUES * 2, call, WIDTH]);

    tape
}

/// Select only the known safe, one-argument System V tapes. No instruction
/// stream from the input can be linked or executed.
pub fn sample(args: &[&str]) -> Result<()> {
    const MAX_TEST_PAGES: u64 = 16;
    match args {
        ["spill", x] => run(&[1, 2, OP_CALL, 0, 0, 0, OP_ADD, 0, 1, WIDTH], x.parse()?),
        ["saved", x] => run(&pressure(), x.parse()?),
        ["stack", x, pages] => {
            let pages = pages.parse::<u64>()?;
            if !(1..=MAX_TEST_PAGES).contains(&pages) {
                return Err("page count outside the test range".into());
            }
            run(&frame_tape(pages * PROBE_INTERVAL), x.parse()?)
        }
        ["branch", x] => {
            // if x != 0 { return probe() } ; return x + probe()
            let tape = [
                1,
                5,
                OP_BRANCH_ZERO,
                0,
                0,
                0,
                OP_CALL,
                0,
                0,
                0,
                OP_EARLY_RETURN,
                2,
                0,
                1,
                OP_CALL,
                0,
                0,
                0,
                OP_ADD,
                0,
                4,
                WIDTH,
            ];

            run(&tape, x.parse()?)
        }
        _ => Err("unknown live x86 probe".into()),
    }
}
