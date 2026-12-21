//! Platform checks for the Windows x64 fiber port (`stack_windows.rs`,
//! `switch_windows.rs`, `fault.rs`), the counterpart of `platform.rs`:
//!
//! * the guard page below a pinned stack faults when touched from the host,
//!   and a running fiber that recurses past its stack gets a real
//!   `STATUS_STACK_OVERFLOW` (which Windows raises only when the TEB stack
//!   limits describe the fiber stack), reported by the fiber fault handler;
//! * an access violation inside a fiber is reported with the fiber's identity
//!   and terminates the process with the exception code; a host-side fault is
//!   not attributed to any fiber;
//! * the TEB stack fields are owned by each context;
//! * every Microsoft x64 callee-saved register (rbx, rbp, rdi, rsi, r12–r15
//!   and all 128 bits of xmm6–xmm15) survives interleaved switches, checked in
//!   assembly on both sides of the switch, with a negative control;
//! * floating-point control and status flags are owned by each context.
#![cfg(all(vesper_direct_fibers, windows))]
mod support;
use std::any::Any;
use std::fmt::Write as _;
use std::process::Command;
use std::rc::Rc;
use vesper_fiber_abi::abi::{EFFECT_ASYNC, OP_YIELD};
use vesper_fiber_abi::abi::{FiberContext, ParkRequest, ResumeSignal, exit};
use vesper_fiber_abi::evidence::{EvidenceRegistry, EvidenceVector, Installation};
use vesper_fiber_abi::fiber::vesper_fiber_park;
mod platform_data;
use vesper_fiber_abi::stack::{DEFAULT_STACK_SIZE, FiberStack, OVERFLOW_RESERVE, TebLimits};
use vesper_fiber_abi::switch::{current_fiber_context, current_teb_limits};
use vesper_fiber_abi::{Fiber, FiberConfig, Outcome, Parked, Resumption, fault};

const STATUS_ACCESS_VIOLATION: u32 = 0xC000_0005;
const STATUS_STACK_OVERFLOW: u32 = 0xC000_00FD;
const STATUS_CPP_EXCEPTION: u32 = 0xE06D_7363;
const STATUS_BREAKPOINT: u32 = 0x8000_0003;
const TEST_STACK: usize = 64 * 1024;

fn evidence() -> Rc<EvidenceVector> {
    let mut registry = EvidenceRegistry::new();
    Rc::new(EvidenceVector::install(&mut registry, &[Installation::parking(EFFECT_ASYNC)]).unwrap())
}

fn spawn(entry: vesper_fiber_abi::fiber::EntryFn, arg: u64, ev: &Rc<EvidenceVector>) -> Fiber {
    let code: Rc<dyn Any> = Rc::new(());
    // SAFETY: every entry in this file is static Rust code following the
    // entry contract.
    unsafe {
        Fiber::new(
            entry,
            arg,
            ev.clone(),
            code,
            FiberConfig {
                data_bytes: 128,
                ..Default::default()
            },
        )
    }
    .unwrap()
}

fn parked(o: Outcome) -> Parked {
    match o {
        Outcome::Parked(k) => k,
        Outcome::Exited(e) => panic!("expected a park, fiber exited: {e:?}"),
    }
}

fn resume(k: Parked) -> Outcome {
    let evidence = k.request().evidence;
    k.resume(Resumption::value(evidence, 0)).unwrap()
}

/// Fill `ctx.park` with a yield on evidence slot 0.
///
/// # Safety
/// `ctx` is the running context and slot 0 of its evidence exists.
unsafe fn request_yield(ctx: *mut FiberContext) {
    unsafe {
        let identity = (*(*(*ctx).evidence).slots).identity;
        (*ctx).park = ParkRequest {
            evidence: identity,
            op: OP_YIELD,
            ..Default::default()
        };
    }
}

// ---- guard pages and structured exceptions -------------------------------

const PROBE_ENV: &str = "VESPER_FIBER_GUARD_PROBE";
/// Exit status of the touch-guard probe if the write unexpectedly succeeded.
const WROTE_GUARD: i32 = 3;

/// Wine (used for local cross-checks) hands an unhandled exception to its
/// debugger, which resumes the faulting thread.
fn under_wine() -> bool {
    use windows_sys::Win32::System::LibraryLoader::{GetModuleHandleA, GetProcAddress};
    // SAFETY: both strings are NUL-terminated; ntdll is always loaded.
    unsafe {
        let ntdll = GetModuleHandleA(c"ntdll.dll".as_ptr().cast());
        !ntdll.is_null() && GetProcAddress(ntdll, c"wine_get_version".as_ptr().cast()).is_some()
    }
}

#[inline(never)]
fn recurse(depth: u64) -> u64 {
    let mut frame = [0u8; 512];
    frame[0] = depth as u8;
    let frame = std::hint::black_box(frame);
    if std::hint::black_box(depth) == u64::MAX {
        return 0;
    }
    recurse(depth + 1).wrapping_add(u64::from(frame[0]))
}

unsafe extern "C" fn overflow_entry(_ctx: *mut FiberContext, _arg: u64) -> u64 {
    recurse(0)
}

unsafe extern "C" fn access_violation_entry(ctx: *mut FiberContext, _arg: u64) -> u64 {
    // Park once first, so the fault happens on a resumed (not just started)
    // context.
    // SAFETY: running context with evidence slot 0.
    unsafe {
        request_yield(ctx);
        if vesper_fiber_park(ctx).is_null() {
            return exit::ABI_VIOLATION;
        }
        std::ptr::write_volatile(std::hint::black_box(0x10usize) as *mut u8, 1);
    }
    exit::COMPLETE
}

/// Child side of the probes: never returns normally for the fault modes.
fn run_probe(mode: &str) {
    let stack = FiberStack::new(TEST_STACK).unwrap();
    match mode {
        "in-bounds" => {
            // SAFETY: the lowest usable byte of our own stack allocation.
            unsafe { std::ptr::write_volatile(stack.base() as *mut u8, 1) };
            std::process::exit(0);
        }
        "touch-guard" => {
            // SAFETY: deliberately touches the PAGE_GUARD page from the host
            // thread; the process is expected to die here.
            unsafe { std::ptr::write_volatile((stack.base() - 1) as *mut u8, 1) };
            std::process::exit(WROTE_GUARD);
        }
        "fiber-overflow" => {
            let fiber = spawn(overflow_entry, 0, &evidence());
            let _ = fiber.start();
            std::process::exit(0);
        }
        "fiber-access-violation" => {
            let k = parked(spawn(access_violation_entry, 0, &evidence()).start());
            eprintln!("probe: fiber {} parked once", k.fiber_id());
            let _ = resume(k);
            std::process::exit(0);
        }
        other => panic!("unknown probe {other}"),
    }
}

struct Probe {
    code: Option<u32>,
    stderr: String,
}

/// Re-run this test binary in probe mode.
fn probe(mode: &str) -> Probe {
    let exe = std::env::current_exe().unwrap();
    let output = Command::new(exe)
        .args([
            "--exact",
            "guard_probe_child",
            "--test-threads=1",
            "--nocapture",
        ])
        .env(PROBE_ENV, mode)
        .output()
        .unwrap();
    Probe {
        code: output.status.code().map(|c| c as u32),
        stderr: String::from_utf8_lossy(&output.stderr).into_owned(),
    }
}

/// Re-executed by the probe tests; does nothing in a normal run.
#[test]
fn guard_probe_child() {
    if let Ok(mode) = std::env::var(PROBE_ENV) {
        run_probe(&mode);
    }
}

#[test]
fn stack_layout_and_guard() {
    let stack = FiberStack::new(TEST_STACK).unwrap();
    let page = FiberStack::page_size();
    let mut log = format!(
        "{page}\n{OVERFLOW_RESERVE}\n{}\n{}\n{}\n{}\n",
        stack.guard_len(),
        stack.base(),
        stack.top(),
        stack.allocation_base()
    );
    drop(stack);
    writeln!(
        log,
        "{}",
        probe("in-bounds").code.expect("probe terminated")
    )
    .unwrap();
    support::verdict("stack_layout_and_guard", &log);
}

#[test]
fn host_touch_of_the_guard_page_faults_and_is_not_attributed_to_a_fiber() {
    let p = probe("touch-guard");
    let wine = under_wine();
    if wine {
        eprintln!(
            "under Wine: guard-page exit status not checked ({:?})",
            p.code
        );
    }
    support::verdict(
        "host_touch_of_the_guard_page_faults_and_is_not_attributed_to_a_fiber",
        &format!(
            "{wine}\n{}\n{}",
            p.code.map_or(String::new(), |code| code.to_string()),
            p.stderr
        ),
    );
}

#[test]
fn fiber_overflow_is_a_stack_overflow_reported_for_that_fiber() {
    let p = probe("fiber-overflow");
    support::verdict(
        "fiber_overflow_is_a_stack_overflow_reported_for_that_fiber",
        &format!("{}\n{}", p.code.expect("fiber probe terminated"), p.stderr),
    );
}

#[test]
fn access_violation_in_a_resumed_fiber_is_reported_with_its_identity() {
    let p = probe("fiber-access-violation");
    support::verdict(
        "access_violation_in_a_resumed_fiber_is_reported_with_its_identity",
        &format!("{}\n{}", p.code.expect("fiber probe terminated"), p.stderr),
    );
}

#[test]
fn fault_classification() {
    let mut log = String::new();
    for code in [
        STATUS_ACCESS_VIOLATION,
        STATUS_STACK_OVERFLOW,
        STATUS_CPP_EXCEPTION,
        STATUS_BREAKPOINT,
    ] {
        writeln!(log, "{}", fault::is_fault(code as i32)).unwrap();
    }
    writeln!(log, "{:?}", fault::last_fault()).unwrap();
    support::verdict("fault_classification", &log);
}

// ---- TEB ownership ---------------------------------------------------------

const TEB_ROUNDS: usize = 2;
const TEB_WORDS: usize = 5;

unsafe extern "C" fn teb_entry(ctx: *mut FiberContext, _arg: u64) -> u64 {
    // SAFETY: running context, 128-byte data frame, evidence slot 0.
    unsafe {
        for round in 0..TEB_ROUNDS {
            let limits = current_teb_limits();
            let base = (*ctx).data_base as *mut u64;
            let out = base.add(TEB_WORDS * round);
            *out = limits.stack_base;
            *out.add(1) = limits.stack_limit;
            *out.add(2) = limits.deallocation_stack;
            *out.add(3) = u64::from(limits.guaranteed_bytes);
            *out.add(4) = match current_fiber_context() {
                Some(seen) if seen == ctx => 1,
                Some(_) => 2,
                None => 0,
            };
            request_yield(ctx);
            if vesper_fiber_park(ctx).is_null() {
                return exit::ABI_VIOLATION;
            }
        }
    }
    exit::COMPLETE
}

/// The host thread's TEB stack fields after a switch back from a fiber.
/// `StackBase`, `DeallocationStack` and the guarantee are exact. `StackLimit`
/// is only required not to rise: the kernel lowers it by a page whenever the
/// host stack grows into its guard page, which an unrelated call (a spawn's
/// allocation, the test harness) can do between two reads.
fn limits(log: &mut String, sample: TebLimits) {
    writeln!(
        log,
        "{}\n{}\n{}\n{}",
        sample.stack_base, sample.stack_limit, sample.deallocation_stack, sample.guaranteed_bytes
    )
    .unwrap();
}

#[test]
fn teb_stack_limits_are_owned_by_each_context() {
    let ev = evidence();
    let host = current_teb_limits();
    let on_host = current_fiber_context().is_none();
    let a = spawn(teb_entry, 0, &ev);
    let b = spawn(teb_entry, 0, &ev);
    let mut ka = parked(a.start());
    let mut hosts = vec![current_teb_limits()];
    let mut kb = parked(b.start());
    hosts.push(current_teb_limits());
    let mut frames = Vec::new();
    let mut exits = Vec::new();
    for round in 0..TEB_ROUNDS {
        for k in [&mut ka, &mut kb] {
            let data = k.data();
            let start = round * TEB_WORDS * size_of::<u64>();
            let (words, _) = data[start..].as_chunks::<{ size_of::<u64>() }>();
            for &word in &words[..TEB_WORDS] {
                frames.push(u64::from_le_bytes(word));
            }
        }
        let next_a = resume(ka);
        hosts.push(current_teb_limits());
        let next_b = resume(kb);
        hosts.push(current_teb_limits());
        match (next_a, next_b) {
            (Outcome::Parked(x), Outcome::Parked(y)) => {
                ka = x;
                kb = y;
            }
            (Outcome::Exited(x), Outcome::Exited(y)) => {
                exits.extend([x.status, y.status]);
                break;
            }
            _ => panic!("fibers diverged"),
        }
    }
    let mut log = format!("{on_host}\n{OVERFLOW_RESERVE}\n{DEFAULT_STACK_SIZE}\n");
    limits(&mut log, host);
    for sample in hosts {
        limits(&mut log, sample);
    }
    for word in frames.into_iter().chain(exits) {
        writeln!(log, "{word}").unwrap();
    }
    writeln!(log, "{:?}", fault::last_fault()).unwrap();
    support::verdict("teb_stack_limits_are_owned_by_each_context", &log);
}

// ---- callee-saved register isolation ---------------------------------------
//
// `probe_park(ctx, seed, mismatches)` loads a seed-derived pattern into every
// Microsoft x64 callee-saved register (rbx, rbp, rdi, rsi, r12-r15 and both
// halves of xmm6-xmm15), parks through `vesper_fiber_park`, and on return
// counts the register halves that no longer hold their pattern (28 checks).
// `probe_call(arg, f, seed, mismatches)` does the same around an ordinary
// call `f(arg)` on the host side. Each helper saves and restores what it uses
// and provides the callee's shadow space, so it is a well-behaved function.

type Callback = extern "C" fn(u64) -> u64;

#[unsafe(naked)]
unsafe extern "C" fn probe_park(
    _ctx: *mut FiberContext,
    _seed: u64,
    _mismatches: *mut u64,
) -> *const ResumeSignal {
    std::arch::naked_asm!(
        "push rbp",
        "push rbx",
        "push rdi",
        "push rsi",
        "push r12",
        "push r13",
        "push r14",
        "push r15",
        "sub rsp, 216",
        "movaps [rsp + 48], xmm6",
        "movaps [rsp + 64], xmm7",
        "movaps [rsp + 80], xmm8",
        "movaps [rsp + 96], xmm9",
        "movaps [rsp + 112], xmm10",
        "movaps [rsp + 128], xmm11",
        "movaps [rsp + 144], xmm12",
        "movaps [rsp + 160], xmm13",
        "movaps [rsp + 176], xmm14",
        "movaps [rsp + 192], xmm15",
        "mov [rsp + 32], rdx",
        "mov [rsp + 40], r8",
        "mov r10, rdx",
        "call {load}",
        "call {park}",
        "mov r10, [rsp + 32]",
        "call {check}",
        "mov r8, [rsp + 40]",
        "mov [r8], r11",
        "movaps xmm6, [rsp + 48]",
        "movaps xmm7, [rsp + 64]",
        "movaps xmm8, [rsp + 80]",
        "movaps xmm9, [rsp + 96]",
        "movaps xmm10, [rsp + 112]",
        "movaps xmm11, [rsp + 128]",
        "movaps xmm12, [rsp + 144]",
        "movaps xmm13, [rsp + 160]",
        "movaps xmm14, [rsp + 176]",
        "movaps xmm15, [rsp + 192]",
        "add rsp, 216",
        "pop r15",
        "pop r14",
        "pop r13",
        "pop r12",
        "pop rsi",
        "pop rdi",
        "pop rbx",
        "pop rbp",
        "ret",
        load = sym load_pattern,
        park = sym vesper_fiber_park,
        check = sym check_pattern,
    )
}

#[unsafe(naked)]
unsafe extern "C" fn probe_call(_arg: u64, _f: Callback, _seed: u64, _mismatches: *mut u64) -> u64 {
    std::arch::naked_asm!(
        "push rbp",
        "push rbx",
        "push rdi",
        "push rsi",
        "push r12",
        "push r13",
        "push r14",
        "push r15",
        "sub rsp, 216",
        "movaps [rsp + 48], xmm6",
        "movaps [rsp + 64], xmm7",
        "movaps [rsp + 80], xmm8",
        "movaps [rsp + 96], xmm9",
        "movaps [rsp + 112], xmm10",
        "movaps [rsp + 128], xmm11",
        "movaps [rsp + 144], xmm12",
        "movaps [rsp + 160], xmm13",
        "movaps [rsp + 176], xmm14",
        "movaps [rsp + 192], xmm15",
        "mov [rsp + 32], r8",
        "mov [rsp + 40], r9",
        "mov [rsp + 208], rdx",
        "mov r10, r8",
        "call {load}",
        "mov rax, [rsp + 208]",
        "call rax",
        "mov r10, [rsp + 32]",
        "call {check}",
        "mov r8, [rsp + 40]",
        "mov [r8], r11",
        "movaps xmm6, [rsp + 48]",
        "movaps xmm7, [rsp + 64]",
        "movaps xmm8, [rsp + 80]",
        "movaps xmm9, [rsp + 96]",
        "movaps xmm10, [rsp + 112]",
        "movaps xmm11, [rsp + 128]",
        "movaps xmm12, [rsp + 144]",
        "movaps xmm13, [rsp + 160]",
        "movaps xmm14, [rsp + 176]",
        "movaps xmm15, [rsp + 192]",
        "add rsp, 216",
        "pop r15",
        "pop r14",
        "pop r13",
        "pop r12",
        "pop rsi",
        "pop rdi",
        "pop rbx",
        "pop rbp",
        "ret",
        load = sym load_pattern,
        check = sym check_pattern,
    )
}

/// Internal helper: r10 = seed; sets the callee-saved registers to the
/// pattern. Clobbers r9, r11 and xmm0; preserves rax, rcx, rdx and r8.
#[unsafe(naked)]
unsafe extern "C" fn load_pattern() {
    std::arch::naked_asm!(
        "lea rbx, [r10 + 1]",
        "lea rbp, [r10 + 2]",
        "lea rdi, [r10 + 3]",
        "lea rsi, [r10 + 4]",
        "lea r12, [r10 + 5]",
        "lea r13, [r10 + 6]",
        "lea r14, [r10 + 7]",
        "lea r15, [r10 + 8]",
        "lea r9, [r10 + 9]",
        "mov r11, r9",
        "not r11",
        "movq xmm6, r9",
        "movq xmm0, r11",
        "punpcklqdq xmm6, xmm0",
        "lea r9, [r10 + 10]",
        "mov r11, r9",
        "not r11",
        "movq xmm7, r9",
        "movq xmm0, r11",
        "punpcklqdq xmm7, xmm0",
        "lea r9, [r10 + 11]",
        "mov r11, r9",
        "not r11",
        "movq xmm8, r9",
        "movq xmm0, r11",
        "punpcklqdq xmm8, xmm0",
        "lea r9, [r10 + 12]",
        "mov r11, r9",
        "not r11",
        "movq xmm9, r9",
        "movq xmm0, r11",
        "punpcklqdq xmm9, xmm0",
        "lea r9, [r10 + 13]",
        "mov r11, r9",
        "not r11",
        "movq xmm10, r9",
        "movq xmm0, r11",
        "punpcklqdq xmm10, xmm0",
        "lea r9, [r10 + 14]",
        "mov r11, r9",
        "not r11",
        "movq xmm11, r9",
        "movq xmm0, r11",
        "punpcklqdq xmm11, xmm0",
        "lea r9, [r10 + 15]",
        "mov r11, r9",
        "not r11",
        "movq xmm12, r9",
        "movq xmm0, r11",
        "punpcklqdq xmm12, xmm0",
        "lea r9, [r10 + 16]",
        "mov r11, r9",
        "not r11",
        "movq xmm13, r9",
        "movq xmm0, r11",
        "punpcklqdq xmm13, xmm0",
        "lea r9, [r10 + 17]",
        "mov r11, r9",
        "not r11",
        "movq xmm14, r9",
        "movq xmm0, r11",
        "punpcklqdq xmm14, xmm0",
        "lea r9, [r10 + 18]",
        "mov r11, r9",
        "not r11",
        "movq xmm15, r9",
        "movq xmm0, r11",
        "punpcklqdq xmm15, xmm0",
        "ret",
    )
}

/// Internal helper: r10 = seed; r11 = number of mismatching register halves.
/// Clobbers rdx, r8, r9 and xmm0; preserves rax.
#[unsafe(naked)]
unsafe extern "C" fn check_pattern() {
    std::arch::naked_asm!(
        "xor r11d, r11d",
        "lea r8, [r10 + 1]",
        "xor edx, edx",
        "cmp rbx, r8",
        "setne dl",
        "add r11, rdx",
        "lea r8, [r10 + 2]",
        "xor edx, edx",
        "cmp rbp, r8",
        "setne dl",
        "add r11, rdx",
        "lea r8, [r10 + 3]",
        "xor edx, edx",
        "cmp rdi, r8",
        "setne dl",
        "add r11, rdx",
        "lea r8, [r10 + 4]",
        "xor edx, edx",
        "cmp rsi, r8",
        "setne dl",
        "add r11, rdx",
        "lea r8, [r10 + 5]",
        "xor edx, edx",
        "cmp r12, r8",
        "setne dl",
        "add r11, rdx",
        "lea r8, [r10 + 6]",
        "xor edx, edx",
        "cmp r13, r8",
        "setne dl",
        "add r11, rdx",
        "lea r8, [r10 + 7]",
        "xor edx, edx",
        "cmp r14, r8",
        "setne dl",
        "add r11, rdx",
        "lea r8, [r10 + 8]",
        "xor edx, edx",
        "cmp r15, r8",
        "setne dl",
        "add r11, rdx",
        "lea r8, [r10 + 9]",
        "movq r9, xmm6",
        "xor edx, edx",
        "cmp r9, r8",
        "setne dl",
        "add r11, rdx",
        "not r8",
        "pshufd xmm0, xmm6, 0x4E",
        "movq r9, xmm0",
        "xor edx, edx",
        "cmp r9, r8",
        "setne dl",
        "add r11, rdx",
        "lea r8, [r10 + 10]",
        "movq r9, xmm7",
        "xor edx, edx",
        "cmp r9, r8",
        "setne dl",
        "add r11, rdx",
        "not r8",
        "pshufd xmm0, xmm7, 0x4E",
        "movq r9, xmm0",
        "xor edx, edx",
        "cmp r9, r8",
        "setne dl",
        "add r11, rdx",
        "lea r8, [r10 + 11]",
        "movq r9, xmm8",
        "xor edx, edx",
        "cmp r9, r8",
        "setne dl",
        "add r11, rdx",
        "not r8",
        "pshufd xmm0, xmm8, 0x4E",
        "movq r9, xmm0",
        "xor edx, edx",
        "cmp r9, r8",
        "setne dl",
        "add r11, rdx",
        "lea r8, [r10 + 12]",
        "movq r9, xmm9",
        "xor edx, edx",
        "cmp r9, r8",
        "setne dl",
        "add r11, rdx",
        "not r8",
        "pshufd xmm0, xmm9, 0x4E",
        "movq r9, xmm0",
        "xor edx, edx",
        "cmp r9, r8",
        "setne dl",
        "add r11, rdx",
        "lea r8, [r10 + 13]",
        "movq r9, xmm10",
        "xor edx, edx",
        "cmp r9, r8",
        "setne dl",
        "add r11, rdx",
        "not r8",
        "pshufd xmm0, xmm10, 0x4E",
        "movq r9, xmm0",
        "xor edx, edx",
        "cmp r9, r8",
        "setne dl",
        "add r11, rdx",
        "lea r8, [r10 + 14]",
        "movq r9, xmm11",
        "xor edx, edx",
        "cmp r9, r8",
        "setne dl",
        "add r11, rdx",
        "not r8",
        "pshufd xmm0, xmm11, 0x4E",
        "movq r9, xmm0",
        "xor edx, edx",
        "cmp r9, r8",
        "setne dl",
        "add r11, rdx",
        "lea r8, [r10 + 15]",
        "movq r9, xmm12",
        "xor edx, edx",
        "cmp r9, r8",
        "setne dl",
        "add r11, rdx",
        "not r8",
        "pshufd xmm0, xmm12, 0x4E",
        "movq r9, xmm0",
        "xor edx, edx",
        "cmp r9, r8",
        "setne dl",
        "add r11, rdx",
        "lea r8, [r10 + 16]",
        "movq r9, xmm13",
        "xor edx, edx",
        "cmp r9, r8",
        "setne dl",
        "add r11, rdx",
        "not r8",
        "pshufd xmm0, xmm13, 0x4E",
        "movq r9, xmm0",
        "xor edx, edx",
        "cmp r9, r8",
        "setne dl",
        "add r11, rdx",
        "lea r8, [r10 + 17]",
        "movq r9, xmm14",
        "xor edx, edx",
        "cmp r9, r8",
        "setne dl",
        "add r11, rdx",
        "not r8",
        "pshufd xmm0, xmm14, 0x4E",
        "movq r9, xmm0",
        "xor edx, edx",
        "cmp r9, r8",
        "setne dl",
        "add r11, rdx",
        "lea r8, [r10 + 18]",
        "movq r9, xmm15",
        "xor edx, edx",
        "cmp r9, r8",
        "setne dl",
        "add r11, rdx",
        "not r8",
        "pshufd xmm0, xmm15, 0x4E",
        "movq r9, xmm0",
        "xor edx, edx",
        "cmp r9, r8",
        "setne dl",
        "add r11, rdx",
        "ret",
    )
}

const REGISTER_PARKS: u64 = 3;

unsafe extern "C" fn register_entry(ctx: *mut FiberContext, seed: u64) -> u64 {
    let mut total = 0u64;
    for i in 0..REGISTER_PARKS {
        let mut mismatches = 0u64;
        // SAFETY: running context with evidence slot 0.
        let signal = unsafe {
            request_yield(ctx);
            probe_park(ctx, seed + i * 0x1000, &mut mismatches)
        };
        if signal.is_null() {
            return exit::ABI_VIOLATION;
        }
        total += mismatches;
        // SAFETY: the resume signal names the current data frame.
        unsafe {
            let base = (*signal).data_base as *mut u64;
            *base = total;
            *base.add(1) = i + 1;
        }
    }
    exit::COMPLETE
}

struct ResumeSlot {
    parked: Option<Parked>,
    outcome: Option<Outcome>,
}

extern "C" fn resume_callback(slot: u64) -> u64 {
    // SAFETY: `slot` is the address of a live `ResumeSlot` on the test stack.
    let slot = unsafe { &mut *(slot as *mut ResumeSlot) };
    let k = slot.parked.take().unwrap();
    slot.outcome = Some(resume(k));
    0
}

#[test]
fn callee_saved_registers_survive_interleaved_switches() {
    let ev = evidence();
    let seeds = [0x1111_0000_0000u64, 0x2222_0000_0000u64];
    let mut fibers: Vec<Option<Parked>> = seeds
        .iter()
        .map(|&s| Some(parked(spawn(register_entry, s, &ev).start())))
        .collect();
    let mut host_mismatches = 0;
    let mut finished = vec![];
    let mut round = 0u64;
    while fibers.iter().any(Option::is_some) {
        for (i, k) in fibers.iter_mut().enumerate() {
            let Some(parked_k) = k.take() else { continue };
            let mut slot = ResumeSlot {
                parked: Some(parked_k),
                outcome: None,
            };
            let mut mismatches = u64::MAX;
            // SAFETY: the callback only resumes the owned continuation.
            unsafe {
                probe_call(
                    &raw mut slot as u64,
                    resume_callback,
                    0x7777_0000_0000 + round * 0x100 + i as u64,
                    &mut mismatches,
                )
            };
            host_mismatches += mismatches;
            match slot.outcome.take().unwrap() {
                Outcome::Parked(next) => *k = Some(next),
                Outcome::Exited(e) => finished.push(e),
            }
        }
        round += 1;
    }
    platform_data::registers(host_mismatches, &finished);
}

#[test]
fn register_probe_detects_clobbering() {
    // Negative controls: callbacks that clobber callee-saved state behind the
    // ABI's back must be reported, so a passing isolation test is not vacuous.
    #[unsafe(naked)]
    extern "C" fn clobber(_: u64) -> u64 {
        // r13, rdi (callee-saved only on Windows) and both halves of xmm9.
        std::arch::naked_asm!(
            "xor r13d, r13d",
            "xor edi, edi",
            "xorps xmm9, xmm9",
            "xor eax, eax",
            "ret"
        )
    }
    #[unsafe(naked)]
    extern "C" fn clobber_high(_: u64) -> u64 {
        // Only the upper 64 bits of xmm15.
        std::arch::naked_asm!("movlhps xmm15, xmm15", "xor eax, eax", "ret")
    }
    #[unsafe(naked)]
    extern "C" fn clobber_all(_: u64) -> u64 {
        // Every checked register: all 28 halves must be reported.
        std::arch::naked_asm!(
            "xor rbx, rbx",
            "xor rbp, rbp",
            "xor rdi, rdi",
            "xor rsi, rsi",
            "xor r12, r12",
            "xor r13, r13",
            "xor r14, r14",
            "xor r15, r15",
            "xorps xmm6, xmm6",
            "xorps xmm7, xmm7",
            "xorps xmm8, xmm8",
            "xorps xmm9, xmm9",
            "xorps xmm10, xmm10",
            "xorps xmm11, xmm11",
            "xorps xmm12, xmm12",
            "xorps xmm13, xmm13",
            "xorps xmm14, xmm14",
            "xorps xmm15, xmm15",
            "xor eax, eax",
            "ret",
        )
    }
    #[unsafe(naked)]
    extern "C" fn clean(_: u64) -> u64 {
        std::arch::naked_asm!("xor eax, eax", "ret")
    }
    let run = |f: Callback| {
        let mut mismatches = u64::MAX;
        // SAFETY: probe_call restores every callee-saved register itself, so
        // the clobber stays inside the probe.
        unsafe { probe_call(0, f, 0x4242_0000, &mut mismatches) };
        mismatches
    };
    let counts = format!(
        "{}\n{}\n{}\n{}\n",
        run(clean),
        run(clobber),
        run(clobber_high),
        run(clobber_all)
    );
    support::verdict("windows_register_probe_detects_clobbering", &counts);
}

// ---- floating-point control and status ------------------------------------

#[test]
fn fp_rounding_and_status_flags_are_owned_by_each_context() {
    platform_data::floating_point();
}

#[test]
fn a_new_fiber_starts_poison_free_and_running() {
    // The fault handler only marks a context poisoned on a fault; ordinary
    // switches never do.
    let ev = evidence();
    let k = parked(spawn(teb_entry, 0, &ev).start());
    let state = k.fiber().state();
    drop(k);
    support::verdict(
        "a_new_fiber_starts_poison_free_and_running",
        &format!("{state:?}\n"),
    );
}
