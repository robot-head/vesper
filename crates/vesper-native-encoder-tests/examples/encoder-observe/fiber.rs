//! Host-only adapter for live executable ownership, physical unwinding
//! and the park/resume ABI. All inputs come from the Vesper consumer.
use super::Result;
use gimli::{
    BaseAddresses, CfaRule, EhFrame, LittleEndian, Register, RegisterRule, UnwindContext,
    UnwindSection,
};
use vesper_fiber_abi::{
    FiberConfig, Resumption,
    image::FiberImage,
    stack::FiberStack,
    switch::SWITCH_FRAME_BYTES,
    unwind::{Stop, UnwindError, unwind},
};
use vesper_native_encoder_tests::binding;
use vesper_native_encoder_tests::fiber::*;

const PLACEMENT_ATTEMPTS: usize = 16;
const IMAGE_LIMIT: usize = 2;

fn secret_register(code: &[u8], slot: usize) -> Result<Register> {
    const LDR_X_UNSIGNED: u32 = 0xf940_0000;
    const SLOT_SHIFT: u32 = 10;
    const OPERANDS: u32 = (1 << SLOT_SHIFT) - 1;
    const DESTINATION: u32 = 0x1f;
    let load = LDR_X_UNSIGNED | ((slot as u32) << SLOT_SHIFT);
    let (instructions, tail) = code.as_chunks::<{ size_of::<u32>() }>();
    if !tail.is_empty() {
        return Err("unaligned call".into());
    }
    let instruction = instructions
        .iter()
        .rev()
        .copied()
        .map(u32::from_le_bytes)
        .find(|word| word & !OPERANDS == load)
        .ok_or("missing live load")?;
    Ok(Register((instruction & DESTINATION) as u16))
}

fn slot(rule: RegisterRule<usize>) -> Result<i64> {
    match rule {
        RegisterRule::Offset(n) => Ok(n),
        _ => Err(format!("non-stack register rule {rule:?}").into()),
    }
}

const RECORD: usize = WORD * RELOCATION_WORDS;
const BASE: u64 = 0x1000;
const RETURN_OFFSET: u64 = size_of::<u32>() as u64;
const ARM_LR: Register = Register(30);
const ARM_FP: Register = Register(29);
const X86_RA: Register = Register(16);
fn word(bytes: &[u8]) -> Result<u64> {
    Ok(u64::from_le_bytes(bytes[..WORD].try_into()?))
}

// A single record per direct call, including the register actually used
// by the last Arm load of the live value. No Arm or Win64 host is needed.
fn cross() -> Result<()> {
    for id in ENTRY..NAMES.len() {
        let words = tape(id);
        let win = windows_tape(id);
        let windows = binding::x86_64_windows_function(&win);
        let (win_code, rest) = split(&windows);
        let (info, calls) = split(rest);
        let (records, tail) = calls.as_chunks::<RECORD>();
        print!(
            "{id} win {} {} {} {}",
            info[0],
            info[1],
            win_code.len(),
            tail.len()
        );
        for call in records {
            print!(" {}:{}", word(&call[WORD..])?, word(call)?);
        }
        println!();
        let darwin = binding::aarch64_darwin_relocatable_block(&words);
        for (target, arm, packet) in [
            ("x86", false, binding::x86_64_system_v_function(&words)),
            ("arm", true, binding::aarch64_system_v_function(&words)),
            ("win", false, binding::x86_64_windows_dwarf_function(&win)),
            ("mac", true, binding::aarch64_darwin_function(&words)),
        ] {
            let (code, rest) = split(&packet);
            let (program, relocations) = split(rest);
            let descriptor = [BASE, code.len() as u64, 0, program.len() as u64];
            let bytes = if arm {
                binding::aarch64_eh_frame(&descriptor, program)
            } else {
                binding::x86_64_eh_frame(&descriptor, program)
            };
            let section = EhFrame::new(&bytes, LittleEndian);
            let mut context = UnwindContext::new();
            let (sites, tail) = relocations.as_chunks::<RECORD>();
            print!("{target} {} {}", program.len(), tail.len());
            match target {
                "win" => print!(" {}", (code, relocations) == (win_code, calls)),
                "mac" => print!(" {}", (code, relocations) == split(&darwin)),
                _ => (),
            }
            for site in sites {
                let offset = word(site)?;
                let row = section
                    .unwind_info_for_address(
                        &BaseAddresses::default(),
                        &mut context,
                        BASE + offset + RETURN_OFFSET,
                        EhFrame::cie_from_offset,
                    )
                    .map_err(|e| e.to_string())?;
                let CfaRule::RegisterAndOffset {
                    register,
                    offset: delta,
                } = row.cfa()
                else {
                    return Err("unsupported CFA".into());
                };
                print!(
                    " {}:{delta}:{}",
                    register.0,
                    slot(row.register(if arm { ARM_LR } else { X86_RA }))?
                );
                if arm && matches!(id, ENTRY | MID) {
                    let reg = secret_register(
                        &code[..offset as usize],
                        if id == ENTRY {
                            ENTRY_SECRET
                        } else {
                            MID_SECRET
                        },
                    )?;
                    print!(":{}:{}", reg.0, slot(row.register(reg))?);
                }
                if target == "mac" {
                    print!(":{}", slot(row.register(ARM_FP))?);
                }
            }
            println!();
        }
    }
    Ok(())
}

fn fixed(prototype: Prototype, input: u64, answer: u64) -> Result<()> {
    let code = prototype.code_liveness();
    let config = FiberConfig {
        data_bytes: DATA_BYTES,
        ..Default::default()
    };
    let small = FiberConfig {
        data_bytes: DATA_BYTES - 1,
        ..config
    };
    let occupied = FiberStack::new(config.stack_size)?;
    let collision = FiberConfig {
        fixed_stack_base: Some(occupied.reservation_base()),
        ..config
    };
    for placement in [small, collision] {
        match prototype.spawn_with(ENTRY, input, placement) {
            Err(e) => println!("placement {:?}", e.kind()),
            Ok(_) => println!("placement accepted"),
        }
    }
    let mut fixed = None;
    for _ in 0..PLACEMENT_ATTEMPTS {
        match prototype.spawn_with(ENTRY, input, config.at_free_fixed_base()?) {
            Ok(fiber) => {
                fixed = Some(fiber);
                break;
            }
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => (),
            Err(e) => return Err(e.into()),
        }
    }
    let parked = fixed
        .ok_or("no fixed stack slot")?
        .start()
        .parked()
        .ok_or("did not park")?;
    let image = FiberImage::decode(&parked.image().unwrap().encode()).unwrap();
    let mut stack = parked.stack_image();
    let registers = parked.register_frame();
    let live = unwind(&stack, &registers, &prototype.cfi, NAMES.len())?;
    let decoded = unwind(
        image.stack(),
        &image.register_frame().unwrap(),
        &prototype.cfi,
        NAMES.len(),
    )?;
    let limited = unwind(&stack, &registers, &prototype.cfi, IMAGE_LIMIT)?;
    println!(
        "roundtrip {} {} {:?}",
        live == decoded,
        limited.frames.len(),
        limited.stop
    );
    stack.bytes.truncate(SWITCH_FRAME_BYTES + WORD);
    stack.top = stack.saved_sp + stack.bytes.len() as u64;
    match unwind(&stack, &registers, &prototype.cfi, NAMES.len()) {
        Err(UnwindError::Unreadable { .. } | UnwindError::BadCfa { .. }) => {
            println!("outside stack")
        }
        other => println!("truncated {other:?}"),
    }
    drop(prototype);
    println!("parked {}", code.upgrade().is_some());
    let token = parked.request().evidence;
    let done = parked
        .resume(Resumption::value(token, answer))
        .unwrap()
        .exited()
        .ok_or("did not exit")?;
    println!(
        "exited {} {} {}",
        done.status,
        done.result,
        code.upgrade().is_some()
    );
    Ok(())
}

fn pulse(p: &Prototype, arg: u64, n: u64) -> Result<()> {
    let fiber = p.spawn(PULSE, arg);
    let first = fiber.evidence().identity(INNER).unwrap();
    let net = fiber.evidence().identity(NET).unwrap();
    let mut parked = fiber.start().parked().ok_or("no initial park")?;
    println!(
        "first {} {}",
        parked.request().evidence == first,
        parked.request().op
    );
    parked.relocate_data();
    let mut read = parked
        .resume(Resumption::value(first, 0))
        .unwrap()
        .parked()
        .ok_or("no read")?;
    let request = read.request();
    println!(
        "read {} {} {} {}",
        request.evidence == net,
        request.op,
        request.arg0,
        request.arg1
    );
    for (i, byte) in read.data_mut()[INBOX..][..CAPACITY].iter_mut().enumerate() {
        *byte = (i + 1) as u8;
    }
    read.relocate_data();
    let done = read
        .resume(Resumption::value(net, n))
        .unwrap()
        .exited()
        .ok_or("read still parked")?;
    println!(
        "exited {} {} {} {} {}",
        done.status,
        done.result,
        done.word(COUNTER),
        done.parks,
        done.data_relocations
    );
    Ok(())
}

fn deep(p: &Prototype, arg: u64, answer: u64, outer: u64, inner: u64) -> Result<()> {
    let mut fiber = p.spawn(ENTRY, arg);
    let identity = fiber.evidence().identity(INNER).unwrap();
    for (slot, value) in [(ENTRY_SECRET, outer), (MID_SECRET, inner)] {
        fiber.data_mut()[slot * WORD..][..WORD].copy_from_slice(&value.to_le_bytes());
    }
    let mut parked = fiber.start().parked().ok_or("did not park")?;
    let req = parked.request();
    println!(
        "request {} {} {} {}",
        req.evidence == identity,
        req.op,
        req.arg0,
        req.arg1
    );
    let stack = parked.stack_image();
    let trace = unwind(&stack, &parked.register_frame(), &p.cfi, NAMES.len())?;
    let frames = LEAF - ENTRY + 1;
    for (i, frame) in trace.frames.iter().enumerate() {
        let index = frames.checked_sub(i + 1).ok_or("extra frame")? * FRAME_WORDS * WORD;
        let saved = u64::from_le_bytes(parked.data()[index..][..WORD].try_into()?);
        println!(
            "{} {} {} {}",
            frame.function,
            frame.sp == saved,
            frame.sp < frame.cfa,
            frame.cfa <= stack.top
        );
    }
    println!(
        "linked {} no-cfi {}",
        trace
            .frames
            .windows(2)
            .all(|pair| pair[0].cfa == pair[1].sp),
        matches!(trace.stop, Stop::NoCfi { .. })
    );
    for (frame, secret) in trace.frames.iter().skip(1).zip([inner, outer]) {
        println!("live {}", frame.registers.iter().any(|&(_, v)| v == secret));
    }
    parked.relocate_data();
    parked.data_mut()[ENTRY_SECRET * WORD..].fill(0);
    let done = parked
        .resume(Resumption::value(req.evidence, answer))
        .unwrap()
        .exited()
        .ok_or("did not exit")?;
    println!("exited {} {}", done.status, done.result);
    Ok(())
}

fn nested(p: &Prototype, arg: u64, first_value: u64, second_value: u64) -> Result<()> {
    let fiber = p.spawn(NESTED, arg);
    let outer = fiber.evidence().identity(OUTER).unwrap();
    let inner = fiber.evidence().identity(INNER).unwrap();
    let mut first = fiber.start().parked().ok_or("did not park")?;
    let req = first.request();
    println!(
        "first {} {} {} {} {}",
        inner != outer,
        req.evidence == inner,
        req.op,
        req.arg0,
        req.arg1
    );
    first.relocate_data();
    let mut second = first
        .resume(Resumption::value(inner, first_value))
        .unwrap()
        .parked()
        .ok_or("no second park")?;
    println!("second {}", second.request().evidence == outer);
    second.relocate_data();
    let done = second
        .resume(Resumption::value(outer, second_value))
        .unwrap()
        .exited()
        .ok_or("did not exit")?;
    println!(
        "exited {} {} {} {} {} {}",
        done.status,
        done.result,
        done.word(NESTED_INNER),
        done.word(NESTED_OUTER),
        done.parks,
        done.data_relocations
    );
    Ok(())
}

fn stale(p: &Prototype, value: u64, relocate: bool) -> Result<()> {
    let mut parked = p.spawn(STALE, 0).start().parked().ok_or("did not park")?;
    let token = parked.request().evidence;
    parked.data_mut()[..WORD].copy_from_slice(&value.to_le_bytes());
    if relocate {
        parked.relocate_data();
    }
    let done = parked
        .resume(Resumption::value(token, 1))
        .unwrap()
        .exited()
        .ok_or("did not exit")?;
    println!("exited {} {:x}", done.word(COUNTER), done.result);
    Ok(())
}

fn signals(p: &Prototype, id: usize, argument: u64, sequence: &[&str]) -> Result<()> {
    let fiber = p.spawn(id, argument);
    let token = fiber.evidence().identity(INNER).unwrap();
    let mut outcome = fiber.start();
    for step in sequence {
        let signal = if let Some(n) = step.strip_prefix("value=") {
            Resumption::value(token, n.parse()?)
        } else if let Some(n) = step.strip_prefix("error=") {
            Resumption::error(token, n.parse()?)
        } else if *step == "cancel" {
            Resumption::cancelled(token)
        } else {
            return Err("invalid signal".into());
        };
        let mut parked = outcome.parked().ok_or("did not park")?;
        if id == CLEANUP {
            let trace = unwind(
                &parked.stack_image(),
                &parked.register_frame(),
                &p.cfi,
                NAMES.len(),
            )?;
            println!(
                "park {} {} {}",
                parked.request().op,
                parked.request().evidence == signal.evidence,
                trace.functions().join(",")
            );
            parked.relocate_data();
        }
        outcome = parked.resume(signal).unwrap();
    }
    let done = outcome.exited().ok_or("unexpected suspension")?;
    if id == CLEANUP {
        println!(
            "exited {} {} {:x} {} {}",
            done.status,
            done.result,
            done.word(EXIT_NOTE),
            done.parks,
            done.data_relocations
        );
    } else {
        println!("exited {} {}", done.status, done.result);
    }
    Ok(())
}

pub fn inspect(args: &[&str]) -> Result<()> {
    if args == ["cross"] {
        return cross();
    }
    let p = Prototype::load();
    match args {
        ["fixed", x, y] => fixed(p, x.parse()?, y.parse()?),
        ["pulse", x, n] => pulse(&p, x.parse()?, n.parse()?),
        ["deep", x, y, outer, inner] => {
            deep(&p, x.parse()?, y.parse()?, outer.parse()?, inner.parse()?)
        }
        ["nested", x, first, second] => nested(&p, x.parse()?, first.parse()?, second.parse()?),
        ["stale", value, relocate] => stale(&p, value.parse()?, relocate.parse()?),
        ["interrupt", x, events @ ..] => signals(&p, ENTRY, x.parse()?, events),
        ["cleanup", events @ ..] => signals(&p, CLEANUP, 0, events),
        _ => Err("unknown fiber observation".into()),
    }
}
