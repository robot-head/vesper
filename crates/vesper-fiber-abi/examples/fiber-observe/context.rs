//! Read the initial stack words, switch context and evidence validation
//! results. The only raw entry point accepts known-invalid contexts.
use super::Result;
use std::rc::Rc;
use vesper_fiber_abi::abi::{
    ABI_VERSION, CONTEXT_MAGIC, FiberContext, FiberState, ParkRequest, ResumeSignal, WORD_BYTES,
};
use vesper_fiber_abi::evidence::{EvidenceRegistry, EvidenceVector, Installation};
use vesper_fiber_abi::{Fiber, FiberConfig};
use vesper_native_encoder_tests::prototype::{EFFECT_ASK, EFFECT_CLOCK, Requirements};
use vesper_native_encoder_tests::{fiber::Prototype, prototype};

#[cfg(not(windows))]
fn fresh() {
    use vesper_fiber_abi::switch::{SWITCH_FRAME_BYTES, initial_stack};
    const MIN_STACK_BYTES: usize = 256;
    const ALIGNMENT: usize = 16;
    const GUARD_WORDS: usize = ALIGNMENT / WORD_BYTES;
    const WORDS: usize = MIN_STACK_BYTES / WORD_BYTES + GUARD_WORDS;
    const CANARY: u64 = 0xabad_feed_bad0_f00d;
    #[repr(align(16))]
    struct Aligned([u64; WORDS]);
    unsafe extern "C" fn entry(_: *mut FiberContext, _: u64) -> ! {
        std::process::abort()
    }

    let mut stack = Aligned([CANARY; WORDS]);
    let mut context = std::mem::MaybeUninit::<FiberContext>::uninit();
    let ctx = context.as_mut_ptr();
    let top_index = WORDS - GUARD_WORDS;
    let top = stack.0.as_mut_ptr().wrapping_add(top_index) as u64;
    // SAFETY: the prefix is exclusively held, writable, aligned and exactly
    // the documented minimum. The saved pointer is inspected but never run.
    let sp = unsafe { initial_stack(top, ctx, entry) };
    let start = usize::try_from(sp - stack.0.as_ptr() as u64).unwrap() / WORD_BYTES;

    println!(
        "{} {} {} {}",
        SWITCH_FRAME_BYTES,
        sp % ALIGNMENT as u64,
        stack.0[..start].iter().all(|&v| v == CANARY),
        stack.0[top_index..].iter().all(|&v| v == CANARY)
    );
    for &word in &stack.0[start..top_index] {
        if word == ctx as u64 {
            print!(" context");
        } else if word == entry as *const () as u64 {
            print!(" entry");
        } else if word == CANARY {
            print!(" untouched");
        } else if word == 0 {
            print!(" 0");
        } else {
            #[cfg(target_arch = "x86_64")]
            if word == stack.0[start] {
                print!(" {word:x}");
                continue;
            }
            print!(" nonzero");
        }
    }
    println!();
}

fn switches(statuses: &[&str]) -> Result<()> {
    use vesper_fiber_abi::fiber::EntryFn;
    const FIELDS: usize = 7;
    unsafe extern "C" fn entry(ctx: *mut FiberContext, status: u64) -> u64 {
        // SAFETY: fiber_main lends this running context to the static entry.
        let c = unsafe { &mut *ctx };
        let stack = c.stack_base..c.stack_base.wrapping_add(c.stack_len);
        let local = &raw const status as u64;
        let fields: [u64; FIELDS] = [
            u64::from(c.state),
            c.generation,
            c.entry_arg,
            u64::from(c.scheduler_sp != 0),
            u64::from(stack.contains(&c.scheduler_sp)),
            u64::from(stack.contains(&c.saved_sp)),
            u64::from(stack.contains(&local)),
        ];
        // SAFETY: switches allocates the full data array below, and this
        // running fiber owns it until the entry returns.
        unsafe {
            std::ptr::copy_nonoverlapping(
                fields.as_ptr().cast::<u8>(),
                c.data_base as *mut u8,
                size_of_val(&fields),
            );
        }
        c.result = ctx as u64;
        status
    }
    let evidence = Rc::new(EvidenceVector::install(&mut EvidenceRegistry::new(), &[])?);
    for status in statuses {
        let config = FiberConfig {
            data_bytes: FIELDS * WORD_BYTES,
            ..Default::default()
        };
        // SAFETY: the static entry and the owned evidence outlive this switch.
        let fiber = unsafe {
            Fiber::new(
                entry,
                status.parse()?,
                evidence.clone(),
                Rc::new(entry as EntryFn),
                config,
            )
        }?;
        let id = fiber.id();
        let address = fiber.context_ptr() as u64;
        print!("{:?}", fiber.state());
        let done = fiber.start().exited().ok_or("parked")?;
        for i in 0..FIELDS {
            print!(" {}", done.word(i));
        }
        println!(
            " {} {} {} {}",
            done.fiber_id == id,
            done.status,
            done.result == address,
            done.parks
        );
    }
    Ok(())
}

fn invalid(states: &[&str]) -> Result<()> {
    let proto = Prototype::load();
    let evidence = prototype::nested_evidence(&mut EvidenceRegistry::new())?;
    let mut data = [0u64; prototype::DATA_BYTES / WORD_BYTES];
    for &spec in states {
        let (state, abi_version) = match spec {
            "created" => (FiberState::Created, ABI_VERSION),
            "parked" => (FiberState::Parked, ABI_VERSION),
            "exited" => (FiberState::Exited, ABI_VERSION),
            "wrong-version" => (FiberState::Running, ABI_VERSION + 1),
            _ => return Err("unsupported context".into()),
        };
        let mut ctx = Box::new(FiberContext {
            magic: CONTEXT_MAGIC,
            abi_version,
            state: state as u32,
            flags: 0,
            generation: 0,
            fiber_id: 0,
            saved_sp: 0,
            scheduler_sp: 0,
            evidence: evidence.header(),
            data_base: data.as_mut_ptr() as u64,
            data_len: size_of_val(&data) as u64,
            park: ParkRequest::default(),
            resume: ResumeSignal::default(),
            entry: 0,
            entry_arg: 0,
            exit_status: 0,
            result: 0,
            stack_base: 0,
            stack_len: 0,
        });

        // SAFETY: the evidence and data match the prototype. Each input is
        // non-running or version-incompatible, so no switch is permitted.
        let status = unsafe { (proto.nested_entry())(&mut *ctx, 0) };
        println!("{status} {}", ctx.state);
    }
    Ok(())
}

fn requirements(rows: &[&str]) -> Result<()> {
    unsafe extern "C" fn direct(_: *mut u8, _: u32, arg: u64) -> u64 {
        arg
    }
    let mut registry = EvidenceRegistry::new();
    for row in rows {
        let (shape, slots) = row.split_once(':').ok_or("missing vector")?;
        let required = match shape {
            "empty" => Requirements { effects: &[] },
            "prefix" => Requirements {
                effects: &[EFFECT_ASK],
            },
            "clock" => Requirements {
                effects: &[EFFECT_ASK, EFFECT_CLOCK],
            },
            "nested" => prototype::NESTED_EVIDENCE,
            _ => return Err("unknown requirements".into()),
        };
        let mut installs = Vec::new();
        for slot in slots.chars() {
            installs.push(match slot {
                'A' => Installation::parking(EFFECT_ASK),
                'C' => Installation::parking(EFFECT_CLOCK),
                // SAFETY: direct ignores its pointer and accepts every argument.
                'D' => unsafe { Installation::direct(EFFECT_ASK, direct, std::ptr::null_mut()) },
                _ => return Err("unknown slot".into()),
            });
        }
        let ev = EvidenceVector::install(&mut registry, &installs)?;
        println!("{:?}", required.check(&ev));
    }
    Ok(())
}

pub fn inspect(args: &[&str]) -> Result<()> {
    match args {
        #[cfg(not(windows))]
        ["fresh"] => {
            fresh();
            Ok(())
        }
        ["switch", statuses @ ..] => switches(statuses),
        ["invalid", states @ ..] => invalid(states),
        ["requirements", rows @ ..] => requirements(rows),
        ["mismatched"] => {
            let proto = Prototype::load();
            let mut registry = EvidenceRegistry::new();
            let nested = prototype::nested_evidence(&mut registry)?;
            let (pulse, _) = prototype::pulse_read_evidence(&mut registry)?;
            println!(
                "{} {}",
                proto.spawn_pulse_read(0, nested).is_ok(),
                proto.spawn_nested(0, pulse).is_ok()
            );
            Ok(())
        }
        _ => Err("unknown context request".into()),
    }
}
