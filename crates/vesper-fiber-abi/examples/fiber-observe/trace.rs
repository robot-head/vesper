//! Host stack addresses are randomized. Report the relations between
//! switch frames, the fixture's saved registers, and the CFI walker.
use super::Result;
use vesper_fiber_abi::{
    FiberConfig, FiberImage, Parked, ResumeError, Resumption,
    abi::WORD_BYTES,
    evidence::EvidenceRegistry,
    stack::FiberStack,
    switch::SWITCH_FRAME_BYTES,
    unwind::{CfiTable, Stop, UnwindError, unwind},
};
use vesper_native_encoder_tests::{fiber::Prototype, prototype as p};

const FRAME_POINTER: &str = if cfg!(target_arch = "aarch64") {
    "x29"
} else {
    "rbp"
};
const PLACEMENT_ATTEMPTS: usize = 16;

fn deep(
    fixed: bool,
    argument: u64,
    answer: u64,
    entry: u64,
    mid: u64,
    limit: usize,
    short: usize,
) -> Result<()> {
    let proto = Prototype::load();
    let (ev, _) = p::pulse_read_evidence(&mut EvidenceRegistry::new())?;
    let mut fiber = if fixed {
        let config = FiberConfig {
            data_bytes: p::DEEP_DATA_BYTES,
            ..Default::default()
        };
        let occupied = FiberStack::new(config.stack_size)?;
        let mut placed = None;
        for attempt in 0..PLACEMENT_ATTEMPTS {
            let candidate = if attempt == 0 {
                FiberConfig {
                    fixed_stack_base: Some(occupied.reservation_base()),
                    ..config
                }
            } else {
                config.at_free_fixed_base()?
            };
            match proto.spawn_deep_with(argument, ev.clone(), candidate) {
                Ok(f) => {
                    placed = Some(f);
                    break;
                }
                Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => {
                    if attempt == 0 {
                        println!("occupied {:?}", e.kind());
                    }
                }
                Err(e) => return Err(e.into()),
            }
        }
        placed.ok_or("no fixed stack")?
    } else {
        proto.spawn_deep(argument, ev)?
    };
    for (index, value) in [(p::DEEP_ENTRY_SECRET, entry), (p::DEEP_MID_SECRET, mid)] {
        fiber.data_mut()[index * WORD_BYTES..][..WORD_BYTES].copy_from_slice(&value.to_le_bytes());
    }
    let k = fiber.start().parked().ok_or("no deep park")?;
    let stack = k.stack_image();
    let saved = k.register_frame();
    let table = proto.cfi();
    let name = |pc: u64| table.function_at(pc - 1).map(|f| f.name.as_str());
    let bt = unwind(&stack, &saved, table, limit)?;
    println!(
        "return {:?} {:?} {}",
        name(saved.return_address),
        saved.abi,
        bt.vector.len()
    );
    for (index, frame) in bt.frames.iter().enumerate() {
        let slot = [p::DEEP_LEAF_WORDS, p::DEEP_MID_WORDS, p::DEEP_ENTRY_WORDS][index];
        let word = |n: usize| {
            u64::from_le_bytes(k.data()[n * WORD_BYTES..][..WORD_BYTES].try_into().unwrap())
        };
        println!(
            "{} {} {} {} {} {:?}",
            frame.function,
            frame.sp == word(slot),
            frame.get(FRAME_POINTER) == Some(word(slot + 1)),
            frame.sp < frame.cfa,
            frame.cfa <= stack.top,
            name(frame.pc)
        );
    }
    for (frame, value) in bt.frames.iter().skip(1).zip([mid, entry]) {
        println!("live {}", frame.registers.iter().any(|&(_, v)| v == value));
    }
    println!(
        "linked {}",
        bt.frames
            .windows(2)
            .all(|frames| frames[0].cfa == frames[1].sp)
    );
    if let Stop::NoCfi { pc } = bt.stop {
        println!("stop {:?}", name(pc));
    } else {
        println!("stop {:?}", bt.stop);
    }
    if fixed {
        let image = FiberImage::decode(&k.image().unwrap().encode()).unwrap();
        let decoded = unwind(
            image.stack(),
            &image.register_frame().unwrap(),
            table,
            limit,
        )?;
        println!("decoded {}", bt == decoded);
        let limited = unwind(&stack, &saved, table, short)?;
        println!("limit {} {:?}", limited.frames.len(), limited.stop);
        let empty = unwind(&stack, &saved, &CfiTable::default(), limit)?;
        println!(
            "empty {} {}",
            empty.frames.len(),
            matches!(empty.stop, Stop::NoCfi { .. })
        );
        let mut truncated = stack;
        truncated.bytes.truncate(SWITCH_FRAME_BYTES + WORD_BYTES);
        truncated.top = truncated.saved_sp + truncated.bytes.len() as u64;
        match unwind(&truncated, &saved, table, limit) {
            Err(UnwindError::BadCfa { .. } | UnwindError::Unreadable { .. }) => {
                println!("truncated outside")
            }
            other => println!("truncated {other:?}"),
        }
    }
    let id = k.request().evidence;
    let e = k
        .resume(Resumption::value(id, answer))
        .unwrap()
        .exited()
        .ok_or("deep exit")?;
    println!("exit {} {}", e.status, e.result);
    Ok(())
}

fn trace_nested(
    proto: &Prototype,
    mut k: Parked,
    id: u64,
    wrong: [u64; 2],
    limit: usize,
) -> Result<(Parked, u64, u64)> {
    let request = k.request();
    println!(
        "request {} {:x} {:x}",
        request.evidence == id,
        request.arg0,
        request.arg1
    );
    let stack = k.stack_image();
    let saved = stack.register_frame().ok_or("no saved frame")?;
    let bt = unwind(&stack, &saved, proto.cfi(), limit)?;
    println!("frames {}", bt.functions().join(","));
    let frame = &bt.frames[0];
    println!(
        "first {} {}",
        frame.sp == stack.saved_sp + SWITCH_FRAME_BYTES as u64,
        frame.pc == saved.return_address
    );
    if let Stop::NoCfi { pc } = bt.stop {
        println!(
            "host {}",
            stack.word_at(frame.cfa - WORD_BYTES as u64) == Some(pc)
        );
    }
    k.relocate_data();
    for offered in wrong {
        let rejected = k.resume(Resumption::value(offered, 0)).unwrap_err();
        k = rejected.continuation;
        println!(
            "reject {} {}",
            rejected.error
                == ResumeError::WrongEvidence {
                    parked: id,
                    offered
                },
            k.stack_image() == stack
        );
    }
    Ok((k, frame.pc, frame.cfa))
}

fn nested(arg: u64, first: u64, second: u64, limit: usize) -> Result<()> {
    let mut registry = EvidenceRegistry::new();
    let proto = Prototype::load();
    let old = p::nested_evidence(&mut registry)?;
    let (former_outer, former_inner) = p::nested_identities(&old);
    drop(old);
    let ev = p::nested_evidence(&mut registry)?;
    let (outer, inner) = p::nested_identities(&ev);
    let k = proto
        .spawn_nested(arg, ev)?
        .start()
        .parked()
        .ok_or("no inner")?;
    let (k, pc, cfa) = trace_nested(&proto, k, inner, [outer, former_inner], limit)?;
    let k = k
        .resume(Resumption::value(inner, first))
        .unwrap()
        .parked()
        .ok_or("no outer")?;
    let (k, pc2, cfa2) = trace_nested(&proto, k, outer, [inner, former_outer], limit)?;
    println!("same {} {}", pc == pc2, cfa == cfa2);
    let e = k
        .resume(Resumption::value(outer, second))
        .unwrap()
        .exited()
        .ok_or("no nested exit")?;
    println!(
        "exit {} {:x} {:x} {:x}",
        e.status,
        e.word(p::NESTED_INNER / WORD_BYTES),
        e.word(p::NESTED_OUTER / WORD_BYTES),
        e.result
    );
    Ok(())
}

pub fn inspect(args: &[&str]) -> Result<()> {
    match args {
        ["pulse", argument, limit] => {
            let proto = Prototype::load();
            let (ev, _) = p::pulse_read_evidence(&mut EvidenceRegistry::new())?;
            let k = proto
                .spawn_pulse_read(argument.parse()?, ev)?
                .start()
                .parked()
                .ok_or("no pulse")?;
            let bt = unwind(
                &k.stack_image(),
                &k.register_frame(),
                proto.cfi(),
                limit.parse()?,
            )?;
            println!(
                "{} {}",
                bt.functions().join(","),
                matches!(bt.stop, Stop::NoCfi { .. })
            );
            Ok(())
        }
        ["deep", fixed, x, answer, entry, mid, limit, short] => deep(
            fixed.parse()?,
            x.parse()?,
            answer.parse()?,
            entry.parse()?,
            mid.parse()?,
            limit.parse()?,
            short.parse()?,
        ),
        ["nested", arg, first, second, limit] => nested(
            arg.parse()?,
            first.parse()?,
            second.parse()?,
            limit.parse()?,
        ),
        _ => Err("unknown unwind request".into()),
    }
}
