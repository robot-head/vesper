//! Own real fibers and expose the transitions selected by the caller.
//! Addresses are process-local. Record identity, movement and membership
//! in the pinned stack instead of printing randomized addresses.
use super::Result;
use std::rc::Rc;
use vesper_fiber_abi::abi::WORD_BYTES;
use vesper_fiber_abi::evidence::{EvidenceRegistry, EvidenceVector};
use vesper_fiber_abi::fiber::abandoned_fibers;
use vesper_fiber_abi::{
    ContinuationTable, Outcome, Parked, RawContinuation, ResumeError, Resumption,
};
use vesper_native_encoder_tests::{fiber::Prototype, prototype};
use vesper_pulse::frames::FrameStack;

const ASYNC: usize = 1;
const NET: usize = 2;

fn rejection(error: ResumeError, ev: &EvidenceVector) -> Result<()> {
    match error {
        ResumeError::UnknownToken => println!("unknown"),
        ResumeError::StaleToken { current, offered } => println!("stale {current} {offered}"),
        ResumeError::WrongEvidence { parked, offered } => println!(
            "wrong {} {:?}",
            ev.depth_of(parked).ok_or("unknown park")?,
            ev.depth_of(offered)
        ),
    }
    Ok(())
}

fn show(outcome: &Outcome, id: u64, ev: &EvidenceVector) -> Result<()> {
    match outcome {
        Outcome::Parked(k) => {
            let request = k.request();
            let depth = ev.depth_of(request.evidence).ok_or("unknown evidence")?;
            let word = |offset: usize| {
                u64::from_le_bytes(k.data()[offset..][..WORD_BYTES].try_into().unwrap())
            };
            println!(
                "park {} {} {depth} {} {} {} {} {:x} {:x}",
                k.fiber_id() == id,
                k.token().generation,
                request.op,
                request.flags,
                request.arg0,
                request.arg1,
                word(prototype::COUNTER),
                word(prototype::EXIT_NOTE)
            );
        }
        Outcome::Exited(e) => println!(
            "exit {} {} {} {} {} {:x} {:x}",
            e.fiber_id == id,
            e.status,
            e.result,
            e.parks,
            e.data_relocations,
            e.word(0),
            e.word(1)
        ),
    }
    Ok(())
}

fn stack(k: &Parked) {
    // SAFETY: the owned fiber is suspended while we inspect its context.
    let ctx = unsafe { &*k.fiber().context_ptr() };
    let range = ctx.stack_base..ctx.stack_base + ctx.stack_len;
    let pointers = k.stack_self_pointers();
    println!(
        "stack {:?} {} {} {}",
        k.fiber().state(),
        range.contains(&ctx.saved_sp),
        !pointers.is_empty(),
        pointers
            .iter()
            .all(|(at, value)| range.contains(at) && range.contains(value))
    );
}

fn run(kind: &str, arg: u64, events: &[&str]) -> Result<()> {
    let proto = Prototype::load();
    let (ev, clock) = prototype::pulse_read_evidence(&mut EvidenceRegistry::new())?;
    // SAFETY: ev owns this counter for the lifetime of the observation.
    let ticks = || unsafe { *clock };
    let fiber = match kind {
        "pulse" => proto.spawn_pulse_read(arg, ev.clone())?,
        "cleanup" => proto.spawn_cancel_repark(ev.clone())?,
        "stale" => proto.spawn_stale_base(ev.clone())?,
        _ => return Err("unknown entry".into()),
    };
    let id = fiber.id();
    println!("{:?}", fiber.state());
    if events == ["before"] {
        show(&Outcome::Exited(fiber.cancel()), id, &ev)?;
        println!("clock {}", ticks());
        return Ok(());
    }
    let mut outcome = fiber.start();
    show(&outcome, id, &ev)?;
    for &event in events {
        let mut parked = outcome.parked().ok_or("not parked")?;
        let (step, value) = event.split_once('=').unwrap_or((event, ""));
        match step {
            "dismiss" => {
                let before = abandoned_fibers();
                drop(parked);
                println!("dropped {} {}", abandoned_fibers() - before, ticks());
                drop(proto.spawn_pulse_read(arg, ev.clone())?);
                println!("unstarted {}", ticks());
                return Ok(());
            }
            "drop" => {
                let code = proto.code_liveness();
                drop(proto);
                let before = abandoned_fibers();
                let shares = Rc::strong_count(&ev);
                print!("drop {} ", code.upgrade().is_some());
                drop(parked);
                println!(
                    "{} {} {} {}",
                    code.upgrade().is_some(),
                    abandoned_fibers() - before,
                    shares - Rc::strong_count(&ev),
                    ticks()
                );
                return Ok(());
            }
            "stack" => stack(&parked),
            "clock" => println!("clock {}", ticks()),
            "move" | "through" => {
                let base = parked.data_base();
                if step == "through" {
                    let mut frames =
                        FrameStack::new(value.parse()?).map_err(|e| format!("{e:?}"))?;
                    parked
                        .relocate_data_through(&mut frames)
                        .map_err(|e| format!("{e:?}"))?;
                    print!("depth {} ", frames.depth());
                } else {
                    parked.relocate_data();
                }
                println!("moved {}", base != parked.data_base());
            }
            "inbox" => {
                let bytes = std::fs::read("packet")?;
                parked.data_mut()[prototype::INBOX..][..bytes.len()].copy_from_slice(&bytes);
            }
            "word" => parked.data_mut()[..WORD_BYTES]
                .copy_from_slice(&value.parse::<u64>()?.to_le_bytes()),
            _ => {
                outcome = if step == "cancel" {
                    parked.cancel()
                } else {
                    let (slot, argument) = value.split_once(':').ok_or("missing evidence")?;
                    let evidence = ev.identity(slot.parse()?).ok_or("unknown depth")?;
                    let signal = match step {
                        "answer" => Resumption::value(evidence, argument.parse()?),
                        "error" => Resumption::error(evidence, argument.parse()?),
                        "cancelled" => Resumption::cancelled(evidence),
                        _ => return Err("unknown resume".into()),
                    };
                    match parked.resume(signal) {
                        Ok(next) => next,
                        Err(err) => {
                            rejection(err.error, &ev)?;
                            Outcome::Parked(err.continuation)
                        }
                    }
                };
                show(&outcome, id, &ev)?;
                continue;
            }
        }
        outcome = Outcome::Parked(parked);
    }
    Ok(())
}

fn table(copies: usize, offset: u64) -> Result<()> {
    let proto = Prototype::load();
    let (ev, _) = prototype::pulse_read_evidence(&mut EvidenceRegistry::new())?;
    let identity = ev.identity(ASYNC).ok_or("async")?;
    let answer = Resumption::value(identity, 0);
    let mut table = ContinuationTable::new();
    let plain = table.insert(
        proto
            .spawn_pulse_read(1, ev.clone())?
            .start()
            .parked()
            .ok_or("no yield")?,
    );
    let mut owners = Vec::new();
    for _ in 0..copies {
        owners.push(
            table.insert(
                proto
                    .spawn_cancel_repark(ev.clone())?
                    .start()
                    .parked()
                    .ok_or("no park")?,
            ),
        );
    }
    let report = table.cancel_all();
    println!(
        "cancel {} {} {}",
        report.exited.len(),
        report.reparked.len(),
        table.len()
    );
    for e in report.exited {
        println!("exited {} {}", e.fiber_id == plain.fiber_id, e.status);
    }
    for old in owners {
        println!("delivered {}", table.cancel_delivered(old.fiber_id));
        rejection(table.resume(old, answer).unwrap_err(), &ev)?;
    }
    rejection(table.resume(plain, answer).unwrap_err(), &ev)?;
    let again = table.cancel_all();
    println!(
        "again {} {} {}",
        again.exited.len(),
        again.reparked.len(),
        table.tokens() == report.reparked
    );
    let token = report.reparked[0];
    rejection(
        table
            .resume(token, Resumption::value(identity + offset, 0))
            .unwrap_err(),
        &ev,
    )?;
    println!("delivered {}", table.cancel_delivered(token.fiber_id));
    show(&table.resume(token, answer)?, token.fiber_id, &ev)?;
    rejection(table.resume(token, answer).unwrap_err(), &ev)?;
    let rest = table.into_parked();
    println!("rest {}", rest.len());
    for k in rest {
        let id = k.fiber_id();
        show(&k.resume(answer).unwrap(), id, &ev)?;
    }
    Ok(())
}

fn raw(arg: u64, delta: u64) -> Result<()> {
    let proto = Prototype::load();
    let (ev, _) = prototype::pulse_read_evidence(&mut EvidenceRegistry::new())?;
    let answer = Resumption::value(ev.identity(ASYNC).ok_or("async")?, 0);
    let net = ev.identity(NET).ok_or("net")?;
    let mut table = ContinuationTable::new();
    let first = table.insert(
        proto
            .spawn_pulse_read(arg, ev.clone())?
            .start()
            .parked()
            .ok_or("no yield")?,
    );
    let forged = RawContinuation {
        generation: first.generation + delta,
        ..first
    };
    rejection(table.resume(forged, answer).unwrap_err(), &ev)?;
    rejection(
        table.resume(first, Resumption::value(net, 0)).unwrap_err(),
        &ev,
    )?;
    println!("owned {}", table.len());
    let read = table.resume(first, answer)?.parked().ok_or("no read")?;
    rejection(table.resume(first, answer).unwrap_err(), &ev)?;
    let second = table.insert(read);
    println!(
        "token {} {} {}",
        first.fiber_id == second.fiber_id,
        first.generation,
        second.generation
    );
    rejection(table.resume(first, answer).unwrap_err(), &ev)?;
    let bytes = std::fs::read("packet")?;
    table.get_mut(second)?.data_mut()[prototype::INBOX..][..bytes.len()].copy_from_slice(&bytes);
    show(
        &table.resume(second, Resumption::value(net, bytes.len() as u64))?,
        first.fiber_id,
        &ev,
    )?;
    println!("empty {}", table.is_empty());
    Ok(())
}

fn queue(count: u64) -> Result<()> {
    let proto = Prototype::load();
    let (ev, _) = prototype::pulse_read_evidence(&mut EvidenceRegistry::new())?;
    let mut waiting = Vec::new();
    for i in 0..count {
        waiting.push(
            proto
                .spawn_pulse_read(i, ev.clone())?
                .start()
                .parked()
                .ok_or("no yield")?,
        );
    }
    let mut reads = Vec::new();
    while let Some(k) = waiting.pop() {
        let read = k
            .resume(Resumption::value(ev.identity(ASYNC).unwrap(), 0))
            .unwrap()
            .parked()
            .ok_or("no read")?;
        reads.push(Box::new(read));
    }
    for mut k in reads {
        k.relocate_data();
        let (id, owner) = (k.fiber_id(), *k);
        show(
            &owner
                .resume(Resumption::value(ev.identity(NET).unwrap(), 0))
                .unwrap(),
            id,
            &ev,
        )?;
    }
    Ok(())
}

fn nested(arg: u64, wrong: bool, first: u64, second: u64) -> Result<()> {
    let proto = Prototype::load();
    let code = proto.code_liveness();
    let mut registry = EvidenceRegistry::new();
    let ev = prototype::nested_evidence(&mut registry)?;
    let (outer, inner) = prototype::nested_identities(&ev);
    let mut k = proto
        .spawn_nested(arg, ev.clone())?
        .start()
        .parked()
        .ok_or("first")?;
    drop(proto);
    println!(
        "inner {} {} {} {}",
        code.upgrade().is_some(),
        outer != inner,
        k.request().evidence == inner,
        k.request().arg0
    );
    if wrong {
        let err = k.resume(Resumption::value(outer, 1)).unwrap_err();
        rejection(err.error, &ev)?;
        k = err.continuation;
    }
    let mut k = k
        .resume(Resumption::value(inner, first))
        .unwrap()
        .parked()
        .ok_or("second")?;
    let word = u64::from_le_bytes(k.data()[prototype::NESTED_INNER..][..WORD_BYTES].try_into()?);
    println!(
        "outer {} {} {word}",
        code.upgrade().is_some(),
        k.request().evidence == outer
    );
    if wrong {
        k.relocate_data();
    }
    let e = k
        .resume(Resumption::value(outer, second))
        .unwrap()
        .exited()
        .ok_or("exit")?;
    println!(
        "exit {} {} {} {}",
        code.upgrade().is_some(),
        e.status,
        e.result,
        e.word(prototype::NESTED_OUTER / WORD_BYTES)
    );
    let fresh = prototype::nested_evidence(&mut registry)?;
    let (a, b) = prototype::nested_identities(&fresh);
    println!(
        "reused {} {}",
        [outer, inner].contains(&a),
        [outer, inner].contains(&b)
    );
    Ok(())
}

pub fn inspect(args: &[&str]) -> Result<()> {
    match args {
        ["table", n, offset] => table(n.parse()?, offset.parse()?),
        ["raw", arg, delta] => raw(arg.parse()?, delta.parse()?),
        ["queue", count] => queue(count.parse()?),
        ["nested", arg, wrong, a, b] => {
            nested(arg.parse()?, wrong.parse()?, a.parse()?, b.parse()?)
        }
        [kind, arg, events @ ..] => run(kind, arg.parse()?, events),
        _ => Err("unknown ownership request".into()),
    }
}
