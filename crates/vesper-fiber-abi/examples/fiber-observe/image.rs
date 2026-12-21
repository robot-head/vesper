//! Real fixed-base reservations and sealed images stay in one process.
//! Every input chooses a placement or a template shape, never an address.
use super::Result;
use std::rc::Rc;
use vesper_fiber_abi::{
    Fiber, FiberConfig, FiberImage, FrameAbi, ImageError, Parked, Resumption,
    abi::WORD_BYTES,
    evidence::{EvidenceRegistry, EvidenceVector},
    stack::FiberStack,
    switch::SWITCH_FRAME_BYTES,
};
use vesper_native_encoder_tests::{fiber::Prototype, prototype as p};

const ALIGNMENT: u64 = 16;
const PLACEMENT_ATTEMPTS: usize = 16;
const CONTEXT_AND_GUARD: usize = 2;
const STACK_DIVISOR: usize = 2;

fn place(size: usize) -> Result<()> {
    use std::io::ErrorKind::AlreadyExists;
    let page = FiberStack::page_size();
    let failure = |base| {
        FiberStack::with_fixed_base(base, size)
            .err()
            .map(|e| e.kind())
    };
    println!("zero {:?}", failure(0));
    let mut retried = false;
    for _ in 0..PLACEMENT_ATTEMPTS {
        let base = FiberStack::free_fixed_base(size)?;
        let unaligned = failure(base + 1);
        let stack = match FiberStack::with_fixed_base(base, size) {
            Ok(stack) => stack,
            Err(e) if e.kind() == AlreadyExists => continue,
            Err(e) => return Err(e.into()),
        };
        let layout = (
            stack.reservation_base() == base,
            stack.len(),
            stack.top() == base + stack.reservation_len(),
            stack.context_slot() == Some(base as *mut u8),
            stack.base() >= base + CONTEXT_AND_GUARD * page,
        );
        let occupied = failure(base);
        drop(stack);
        let again = match FiberStack::with_fixed_base(base, size) {
            Ok(stack) => stack,
            Err(e) if e.kind() == AlreadyExists => continue,
            Err(e) => return Err(e.into()),
        };
        println!(
            "fixed {unaligned:?} {layout:?} {occupied:?} {}",
            again.reservation_base() == base
        );
        retried = true;
        break;
    }
    let floating = FiberStack::new(size)?;
    println!(
        "floating {} {} {}",
        retried,
        floating.context_slot().is_none(),
        floating.reservation_base() + floating.guard_len() == floating.base()
    );
    println!("overflow {}", failure(usize::MAX & !(page - 1)).is_some());
    Ok(())
}

struct Probe {
    proto: Prototype,
    evidence: Rc<EvidenceVector>,
    clock: *const u64,
    argument: u64,
    config: FiberConfig,
}

fn resume(k: Parked, value: u64) -> vesper_fiber_abi::Outcome {
    let id = k.request().evidence;
    k.resume(Resumption::value(id, value)).unwrap()
}

fn read(k: Parked, bytes: &[u8]) -> Result<Parked> {
    let mut k = resume(k, 0).parked().ok_or("no read")?;
    println!("read {}", k.request().op);
    k.data_mut()[p::INBOX..][..bytes.len()].copy_from_slice(bytes);
    Ok(k)
}

impl Probe {
    fn new(argument: u64, fixed: bool) -> Result<Self> {
        let proto = Prototype::load();
        let (evidence, clock) = p::pulse_read_evidence(&mut EvidenceRegistry::new())?;
        let config = FiberConfig {
            data_bytes: p::DATA_BYTES,
            ..Default::default()
        };
        let config = if fixed {
            config.at_free_fixed_base()?
        } else {
            config
        };
        Ok(Self {
            proto,
            evidence,
            clock,
            argument,
            config,
        })
    }
    fn spawn(&self, config: FiberConfig) -> std::io::Result<Fiber> {
        self.proto
            .spawn_pulse_read_with(self.argument, self.evidence.clone(), config)
    }
    fn start(&self, config: FiberConfig) -> Result<Parked> {
        let k = self.spawn(config)?.start().parked().ok_or("no yield")?;
        println!("yield {}", k.request().op);
        Ok(k)
    }
    fn finish(&self, k: Parked, n: usize) -> Result<()> {
        let e = resume(k, n as u64).exited().ok_or("no exit")?;
        // SAFETY: self.evidence owns the counter. The handler is inactive.
        let ticks = unsafe { *self.clock };
        println!(
            "exit {} {} {} {} {ticks}",
            e.completed(),
            e.word(0),
            e.result,
            e.parks
        );
        Ok(())
    }
    fn restore(&self, template: Fiber, image: &FiberImage) -> Parked {
        let id = template.id();
        let k = Fiber::from_image(template, image).unwrap();
        println!(
            "restore {} {:?} {} {} {} {}",
            k.fiber_id() == id,
            k.fiber().state(),
            k.token().generation == image.generation(),
            k.request() == image.park(),
            k.stack_image() == *image.stack(),
            k.data() == image.data()
        );
        k
    }

    fn registers(&self, inbox: &[u8]) -> Result<()> {
        let k = read(self.start(self.config)?, inbox)?;
        let (base, top) = k.fiber().stack_range();
        let image = k.stack_image();
        println!(
            "stack {} {} {} {} {} {} {}",
            k.fiber().is_fixed_address(),
            image.top == top,
            (base..top).contains(&image.saved_sp),
            image.saved_sp % ALIGNMENT,
            image.bytes.len() as u64 == top - image.saved_sp,
            image.bytes.len() >= SWITCH_FRAME_BYTES,
            k.stack_self_pointers()
                .iter()
                .all(|&(at, value)| image.word_at(at) == Some(value))
        );
        let frame = k.register_frame();
        let function = self
            .proto
            .cfi()
            .function_at(frame.return_address - 1)
            .map(|f| f.name.as_str());
        println!(
            "registers {} {} {} {function:?}",
            frame.abi == FrameAbi::HOST,
            image.register_frame().as_ref() == Some(&frame),
            frame.return_address != 0
        );
        match frame.abi {
            FrameAbi::SysVX86_64 | FrameAbi::WindowsX64 => {
                const MXCSR_CONTROL: u64 = 0xffc0;
                println!(
                    "fp {:x} {:x}",
                    frame.get("mxcsr").ok_or("mxcsr")? & MXCSR_CONTROL,
                    frame.get("x87_cw").ok_or("x87")?
                );
                if frame.abi == FrameAbi::WindowsX64 {
                    println!(
                        "bounds {} {}",
                        frame.get("stack_base") == Some(top),
                        frame.get("stack_limit") == Some(base)
                    );
                }
            }
            FrameAbi::Aarch64 => println!(
                "fp {} {} {}",
                frame.get("fpcr").ok_or("fpcr")?,
                frame.general.len(),
                frame.vector.len()
            ),
        }
        self.finish(k, inbox.len())
    }

    fn repeat(&self, inbox: &[u8], actions: &[&str]) -> Result<()> {
        let k = read(self.start(self.config)?, inbox)?;
        let reservation = k.fiber().reservation();
        let image = k.image()?;
        println!(
            "capture {} {} {} {} {} {} {} {} {:?}",
            self.config.fixed_stack_base == Some(reservation.0 as usize),
            image.reservation() == reservation,
            image.fiber_id() == k.fiber_id(),
            image.generation() == k.token().generation,
            image.park() == k.request(),
            image.parks(),
            image.entry_arg(),
            image.stack() == &k.stack_image(),
            &image.data()[p::INBOX..][..inbox.len()]
        );
        println!(
            "collision {:?}",
            self.spawn(self.config).err().map(|e| e.kind())
        );
        self.finish(k, inbox.len())?;
        for &action in actions {
            let mut k = self.restore(self.spawn(self.config)?, &image);
            match action {
                "resume" => (),
                "move" => {
                    let old = k.data_base();
                    k.relocate_data();
                    println!("move {}", old != k.data_base());
                }
                _ => return Err("unknown restore action".into()),
            }
            self.finish(k, inbox.len())?;
        }
        Ok(())
    }

    fn first(&self, deliveries: &[u8]) -> Result<()> {
        let (inbox, other) = deliveries.split_at(p::READ_LEN as usize);
        let k = self.start(self.config)?;
        let image = k.image()?;
        self.finish(read(k, inbox)?, inbox.len())?;
        let k = self.restore(self.spawn(self.config)?, &image);
        self.finish(read(k, other)?, other.len())
    }

    fn encoded(&self, inbox: &[u8], stride: usize, mask: u8, prefixes: &[&str]) -> Result<()> {
        let k = read(self.start(self.config)?, inbox)?;
        let image = k.image()?;
        self.finish(k, inbox.len())?;
        let bytes = image.encode();
        let decoded = FiberImage::decode(&bytes)?;
        println!("decoded {}", decoded == image);
        let mut changed = bytes.clone();
        let mut accepts = 0;
        for i in (0..bytes.len()).step_by(stride) {
            changed[i] ^= mask;
            accepts += usize::from(FiberImage::decode(&changed).is_ok());
            changed[i] ^= mask;
        }
        println!("accepted {accepts}");
        for &prefix in prefixes {
            let n = match prefix {
                "half" => bytes.len() / 2,
                "last" => bytes.len() - 1,
                s => s.parse()?,
            };
            println!(
                "prefix {prefix} {}",
                FiberImage::decode(&bytes[..n]).is_ok()
            );
        }
        println!("zeros {:?}", FiberImage::decode(&[0; 64]).err());
        // Pin the template before a new thread can claim its address.
        let template = self.spawn(self.config)?;
        let foreign = std::thread::spawn(move || FiberImage::decode(&bytes).err())
            .join()
            .unwrap();
        println!("foreign {foreign:?}");
        self.finish(self.restore(template, &decoded), inbox.len())
    }
}

fn reject(template: Fiber, image: &FiberImage) -> Result<()> {
    let err = *Fiber::from_image(template, image).unwrap_err();
    print!("{:?} ", err.template.state());
    match err.error {
        ImageError::EntryMismatch { .. } => println!("entry"),
        ImageError::AddressMismatch { .. } => println!("address"),
        ImageError::StackSize { .. } => println!("stack"),
        other => println!("{other:?}"),
    }
    Ok(())
}

fn templates(argument: u64, inbox: &[u8], shapes: &[&str]) -> Result<()> {
    let other = Prototype::load();
    let (other_ev, _) = p::pulse_read_evidence(&mut EvidenceRegistry::new())?;
    let probe = Probe::new(argument, true)?;
    let config = probe.config;
    let k = read(probe.start(config)?, inbox)?;
    let image = k.image()?;
    probe.finish(k, inbox.len())?;
    for &shape in shapes {
        let ev = probe.evidence.clone();
        let template = match shape {
            "arg" => probe
                .proto
                .spawn_pulse_read_with(argument + 1, ev, config)?,
            "nested" => probe.proto.spawn_nested_with(
                argument,
                p::nested_evidence(&mut EvidenceRegistry::new())?,
                config,
            )?,
            "owner" => {
                // SAFETY: probe holds this entry's code until the rejected
                // template is dropped. Its stand-in owner differs by design.
                unsafe {
                    Fiber::new(
                        probe.proto.pulse_read_entry(),
                        argument,
                        ev,
                        Rc::new(()),
                        config,
                    )?
                }
            }
            "other" => other.spawn_pulse_read_with(argument, ev, config)?,
            "evidence" => probe
                .proto
                .spawn_pulse_read_with(argument, other_ev.clone(), config)?,
            "data" => probe.spawn(FiberConfig {
                data_bytes: p::DATA_BYTES + WORD_BYTES,
                ..config
            })?,
            "stack" => probe.spawn(FiberConfig {
                stack_size: config.stack_size / STACK_DIVISOR,
                ..config
            })?,
            "address" => {
                let holder = probe.spawn(config)?;
                let elsewhere = config.at_free_fixed_base()?;
                println!(
                    "different {}",
                    config.fixed_stack_base != elsewhere.fixed_stack_base
                );
                drop(holder);
                probe.spawn(elsewhere)?
            }
            "floating" => probe.spawn(FiberConfig {
                fixed_stack_base: None,
                ..config
            })?,
            "capture" => {
                let k = read(
                    probe.start(FiberConfig {
                        fixed_stack_base: None,
                        ..config
                    })?,
                    inbox,
                )?;
                println!("floating {:?}", k.image().err());
                continue;
            }
            _ => return Err("unknown template".into()),
        };
        reject(template, &image)?;
    }
    probe.finish(probe.restore(probe.spawn(config)?, &image), inbox.len())?;
    let hold = FiberStack::with_fixed_base(config.fixed_stack_base.unwrap(), config.stack_size)?;
    drop(probe.proto);
    let replacement = Prototype::load();
    drop(hold);
    let fresh = replacement.spawn_pulse_read_with(argument, probe.evidence, config)?;
    let err = *Fiber::from_image(fresh, &image).unwrap_err();
    match err.error {
        ImageError::CodeMismatch | ImageError::EntryMismatch { .. } => println!("replacement code"),
        other => println!("replacement {other:?}"),
    }
    Ok(())
}

pub fn inspect(args: &[&str]) -> Result<()> {
    if let ["place", size] = args {
        return place(size.parse()?);
    }
    let inbox = std::fs::read("packet")?;
    match args {
        ["registers", x, fixed] => Probe::new(x.parse()?, fixed.parse()?)?.registers(&inbox),
        ["repeat", x, actions @ ..] => Probe::new(x.parse()?, true)?.repeat(&inbox, actions),
        ["first", x] => Probe::new(x.parse()?, true)?.first(&inbox),
        ["encoded", x, stride, mask, prefixes @ ..] => {
            Probe::new(x.parse()?, true)?.encoded(&inbox, stride.parse()?, mask.parse()?, prefixes)
        }
        ["templates", x, shapes @ ..] => templates(x.parse()?, &inbox, shapes),
        _ => Err("unknown image request".into()),
    }
}
