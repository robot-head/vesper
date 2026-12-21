//! BTF CO-RE and `.BTF.ext`: relocation against synthetic and real kernel
//! BTF, the object round trip, aya-obj's independent reading and
//! relocation of our records, and the kernel applying them itself.

pub mod verdict;
use verdict::observe;
#[path = "../common/mod.rs"]
mod common;

use vesper_ebpf::btf::{Btf, BtfBuilder};
use vesper_ebpf::core::{CoreKind, CoreSpec, LocalType, apply};
use vesper_ebpf::elf::{read_object, write_object};
use vesper_ebpf::insn::{Reg, Size};
use vesper_ebpf::{Asm, Program, ProgramType, VerifierPolicy, verify};

fn ulong() -> LocalType {
    LocalType::int("long unsigned int", 8, false)
}

/// A local `struct pt_regs` with only the members the probe uses, at
/// deliberately wrong offsets: CO-RE must move them.
fn local_pt_regs() -> LocalType {
    LocalType::structure("pt_regs", 16, vec![("di", ulong(), 0), ("si", ulong(), 8)])
}

fn local_map_type() -> LocalType {
    LocalType::enumeration(
        "bpf_map_type",
        4,
        &[("BPF_MAP_TYPE_HASH", 99), ("BPF_MAP_TYPE_PROG_ARRAY", 98)],
    )
}

/// A kprobe that reads `regs->di` and `regs->si` through CO-RE offsets and
/// loads a type size, a field-exists flag and an enumerator value.
fn core_probe() -> Program {
    let mut a = Asm::new();
    let regs = local_pt_regs();
    a.line("probe.ves", 3, 5, "let di = regs.di");
    a.core_ldx(
        Size::DW,
        Reg::R2,
        Reg::R1,
        CoreSpec::field(CoreKind::FieldByteOffset, regs.clone(), &["di"]).unwrap(),
    )
    .unwrap();
    a.line("probe.ves", 4, 5, "let si = regs.si");
    a.core_ldx(
        Size::DW,
        Reg::R3,
        Reg::R1,
        CoreSpec::field(CoreKind::FieldByteOffset, regs.clone(), &["si"]).unwrap(),
    )
    .unwrap();
    a.core(
        Reg::R4,
        CoreSpec::of_type(CoreKind::TypeSize, regs.clone()).unwrap(),
    )
    .unwrap();
    a.core(
        Reg::R5,
        CoreSpec::enumval(
            CoreKind::EnumvalValue,
            local_map_type(),
            "BPF_MAP_TYPE_PROG_ARRAY",
        )
        .unwrap(),
    )
    .unwrap();
    a.core(
        Reg::R0,
        CoreSpec::field(CoreKind::FieldExists, regs, &["si"]).unwrap(),
    )
    .unwrap();
    a.line("probe.ves", 6, 5, "0");
    a.mov64(Reg::R0, 0);
    a.exit();
    let mut p = a.finish("core_probe", ProgramType::Kprobe).unwrap();
    p.attach = "do_unlinkat".into();
    p
}

/// Target BTF: `struct pt_regs { u64 pad[3]; u64 si; u64 di; }` and
/// `enum bpf_map_type { ..., BPF_MAP_TYPE_PROG_ARRAY = 3 }`.
fn synthetic_target() -> Btf {
    let mut b = BtfBuilder::new();
    let u64t = b.int("long unsigned int", 8, false);
    let idx = b.int("int", 4, true);
    let pad = b.array(u64t, idx, 3);
    b.structure(
        "pt_regs",
        false,
        40,
        &[("pad", pad, 0), ("si", u64t, 192), ("di", u64t, 256)],
    );
    b.enumeration(
        "bpf_map_type",
        4,
        &[
            ("BPF_MAP_TYPE_UNSPEC", 0),
            ("BPF_MAP_TYPE_HASH", 1),
            ("BPF_MAP_TYPE_PROG_ARRAY", 3),
        ],
    );
    Btf::parse(&b.finish()).unwrap()
}

/// (slot, off, imm) of every relocated instruction of `core_probe()`.
fn relocated(p: &Program) -> Vec<(i16, i32)> {
    [0usize, 1, 2, 3, 4]
        .iter()
        .map(|&s| (p.insns[s].off, p.insns[s].imm))
        .collect()
}

observe!(core_relocates_against_a_synthetic_target, facts, {
    let p = core_probe();
    facts.count(p.core_relos.len());
    facts.push(relocated(&p));
    let r = apply(&p, &synthetic_target()).unwrap();
    facts.count(r.core_relos.len());
    facts.push(relocated(&r));
    // field-exists of a member the target lacks is 0, not an error
    let mut a = Asm::new();
    let local = LocalType::structure("pt_regs", 8, vec![("orig_ax", ulong(), 0)]);
    a.core(
        Reg::R0,
        CoreSpec::field(CoreKind::FieldExists, local.clone(), &["orig_ax"]).unwrap(),
    )
    .unwrap();
    a.exit();
    let p = a.finish("exists", ProgramType::Kprobe).unwrap();
    let r = apply(&p, &synthetic_target()).unwrap();
    facts.push(r.insns[0].imm);
    // ... but its offset is a typed error
    let mut a = Asm::new();
    a.core_ldx(
        Size::DW,
        Reg::R0,
        Reg::R1,
        CoreSpec::field(CoreKind::FieldByteOffset, local, &["orig_ax"]).unwrap(),
    )
    .unwrap();
    a.exit();
    let p = a.finish("missing", ProgramType::Kprobe).unwrap();
    facts.push(apply(&p, &synthetic_target()).err());
});

observe!(objects_round_trip_btf_ext, facts, {
    let mut progs = vec![core_probe()];
    for case in common::corpus::corpus() {
        if case.rule.is_none()
            && (!case.prog.kfuncs.is_empty() || case.name.starts_with("accept/bpf_loop"))
        {
            progs.push(case.prog);
        }
    }
    facts.count(progs.len());
    for p in progs {
        let bytes = write_object(&p).unwrap();
        let back = read_object(&bytes).unwrap();
        facts.push(back.prog_type);
        facts.push(p.prog_type);
        facts.push(&back.attach);
        facts.push(&p.attach);
        facts.push(&back.insns);
        facts.push(&p.insns);
        facts.push(&back.maps);
        facts.push(&p.maps);
        facts.push(&back.kfuncs);
        facts.push(&p.kfuncs);
        facts.push(&back.core_relos);
        facts.push(&p.core_relos);
        facts.push(&back.lines);
        facts.push(&p.lines);
        // never panics on truncated objects
        for cut in (0..bytes.len()).step_by(7) {
            let _ = read_object(&bytes[..cut]);
        }
    }
});

observe!(malformed_btf_ext_is_an_error, facts, {
    let p = core_probe();
    let ob = vesper_ebpf::btf_ext::build(&p, "kprobe/do_unlinkat").unwrap();
    let btf = Btf::parse(&ob.btf).unwrap();
    let ok = vesper_ebpf::btf_ext::parse_ext(&btf, &ob.ext, "kprobe/do_unlinkat").unwrap();
    facts.push(&ok.core_relos);
    facts.push(&p.core_relos);
    facts.push(&ok.lines);
    facts.push(&p.lines);
    for cut in 0..ob.ext.len() {
        let _ = vesper_ebpf::btf_ext::parse_ext(&btf, &ob.ext[..cut], "kprobe/do_unlinkat");
    }
    let mut bad = ob.ext.clone();
    bad[0] ^= 0xff;
    facts.flag(vesper_ebpf::btf_ext::parse_ext(&btf, &bad, "kprobe/do_unlinkat").is_err());
    // a record count far past the end
    let mut bad = ob.ext.clone();
    let n = bad.len();
    bad[n - 4..].copy_from_slice(&u32::MAX.to_le_bytes());
    let _ = vesper_ebpf::btf_ext::parse_ext(&btf, &bad, "kprobe/do_unlinkat");
});

fn host_btf() -> Option<Btf> {
    match vesper_ebpf::btf::host_vmlinux() {
        Ok(b) => Some(b),
        Err(e) => {
            eprintln!("kernel BTF unavailable on this host: {e}");
            None
        }
    }
}

observe!(core_relocates_against_the_host_kernel, facts, {
    let target = host_btf();
    facts.flag(target.is_some());
    if let Some(btf) = target {
        facts.count(btf.len());
        facts.flag(btf.func_id("bpf_preempt_disable").is_some());
        let r = apply(&core_probe(), &btf).unwrap();
        facts.flag(cfg!(target_arch = "x86_64"));
        if cfg!(target_arch = "x86_64") {
            // struct pt_regs: r15 .. ax, orig_ax, ip, cs, flags, sp, ss
            facts.push(relocated(&r));
            verify(&r, &VerifierPolicy::default()).expect("relocated probe verifies");
        }
    }
});

#[cfg(unix)]
observe!(aya_reads_and_relocates_our_btf_ext, facts, {
    let target = host_btf();
    facts.flag(target.is_some());
    if let Some(btf) = target {
        let p = core_probe();
        let bytes = write_object(&p).unwrap();
        let mut obj = aya_obj::Object::parse(&bytes).expect("aya-obj parses the object");
        facts.flag(obj.btf_ext.is_some());
        let prog = &obj.programs["core_probe"];
        facts.flag(matches!(prog.section, aya_obj::ProgramSection::KProbe));
        {
            let f = obj.functions.values().next().expect("function");
            facts.count(f.line_info.line_info.len());
            facts.count(p.lines.len());
            facts.count(f.func_info.func_info.len());
        }
        let target = aya_obj::btf::Btf::from_sys_fs().expect("aya parses vmlinux BTF");
        obj.relocate_btf(&target)
            .expect("aya applies our CO-RE records");
        let ours = apply(&p, &btf).unwrap();
        let f = obj.functions.values().next().expect("function");
        facts.count(f.instructions.len());
        facts.count(ours.insns.len());
        for (a, o) in f.instructions.iter().zip(&ours.insns) {
            facts.push((a.code, a.off, a.imm));
            facts.push((o.code, o.off, o.imm));
        }
    }
});

#[cfg(target_os = "linux")]
observe!(
    kernel_applies_our_core_records_and_takes_our_line_info,
    facts,
    {
        use vesper_ebpf::kernel;
        if let Err(e) = kernel::probe() {
            eprintln!("kernel BPF evidence unavailable on this host: {e}");
            facts.flag(false);
            facts.verdict(stringify!(
                kernel_applies_our_core_records_and_takes_our_line_info
            ));
            return;
        }
        if !cfg!(target_arch = "x86_64") {
            facts.flag(false);
            facts.verdict(stringify!(
                kernel_applies_our_core_records_and_takes_our_line_info
            ));
            return;
        }
        let p = core_probe();
        facts.flag(true); // the kernel relocates the records itself (BPF_PROG_LOAD core_relos)
        facts.flag(kernel::load_with_ext(&p).is_ok());
        // the records really are applied by the kernel: one naming a type the
        // kernel lacks poisons its instruction and the load fails
        let mut a = Asm::new();
        let ghost = LocalType::structure("vesper_no_such_type", 8, vec![("x", ulong(), 0)]);
        a.core_ldx(
            Size::DW,
            Reg::R0,
            Reg::R1,
            CoreSpec::field(CoreKind::FieldByteOffset, ghost, &["x"]).unwrap(),
        )
        .unwrap();
        a.mov64(Reg::R0, 0);
        a.exit();
        let ghost = a.finish("ghost", ProgramType::Kprobe).unwrap();
        verify(&ghost, &VerifierPolicy::default()).expect("the unrelocated program verifies");
        match kernel::load_with_ext(&ghost) {
            Err(kernel::LoadError::Rejected { log, .. }) => {
                facts.bytes(log.as_bytes());
            }
            other => panic!("expected a rejection, got {:?}", other.map(|_| ())),
        }
        // and the program rebuilt from our object loads the same way
        let back = read_object(&write_object(&p).unwrap()).unwrap();
        facts.flag(kernel::load_with_ext(&back).is_ok());
        // user-space relocation then load
        facts.flag(kernel::load(&p).is_ok());
        // callbacks and kfuncs with program BTF
        for case in common::corpus::corpus() {
            if case.rule.is_none()
                && (!case.prog.kfuncs.is_empty() || case.name.starts_with("accept/bpf_loop"))
            {
                kernel::load_with_ext(&case.prog).unwrap_or_else(|e| panic!("{}: {e}", case.name));
            }
        }
    }
);

observe!(core_writes_negative_enumerators, facts, {
    let mut b = BtfBuilder::new();
    b.enumeration("vesper_sign", 4, &[("NEG", -1), ("POS", 1)]);
    let target = Btf::parse(&b.finish()).unwrap();
    let mut a = Asm::new();
    let local = LocalType::enumeration("vesper_sign", 4, &[("NEG", 1)]);
    a.core(
        Reg::R0,
        CoreSpec::enumval(CoreKind::EnumvalValue, local, "NEG").unwrap(),
    )
    .unwrap();
    a.exit();
    let p = a.finish("neg", ProgramType::Kprobe).unwrap();
    let r = apply(&p, &target).unwrap();
    facts.push(r.insns[0].imm);
});
