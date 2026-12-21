//! The interpreter runs every program type: tc (`__sk_buff` context with
//! packet pointers and writable fields), tracepoint (read-only record)
//! and kprobe (read-only `pt_regs`), and tail calls through program
//! arrays. Each program is checked by this crate's verifier first; where
//! the host permits `bpf()` the same program runs under
//! `BPF_PROG_TEST_RUN` (tc, XDP) and the results must be identical.
//! Tracepoint and kprobe programs cannot be test-run by the kernel; for
//! those the kernel verifier verdict is checked, and execution evidence
//! comes from the modelled contexts only.

pub mod verdict;
use verdict::observe;
use vesper_ebpf::helpers as h;
use vesper_ebpf::insn::{AluOp, JmpOp, Reg, Size};
use vesper_ebpf::interp::{
    Env, Input, LOOPBACK_IFINDEX, MAX_TAIL_CALL_CNT, SkbMeta, Task, run, run_skb, run_xdp,
};
use vesper_ebpf::program::{Asm, MapDef, MapKind, Program, ProgramType};
use vesper_ebpf::verifier::{PT_REGS_SIZE, SKB_DATA, SKB_DATA_END};
use vesper_ebpf::{VerifierPolicy, verify};

fn verified(p: Program) -> Program {
    if let Err(e) = verify(&p, &VerifierPolicy::default()) {
        panic!(
            "{}: {e}\n{}",
            p.name,
            vesper_ebpf::insn::disassemble(&p.insns)
        );
    }
    p
}

/// `r0 = ((u32 *)ctx)[off / 4]; exit`.
fn read_field(t: ProgramType, off: i16, size: Size) -> Program {
    let mut a = Asm::new();
    a.ldx(size, Reg::R0, Reg::R1, off);
    a.exit();
    verified(a.finish("read_field", t).unwrap())
}

/// The `__sk_buff` fields this crate's tc model reads.
const SKB_FIELDS: &[(i16, &str)] = &[
    (0, "len"),
    (4, "pkt_type"),
    (8, "mark"),
    (12, "queue_mapping"),
    (16, "protocol"),
    (24, "vlan_tci"),
    (28, "vlan_proto"),
    (32, "priority"),
    (36, "ingress_ifindex"),
    (40, "ifindex"),
    (44, "tc_index"),
    (48, "cb[0]"),
    (52, "cb[1]"),
    (56, "cb[2]"),
    (60, "cb[3]"),
    (64, "cb[4]"),
    (68, "hash"),
    (72, "tc_classid"),
];

fn eth(dst: [u8; 6], ether_type: u16, len: usize) -> Vec<u8> {
    let mut p = dst.to_vec();
    p.extend([0x02, 0, 0, 0, 0, 1]);
    p.extend(ether_type.to_be_bytes());
    p.resize(len.max(14), 0x5a);
    p
}

/// Packets that exercise every `pkt_type` and protocol rule of
/// `eth_type_trans`.
fn skb_packets() -> Vec<Vec<u8>> {
    let mut raw8023 = eth([0; 6], 0x0040, 60);
    raw8023[14] = 0xff;
    raw8023[15] = 0xff;
    vec![
        eth([0; 6], 0x0800, 64),
        eth([0xff; 6], 0x0806, 42),
        eth([0x01, 0x00, 0x5e, 0, 0, 1], 0x86dd, 80),
        eth([0x02, 0, 0, 0, 0, 2], 0x0800, 34),
        eth([0x02, 0, 0, 0, 0, 2], 0x88b5, 14),
        raw8023,
        eth([0; 6], 0x0040, 60),
    ]
}

observe!(skb_meta_follows_eth_type_trans, facts, {
    let p = skb_packets();
    let m: Vec<(u32, u16)> = p
        .iter()
        .map(|p| {
            let m = SkbMeta::test_run(p);
            (m.pkt_type, m.protocol)
        })
        .collect();
    facts.push(m);
    facts.count(SkbMeta::test_run(&p[0]).ifindex);
    facts.count(LOOPBACK_IFINDEX);
});

observe!(tc_reads_every_modelled_field, facts, {
    let pkt = eth([0xff; 6], 0x0800, 70);
    let meta = SkbMeta {
        mark: 7,
        priority: 9,
        cb: [1, 2, 3, 4, 5],
        hash: 0xabcd,
        tc_index: 3,
        ..SkbMeta::test_run(&pkt)
    };
    let mut got = Vec::new();
    for &(off, _) in SKB_FIELDS {
        let p = read_field(ProgramType::SchedCls, off, Size::W);
        let mut env = Env::new(&p);
        got.push(run_skb(&p, &mut env, &pkt, meta.clone()).unwrap().ret);
    }
    // protocol holds the two network-order bytes: 08 00 read as LE
    facts.push(got);
});

/// A tc program that bounds-checks and rewrites the packet, writes the
/// writable fields and returns `len + data[12]`.
fn tc_writer() -> Program {
    let mut a = Asm::new();
    let out = a.label();
    a.mov64(Reg::R6, Reg::R1);
    a.ldx(Size::W, Reg::R2, Reg::R6, SKB_DATA as i16);
    a.ldx(Size::W, Reg::R3, Reg::R6, SKB_DATA_END as i16);
    a.mov64(Reg::R4, Reg::R2);
    a.add64(Reg::R4, 14);
    a.mov64(Reg::R0, 2); // TC_ACT_SHOT
    a.jmp(JmpOp::Gt, Reg::R4, Reg::R3, out);
    a.ldx(Size::B, Reg::R5, Reg::R2, 12);
    a.st(Size::B, Reg::R2, 0, 0x42);
    a.st(Size::H, Reg::R2, 6, 0x1234);
    a.ldx(Size::W, Reg::R0, Reg::R6, 0);
    a.add64(Reg::R0, Reg::R5);
    a.mov64(Reg::R7, 0x55);
    a.stx(Size::W, Reg::R6, 8, Reg::R7); // mark
    a.stx(Size::W, Reg::R6, 32, Reg::R0); // priority
    a.ldx(Size::W, Reg::R8, Reg::R6, 48);
    a.add64(Reg::R8, 1);
    a.stx(Size::W, Reg::R6, 64, Reg::R8); // cb[4] = cb[0] + 1
    a.stx(Size::W, Reg::R6, 44, Reg::R8); // tc_index
    a.bind(out).unwrap();
    a.exit();
    verified(a.finish("tc_writer", ProgramType::SchedCls).unwrap())
}

fn u32_at(b: &[u8], at: usize) -> u32 {
    u32::from_le_bytes(b[at..at + 4].try_into().unwrap())
}

observe!(tc_writes_packet_and_fields, facts, {
    let p = tc_writer();
    let pkt = eth([0; 6], 0x0800, 40);
    let mut env = Env::new(&p);
    let meta = SkbMeta {
        cb: [10, 0, 0, 0, 0],
        ..SkbMeta::test_run(&pkt)
    };
    let r = run_skb(&p, &mut env, &pkt, meta).unwrap();
    facts.count(r.ret);
    facts.count(r.packet[0]);
    facts.push(&r.packet[6..8]);
    facts.push(&r.packet[8..]);
    facts.push(&pkt[8..]);
    facts.count(u32_at(&r.ctx, 8));
    facts.count(u32_at(&r.ctx, 32));
    facts.count(u32_at(&r.ctx, 64));
    facts.count(u32_at(&r.ctx, 44));
    // a runt packet takes the bounds-check exit
    let short = vec![0u8; 10];
    let meta = SkbMeta::test_run(&short);
    facts.count(run_skb(&p, &mut env, &short, meta).unwrap().ret);
});

/// A tracepoint program in the shape of `syscalls/sys_enter_*`: `id` (the
/// syscall number) at 8 and six `u64` arguments from 16; it stores
/// `args[0] + args[1]` under key `id` and returns `args[2]`.
fn tracepoint_prog() -> Program {
    let mut a = Asm::new();
    let m = a
        .map(MapDef::new("tp_sum", MapKind::Hash, 4, 8, 16))
        .unwrap();
    a.mov64(Reg::R6, Reg::R1);
    a.ldx(Size::DW, Reg::R7, Reg::R6, 16);
    a.ldx(Size::DW, Reg::R8, Reg::R6, 24);
    a.add64(Reg::R7, Reg::R8);
    a.stx(Size::DW, Reg::R10, -16, Reg::R7);
    a.ldx(Size::W, Reg::R9, Reg::R6, 8);
    a.stx(Size::W, Reg::R10, -4, Reg::R9);
    a.ld_map(Reg::R1, m);
    a.mov64(Reg::R2, Reg::R10);
    a.add64(Reg::R2, -4);
    a.mov64(Reg::R3, Reg::R10);
    a.add64(Reg::R3, -16);
    a.mov64(Reg::R4, 0);
    a.call(h::MAP_UPDATE_ELEM);
    a.ldx(Size::DW, Reg::R0, Reg::R6, 32);
    a.exit();
    verified(a.finish("tp", ProgramType::Tracepoint).unwrap())
}

fn sys_enter(nr: i32, args: [u64; 6]) -> Vec<u8> {
    let mut r = vec![0u8; 8]; // common_type, flags, preempt_count, pid
    r.extend(nr.to_le_bytes());
    r.extend([0u8; 4]);
    for a in args {
        r.extend(a.to_le_bytes());
    }
    r
}

observe!(tracepoint_reads_the_record, facts, {
    let p = tracepoint_prog();
    let mut env = Env::new(&p);
    let r = run(
        &p,
        &mut env,
        Input::Tracepoint(&sys_enter(3, [40, 2, 99, 0, 0, 0])),
    )
    .unwrap();
    facts.count(r.ret);
    facts.count(r.packet.len());
    facts.bytes(&env.map_get(0, &3u32.to_le_bytes()).unwrap());
    // a short record reads as zero past its end
    let r = run(
        &p,
        &mut env,
        Input::Tracepoint(&sys_enter(5, [1, 1, 0, 0, 0, 0])[..24]),
    )
    .unwrap();
    facts.count(r.ret);
    facts.bytes(&env.map_get(0, &5u32.to_le_bytes()).unwrap());
    // the common fields are not readable
    let bad = read_field(ProgramType::Kprobe, 0, Size::W);
    let mut bad = bad.clone();
    bad.prog_type = ProgramType::Tracepoint;
    facts.flag(verify(&bad, &VerifierPolicy::default()).is_err());
    let mut env = Env::new(&bad);
    facts.push((run(&bad, &mut env, Input::Tracepoint(&[0; 64]))).err());
    // oversized records and mismatched inputs are typed errors
    facts.push((run(&p, &mut Env::new(&p), Input::Tracepoint(&[0; 4096]))).err());
    facts.push((run(&p, &mut Env::new(&p), Input::Xdp(&[0; 64]))).err());
});

/// Offset of the first argument register in `pt_regs` (`di` on x86-64,
/// `regs[0]` on AArch64).
const ARG0: i16 = if cfg!(target_arch = "x86_64") { 112 } else { 0 };
const ARG1: i16 = if cfg!(target_arch = "x86_64") { 104 } else { 8 };

observe!(kprobe_reads_pt_regs_and_task, facts, {
    if PT_REGS_SIZE == 0 {
        eprintln!("kprobe contexts are not modelled on this architecture");
        facts.flag(false);
        facts.verdict(stringify!(kprobe_reads_pt_regs_and_task));
        return;
    }
    facts.flag(true);
    let mut a = Asm::new();
    a.mov64(Reg::R6, Reg::R1);
    a.call(h::GET_CURRENT_PID_TGID);
    a.mov64(Reg::R7, Reg::R0);
    a.alu64(AluOp::Rsh, Reg::R7, 32); // tgid
    a.mov64(Reg::R2, 16);
    a.mov64(Reg::R1, Reg::R10);
    a.add64(Reg::R1, -16);
    a.call(h::GET_CURRENT_COMM);
    a.ldx(Size::B, Reg::R8, Reg::R10, -16); // comm[0]
    a.ldx(Size::DW, Reg::R0, Reg::R6, ARG0);
    a.ldx(Size::DW, Reg::R9, Reg::R6, ARG1);
    a.alu64(AluOp::Mul, Reg::R0, Reg::R9);
    a.add64(Reg::R0, Reg::R7);
    a.alu64(AluOp::Lsh, Reg::R8, 40);
    a.add64(Reg::R0, Reg::R8);
    a.exit();
    let p = verified(a.finish("kp", ProgramType::Kprobe).unwrap());
    let mut regs = vec![0u8; PT_REGS_SIZE as usize];
    regs[ARG0 as usize..ARG0 as usize + 8].copy_from_slice(&6u64.to_le_bytes());
    regs[ARG1 as usize..ARG1 as usize + 8].copy_from_slice(&7u64.to_le_bytes());
    let mut env = Env::new(&p);
    env.task = Task::named("init", 1, 77);
    let r = run(&p, &mut env, Input::Kprobe(&regs)).unwrap();
    facts.count(r.ret);
    facts.push((run(&p, &mut env, Input::Kprobe(&regs[..8]))).err());
});

observe!(get_current_comm_truncates_and_pads, facts, {
    let mut a = Asm::new();
    a.mov64(Reg::R1, Reg::R10);
    a.add64(Reg::R1, -8);
    a.mov64(Reg::R2, 4);
    a.call(h::GET_CURRENT_COMM);
    a.ldx(Size::W, Reg::R0, Reg::R10, -8);
    a.exit();
    let p = verified(a.finish("comm", ProgramType::Tracepoint).unwrap());
    let mut env = Env::new(&p);
    env.task = Task::named("vesperd", 5, 5);
    let r = run(&p, &mut env, Input::Tracepoint(&[0; 16])).unwrap();
    facts.bytes(&r.ret.to_le_bytes()[..4]);
});

/// An XDP or tc owner that tail-calls slot `r = ctx-derived index` of a
/// program array and returns 1 when the call falls through.
fn owner(t: ProgramType, slots: u32, index: i32, counter: bool) -> Program {
    let mut a = Asm::new();
    let pa = a.map(MapDef::prog_array("jmp", slots)).unwrap();
    if counter {
        a.map(MapDef::new("hits", MapKind::Array, 4, 8, 1)).unwrap();
    }
    a.ld_map(Reg::R2, pa);
    a.mov64(Reg::R3, index);
    a.call(h::TAIL_CALL);
    a.mov64(Reg::R0, 1);
    a.exit();
    verified(a.finish("owner", t).unwrap())
}

/// A tail-call target: bumps `hits[0]`, then tail-calls slot `next` of the
/// same array (if any) and returns `ret` when that falls through.
fn target(t: ProgramType, slots: u32, next: Option<i32>, ret: i32) -> Program {
    let mut a = Asm::new();
    let pa = a.map(MapDef::prog_array("jmp", slots)).unwrap();
    let hits = a.map(MapDef::new("hits", MapKind::Array, 4, 8, 1)).unwrap();
    let skip = a.label();
    a.mov64(Reg::R6, Reg::R1);
    a.st(Size::W, Reg::R10, -4, 0);
    a.ld_map(Reg::R1, hits);
    a.mov64(Reg::R2, Reg::R10);
    a.add64(Reg::R2, -4);
    a.call(h::MAP_LOOKUP_ELEM);
    a.jmp(JmpOp::Eq, Reg::R0, 0, skip);
    a.mov64(Reg::R1, 1);
    a.atomic(
        Size::DW,
        vesper_ebpf::insn::AtomicOp::Add { fetch: false },
        Reg::R0,
        0,
        Reg::R1,
    );
    a.bind(skip).unwrap();
    if let Some(n) = next {
        a.mov64(Reg::R1, Reg::R6);
        a.ld_map(Reg::R2, pa);
        a.mov64(Reg::R3, n);
        a.call(h::TAIL_CALL);
    }
    a.mov64(Reg::R0, ret);
    a.exit();
    verified(a.finish("target", t).unwrap())
}

fn hits(env: &Env) -> u64 {
    u64::from_le_bytes(
        env.map_get(1, &0u32.to_le_bytes())
            .unwrap()
            .try_into()
            .unwrap(),
    )
}

observe!(tail_calls_jump_to_installed_targets, facts, {
    let t = ProgramType::Xdp;
    let own = owner(t, 4, 2, true);
    let mut env = Env::new(&own);
    let pkt = [0u8; 64];
    // empty slot: falls through
    let r = run_xdp(&own, &mut env, &pkt).unwrap();
    facts.num(r.ret);
    facts.count(r.tail_calls);
    // slot 2 -> target returning 3
    env.install_tail_call(0, 2, &target(t, 4, None, 3)).unwrap();
    let r = run_xdp(&own, &mut env, &pkt).unwrap();
    facts.num(r.ret);
    facts.count(r.tail_calls);
    facts.num(hits(&env));
    // slot 2 -> slot 3 -> slot 3 -> ...: a self tail call stops after
    // MAX_TAIL_CALL_CNT and returns from the last one
    env.install_tail_call(0, 2, &target(t, 4, Some(3), 5))
        .unwrap();
    env.install_tail_call(0, 3, &target(t, 4, Some(3), 6))
        .unwrap();
    let before = hits(&env);
    let r = run_xdp(&own, &mut env, &pkt).unwrap();
    facts.count(r.ret);
    facts.count(r.tail_calls);
    facts.count(hits(&env) - before);
    facts.flag(env.remove_tail_call(0, 2));
    facts.count(run_xdp(&own, &mut env, &pkt).unwrap().ret);
});

observe!(tail_call_install_errors_are_typed, facts, {
    let own = owner(ProgramType::Xdp, 4, 0, true);
    let mut env = Env::new(&own);
    let tgt = target(ProgramType::Xdp, 4, None, 0);
    facts.push(env.install_tail_call(1, 0, &tgt).err());
    facts.push(env.install_tail_call(0, 4, &tgt).err());
    facts.push((env.install_tail_call(0, 0, &target(ProgramType::SchedCls, 4, None, 0))).err());
    // a target whose program array has another size is another map
    facts.push((env.install_tail_call(0, 0, &target(ProgramType::Xdp, 8, None, 0))).err());
});

#[cfg(target_os = "linux")]
mod kernel {
    use super::*;
    use vesper_ebpf::kernel::{self, LoadError};

    fn available() -> bool {
        match kernel::probe() {
            Ok(()) => true,
            Err(e) => {
                eprintln!("kernel BPF evidence unavailable on this host: {e}");
                false
            }
        }
    }

    fn ctx_in(meta: &SkbMeta) -> Vec<u8> {
        // only the fields BPF_PROG_TEST_RUN accepts from user space
        let m = SkbMeta {
            mark: meta.mark,
            priority: meta.priority,
            cb: meta.cb,
            ..SkbMeta::default()
        };
        m.to_ctx(0)
    }

    observe!(tc_field_reads_match_the_kernel, facts, {
        if !available() {
            facts.flag(false);
            facts.verdict(stringify!(tc_field_reads_match_the_kernel));
            return;
        }
        facts.flag(true);
        let mut checked = 0;
        facts.count(SKB_FIELDS.len());
        facts.count(skb_packets().len());
        for &(off, name) in SKB_FIELDS {
            let p = read_field(ProgramType::SchedCls, off, Size::W);
            let loaded = kernel::load(&p).unwrap_or_else(|e| panic!("{name}: {e}"));
            for (i, pkt) in skb_packets().into_iter().enumerate() {
                let meta = SkbMeta {
                    mark: 0x1000 + i as u32,
                    priority: 0x2000 + i as u32,
                    cb: [i as u32, 11, 12, 13, 14],
                    ..SkbMeta::test_run(&pkt)
                };
                let k = kernel::test_run_ctx(&loaded.prog, &pkt, Some(&ctx_in(&meta)))
                    .unwrap_or_else(|e| panic!("{name} packet {i}: {e}"));
                let u = run_skb(&p, &mut Env::new(&p), &pkt, meta).unwrap();
                facts.count(k.retval);
                facts.num(u.ret);
                checked += 1;
            }
        }
        facts.count(checked);
        eprintln!("{checked} __sk_buff field reads identical to BPF_PROG_TEST_RUN");
    });

    observe!(tc_writes_match_the_kernel, facts, {
        if !available() {
            facts.flag(false);
            facts.verdict(stringify!(tc_writes_match_the_kernel));
            return;
        }
        facts.flag(true);
        let p = tc_writer();
        let loaded = kernel::load(&p).expect("loads");
        for len in [10usize, 14, 40, 100] {
            let pkt: Vec<u8> = (0..len as u8).collect();
            let meta = SkbMeta {
                mark: 3,
                priority: 4,
                cb: [10, 20, 30, 40, 50],
                ..SkbMeta::test_run(&pkt)
            };
            let k = match kernel::test_run_ctx(&loaded.prog, &pkt, Some(&ctx_in(&meta))) {
                Ok(k) => k,
                // the kernel refuses packets shorter than an Ethernet header
                Err(LoadError::Invalid(_)) if len < 14 => continue,
                Err(e) => panic!("{e}"),
            };
            let u = run_skb(&p, &mut Env::new(&p), &pkt, meta).unwrap();
            facts.count(k.retval);
            facts.num(u.ret);
            facts.push(&k.packet);
            facts.push(&u.packet);
            // ctx_out carries mark, priority and cb[] back
            for at in [8usize, 32, 48, 52, 56, 60, 64] {
                facts.count(u32_at(&k.ctx, at));
                facts.count(u32_at(&u.ctx, at));
            }
        }
    });

    /// Load `prog` against the maps of an owner.
    fn load_target(
        p: &Program,
        owner: &Program,
        maps: &[vesper_ebpf::kernel::Fd],
    ) -> kernel::Loaded {
        let fds: Vec<&kernel::Fd> = p
            .maps
            .iter()
            .map(|d| &maps[owner.maps.iter().position(|o| o == d).expect("shared map")])
            .collect();
        kernel::load_using(p, &fds).expect("target loads")
    }

    observe!(tail_calls_match_the_kernel, facts, {
        if !available() {
            facts.flag(false);
            facts.verdict(stringify!(tail_calls_match_the_kernel));
            return;
        }
        facts.flag(true);
        for t in [ProgramType::Xdp, ProgramType::SchedCls] {
            let own = owner(t, 4, 2, true);
            let loaded = kernel::load(&own).expect("owner loads");
            let mut env = Env::new(&own);
            let pkt = eth([0; 6], 0x0800, 64);
            let mut targets = Vec::new();
            let run_both = |env: &mut Env| {
                let k = if t == ProgramType::Xdp {
                    kernel::test_run(&loaded.prog, &pkt)
                } else {
                    let meta = SkbMeta::test_run(&pkt);
                    kernel::test_run_ctx(&loaded.prog, &pkt, Some(&ctx_in(&meta)))
                }
                .expect("test run");
                let u = if t == ProgramType::Xdp {
                    run_xdp(&own, env, &pkt)
                } else {
                    run_skb(&own, env, &pkt, SkbMeta::test_run(&pkt))
                }
                .unwrap();
                let kh = kernel::lookup(&loaded.maps[1], &0u32.to_le_bytes())
                    .unwrap()
                    .unwrap();
                (
                    k.retval as u64,
                    u.ret,
                    u64::from_le_bytes(kh[..8].try_into().unwrap()),
                )
            };
            let (k, u, kh) = run_both(&mut env);
            facts.count(k);
            facts.count(u);
            facts.count(kh);
            facts.count(hits(&env));
            for (slot, next, ret) in [(2u32, Some(3), 5), (3, Some(3), 6)] {
                let p = target(t, 4, next, ret);
                let l = load_target(&p, &own, &loaded.maps);
                kernel::update(
                    &loaded.maps[0],
                    &slot.to_le_bytes(),
                    &(l.prog.raw() as u32).to_ne_bytes(),
                )
                .expect("install");
                env.install_tail_call(0, slot, &p).unwrap();
                targets.push(l);
            }
            let (k, u, kh) = run_both(&mut env);
            facts.count(k);
            facts.count(u);

            facts.count(kh);
            facts.count(hits(&env));
            facts.count(MAX_TAIL_CALL_CNT);
        }
    });
}

observe!(get_current_comm_fills_a_reserved_ring_record, facts, {
    let mut a = Asm::new();
    let rb = a.map(MapDef::ringbuf("events", 4096)).unwrap();
    let out = a.label();
    a.ld_map(Reg::R1, rb);
    a.mov64(Reg::R2, 16);
    a.mov64(Reg::R3, 0);
    a.call(h::RINGBUF_RESERVE);
    a.jmp(JmpOp::Eq, Reg::R0, 0, out);
    a.mov64(Reg::R6, Reg::R0);
    a.mov64(Reg::R1, Reg::R6);
    a.mov64(Reg::R2, 16);
    a.call(h::GET_CURRENT_COMM);
    a.mov64(Reg::R1, Reg::R6);
    a.mov64(Reg::R2, 0);
    a.call(h::RINGBUF_SUBMIT);
    a.bind(out).unwrap();
    a.mov64(Reg::R0, 0);
    a.exit();
    let p = verified(a.finish("comm_event", ProgramType::Tracepoint).unwrap());
    let mut env = Env::new(&p);
    env.task = Task::named("vesperd", 5, 5);
    run(&p, &mut env, Input::Tracepoint(&[0; 16])).unwrap();
    let ring = env.ring(0).expect("ring");
    let mut rd =
        vesper_ebpf::interp::RingBufReader::new(&ring.data, ring.consumer, ring.producer).unwrap();

    facts.bytes(&rd.next_record().unwrap().unwrap());
});
