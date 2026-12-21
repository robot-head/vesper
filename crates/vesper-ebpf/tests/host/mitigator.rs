//! The §27.3 SYN-flood mitigator over packet fixtures: in this crate's
//! interpreter against the reference decision, and (when the host allows
//! `bpf()`) in the kernel via `BPF_PROG_TEST_RUN`, with the alerts read out
//! of the kernel ring buffer by the same reader used for the interpreter.

pub mod verdict;
use verdict::observe;
#[path = "../common/mod.rs"]
mod common;

use common::Rng;
use vesper_ebpf::interp::{RingBufReader, XdpEnv, run_xdp};
use vesper_ebpf::mitigator::{ALERTS_MAP, COUNTS_MAP, MitigatorConfig, build, reference_decision};
use vesper_ebpf::wire::{
    ETH_P_IPV4, EthIpv4TcpWire, IPPROTO_TCP, SynDropAlertWire, TCP_FLAG_ACK, TCP_FLAG_SYN,
    WireFrame, XdpAction,
};
use vesper_ebpf::{VerifierPolicy, verify};

const THRESHOLD: u64 = 3;

fn cfg() -> MitigatorConfig {
    MitigatorConfig {
        pps_threshold: THRESHOLD,
        max_sources: 1024,
        ring_bytes: 4096,
    }
}

fn tcp(src: u32, dport: u16, flags: u16) -> Vec<u8> {
    let h = EthIpv4TcpWire {
        dst_mac: [2, 0, 0, 0, 0, 1],
        src_mac: [2, 0, 0, 0, 0, 2],
        ether_type: ETH_P_IPV4,
        ver_ihl: 0x45,
        total_len: 40,
        ttl: 64,
        proto: IPPROTO_TCP,
        src_ipv4: src,
        dst_ipv4: 0x0a00_0001,
        src_port: 40000,
        dst_port: dport,
        seq_num: 1,
        data_offset_flags: (5 << 12) | flags,
        window_size: 1024,
        ..Default::default()
    };
    h.encode()
}

/// The same packet with an IPv4 header of `ihl` 32-bit words: options
/// (zero bytes) are inserted after the 20-byte base header, so the TCP
/// header starts at `14 + 4 * ihl`. `ihl` below 5 only rewrites the field.
fn tcp_ihl(src: u32, dport: u16, flags: u16, ihl: u8) -> Vec<u8> {
    let mut p = tcp(src, dport, flags);
    p[14] = 0x40 | (ihl & 0x0f);
    if ihl > 5 {
        let opts = vec![0u8; (usize::from(ihl) - 5) * 4];
        p.splice(34..34, opts);
    }
    p
}

fn alerts(env: &XdpEnv) -> Vec<SynDropAlertWire> {
    let ring = env.ring(ALERTS_MAP).expect("ring");
    let mut r = RingBufReader::new(&ring.data, ring.consumer, ring.producer).expect("reader");
    let mut out = Vec::new();
    while let Some(rec) = r.next_record().expect("record") {
        out.push(SynDropAlertWire::decode(&rec).expect("alert"));
    }
    out
}

observe!(wire_layouts_are_exact, facts, {
    facts.count(EthIpv4TcpWire::SIZE);
    facts.count(SynDropAlertWire::SIZE);
    let p = tcp(0xc0a8_0001, 80, TCP_FLAG_SYN);
    facts.count(p.len());
    facts.count(EthIpv4TcpWire::decode(&p).unwrap().src_ipv4);
    let a = SynDropAlertWire {
        src_ipv4: 0x0102_0304,
        dst_port: 0x0506,
        tcp_flags: 0x0002,
        observed_pps: 0x1122_3344_5566_7788,
    };
    let b = a.encode();
    facts.num(u64::from_be_bytes(b[..8].try_into().unwrap()));
    facts.num(u64::from_le_bytes(b[8..].try_into().unwrap()));
    facts.push(SynDropAlertWire::decode(&b).unwrap());
    facts.push(a);
    facts.flag(SynDropAlertWire::decode(&b[..15]).is_err());
});

observe!(verified_within_the_stack_budget, facts, {
    let p = build(&cfg()).unwrap();
    let r = verify(&p, &VerifierPolicy::default()).expect("mitigator verifies");
    facts.count(r.worst_stack);
});

observe!(fixtures_follow_the_specification, facts, {
    let p = build(&cfg()).unwrap();
    let mut env = XdpEnv::new(&p);
    let attacker = 0xc633_6407; // 198.51.100.7
    let peer = 0xcb00_7101; // 203.0.113.1
    // SYNs up to the threshold pass, then drop with one alert each
    for _ in 1..=6u64 {
        let r = run_xdp(&p, &mut env, &tcp(attacker, 443, TCP_FLAG_SYN)).unwrap();

        facts.count(r.ret);
    }
    let key = attacker.to_be_bytes();
    let count = env.map_get(COUNTS_MAP, &key).unwrap();
    facts.count(u64::from_le_bytes(count.try_into().unwrap()));
    let a = alerts(&env);
    facts.count(a.len());
    for al in &a {
        facts.count(al.src_ipv4);
        facts.count(al.dst_port);
        facts.count(al.tcp_flags);
        facts.count(al.observed_pps);
    }
    // established traffic from the same source is never dropped
    for flags in [TCP_FLAG_ACK, TCP_FLAG_SYN | TCP_FLAG_ACK, 0x18, 0x11, 0x3f] {
        let r = run_xdp(&p, &mut env, &tcp(attacker, 443, flags)).unwrap();
        facts.count(r.ret);
    }
    // other sources keep their own count
    let r = run_xdp(&p, &mut env, &tcp(peer, 22, TCP_FLAG_SYN)).unwrap();
    facts.count(r.ret);
    // short, non-IPv4 and non-TCP frames pass and are not counted
    let mut udp = tcp(attacker, 53, TCP_FLAG_SYN);
    udp[23] = 17;
    let mut arp = tcp(attacker, 0, TCP_FLAG_SYN);
    arp[12..14].copy_from_slice(&0x0806u16.to_be_bytes());
    let short = tcp(attacker, 443, TCP_FLAG_SYN)[..53].to_vec();
    for pkt in [udp, arp, short, Vec::new()] {
        let r = run_xdp(&p, &mut env, &pkt).unwrap();
        facts.count(r.ret);
    }
    facts.count(u64::from_le_bytes(
        env.map_get(COUNTS_MAP, &key).unwrap().try_into().unwrap(),
    ));
    // flags above the low 6 bits (ECE/CWR/NS) do not change the decision
    let r = run_xdp(&p, &mut env, &tcp(attacker, 443, 0x1c0 | TCP_FLAG_SYN)).unwrap();
    facts.count(r.ret);
});

observe!(ipv4_options_do_not_hide_the_tcp_flags, facts, {
    let p = build(&cfg()).unwrap();
    let mut env = XdpEnv::new(&p);
    let src = 0xc633_6408;
    // SYN after 4 bytes of options; the ack number (where a fixed offset
    // would look for flags) is zero
    for _ in 1..=5u64 {
        let pkt = tcp_ihl(src, 443, TCP_FLAG_SYN, 6);
        let r = run_xdp(&p, &mut env, &pkt).unwrap();

        facts.count(r.ret);
    }
    let a = alerts(&env);
    facts.count(a.len());
    for al in &a {
        facts.count(al.dst_port);
        facts.count(al.tcp_flags);
    }
    // ACK with options passes even though the first four option bytes
    // would look like SYN at the fixed offset
    let mut ack = tcp_ihl(src, 443, TCP_FLAG_ACK, 6);
    ack[46] = 0x50;
    ack[47] = TCP_FLAG_SYN as u8;
    let r = run_xdp(&p, &mut env, &ack).unwrap();
    facts.count(r.ret);
    // maximal options (IHL 15)
    let r = run_xdp(&p, &mut env, &tcp_ihl(src, 443, TCP_FLAG_SYN, 15)).unwrap();
    facts.count(r.ret);
    let count = |env: &XdpEnv| {
        u64::from_le_bytes(
            env.map_get(COUNTS_MAP, &src.to_be_bytes())
                .unwrap()
                .try_into()
                .unwrap(),
        )
    };
    facts.count(count(&env));
    // malformed IHL, or a TCP header cut off by the options: pass, uncounted
    for pkt in [
        tcp_ihl(src, 443, TCP_FLAG_SYN, 4),
        tcp_ihl(src, 443, TCP_FLAG_SYN, 0),
        tcp_ihl(src, 443, TCP_FLAG_SYN, 15)[..93].to_vec(),
    ] {
        let r = run_xdp(&p, &mut env, &pkt).unwrap();
        facts.count(r.ret);
    }
    facts.count(count(&env));
});

observe!(a_full_ring_still_drops, facts, {
    let p = build(&cfg()).unwrap();
    let mut env = XdpEnv::new(&p);
    let src = 0x0a0a_0a0a;
    let mut drops = 0;
    for _ in 0..400 {
        let r = run_xdp(&p, &mut env, &tcp(src, 80, TCP_FLAG_SYN)).unwrap();
        if r.ret == XdpAction::Drop as u64 {
            drops += 1;
        }
    }
    facts.count(drops);
    // 4096-byte ring, 24 bytes per record: 170 alerts fit
    facts.count(alerts(&env).len());
});

observe!(random_packets_match_the_reference_decision, facts, {
    let p = build(&cfg()).unwrap();
    let mut env = XdpEnv::new(&p);
    let mut model: std::collections::HashMap<u32, u64> = Default::default();
    let mut rng = Rng(77);
    for _ in 0..20_000 {
        let src = rng.pick(&[1u32, 2, 3, 0xffff_ffff]);
        let ihl = if rng.chance(25) {
            rng.below(16) as u8
        } else {
            5
        };
        let mut pkt = tcp_ihl(src, rng.below(65536) as u16, rng.below(64) as u16, ihl);
        if rng.chance(10) {
            pkt[12] = rng.next() as u8;
        }
        if rng.chance(10) {
            pkt[23] = rng.next() as u8;
        }
        if rng.chance(10) {
            pkt.truncate(rng.below(60) as usize);
        }
        let extra = rng.below(20) as usize;
        pkt.extend(rng.bytes(extra));
        let (want, count) = reference_decision(&pkt, model.get(&src).copied(), THRESHOLD);
        let got = run_xdp(&p, &mut env, &pkt).unwrap();
        facts.num(got.ret);
        facts.num(want as u64);
        if let Some(c) = count {
            model.insert(src, c);
        }
    }
});

#[cfg(target_os = "linux")]
observe!(kernel_runs_the_mitigator_identically, facts, {
    use vesper_ebpf::kernel;
    if let Err(e) = kernel::probe() {
        eprintln!("kernel BPF evidence unavailable on this host: {e}");
        facts.flag(false);
        facts.verdict(stringify!(kernel_runs_the_mitigator_identically));
        return;
    }
    facts.flag(true);
    kernel::pin_to_cpu(0).expect("pin to CPU 0");
    let p = build(&cfg()).unwrap();
    let loaded = kernel::load(&p).expect("kernel verifier accepts the mitigator");
    let mut ring = kernel::MappedRing::new(&loaded.maps[ALERTS_MAP], 4096).expect("mmap ringbuf");
    let mut env = XdpEnv::new(&p);
    let mut rng = Rng(5);
    let srcs = [0x0a00_0002u32, 0x0a00_0003];
    for _ in 0..200 {
        let src = rng.pick(&srcs);
        let flags = rng.pick(&[TCP_FLAG_SYN, TCP_FLAG_SYN, TCP_FLAG_ACK, 0x12]);
        let ihl = rng.pick(&[5u8, 5, 6, 15, 4]);
        let pkt = tcp_ihl(src, 8080, flags, ihl);
        let k = kernel::test_run(&loaded.prog, &pkt).expect("test run");
        let u = run_xdp(&p, &mut env, &pkt).unwrap();
        facts.count(k.retval);
        facts.count(u.ret);
        facts.push(&k.packet);
        facts.push(&u.packet);
    }
    // per-source counts: the kernel's per-CPU values summed over CPUs
    let cpus = kernel::possible_cpus().unwrap();
    facts.count(cpus);
    for src in srcs {
        let key = src.to_be_bytes();
        let kv = kernel::lookup(&loaded.maps[COUNTS_MAP], &key).unwrap();
        facts.flag(kv.is_some());
        if let Some(v) = &kv {
            facts.count(v.len());
        }
        let ksum: u64 = kv
            .map(|v| {
                v.chunks(8)
                    .map(|c| u64::from_le_bytes(c.try_into().unwrap()))
                    .sum()
            })
            .unwrap_or(0);
        let mine = env
            .map_get(COUNTS_MAP, &key)
            .map_or(0, |v| u64::from_le_bytes(v.try_into().unwrap()));
        facts.count(ksum);
        facts.num(mine);
    }
    // a key of the wrong size is refused before the syscall
    facts.flag(kernel::lookup(&loaded.maps[COUNTS_MAP], &[0u8; 2]).is_err());
    // the kernel ring holds exactly the interpreter's alerts
    let (data, cons, prod) = ring.snapshot();
    let mut r = RingBufReader::new(&data, cons, prod).unwrap();
    let mut kernel_alerts = Vec::new();
    while let Some(rec) = r.next_record().unwrap() {
        kernel_alerts.push(SynDropAlertWire::decode(&rec).unwrap());
    }
    ring.set_consumer(r.consumer());
    facts.count(kernel_alerts.len());
    facts.push(&kernel_alerts);
    facts.push(alerts(&env));
});
